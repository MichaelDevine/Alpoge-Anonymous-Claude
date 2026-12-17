module
public import Proofs.MvPolynomial.MvpolyMatrixZmodEqZero
public import Proofs.Matrix.MatrixZmodPrimeEq19
public import Proofs.Polynomial.PolyLaurentMatrixEq9
public import Proofs.Matrix.MatrixSubmoduleZmodEqZero

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem complex_coeff_of_laurent_lem (f g : LaurentSeries ℚ) (n : ℤ) :
    HasSum (fun i : ℤ => (f.coeff i : ℂ) * (g.coeff (n - i) : ℂ)) ((f * g).coeff n : ℂ) := by
  classical
  set s := Finset.antidiagonal f.isPWO_support g.isPWO_support n with hs
  have hmem : ∀ aux_sym_9412 ∈ s, aux_sym_9412.2 = n - aux_sym_9412.1 := fun aux_sym_9412 hij => by
    simp only [hs, Finset.mem_antidiagonal] at hij
    omega
  have hinj : Set.InjOn Prod.fst (s : Set (ℤ × ℤ)) := fun x hx y hy hxy =>
    Prod.ext hxy (by rw [hmem x hx, hmem y hy, hxy])
  have hsum : ((f * g).coeff n : ℂ) =
      ∑ i ∈ s.image Prod.fst, (f.coeff i : ℂ) * (g.coeff (n - i) : ℂ) := by
    rw [Finset.sum_image hinj, HahnSeries.coeff_mul]
    push_cast
    exact Finset.sum_congr rfl fun aux_sym_9412 hij => by rw [hmem aux_sym_9412 hij]
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  refine hi (Finset.mem_image.2 ⟨(i, n - i), ?_, rfl⟩)
  simp only [hs, Finset.mem_antidiagonal, HahnSeries.mem_support]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by ring⟩

private def AuxNs2277 (z : ℂ) (f : LaurentSeries ℚ) (s : ℂ) : Prop :=
  HasSum (fun n : ℤ => (f.coeff n : ℂ) * z ^ n) s

private theorem AuxNs2277.mul {z : ℂ} (hz : z ≠ 0) {f g : LaurentSeries ℚ} {s t : ℂ}
    (hf : AuxNs2277 z f s) (hg : AuxNs2277 z g t) : AuxNs2277 z (f * g) (s * t) := by
  have h := HasSum.mul hf hg
    (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun x => (x.2, x.1 - x.2)
      invFun := fun x => (x.1 + x.2, x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  refine HasSum.prod_fiberwise (e.hasSum_iff.2 h) fun n => ?_
  convert (complex_coeff_of_laurent_lem f g n).mul_right (z ^ n) using 2 with i
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [show z ^ n = z ^ i * z ^ (n - i) by rw [← zpow_add₀ hz]; congr 1; ring]
  ring

private theorem laurent_of_complex_lem_2 (z : ℂ) (r : ℚ) : AuxNs2277 z (HahnSeries.C r) r := by
  have h := hasSum_single (f := fun n : ℤ => ((HahnSeries.C r : LaurentSeries ℚ).coeff n : ℂ) * z ^ n)
    0 fun n hn => by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn, Rat.cast_zero, zero_mul]
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, zpow_zero, mul_one] at h
  exact h

private noncomputable def laurentSubringComplexDef {z : ℂ} (hz : z ≠ 0) : Subring (LaurentSeries ℚ × ℂ) where
  carrier := {x | AuxNs2277 z x.1 x.2}
  mul_mem' hx hy := AuxNs2277.mul hz hx hy
  one_mem' := by simpa using laurent_of_complex_lem_2 z 1
  add_mem' {x y} hx hy := by
    simpa [AuxNs2277, add_mul] using HasSum.add hx hy
  zero_mem' := by simpa using laurent_of_complex_lem_2 z 0
  neg_mem' {x} hx := by
    simpa [AuxNs2277] using HasSum.neg hx

private theorem det_ne_zero_of_laurent_matrix_lem {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℂ} (hz : z ≠ 0)
    {Φ : Matrix ι ι (LaurentSeries ℚ)} {V : Matrix ι ι ℂ} (h : ∀ l i, AuxNs2277 z (Φ l i) (V l i))
    (hV : V.det ≠ 0) : Φ.det ≠ 0 := by
  intro h0
  let W : Matrix ι ι (laurentSubringComplexDef hz) := Matrix.of fun l i => ⟨(Φ l i, V l i), h l i⟩
  have h1 : (W.det : LaurentSeries ℚ × ℂ).1 = Φ.det :=
    ((RingHom.fst _ _).comp (laurentSubringComplexDef hz).subtype).map_det W
  have h2 : (W.det : LaurentSeries ℚ × ℂ).2 = V.det :=
    ((RingHom.snd _ _).comp (laurentSubringComplexDef hz).subtype).map_det W
  have h3 : AuxNs2277 z _ _ := W.det.2
  rw [h1, h2, h0] at h3
  exact hV (h3.unique (by simp))

private theorem matrix_det_ne_zero_of_submodule_lem_2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Set (ι → ℂ)} (hT : Submodule.span ℂ T = ⊤) :
    ∃ V : Matrix ι ι ℂ, (∀ l, V l ∈ T) ∧ V.det ≠ 0 := by
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ T
  have hcard : Fintype.card ι = Module.finrank ℂ (Submodule.span ℂ T) := by
    rw [hT, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨Matrix.of fun l => f (e l), fun l => hf _, ?_⟩
  have h : LinearIndependent ℂ (Matrix.of fun l => f (e l)).row := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero

private theorem laurent_coeff_lt_of_matrix_lem {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι (LaurentSeries K)) (hΦ : Φ.det ≠ 0) {J : LaurentSeries K}
    (aux_sym_5952 : J.coeff (-1) = 1) (hJ' : ∀ n < -1, J.coeff n = 0) (N : Submodule K (ι → ℤ → K))
    (hN : ∀ l (k : ℕ), (fun i => (J ^ k * Φ l i).coeff) ∈ N) :
    ∃ B : ℕ, ∀ v : ι → LaurentSeries K, ∃ u ∈ N, ∀ i (n : ℤ), n < -(B : ℤ) → (v i).coeff n = u i n := by
  let e := Fintype.equivFin ι
  obtain ⟨B, hB⟩ := poly_laurent_eq_zero_of_matrix_lem (Φ.submatrix e.symm e.symm)
    (by rwa [Matrix.det_submatrix_equiv_self]) aux_sym_5952 hJ'
  refine ⟨B, fun v => ?_⟩
  obtain ⟨P, hP⟩ := hB (v ∘ e.symm)
  refine ⟨∑ l, ∑ k ∈ Finset.range ((P l).natDegree + 1),
    (P l).coeff k • fun i => (J ^ k * Φ (e.symm l) i).coeff,
    N.sum_mem fun l _ => N.sum_mem fun k _ => N.smul_mem _ (hN _ k), fun i n hn => ?_⟩
  have h := hP (e i) n hn
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.submatrix_apply,
    HahnSeries.coeff_sub, sub_eq_zero, HahnSeries.coeff_sum] at h
  simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_assoc, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

private def aux_sym_269 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ := (-X.det).val

private theorem aux_eq_lem_6373 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : aux_sym_269 (-X) = aux_sym_269 X := by
  simp [aux_sym_269, Matrix.det_neg]

private theorem eq_of_matrix_det_lem_39 {m : ℤ} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hm : (m : ZMod p) = -X.det) : ∃ n : ℤ, m = p * n + aux_sym_269 X := by
  have h : ((m - aux_sym_269 X : ℤ) : ZMod p) = 0 := by simp [aux_sym_269, hm]
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h
  exact ⟨n, by omega⟩

variable (p) in
private noncomputable def matrixSubmoduleZmodDef : Submodule ℚ (Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ → ℚ) where
  carrier := {u | ∃ P ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p,
    ∀ (m : ℕ) X (n : ℤ), -(m : ℤ) = p * n + aux_sym_269 X → P (m, X) = u X n}
  add_mem' := by
    rintro u v ⟨P, hP, hu⟩ ⟨Q, hQ, aux_sym_6589⟩
    exact ⟨P + Q, add_mem hP hQ, fun m X n h => by simp [hu m X n h, aux_sym_6589 m X n h]⟩
  zero_mem' := ⟨0, zero_mem _, fun _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro r u ⟨P, hP, hu⟩
    exact ⟨r • P, Submodule.smul_mem _ r hP, fun m X n h => by simp [hu m X n h]⟩

private theorem aux_lem_29187 (c : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℚ) (B : ℕ)
    (hc : ∀ m X, B < m → c m X = 0) :
    ∃ P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ, ∀ m X, P (m, X) = c m X := by
  classical
  refine ⟨Finsupp.onFinset (Finset.range (B + 1) ×ˢ Finset.univ) (fun x => c x.1 x.2) ?_,
    fun _ _ => rfl⟩
  rintro ⟨m, X⟩ h
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  by_contra h'
  exact h (hc m X (by omega))

private theorem mem_of_matrix_zmod_lem_9 {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∀ m X, P (m, -X) = -P (m, X)) : P ∈ matrixDetSubmoduleDef_3 p := by
  classical
  have h : P = ∑ x ∈ P.support, (P x / 2) •
      (Finsupp.single x (1 : ℚ) - Finsupp.single (x.1, -x.2) 1) := by
    ext ⟨m, X⟩
    have hneg : ∀ x : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p), ((x.1, -x.2) = (m, X)) ↔ x = (m, -X) := by
      rintro ⟨m', X'⟩
      simp [neg_eq_iff_eq_neg]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
      Finsupp.single_apply, hneg, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finsupp.mem_support_iff, hP]
    by_cases h0 : P (m, X) = 0
    · simp [h0]
    · simp only [ne_eq, h0, not_false_eq_true, neg_eq_zero, ite_true]
      ring
  rw [h]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Or.inr ⟨x.1, x.2, rfl⟩))

private theorem coeff_mem_of_laurent_matrix_lem {w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ}
    (hw : ∀ X, w (-X) = -w X) : (fun X => (w X).coeff) ∈ matrixSubmoduleZmodDef p := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨P, hP⟩ := aux_lem_29187 (fun m X => (w X).coeff ((-(m : ℤ) - aux_sym_269 X) / p))
    (p * ∑ X, (w X).order.natAbs) fun m X hm => by
      refine HahnSeries.coeff_eq_zero_of_lt_order ((Int.ediv_lt_iff_lt_mul hp).2 ?_)
      have hle : (w X).order.natAbs ≤ ∑ X, (w X).order.natAbs :=
        Finset.single_le_sum (f := fun X => (w X).order.natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ X)
      generalize ∑ X, (w X).order.natAbs = S at hm hle
      have h1 : (p : ℤ) * S < m := by exact_mod_cast hm
      have h2 : -(S : ℤ) ≤ (w X).order := by omega
      nlinarith [Int.natCast_nonneg (aux_sym_269 X)]
  refine ⟨P, Submodule.mem_sup_right (mem_of_matrix_zmod_lem_9 fun m X => ?_), fun m X n h => ?_⟩
  · simp [hP, hw, aux_eq_lem_6373]
  · rw [hP, h, add_sub_cancel_right, Int.mul_ediv_cancel_left _ hp.ne']

private def AuxNs352 (w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ)
    (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  ∃ A c, AuxNs596 F A c ∧ ∀ (n : ℤ) X, c (p * n + aux_sym_269 X) X = ((w X).coeff n : ℂ)

private theorem AuxNs6511.aux_exists_lem_505 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hF : AuxNs6511 F) : ∃ w, AuxNs352 w F := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨-, A, d, c, hd, hc, hz⟩ := hF
  choose z hz using hz
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun X => HahnSeries.ofSuppBddBelow (fun n : ℤ => (z (p * n + aux_sym_269 X) X : ℚ) / d)
    ⟨-(A + aux_sym_269 X : ℤ), fun n hn => ?_⟩, A, c, hc, fun n X => by
      change _ = (((z (p * n + aux_sym_269 X) X : ℚ) / d : ℚ) : ℂ)
      simp [hz]⟩
  by_contra hlt
  have h0 := (hc X).2.1 (p * n + aux_sym_269 X) (by
    nlinarith [Int.natCast_nonneg (aux_sym_269 X), Int.natCast_nonneg A])
  rw [hz, div_eq_zero_iff, or_iff_left hd', Int.cast_eq_zero] at h0
  exact hn (by simp [h0])

private theorem AuxNs352.coeff_mem_of_laurent_matrix_lem_2 {w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ}
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hw : AuxNs352 w F) (hF : AuxNs6511 F) :
    (fun X => (w X).coeff) ∈ matrixSubmoduleZmodDef p := by
  obtain ⟨A, c, hc, hw⟩ := hw
  obtain ⟨-, A', d, c', hd, hc', hz⟩ := id hF
  obtain rfl := hc.aux_sym_213 hc'
  choose z hz using hz
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨P, hP⟩ := aux_lem_29187 (fun m X => (z (-(m : ℤ)) X : ℚ) / d) A fun m X hm => by
    have h0 := (hc X).2.1 (-(m : ℤ)) (by omega)
    rw [hz, div_eq_zero_iff, or_iff_left hd', Int.cast_eq_zero] at h0
    simp [h0]
  have hPc : ∀ (m : ℕ) X, c (-(m : ℤ)) X = (P (m, X) : ℂ) := fun m X => by simp [hP, hz]
  refine ⟨P, Submodule.mem_sup_left (Submodule.subset_span ⟨F, hF, A, c, hc, hPc⟩),
    fun m X n h => ?_⟩
  have h1 := hPc m X
  rw [h, hw] at h1
  exact_mod_cast h1.symm

private noncomputable def aux_sym_965 (a : ℕ → ℤ) : LaurentSeries ℚ :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => if -1 ≤ n then (a (n + 1).toNat : ℚ) else 0)
    ⟨-1, fun n hn => by
      by_contra h
      exact hn (ite_eq_right h)⟩

private theorem coeff_le_lem_24 (a : ℕ → ℤ) (n : ℤ) :
    (aux_sym_965 a).coeff n = if -1 ≤ n then (a (n + 1).toNat : ℚ) else 0 := rfl

private theorem AuxNs352.of_matrix_zmod_lem_14 {a : ℕ → ℤ} (ha : AuxNs6518 1 1 aux_sym_10519 (fun k => (a k : ℂ)))
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ} {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hw : AuxNs352 w F) :
    AuxNs352 (fun X => aux_sym_965 a * w X) (fun X τ => aux_sym_10519 τ * F X τ) := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨A, c, hc, hw⟩ := hw
  refine ⟨_, _, hc.of_matrix_zmod_lem_14 ha, fun n X => ?_⟩
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - 1 := fun k l h => by
    simpa using h
  have h1 := (hinj.hasSum_iff fun i hi => by
    have : ¬ -1 ≤ i := fun h => hi ⟨(i + 1).toNat, by simp only; omega⟩
    simp [coeff_le_lem_24, this]).2 (complex_coeff_of_laurent_lem (aux_sym_965 a) (w X) n)
  refine HasSum.unique (L := SummationFilter.unconditional ℕ)
    (hasSum_sum_of_ne_finset_zero fun k hk => ?_) ?_
  · simp only [Finset.mem_range, not_lt] at hk
    have hk' : p * n + aux_sym_269 X + A + p < (k : ℤ) := by omega
    rw [(hc X).2.1 _ (by nlinarith [Int.natCast_nonneg k]), mul_zero]
  · convert h1 using 2 with k
    have hk : (-1 : ℤ) ≤ k - 1 := by omega
    simp only [Function.comp_apply, coeff_le_lem_24, hk, ite_true, sub_add_cancel, Int.toNat_natCast,
      Rat.cast_intCast, ← hw]
    congr 2
    ring

private theorem AuxNs352.of_laurent_matrix_lem {w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ}
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hw : AuxNs352 w F) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    AuxNs2277 (Function.Periodic.qParam p τ ^ p) (w X)
      ((Function.Periodic.qParam p τ ^ aux_sym_269 X)⁻¹ * F X τ) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨A, c, hc, hw⟩ := hw
  obtain ⟨⟨-, hs⟩, aux_sym_8976, hcong⟩ := hc X
  set T := Function.Periodic.qParam p τ
  have hT : T ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - A := fun k l h => by
    simpa using h
  have h1 : HasSum (fun m : ℤ => c m X * T ^ m) (F X τ) := by
    refine (hinj.hasSum_iff fun i hi => ?_).1 ?_
    · rw [aux_sym_8976 i (by
        by_contra h
        exact hi ⟨(i + A).toNat, by simp only; omega⟩), zero_mul]
    · convert (hs τ).mul_left (T ^ A)⁻¹ using 1
      · funext k
        simp only [Function.comp_apply, zpow_sub₀ hT, zpow_natCast]
        ring
      · exact (inv_mul_cancel_left₀ (pow_ne_zero _ hT) _).symm
  have h_step_21209 : Function.Injective fun n : ℤ => p * n + aux_sym_269 X := fun k l h =>
    mul_left_cancel₀ hp (add_right_cancel h)
  have h2 := (h_step_21209.hasSum_iff fun m hm => by
    rw [hcong m fun h => hm (by
      obtain ⟨n, hn⟩ := eq_of_matrix_det_lem_39 h
      exact ⟨n, hn.symm⟩), zero_mul]).2 h1
  convert h2.mul_left (T ^ aux_sym_269 X)⁻¹ using 1
  unfold AuxNs2277
  congr! 2 with n
  simp only [Function.comp_apply, hw, zpow_add₀ hT, _root_.zpow_mul, zpow_natCast]
  field_simp

private theorem laurent_matrix_ne_zero_of_complex_lem (hW : matrixZmodDef_19) (hE : zmodComplexDef_3) (hG : ringHomZmodComplexDef)
    (hS : zmodComplexDef_18) (aux_sym_5952 : auxDef_3268) (h_step_40867 : complexDef_569) {a : ℕ → ℤ}
    (ha : AuxNs6518 1 1 aux_sym_10519 (fun k => (a k : ℂ))) :
    ∃ Φ : Matrix (Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix (Fin 2) (Fin 2) (ZMod p)) (LaurentSeries ℚ),
      Φ.det ≠ 0 ∧ ∀ l (k : ℕ), (fun X => (aux_sym_965 a ^ k * Φ l X).coeff) ∈ matrixSubmoduleZmodDef p := by
  classical
  obtain ⟨τ, hτ⟩ := h_step_40867.1 1
  set T := Function.Periodic.qParam p τ with h_step_53689
  have hT : T ≠ 0 := Function.Periodic.qParam_ne_zero _
  let S : Set (Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) := {v | ∃ w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ,
    (∀ k : ℕ, (fun X => (aux_sym_965 a ^ k * w X).coeff) ∈ matrixSubmoduleZmodDef p) ∧
      ∀ X, AuxNs2277 (T ^ p) (w X) (v X)}
  have aux_sym_4336 : ∀ F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, AuxNs6511 F →
      (fun X => (T ^ aux_sym_269 X)⁻¹ * F X τ) ∈ S := fun F hF => by
    obtain ⟨w, hw⟩ := hF.aux_exists_lem_505
    refine ⟨w, fun k => ?_, fun X => hw.of_laurent_matrix_lem X τ⟩
    suffices h : ∃ G, AuxNs6511 G ∧ AuxNs352 (fun X => aux_sym_965 a ^ k * w X) G from
      h.elim fun G hG => hG.2.coeff_mem_of_laurent_matrix_lem_2 hG.1
    induction k with
    | zero => exact ⟨F, hF, by simpa using hw⟩
    | succ k ih =>
      obtain ⟨G, aux_sym_4939, aux_sym_7803⟩ := ih
      exact ⟨_, aux_sym_4939.of_matrix_zmod_lem_14 h_step_40867 ha, by simpa only [pow_succ', mul_assoc] using aux_sym_7803.of_matrix_zmod_lem_14 ha⟩
  have h_step_26873 : Submodule.span ℂ S = ⊤ := by
    refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℂ _)).2 fun Y => ?_
    let r : Matrix (Fin 2) (Fin 2) (ZMod p) → ℚ := fun X => if X = Y then 1 else 0
    have hodd : (fun X => ((r X - r (-X) : ℚ) : ℂ)) ∈ S :=
      ⟨fun X => HahnSeries.C (r X - r (-X)), fun k => coeff_mem_of_laurent_matrix_lem fun X => by
        simp only [neg_neg, ← mul_neg, ← map_neg, neg_sub], fun X => laurent_of_complex_lem_2 _ _⟩
    obtain ⟨n, F, b, hF, hb⟩ := matrix_zmod_eq_lem_2 hW hE hG hS aux_sym_5952 (τ₁ := τ)
      (by rw [hτ]; norm_num) (by rw [hτ]; norm_num)
      (fun X => T ^ aux_sym_269 X * ((r X + r (-X) : ℚ) : ℂ)) fun X => by
        rw [aux_eq_lem_6373, neg_neg, add_comm]
    have he : Pi.basisFun ℂ _ Y = (1 / 2 : ℂ) • ((fun X => ((r X - r (-X) : ℚ) : ℂ)) +
        ∑ i, b i • fun X => (T ^ aux_sym_269 X)⁻¹ * F i X τ) := by
      funext X
      have h1 : ∑ i, b i * ((T ^ aux_sym_269 X)⁻¹ * F i X τ) = ((r X + r (-X) : ℚ) : ℂ) := by
        rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hT)).2 (hb X), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [Pi.basisFun_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, h1,
        Pi.single_apply]
      push_cast
      by_cases h : X = Y <;> simp [r, h, one_add_one_eq_two]
    rw [he]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span hodd) (Submodule.sum_mem _
      fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (aux_sym_4336 _ (hF i)))))
  obtain ⟨V, hV, aux_sym_6395⟩ := matrix_det_ne_zero_of_submodule_lem_2 h_step_26873
  choose w hw aux_sym_1515 using hV
  exact ⟨Matrix.of w, det_ne_zero_of_laurent_matrix_lem (pow_ne_zero _ hT) aux_sym_1515 aux_sym_6395, hw⟩

theorem of_complex_lem_531 (hW : matrixZmodDef_19) (hE : zmodComplexDef_3) (hG : ringHomZmodComplexDef) (hS : zmodComplexDef_18)
    (aux_sym_5952 : auxDef_3268) (h_step_40867 : complexDef_569) {a : ℕ → ℤ} (ha : AuxNs6518 1 1 aux_sym_10519 (fun k => (a k : ℂ))) (ha0 : a 0 = 1) : FiniteDimensional ℚ (matrixZmodDef_30 p) := by
  classical
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨Φ, hΦ, hN⟩ := laurent_matrix_ne_zero_of_complex_lem (p := p) hW hE hG hS aux_sym_5952 h_step_40867 ha
  obtain ⟨B, hB⟩ := laurent_coeff_lt_of_matrix_lem Φ hΦ (J := aux_sym_965 a) (by simp [coeff_le_lem_24, ha0])
    (fun n hn => by simp [coeff_le_lem_24, not_le.2 hn]) _ hN
  let s : Finset (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
    (Finset.range (p * B + 1) ×ˢ Finset.univ).image fun x => Finsupp.single x 1
  let U := (matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p) ⊔ Submodule.span ℚ (s : Set (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ))
  have aux_sym_8976 : ∀ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), (m : ZMod p) ≠ X.det ∨ m ≤ p * B →
      Finsupp.single (m, X) (1 : ℚ) ∈ U := by
    rintro m X (h | h)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_image_of_mem _
        (by simpa using Nat.lt_succ_of_le h)))
  have hU : U = ⊤ := by
    refine (Submodule.eq_top_iff_forall_basis_mem Finsupp.basisSingleOne).2 fun ⟨m, X⟩ => ?_
    rw [Finsupp.coe_basisSingleOne]
    by_cases hm : (m : ZMod p) = X.det
    swap
    · exact aux_sym_8976 m X (Or.inl hm)
    obtain ⟨n, hn⟩ := eq_of_matrix_det_lem_39 (m := -(m : ℤ)) (X := X) (by simp [hm])
    obtain ⟨u, ⟨P, hP, h_step_32599⟩, hu⟩ := hB (Pi.single X (HahnSeries.single n 1))
    set D := Finsupp.single (m, X) (1 : ℚ) - P with hD
    have h_step_36136 : D ∈ U := by
      rw [← D.sum_single]
      refine Submodule.sum_mem _ fun ⟨m', X'⟩ hx => ?_
      rw [← Finsupp.smul_single_one]
      refine Submodule.smul_mem _ _ (aux_sym_8976 m' X' ?_)
      by_contra hcon
      push Not at hcon
      obtain ⟨n', hn'⟩ := eq_of_matrix_det_lem_39 (m := -(m' : ℤ)) (X := X') (by simp [hcon.1])
      have hlt : n' < -(B : ℤ) := by
        have h1 : (p : ℤ) * B < m' := by exact_mod_cast hcon.2
        nlinarith [Int.natCast_nonneg (aux_sym_269 X')]
      refine Finsupp.mem_support_iff.1 hx ?_
      rw [hD, Finsupp.sub_apply, h_step_32599 m' X' n' hn', ← hu X' n' hlt, sub_eq_zero]
      by_cases hX : X' = X
      · subst hX
        have hiff : m = m' ↔ n' = n := by
          constructor
          · rintro rfl
            exact mul_left_cancel₀ hp.ne' (by omega)
          · rintro rfl
            omega
        simp [Finsupp.single_apply, HahnSeries.coeff_single, hiff]
      · simp [hX]
    have := add_mem h_step_36136 (Submodule.mem_sup_left hP)
    simpa [hD] using this
  refine ⟨?_⟩
  rw [← (Submodule.map_mkQ_eq_top _ _).2 hU]
  exact (Submodule.fg_span s.finite_toSet).map _

end AuxNs3019
