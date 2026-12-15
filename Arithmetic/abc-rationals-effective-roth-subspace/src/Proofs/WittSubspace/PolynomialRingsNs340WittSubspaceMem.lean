import Proofs.MatrixLinear.PolynomialRingsNs340MatrixLinear1180
import Proofs.WittSubspace.PolynomialRingsNs340WittSubspaceEq
import Proofs.WittSubspace.PolynomialRingsNs340WittVectorWittEq70
import Proofs.WittSubspace.PolynomialRingsNs340PolynomialRingsEq
import Proofs.WittSubspace.ExplicitBoundsMvpolyPolyWeighted
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {τ : ι → ℝ}

private theorem witt_subspace_mem_lem_394 {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} (h : x ≤ y) :
    IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

omit [Fact p.Prime] in
private theorem witt_subspace_mem_of_mvpoly_poly_lem_34 {L A : Type} [CommRing A] [Algebra K A]
    (ψ : MvPolynomial L K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial L K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

private theorem witt_subspace_eq_lem_916 {L : Type} (v : ConvexMeasureNs106 fun _ : L => m + 1) :
    val_iff_lem_160 p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [val_iff_lem_160]
  field_simp
  ring

private theorem witt_subspace_eq_lem_3298 {L : Type} (v : ConvexMeasureNs106 fun _ : L => m + 1) :
    val_iff_lem_160 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m :=
  eq_div_of_mul_eq (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m).ne' (witt_subspace_eq_lem_916 v)

omit [Fact p.Prime] in
private theorem matrix_linear_le_lem_2118 {L : Type} {dep : L → ℕ} (c : ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun _ => c) a = c * deg_ne_lem p 1 a := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem witt_subspace_eq_lem_1820 (a : CombinatoricsGraphNs4 fun _ : PolynomialRingsStruct210 ι φ s => m + 1) :
    deg_ne_lem p (IsSuppLePred2 (m + 1) k τ) a * (p : ℝ) ^ m = matrixDef_272 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem, matrixDef_272]
  | add a b ha hb => rw [witt_subspace_le_lem_1044, add_mul, ha, hb, matrixDef_272, matrixDef_272,
      matrixDef_272, map_add, Nat.cast_add]
  | single v c =>
    have e : IsSuppLePred2 (m + 1) k τ v.1.1 = absDef_540 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [IsSuppLePred2, absDef_540]
    rw [WittSubspaceNs372.polynomial_rings_eq_lem_1690, matrixDef_272, Finsupp.weight_single, mul_assoc, mul_assoc,
      witt_subspace_eq_lem_916, e, smul_eq_mul]
    push_cast
    rfl

private theorem witt_subspace_iff_lem_88 {N : ℕ} {F : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct210 ι φ s => m + 1} :
    F ∈ mvpolyPolyDef_922 p K (m + 1) k τ N ↔ F ∈ IsSubmoduleAbsLePred p _ K (IsSuppLePred2 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  change matrixDef_272 p (m + 1) k τ a ≤ N ↔ deg_ne_lem p _ a ≤ _
  rw [le_div_iff₀ hp, witt_subspace_eq_lem_1820, Nat.cast_le]

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_240 {N : ℕ} {T : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct210 ι φ s => m + 1}
    (h : T ∈ submoduleDef_56 p K (m + 1) k τ N) :
    mvpolyPolyDef_462 K (m + 1) m.succ_pos T ∈ mvpolyPolyDef_922 p K (m + 1) k τ N := by
  classical
  have key := (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => m + 1) =>
      ((absDef_540 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).mvpoly_poly_supp_eq_lem (WittJetPolynomials.polynomial_rings_mem_lem_514 _)
    (fun v => ((absDef_540 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => mvpolyPolyDef_462 K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [mvpolyPolyDef_462, aeval_X]
      split_ifs
      · exact WittJetPolynomials.mono_mem_lem_14 _ (Int.natCast_nonneg _) (WittJetPolynomials.FilteredRingGrading.one _)
      · exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ v)
    fun a ha => by rw [WittJetPolynomials.supp_sum_mem_lem_52]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => mvpolyPolyDef_462 K (m + 1) m.succ_pos (X v)) T =
      mvpolyPolyDef_462 K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 (e ▸ key) a ha
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at this
  exact Int.ofNat_le.1 this

private theorem polynomial_rings_le_lem_1084 (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    mvpolyPolyDef_696 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [mvpolyPolyDef_696, Nat.ceil_le, polynomialRingsDef_386]
  push_cast
  nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

private theorem tot_deg_le_of_mvpoly_poly_lem_96 {L : Type} (w : L → ℕ) (U : MvPolynomial L ℤ) (B : ℕ)
    (hw : ∀ l, w l ≤ B) : mvpolyPolySuppDef_94 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a = ∑ l ∈ a.support, a l * w l := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ l ∈ a.support, a l * B := Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hw l)
    _ = (∑ l ∈ a.support, a l) * B := (Finset.sum_mul ..).symm
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private def mvpolyPolyDef_546 (κ : Type) : κ ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => 1

private def primeDef_216 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (κ : Type) :
    ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : κ ⊕ κ => m + 1) :=
  fun i => threeSiteGhzOrWittVar p _ K (.inl i) * threeSiteGhzOrWittVar p _ K (.inr i)

private theorem weighted_homog_coeff_eq_lem (ω : κ ⊕ κ → ℝ) (i : κ) {j : ℕ}
    (hj : j < m + 1) :
    IsWeightedHomogeneous (fun v : ConvexMeasureNs106 (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * val_iff_lem_160 p v)
      ((primeDef_216 p K m κ i).coeff j)
      ((ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m)) := by
  classical
  have hf : ∀ (b : Fin 2) (t : ℕ) (ht : t < m + 1),
      Function.uncurry ![(threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
        (threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] (b, t) =
        X (⟨(![Sum.inl i, Sum.inr i] b, t), ht⟩ : ConvexMeasureNs106 fun _ : κ ⊕ κ => m + 1) := by
    intro b t ht
    fin_cases b <;> simp [threeSiteGhzOrWittVar, Nat.lt_succ_iff.1 ht] <;> rfl
  rw [primeDef_216, WittVector.mul_coeff, WittVector.peval, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw := fun b => ExplicitBounds.sum_eq_zero_of_witt_prime_lem p j hd b
  have hle : ∀ x ∈ d.support, x.2 ≤ j := fun x hx =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hx ((hw x.1).2 x.2 h)
  have hsum : ∀ b : Fin 2, ∑ t ∈ Finset.range (j + 1),
      d (b, t) • (ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ t / (p : ℝ) ^ m)) =
        ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := fun b => by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hw b).1
    push_cast at h
    rw [← h, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have key : ∑ x ∈ d.support,
      d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)) =
        (ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := by
    rw [Finset.sum_subset (s₂ := Finset.univ ×ˢ Finset.range (j + 1))
      (fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
        (Nat.lt_succ_of_le (hle x hx))⟩)
      (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]),
      Finset.sum_product, Fin.sum_univ_two, hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := (isWeightedHomogeneous_C (fun v : ConvexMeasureNs106 (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * val_iff_lem_160 p v)
    (((WittVector.wittMul p j).coeff d : ℤ) : K)).mul
      (IsWeightedHomogeneous.prod d.support (fun x => Function.uncurry
        ![(threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
          (threeSiteGhzOrWittVar p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] x ^ d x)
        (fun x => d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)))
        fun x hx => by
        obtain ⟨b, t⟩ := x
        rw [hf b t ((hle _ hx).trans_lt hj)]
        have := (isWeightedHomogeneous_X K (fun v : ConvexMeasureNs106 (fun _ : κ ⊕ κ => m + 1) =>
          ω v.1.1 * val_iff_lem_160 p v) ⟨(![Sum.inl i, Sum.inr i] b, t), (hle _ hx).trans_lt hj⟩).pow (d (b, t))
        convert this using 2
        · rfl
        · exact congrArg (HMul.hMul _) (witt_subspace_eq_lem_3298 (p := p) (⟨(![Sum.inl i, Sum.inr i] b, t),
            (hle _ hx).trans_lt hj⟩ : ConvexMeasureNs106 fun _ : κ ⊕ κ => m + 1)).symm)
  rw [zero_add, key, map_intCast] at h
  rwa [eq_intCast]

private theorem weighted_homog_eq_lem_14 (ω : κ ⊕ κ → ℝ)
    (a : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    IsWeightedHomogeneous (fun v : ConvexMeasureNs106 (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * val_iff_lem_160 p v)
      (ev K _ (primeDef_216 p K m κ) (monomial a 1))
      (deg_ne_lem p (fun i => ω (.inl i) + ω (.inr i)) a) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, ideal_eq_lem_354]
  convert IsWeightedHomogeneous.prod a.support _ _ fun v _ =>
    (weighted_homog_coeff_eq_lem (K := K) ω v.1.1 v.2).pow (a v) using 1
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, witt_subspace_eq_lem_3298]

private theorem witt_subspace_prop_of_coeff_abs_lem {b : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : PolynomialRingsStruct210 ι φ s => m + 1)}
    {r : ArtinGaloisNs1088 p (PolynomialRingsStruct410 κ φ s) (CoreArithmeticNs16 K fun _ : PolynomialRingsStruct210 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ}
    (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ mvpolyPolyDef_922 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => m + 1) |
        ∀ v, a v ≠ 0 → v.1.1 = polynomialRingsDef_282 ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ submoduleDef_56 p K (m + 1) k τ (e i * p ^ j))
    (a : CombinatoricsGraphNs4 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct210 ι φ s => m + 1)
      (a' : CombinatoricsGraphNs4 fun _ : PolynomialRingsStruct410 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i =>
          WittVector.map (mvpolyPolyDef_462 K (m + 1) m.succ_pos).toRingHom (r (.inl i)))
          (monomial a 1) =
        mvpolyPolyDef_462 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ submoduleDef_56 p K (m + 1) k τ N ∧
      deg_ne_lem p 1 a' = deg_ne_lem p (mvpolyPolyDef_546 κ) a ∧ (N : ℝ) ≤ c * deg_ne_lem p 1 a * (p : ℝ) ^ m ∧
      β ∈ IsSubmoduleAbsLePred p _ K (IsSuppLePred2 (m + 1) k τ) (m * deg_ne_lem p 1 a) ∧
      β ∈ IsSubmoduleAbsLePred p _ K 1 (m * deg_ne_lem p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : PolynomialRingsStruct210 ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct210 ι φ s => m + 1) ∈ IsSubmoduleAbsLePred p _ K ω x := fun ω x hx => by
    have h := abs_mem_lem_232 (Q := (0 : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct210 ι φ s => m + 1)) (γ := x) (p := p)
      (ω := ω) (Submodule.zero_mem _) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact witt_subspace_mem_lem_394 hx h
  have one' : ev K (fun _ : PolynomialRingsStruct410 κ φ s => m + 1) r (monomial 0 1) ∈
      submoduleDef_56 p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure
      (Set.range fun v => (Finsupp.single v 1 : CombinatoricsGraphNs4 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [deg_ne_lem], by simp [deg_ne_lem], one _ (by simp [deg_ne_lem]),
      one _ (by simp [deg_ne_lem])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := hx
    obtain ⟨N', β', a'', f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ),
        (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := supp_exists_lem_20 hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 core_arithmetic_eq_lem_15176))
    · rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, matrix_linear_eq_lem_9940, linear_recurrence_eq_lem_228]
    · rw [witt_subspace_le_lem_1044, Nat.cast_add]
      linarith
    · rw [witt_subspace_le_lem_1044, mul_add]
      exact witt_subspace_mem_lem_190 matrix_linear_eq_lem_8308 linear_recurrence_eq_lem_360
    · rw [witt_subspace_le_lem_1044, mul_add]
      exact witt_subspace_mem_lem_190 core_arithmetic_eq_lem_18972 linear_recurrence_iff_lem_14
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := witt_subspace_eq_lem_916 (p := p) v
    have h0 := (witt_subspace_le_lem_354 (p := p) v).le
    simp only [WittSubspaceNs372.polynomial_rings_eq_lem_1690 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : CoreArithmeticNs16 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ideal_eq_lem_354]
    generalize core_arithmetic_eq_lem_15176 : val_iff_lem_160 p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := witt_subspace_iff_lem_88.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [deg_ne_lem, mvpolyPolyDef_546],
        by rw [Nat.cast_zero]; positivity, h1,
        supp_iff_lem_50.2 fun z hz => le_trans (le_of_eq ?_) (supp_iff_lem_50.1 h1 z hz)⟩
      simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : ConvexMeasureNs106 fun _ : PolynomialRingsStruct410 κ φ s => m + 1, w.1 = (.inl i, j) :=
        ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have primeSpectrumIdealPrimeSpectrumDef_10 : ev K (fun _ : PolynomialRingsStruct410 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : CoreArithmeticNs16 K fun _ : PolynomialRingsStruct410 κ φ s => m + 1) =
          X w from rfl, ideal_eq_lem_354, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [primeSpectrumIdealPrimeSpectrumDef_10, mul_one]; rfl, primeSpectrumIdealPrimeSpectrumDef_10 ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [WittSubspaceNs372.polynomial_rings_eq_lem_1690, ← core_arithmetic_eq_lem_15176]
        simp [mvpolyPolyDef_546, val_iff_lem_160, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)

end

theorem witt_subspace_prop_of_mvpoly_poly_lem_172 (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k) {c : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n}
    (hc : c ∈ Arithmetic2.submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_948 p n ρ)) {A : CoreArithmeticNs16
      (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n}
    (hA : A ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 k) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (c * A) ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (IsSuppLePred2 n k τ) (wittSubspaceDef_180 n k) ∧
      wittSubspaceDef_532 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (wittSubspaceDef_180 n k)
          (mvpolyPolyDef_1212 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ (c * A)) ∈
        Arithmetic2.submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p n k τ ρ u) *
          IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (2 * (wittSubspaceDef_180 n k : ℝ)) := by
  classical
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hκ := fun l => polynomial_rings_le_lem_1084 (m + 1) k τ l (hτ l).2
  have h_mem_hyp_4014 : A ∈ IsSubmoduleAbsLePred p _ _ (fun l => (mvpolyPolyDef_696 (m + 1) k τ l : ℝ))
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) := supp_iff_lem_50.2 fun a ha =>
    (sum_le_lem_1482 (fun l => Nat.cast_le.2 (hκ l)) a).trans <| by
      rw [matrix_linear_le_lem_2118]
      exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨dA, h_step_hyp_19754⟩ := witt_subspace_prop_lem_418 (s := s) (φ := φ) k τ (hn := hn) (hd := hA) (he := h_mem_hyp_4014)
  have fac := witt_subspace_prop_of_coeff_abs_lem (r := mvpolyPolyDef_568 (s := s) p (m + 1) k τ ρ u)
    (b := fun i => wittSumDef p _ (m + 1) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 (m + 1) k τ) (ρ i)))
    (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (tot_deg_le_of_mvpoly_poly_lem_96 _ (ρ i) _ hκ).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i j hj => witt_subspace_prop_lem_812 _ (m + 1) k τ _ hj)
    (fun i j hj => witt_subspace_prop_of_mvpoly_poly_lem_180 (m + 1) k τ ρ u i hj)
  have exp_eventually_lem_18 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      wittSubspaceDef_180 (m + 1) k := by
    have tensorPower : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := tensorPower 4 (by norm_num)
    have h3 := tensorPower 3 (by norm_num)
    have h4 := tensorPower 1 (by norm_num)
    rw [wittSubspaceDef_180, polynomialRingsDef_386]
    nlinarith
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : k ≤ polynomialRingsDef_1110 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [polynomialRingsDef_1110]
    omega
  have h_lt_hyp_1354 := fun i j (hj : j < m + 1) =>
    witt_prop_lem_14 (s := s) (φ := φ) (p := p) k τ ρ i hj
  have h_lt_hyp_190 := fun i j (hj : j < m + 1) =>
    witt_subspace_prop_of_mvpoly_poly_lem_210 (s := s) (p := p) k τ ρ hn u i hj
  generalize mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) k τ = Φ at dA h_step_hyp_19754 h_lt_hyp_1354 ⊢
  generalize hz : (Sum.elim (fun i => wittSumDef (ι := ι) (φ := φ) (s := s) p
    (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 (m + 1) k τ) (ρ i))) fun i =>
      WittVector.map (mvpolyPolyDef_462 (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1) m.succ_pos).toRingHom
        (mvpolyPolyDef_568 (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ.comp (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => m + 1) (mvpolyPolyDef_948 p (m + 1) ρ)) =
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ z).comp (ev _ _ (primeDef_216 p (MatrixLinearNs370.AlgClosureLoc6 p) m κ)) := by
    refine AlgHom.ext fun Q => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, witt_eq_lem_238, witt_eq_lem_238]
    refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun i => ?_) Q
    have t := fun y => witt_eq_lem_228 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => h_lt_hyp_1354 i j (Nat.lt_succ_of_le hj)
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (absDef_486 p (MatrixLinearNs370.AlgClosureLoc6 p) (m + 1)) (mvpolyPolyDef_10 (s := s)
          (mvpolyPolyDef_696 (m + 1) k τ) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 (m + 1) k τ) (ρ i)) (ρ i))) :=
      WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => by rw [← hz]; exact h_lt_hyp_190 i j (Nat.lt_succ_of_le hj)
    refine t1.trans ?_
    simp only [ArtinGaloisNs1088.map, primeDef_216] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
      fun _ : PolynomialRingsStruct210 ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ IsSubmoduleAbsLePred p _ _ (IsSuppLePred2 (m + 1) k τ) (wittSubspaceDef_180 (m + 1) k) ∧
        wittSubspaceDef_532 p _ (m + 1) k hn τ (wittSubspaceDef_180 (m + 1) k) (X * Φ A) ∈
          Arithmetic2.submoduleAbsDef_20 p _ (m + 1) (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p (m + 1) k τ ρ u) *
            IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_180 (m + 1) k : ℝ)) :=
    ⟨(IsSubmoduleAbsLePred p _ _ (IsSuppLePred2 (m + 1) k τ) (wittSubspaceDef_180 (m + 1) k) ⊓
      (Arithmetic2.submoduleAbsDef_20 p _ (m + 1) (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p (m + 1) k τ ρ u) *
        IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_180 (m + 1) k : ℝ))).comap
      ({ toFun := wittSubspaceDef_532 p _ (m + 1) k hn τ (wittSubspaceDef_180 (m + 1) k)
         map_add' := matrix_linear_eq_lem_7372 _
         map_smul' := matrix_linear_eq_lem_12180 _ } : _ →ₗ[MatrixLinearNs370.AlgClosureLoc6 p] _)).comap
        (LinearMap.mulRight _ (Φ A)),
      fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← IsConvexMeasureExistsPred82, ← AlgHom.comp_apply, e]
  refine witt_subspace_mem_of_mvpoly_poly_lem_34 _ fun a ha => ?_
  rw [AlgHom.comp_apply]
  refine witt_subspace_mem_of_mvpoly_poly_lem_34 _ fun b hb => ?_
  have lo : deg_ne_lem p (mvpolyPolyDef_546 κ) b = deg_ne_lem p 1 a :=
    (weighted_homog_eq_lem_14 _ a (mem_support_iff.1 hb)).trans
      (by simp [mvpolyPolyDef_546, matrix_linear_le_lem_2118])
  have hi : deg_ne_lem p 1 b = 2 * deg_ne_lem p 1 a :=
    (weighted_homog_eq_lem_14 1 a (mem_support_iff.1 hb)).trans
      (by rw [← matrix_linear_le_lem_2118]; norm_num)
  have polynomial_rings_lt_lem_106 := supp_iff_lem_72.1 hB.1 a ha
  have hak := supp_iff_lem_50.1 hB.2 a ha
  obtain ⟨N, β, a', e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := fac b
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * (2 * (k : ℝ)) := by
    rw [div_le_iff₀ hp]
    refine matrix_linear_eq_lem_662.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      hp.le)
    linarith
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have polynomial_rings_not_lem_24 : (m : ℝ) * deg_ne_lem p 1 b ≤ m * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) m0
  have prop_fld_1942 := (Nat.cast_le (α := ℝ)).2 exp_eventually_lem_18
  have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have core_arithmetic_exists_lem_182 : (0 : ℝ) ≤ (m + 1) * k := by positivity
  push_cast at n1 prop_fld_1942 dA h_step_hyp_19754
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * wittSubspaceDef_180 (m + 1) k = N + N' :=
    Nat.exists_eq_add_of_le (by
      have : (N : ℝ) ≤ wittSubspaceDef_180 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
      rw [mul_comm]
      exact_mod_cast this)
  have convexMeasureDef_106 : (N' : ℝ) / (p : ℝ) ^ m = wittSubspaceDef_180 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have abelianHeightsDef_260 := witt_subspace_mem_lem_240 e2
  have complexAnalyticDef_38 : β * Φ A ∈ IsSubmoduleAbsLePred p _ _ (IsSuppLePred2 (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
    witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 matrix_linear_eq_lem_8308 dA)
  rw [IsConvexMeasureExistsPred82, e1, mul_assoc]
  refine ⟨witt_subspace_mem_lem_394 (by linarith) (witt_subspace_mem_lem_190 (witt_subspace_iff_lem_88.1 abelianHeightsDef_260) complexAnalyticDef_38), ?_⟩
  rw [wittSubspaceDef_532, Nat.add_sub_cancel, hN', matrix_linear_eq_lem_378 abelianHeightsDef_260 (witt_subspace_iff_lem_88.2 complexAnalyticDef_38),
    matrix_linear_eq_lem_13698 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨supp_iff_lem_72.2 fun x hx => ?_, supp_iff_lem_50.2 fun x hx => ?_⟩,
    rfl⟩ (witt_subspace_mem_lem_394 ?_ (matrix_linear_mem_lem_1896 (witt_subspace_mem_lem_190 core_arithmetic_eq_lem_18972 h_step_hyp_19754)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), matrix_linear_eq_lem_9940, lo]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), matrix_linear_eq_lem_9940, lo]
    exact hak.trans (by exact_mod_cast matrix_linear_mem_of_mvpoly_poly_lem_134)
  · rw [Nat.add_sub_cancel]
    linarith

end ExplicitBounds.PolynomialRingsNs340
