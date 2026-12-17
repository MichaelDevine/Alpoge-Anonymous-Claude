import Mathlib
import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxStruct4
open aux_sym_6671.aux_sym_4702 MvPolynomial

theorem matrix_det_ne_zero_lem_22 {K Y : Type} [Field K] : ∀ (r : ℕ) (f : Fin r → Y → K), LinearIndependent K f →
    ∃ y : Fin r → Y, (Matrix.of fun i j => f i (y j)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | r + 1, f, hf => by
    obtain ⟨y, hy⟩ := matrix_det_ne_zero_lem_22 r (fun i => f (Fin.castSucc i)) (hf.comp _ (Fin.castSucc_injective r))
    let c : Fin (r + 1) → K := fun i => (-1) ^ (i + Fin.last r : ℕ) *
      (Matrix.of fun a b => f (i.succAbove a) (y b)).det
    have hc : c (Fin.last r) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      simpa [Fin.succAbove_last] using hy
    have hg : (∑ i, c i • f i) ≠ 0 := fun h => hc (Fintype.linearIndependent_iff.1 hf c h _)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
    refine ⟨Fin.snoc (α := fun _ => Y) y x, ?_⟩
    rw [Matrix.det_succ_column _ (Fin.last r)]
    convert hx using 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Matrix.of fun i j => f i (Fin.snoc (α := fun _ => Y) y x j)).submatrix i.succAbove
        (Fin.last r).succAbove = Matrix.of fun a b => f (i.succAbove a) (y b) := by
      ext a b; simp [Fin.succAbove_last]
    rw [hs]; simp only [Matrix.of_apply, Fin.snoc_last]; ring

theorem submodule_lin_indep_mem_lem_3 {K Y ι : Type} [Field K] [Fintype ι] (v : ι → Y → K) :
    ∃ (r : ℕ) (σ : Fin r → ι), LinearIndependent K (fun j => v (σ j)) ∧ Function.Injective σ ∧
      ∀ c, v c ∈ Submodule.span K (Set.range fun j => v (σ j)) := by
  obtain ⟨b, hb, aux_sym_2720, hli⟩ := exists_linearIndependent K (Set.range v)
  have hfin : b.Finite := (Set.finite_range v).subset hb
  haveI : Fintype b := hfin.fintype
  let e := Fintype.equivFin b
  have hmem : ∀ j : Fin (Fintype.card b), ∃ c, v c = ((e.symm j : b) : Y → K) := fun j => hb (e.symm j).2
  choose σ hσ using hmem
  have hvs : (fun j => v (σ j)) = fun j => ((e.symm j : b) : Y → K) := funext hσ
  have h_step_21558 : LinearIndependent K fun j => v (σ j) := by
    rw [hvs]; exact hli.comp _ e.symm.injective
  refine ⟨_, σ, h_step_21558, fun i j h => h_step_21558.injective (by simp only [h]), fun c => ?_⟩
  have hr : Set.range (fun j => v (σ j)) = b := by
    rw [hvs]; ext u; constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hu; exact ⟨e ⟨u, hu⟩, by simp⟩
  rw [hr, aux_sym_2720]; exact Submodule.subset_span ⟨c, rfl⟩

theorem lt_of_complex_lem_14 {V : ValuationSubring ℂ} {x y : ℂ} (hx : V.valuation x ≤ 1) (hy : V.valuation y < 1) :
    V.valuation (x * y) < 1 := by
  rw [Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem complex_eq_of_prime_lem {n : ℤ} {p : ℕ} (hp : p.Prime) (h0 : n ≠ 0) (hn : |n| < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (n : ℂ) = 1 := by
  have hle : ∀ k : ℤ, V.valuation (k : ℂ) ≤ 1 := fun k => (V.valuation_le_one_iff _).2 (intCast_mem V k)
  refine le_antisymm (hle n) (not_lt.1 fun hlt => ?_)
  have hcop : IsCoprime (p : ℤ) n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnd : ¬ p ∣ n.natAbs := fun hd => by
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 h0) hd
      have h2 : (n.natAbs : ℤ) < p := by rw [Int.natCast_natAbs]; exact hn
      omega
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  obtain ⟨u, w, huw⟩ := hcop
  have h1 : ((u * p + w * n : ℤ) : ℂ) = 1 := by rw [huw]; simp
  have h2 : V.valuation ((u * p + w * n : ℤ) : ℂ) < 1 := by
    push_cast
    refine Valuation.map_add_lt _ (lt_of_complex_lem_14 (hle u) (by exact_mod_cast hV)) (lt_of_complex_lem_14 (hle w) hlt)
  rw [h1, Valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem mem_of_complex_lem_28 {y : ℂ} (h : IsIntegral ℤ y) (V : ValuationSubring ℂ) : y ∈ V := by
  have h' : IsIntegral (V.valuation.integer) y := h.tower_top
  have := (Valuation.integer.integers V.valuation).mem_of_integral h'
  exact (V.valuation_le_one_iff _).1 this

theorem mem_of_prime_complex_lem_3 {R : ℕ} {z : ℂ} (hz : aux_sym_1701 R z) {p : ℕ} (hp : p.Prime) (h_step_40546 : R < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : z ∈ V := by
  obtain ⟨P, hP0, -, hPc, hPz⟩ := hz
  have hlc : V.valuation (P.leadingCoeff : ℂ) = 1 :=
    complex_eq_of_prime_lem hp (Polynomial.leadingCoeff_ne_zero.2 hP0) (lt_of_le_of_lt (hPc P.natDegree) (by exact_mod_cast h_step_40546)) V hV
  have hmem : P.leadingCoeff • z ∈ V := mem_of_complex_lem_28 (isIntegral_leadingCoeff_smul (p := P) (x := z) hPz) V
  rw [zsmul_eq_mul, ← V.valuation_le_one_iff, Valuation.map_mul, hlc, one_mul] at hmem
  exact (V.valuation_le_one_iff _).1 hmem

theorem mem_of_complex_lem_11 {R : ℕ} {z : ℂ} (h : aux_sym_1701 R z) : z ∈ aux_sym_4014 := by
  obtain ⟨P, hP0, -, -, hPz⟩ := h
  have : IsAlgebraic ℤ z := ⟨P, hP0, hPz⟩
  exact (this.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral

section
variable {T : aux_sym_6157}

theorem aux_eq_zero_lem_1610 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 := T.ind {f} ((linearIndepOn_singleton_iff aux_sym_4014).2 hf)
  exact (linearIndepOn_singleton_iff ℂ).1 h1 (funext fun x => h x)

theorem aeval_eq_of_mvpoly_lem_93 {κ : Type} (z : κ → T.R) (x : T.X) (P : MvPolynomial κ aux_sym_4014) :
    T.ev x (aeval z P) = aeval (fun i => T.ev x (z i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_eq_of_mvpoly_complex_lem_18 {κ : Type} {Q : MvPolynomial κ aux_sym_4014} {j : ℕ} (hQ : Q.IsHomogeneous j) (c : ℂ) (w : κ → ℂ) :
    aeval (c • w) Q = c ^ j * aeval w Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have aux_sym_8921 : m.degree = j := by
    have := hQ (mem_support_iff.1 hm)
    rw [Finsupp.degree_eq_weight_one]; exact this
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, aux_sym_8921]; ring

theorem aeval_of_mvpoly_lem_17 {κ : Type} (z : κ → T.R) (hz : ∀ i, T.aux_sym_235 1 (z i)) {Q : MvPolynomial κ aux_sym_4014} {j : ℕ}
    (hQ : Q.IsHomogeneous j) : T.aux_sym_235 j (aeval z Q) := by
  intro s x
  show T.ev (s • x) (aeval z Q) = s.1 ^ j * T.ev x (aeval z Q)
  rw [aeval_eq_of_mvpoly_lem_93, aeval_eq_of_mvpoly_lem_93]
  have : (fun i => T.ev (s • x) (z i)) = s.1 • fun i => T.ev x (z i) := by
    funext i; simpa [Pi.smul_apply] using hz i s x
  rw [this, aeval_eq_of_mvpoly_complex_lem_18 hQ]

theorem aeval_eq_of_mvpoly_lem_11 {κ : Type} (z : κ → T.R) (hz : ∀ i, T.aux_sym_235 1 (z i)) (d : ℕ) (P : MvPolynomial κ aux_sym_4014)
    (h : T.aux_sym_235 d (aeval z P)) : aeval z P = aeval z (homogeneousComponent d P) := by
  classical
  set N := max P.totalDegree d + 1 with hN
  have hP : P = ∑ j ∈ Finset.range N, homogeneousComponent j P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
    · simp only [Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_range] at hj hj'
      exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [← sub_eq_zero]
  refine aux_eq_zero_lem_1610 _ fun x => ?_
  have hsum : ∀ y, T.ev y (aeval z P) =
      ∑ j ∈ Finset.range N, T.ev y (aeval z (homogeneousComponent j P)) := by
    intro y; conv_lhs => rw [hP]
    rw [map_sum, map_sum]
  have aux_sym_9897 : ∀ j (s : ℂˣ), T.ev (s • x) (aeval z (homogeneousComponent j P)) =
      s.1 ^ j * T.ev x (aeval z (homogeneousComponent j P)) :=
    fun j s => aeval_of_mvpoly_lem_17 z hz (homogeneousComponent_isHomogeneous j P) s x
  have key : ∀ s : ℂ, s ≠ 0 → ∑ j ∈ Finset.range N,
      T.ev x (aeval z (homogeneousComponent j P)) * (s ^ j - s ^ d) = 0 := by
    intro s hs
    have h1 : T.ev (Units.mk0 s hs • x) (aeval z P) = s ^ d * T.ev x (aeval z P) := h (Units.mk0 s hs) x
    rw [hsum, hsum] at h1
    simp only [aux_sym_9897, Units.val_mk0] at h1
    rw [← sub_eq_zero] at h1
    rw [← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range N,
    Polynomial.C (T.ev x (aeval z (homogeneousComponent j P))) * (Polynomial.X ^ j - Polynomial.X ^ d)
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun s (hs : s ≠ 0) => ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact key s hs
  have hc0 : ∀ j ∈ Finset.range N, j ≠ d → T.ev x (aeval z (homogeneousComponent j P)) = 0 := by
    intro j hj h_step_4516
    have h2 := congrArg (fun q => Polynomial.coeff q j) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, h_step_4516, hj, mul_sub] using h2
  have hd : d ∈ Finset.range N := by simp only [Finset.mem_range, N]; omega
  rw [map_sub, hsum x, Finset.sum_eq_single d (fun j hj h_step_4516 => hc0 j hj h_step_4516) (fun h => absurd hd h)]
  exact sub_self _

end

def finsetFinsuppDef_2 (κ : Type) [Fintype κ] (d : ℕ) : Finset (κ →₀ ℕ) := by
  classical exact ((Finset.univ : Finset (κ → Fin (d + 1))).image
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)).filter fun c => c.degree = d

theorem aux_iff_lem_445 {κ : Type} [Fintype κ] {d : ℕ} {c : κ →₀ ℕ} : c ∈ finsetFinsuppDef_2 κ d ↔ c.degree = d := by
  classical
  unfold finsetFinsuppDef_2
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨fun i => ⟨c i, ?_⟩, Finset.mem_univ _, ?_⟩, h⟩⟩
  · have : c i ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · ext i; simp

theorem card_le_lem_193 {κ : Type} [Fintype κ] (d : ℕ) : (finsetFinsuppDef_2 κ d).card ≤ (d + 1) ^ Fintype.card κ := by
  classical
  unfold finsetFinsuppDef_2
  refine (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans ?_)
  simp

theorem coeff_sum_eq_of_mvpoly_lem_35 {κ : Type} [Fintype κ] (d : ℕ) (P : MvPolynomial κ aux_sym_4014) :
    homogeneousComponent d P = ∑ c ∈ finsetFinsuppDef_2 κ d, monomial c (P.coeff c) := by
  classical
  ext c'
  rw [coeff_homogeneousComponent, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : c'.degree = d
  · rw [if_pos h, if_pos (aux_iff_lem_445.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (aux_iff_lem_445.1 h'))]

theorem prod_of_complex_card_lem {R : ℕ} {κ : Type} [Fintype κ] (hκ : Fintype.card κ ≤ R) (w : κ → ℂ) (hw : ∀ k, aux_sym_1701 R (w k))
    (c : κ →₀ ℕ) (hc : ∀ k, c k ≤ R) : aux_sym_1701 (AuxNs924.aux_sym_9569^[8] R) (c.prod fun k n => w k ^ n) := by
  have aux_sym_5406 : ∀ k, aux_sym_1701 (AuxNs924.aux_sym_9569^[4] R) (w k ^ c k) := by
    intro k
    have := AuxNs924.prod_lem_103 (s := Finset.range (c k)) (f := fun _ => w k) (by simpa using hc k) (fun _ _ => hw k)
    simpa using this
  have := AuxNs924.prod_lem_103 (s := c.support) (f := fun k => w k ^ c k) (R := AuxNs924.aux_sym_9569^[4] R)
    ((Finset.card_le_univ _).trans (hκ.trans (AuxNs924.aux_sym_2349 4 R))) (fun k _ => aux_sym_5406 k)
  simpa [Finsupp.prod, ← Function.iterate_add_apply] using this

theorem det_of_matrix_complex_lem_14 {R r : ℕ} (hB : aux_sym_6058 R) (hr : r ≤ AuxNs924.aux_sym_9569 R) (M : Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i j, aux_sym_1701 (AuxNs924.aux_sym_9569^[8] R) (M i j)) : aux_sym_1701 (AuxNs924.aux_sym_9569^[20] R) M.det := by
  have h2 : ∀ k, 2 ≤ AuxNs924.aux_sym_9569^[k] R := fun k => le_trans (by unfold aux_sym_6058 at hB; omega) (AuxNs924.aux_sym_2349 k R)
  rw [Matrix.det_apply]
  have aux_sym_8200 : ∀ τ : Equiv.Perm (Fin r), aux_sym_1701 (AuxNs924.aux_sym_9569^[12] R) (∏ i, M (τ i) i) := by
    intro τ
    have := AuxNs924.prod_lem_103 (s := Finset.univ) (f := fun i => M (τ i) i) (R := AuxNs924.aux_sym_9569^[8] R)
      (by simpa using hr.trans (AuxNs924.aux_lem_25700 (k := 1) (l := 8) (by norm_num) R)) (fun i _ => hM _ _)
    simpa [← Function.iterate_add_apply] using this
  have h_step_12338 : ∀ τ : Equiv.Perm (Fin r), aux_sym_1701 (AuxNs924.aux_sym_9569^[16] R) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := by
    intro τ
    rw [Units.smul_def, zsmul_eq_mul]
    have hs : aux_sym_1701 (AuxNs924.aux_sym_9569^[12] R) (((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
      refine AuxNs924.aux_lem_17504 ?_ (le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12))
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;>
        simp only [Units.val_one, Units.val_neg, abs_neg, abs_one] <;>
        exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12)
    have := AuxNs924.aux_lem_24486 hs (aux_sym_8200 τ) (h2 12)
    simpa [← Function.iterate_add_apply] using this
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin r))).card ≤ AuxNs924.aux_sym_9569^[16] R := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact (AuxNs924.aux_lem_14268 r).trans ((AuxNs924.aux_sym_4375 hr).trans (AuxNs924.aux_lem_25700 (by norm_num : 2 ≤ 16) R))
  have := AuxNs924.sum_mem_of_card_lem_2 (s := Finset.univ) (R := AuxNs924.aux_sym_9569^[16] R) (f := fun τ => Equiv.Perm.sign τ • ∏ i, M (τ i) i)
    hcard (fun τ _ => h_step_12338 τ)
  simpa [← Function.iterate_add_apply] using this

theorem aux_lem_26639 {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_3881 F := by
  classical
  intro T m R hM d hd X hX H p hp h_step_40546 V hV a hda aux_sym_6589
  obtain ⟨hB, hκ, -⟩ := hM
  have hA : ∀ k ≤ 16384, AuxNs924.aux_sym_9569^[k] R ≤ F R := fun k hk =>
    (AuxNs924.aux_le_lem_5047 hB hk).trans ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le)
      (by norm_num : 1 ≤ 9) R).trans (g.le R))
  have h_step_26370 : R < p := lt_of_le_of_lt (hA 0 (by norm_num) : R ≤ F R) h_step_40546
  have aux_sym_8854 : ∀ x ∈ X, ∀ i, aux_sym_1701 R (T.ev x (m.z i)) := fun x hx i => hX x hx (i, ())
  have hqb : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ aux_sym_4014 := fun x hx i => mem_of_complex_lem_11 (aux_sym_8854 x hx i)
  have h_step_2787 : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ V := fun x hx i => mem_of_prime_complex_lem_3 (aux_sym_8854 x hx i) hp h_step_26370 V hV
  have hadj : ∀ b : m.A V ⊤, b.1 ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) := by
    intro b
    have hle : m.A V ⊤ ≤ (Algebra.adjoin aux_sym_4014 (Set.range m.z)).toSubring := by
      refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, -, rfl⟩; exact Subalgebra.algebraMap_mem _ q
      · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
    exact hle b.2
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ aux_sym_4014, aeval m.z P = a.1 := by
    have := hadj a
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  have h_step_28935 := aeval_eq_of_mvpoly_lem_11 m.z m.aux_sym_7014 d P (by rw [hP]; exact hda)
  have haM : a.1 = ∑ c ∈ finsetFinsuppDef_2 m.κ d, algebraMap aux_sym_4014 T.R (P.coeff c) * m.aux_sym_176 c := by
    rw [← hP, h_step_28935, coeff_sum_eq_of_mvpoly_lem_35, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aeval_monomial]; rfl
  have hcle : ∀ c ∈ finsetFinsuppDef_2 m.κ d, ∀ k, c k ≤ R := by
    intro c hc k
    have : c k ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [aux_iff_lem_445.1 hc] at this; omega
  let aux_sym_7043 : X → m.κ → aux_sym_4014 := fun x i => ⟨T.ev x.1 (m.z i), hqb x.1 x.2 i⟩
  let aux_sym_4658 : finsetFinsuppDef_2 m.κ d → X → aux_sym_4014 := fun c x => c.1.prod fun i k => aux_sym_7043 x i ^ k
  have hvf : ∀ c x, algebraMap aux_sym_4014 ℂ (aux_sym_4658 c x) = T.ev x.1 (m.aux_sym_176 c.1) := by
    intro c x
    simp only [aux_sym_4658, aux_sym_6157.aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod, map_pow]
    rfl
  let va : X → aux_sym_4014 := fun x => ∑ c : finsetFinsuppDef_2 m.κ d, P.coeff c.1 * aux_sym_4658 c x
  have hva : ∀ x : X, algebraMap aux_sym_4014 ℂ (va x) = T.ev x.1 a.1 := by
    intro x
    rw [haM, ← Finset.sum_coe_sort (finsetFinsuppDef_2 m.κ d) (fun c => algebraMap aux_sym_4014 T.R (P.coeff c) * m.aux_sym_176 c),
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, hvf, AlgHom.commutes]
  obtain ⟨r, σ, hli, hσ, h_step_26873⟩ := submodule_lin_indep_mem_lem_3 (K := aux_sym_4014) (Y := X) aux_sym_4658
  obtain ⟨y, hy⟩ := matrix_det_ne_zero_lem_22 r (fun j => aux_sym_4658 (σ j)) hli
  have hmem : va ∈ Submodule.span aux_sym_4014 (Set.range fun j => aux_sym_4658 (σ j)) := by
    have : va = ∑ c : finsetFinsuppDef_2 m.κ d, P.coeff c.1 • aux_sym_4658 c := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, va]
    rw [this]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (h_step_26873 c)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_4014).1 hmem
  have aux_sym_1515 : ∀ x, va x = ∑ i, μ i * aux_sym_4658 (σ i) x := fun x => by
    rw [← hμ]; simp [Finset.sum_apply]
  set f : T.R := a.1 - ∑ i, algebraMap aux_sym_4014 T.R (μ i) * m.aux_sym_176 (σ i).1 with hf
  have h_step_19765 : ∀ c, m.aux_sym_176 c ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) := by
    intro c; unfold aux_sym_6157.aux_sym_6412.aux_sym_176 Finsupp.prod
    exact Subalgebra.prod_mem _ fun k _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self k)) _
  have h_step_90 : ∀ c ∈ finsetFinsuppDef_2 m.κ d, T.aux_sym_235 d (m.aux_sym_176 c) := by
    intro c hc
    have := aeval_of_mvpoly_lem_17 m.z m.aux_sym_7014 (isHomogeneous_monomial (1 : aux_sym_4014) (aux_iff_lem_445.1 hc))
    rwa [aeval_monomial, map_one, one_mul] at this
  have hfix : f ∈ T.aux_sym_35 m.Γ := (m.full f).2 (Subalgebra.sub_mem _ (hadj a)
    (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (h_step_19765 _)))
  have hDf : T.aux_sym_235 d f := by
    intro s x
    show T.ev (s • x) f = s.1 ^ d * T.ev x f
    have ha' : T.ev (s • x) a.1 = s.1 ^ d * T.ev x a.1 := hda s x
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [ha', mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show T.ev (s • x) (m.aux_sym_176 (σ i).1) = s.1 ^ d * T.ev x (m.aux_sym_176 (σ i).1) from h_step_90 _ (σ i).2 s x]
    ring
  have h_step_17180 : ∀ x ∈ X, T.ev x f = 0 := by
    intro x hx
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [← hva ⟨x, hx⟩, aux_sym_1515 ⟨x, hx⟩, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hvf]
  set M : Matrix (Fin r) (Fin r) aux_sym_4014 := Matrix.of fun i j => aux_sym_4658 (σ i) (y j) with h_step_20107
  have hvm : Matrix.vecMul μ M = fun j => va (y j) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply]
    rw [aux_sym_1515]
  have aux_sym_6395 : IsUnit M.det := isUnit_iff_ne_zero.2 hy
  have h_step_40861 : μ = Matrix.vecMul (fun j => va (y j)) M⁻¹ := by
    rw [← hvm, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ aux_sym_6395, Matrix.vecMul_one]
  have h_step_14710 : ∀ i j, algebraMap aux_sym_4014 ℂ (M i j) = (σ i).1.prod fun k n => T.ev (y j).1 (m.z k) ^ n := by
    intro i j
    simp only [M, Matrix.of_apply, aux_sym_4658, Finsupp.prod, map_prod, map_pow]
    rfl
  have h_step_52978 : ∀ i j, algebraMap aux_sym_4014 ℂ (M i j) ∈ V := by
    intro i j
    rw [h_step_14710]
    simp only [Finsupp.prod]
    exact prod_mem fun k _ => pow_mem (h_step_2787 _ (y j).2 k) _
  have hr : r ≤ AuxNs924.aux_sym_9569 R := by
    have h1 : r ≤ (finsetFinsuppDef_2 m.κ d).card := by
      simpa using Fintype.card_le_of_injective σ hσ
    exact h1.trans ((card_le_lem_193 d).trans (AuxNs924.aux_sym_32 (by omega) (by omega)))
  have h_step_9442 : aux_sym_1701 (AuxNs924.aux_sym_9569^[20] R) (M.map (algebraMap aux_sym_4014 ℂ)).det := by
    refine det_of_matrix_complex_lem_14 hB hr _ fun i j => ?_
    rw [Matrix.map_apply, h_step_14710]
    exact prod_of_complex_card_lem hκ _ (fun k => aux_sym_8854 _ (y j).2 k) _ (hcle _ (σ i).2)
  have hδ : algebraMap aux_sym_4014 ℂ M.det = (M.map (algebraMap aux_sym_4014 ℂ)).det := RingHom.map_det _ _
  have h_step_5999 : (algebraMap aux_sym_4014 ℂ M.det)⁻¹ ∈ V := by
    rw [hδ]
    exact mem_of_prime_complex_lem_3 (AuxNs924.aux_lem_4805 h_step_9442) hp (lt_of_le_of_lt (hA 20 (by norm_num)) h_step_40546) V hV
  have hinv : ∀ i j, algebraMap aux_sym_4014 ℂ (M⁻¹ i j) ∈ V := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀]
    refine mul_mem h_step_5999 ?_
    let aux_sym_7961 : Matrix (Fin r) (Fin r) V.toSubring := Matrix.of fun i j => ⟨_, h_step_52978 i j⟩
    have h1 : (algebraMap aux_sym_4014 ℂ).mapMatrix M = V.toSubring.subtype.mapMatrix aux_sym_7961 := by ext i j; rfl
    have h2 := congrFun (congrFun (RingHom.map_adjugate (algebraMap aux_sym_4014 ℂ) M) i) j
    rw [h1, ← RingHom.map_adjugate] at h2
    have h3 : algebraMap aux_sym_4014 ℂ (M.adjugate i j) = (aux_sym_7961.adjugate i j : ℂ) := h2
    rw [h3]; exact (aux_sym_7961.adjugate i j).2
  have h_step_35181 : ∀ i, V.valuation (algebraMap aux_sym_4014 ℂ (μ i)) < 1 := by
    intro i
    rw [h_step_40861]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    rw [mul_comm]
    refine lt_of_complex_lem_14 ((V.valuation_le_one_iff _).2 (hinv j i)) ?_
    rw [hva]; exact aux_sym_6589 _ (y j).2
  have hfin : a.1 = ∑ i, algebraMap aux_sym_4014 T.R (μ i) * m.aux_sym_176 (σ i).1 := sub_eq_zero.1 (H f hfix hDf h_step_17180)
  have h_step_42066 : ∀ c, m.aux_sym_176 c ∈ m.A V ⊤ := by
    intro c; unfold aux_sym_6157.aux_sym_6412.aux_sym_176 Finsupp.prod
    exact Subring.prod_mem _ fun k _ =>
      Subring.pow_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self k))) _
  have h_step_54585 : ∀ i, algebraMap aux_sym_4014 T.R (μ i) ∈ m.A V ⊤ := fun i =>
    Subring.subset_closure (Or.inl ⟨μ i, ⟨(V.valuation_le_one_iff _).1 (h_step_35181 i).le, by simp⟩, rfl⟩)
  have hsum : a = ∑ i, (⟨_, h_step_54585 i⟩ : m.A V ⊤) * ⟨_, h_step_42066 (σ i).1⟩ := by
    apply Subtype.ext; rw [hfin]; push_cast; rfl
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨μ i, h_step_35181 i, rfl⟩)

theorem aux_lem_18746 {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_3881 (aux_sym_8270 F) := by
  intro T m R hM d hd X hX H p hp h_step_40546
  have aux_sym_8526 : id ≤ F := fun n =>
    (Function.id_le_iterate_of_id_le (fun k => (lt_ack_right 6 k).le) 9 n).trans (g.le n)
  exact aux_lem_26639 g T m R hM d hd X hX H p hp
    (lt_of_le_of_lt (Function.monotone_iterate_of_id_le aux_sym_8526 (by norm_num : 1 ≤ 99) R : F R ≤ aux_sym_8270 F R) h_step_40546)

end aux_sym_4729.M.AuxStruct4
