import Proofs.MatrixLinear.WittSubspaceNs1056MatrixLinearNs2316
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace MatrixLinearNs284

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem witt_subspace_mem_lem_580 (ω : ι → ℝ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

theorem witt_subspace_mem_lem_394 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem sum_prod_mem_lem_224 {σ : Type} (s : Finset σ) (f : σ → CoreArithmeticNs16 K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using witt_subspace_mem_lem_580 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_mem_lem_190 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem matrix_linear_mem_of_mvpoly_poly_lem_60 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] CoreArithmeticNs16 K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ IsSubmoduleAbsLePred p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ IsSubmoduleAbsLePred p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← IsPolyCoeffNatDegLePred6, Finset.sum_mul]
  exact sum_prod_mem_lem_224 _ _ _ fun i _ => by rw [map_pow]; exact abs_mem_lem_232 (hX i) (e i)

omit [Fact p.Prime] in
theorem polynomial_rings_eq_lem_1690 (ω : ι → ℝ) (v : ConvexMeasureNs106 dep) (k : ℕ) :
    deg_ne_lem p ω (Finsupp.single v k) = k * (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem witt_subspace_mem_lem_518 (ω : ι → ℝ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K ω (ω l) := by
  have core_arithmetic_eq_lem_15176 : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), core_arithmetic_eq_lem_15176⟩ : ConvexMeasureNs106 (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [IsPolynomialRingsExistsPred102, aeval_X, WittSubspaceNs882.witt_coeff_eq_lem_34 (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) core_arithmetic_eq_lem_15176]
    rfl
  rw [e]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (polynomial_rings_eq_lem_1690 (p := p) ω _ _).trans ?_
  simp only [val_iff_lem_160, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end General

section WittSubspaceWeightsNs4
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem matrix_linear_mem_of_mvpoly_poly_lem_90 (ω : CoreArithmeticNs2806 r × Fin d → ℝ) {M : ℝ} (h : Fin d → MvPolynomial (Fin 2) K) {δ : ℕ}
    (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (CoreArithmeticNs2806.coreArithmeticDef_472, i) ≤ M) (hb : ω (CoreArithmeticNs2806.mvpolyPolyDerivDef, i) ≤ M) :
    IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (mvpolyPolyMvpolyDef_162 K d r h i) ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K ω (δ * M) := by
  refine matrix_linear_mem_of_mvpoly_poly_lem_60
    ((IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K).comp (aeval ![X (CoreArithmeticNs2806.coreArithmeticDef_472, i), X (CoreArithmeticNs2806.mvpolyPolyDerivDef, i)])) ?_ hh
  intro k
  fin_cases k
  · simpa using witt_subspace_mem_lem_394 ha (witt_subspace_mem_lem_518 (p := p) (K := K) (m := m) ω (CoreArithmeticNs2806.coreArithmeticDef_472, i))
  · simpa using witt_subspace_mem_lem_394 hb (witt_subspace_mem_lem_518 (p := p) (K := K) (m := m) ω (CoreArithmeticNs2806.mvpolyPolyDerivDef, i))

theorem matrix_linear_mem_of_mvpoly_poly_lem_190 (ω : CoreArithmeticNs2806 r × Fin d → ℝ) {M : ℝ} (val_ne_zero_lem_8 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K)
    {δ : ℕ} (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (CoreArithmeticNs2806.coreArithmeticDef_472, i) ≤ M)
    (hb : ω (CoreArithmeticNs2806.mvpolyPolyDerivDef, i) ≤ M) :
    IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (mvpolyPolyMvpolyDef_404 K d r val_ne_zero_lem_8 h i) ∈
      IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K ω (((val_ne_zero_lem_8 : ℝ) + δ) * M) := by
  rw [mvpolyPolyMvpolyDef_404, map_mul, map_pow]
  refine witt_subspace_mem_lem_394 (le_of_eq (by ring)) (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_394 ha
    (witt_subspace_mem_lem_518 (p := p) (K := K) (m := m) ω (CoreArithmeticNs2806.coreArithmeticDef_472, i))) val_ne_zero_lem_8) (matrix_linear_mem_of_mvpoly_poly_lem_90 ω h i hh ha hb))

theorem matrix_linear_mem_lem_214 (ω : CoreArithmeticNs2806 r × Fin d → ℝ) {M : ℝ} (val_ne_zero_lem_8 E : ℕ) (δ : Fin d → ℕ) (i : Fin d)
    (ha : ∀ i', ω (CoreArithmeticNs2806.coreArithmeticDef_472, i') ≤ M) :
    IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (matrixLinearDef_94 K d r val_ne_zero_lem_8 E δ i) ∈
      IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K ω (((val_ne_zero_lem_8 : ℝ) + δ i) * M + E * (((d : ℝ) - 1) * M)) := by
  rw [matrixLinearDef_94, map_mul, map_pow, map_pow, map_prod]
  have hP := sum_prod_mem_lem_224 (p := p) (Finset.univ.erase i)
    (fun i' => IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (X (CoreArithmeticNs2806.coreArithmeticDef_472, i'))) (fun _ => M)
    fun i' _ => witt_subspace_mem_lem_394 (ha i') (witt_subspace_mem_lem_518 (p := p) (K := K) (m := m) ω (CoreArithmeticNs2806.coreArithmeticDef_472, i'))
  have hd : 1 ≤ d := Fin.pos i
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one] at hP
  have H := witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_394 (ha i) (witt_subspace_mem_lem_518 (p := p) (K := K) (m := m) ω (CoreArithmeticNs2806.coreArithmeticDef_472, i)))
    (val_ne_zero_lem_8 + δ i)) (abs_mem_lem_232 hP E)
  refine witt_subspace_mem_lem_394 (le_of_eq ?_) H
  push_cast
  ring

theorem sum_lt_lem_12 {j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_le_lem_1536 {j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ =>
    show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
      split_ifs <;> first | omega | simp]
  simp

theorem sum_mem_of_mvpoly_poly_lem_120 (ω : CoreArithmeticNs2806 r × Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) (val_ne_zero_lem_8 κ : ℕ) (E : ℕ → ℕ)
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (hh : ∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ)
    (ha : ∀ i, ω (CoreArithmeticNs2806.coreArithmeticDef_472, i) ≤ M) (hb : ∀ i, ω (CoreArithmeticNs2806.mvpolyPolyDerivDef, i) ≤ M) {j : ℕ} (hj : j ≤ d) :
    IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (IsMvpolyPolyProdLePred K d r val_ne_zero_lem_8 E h δ j) ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) K ω
      (((d : ℝ) * ((val_ne_zero_lem_8 : ℝ) + κ) + ((d : ℝ) - 1) * ∑ i ∈ Finset.range j, (E (i + 1) : ℝ)) * M) := by
  have hδ : ∀ i, ((val_ne_zero_lem_8 : ℝ) + δ i) * M ≤ ((val_ne_zero_lem_8 : ℝ) + κ) * M := fun i =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left (hh i).2 val_ne_zero_lem_8) hM
  rw [IsMvpolyPolyProdLePred, map_mul, map_prod, map_prod]
  have h1 := sum_prod_mem_lem_224 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (mvpolyPolyMvpolyDef_404 K d r val_ne_zero_lem_8 h i)) (fun _ => ((val_ne_zero_lem_8 : ℝ) + κ) * M)
    fun i _ => witt_subspace_mem_lem_394 (hδ i) (matrix_linear_mem_of_mvpoly_poly_lem_190 ω val_ne_zero_lem_8 h i (hh i).1 (ha i) (hb i))
  have h2 := sum_prod_mem_lem_224 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (matrixLinearDef_94 K d r val_ne_zero_lem_8 (E ((i : ℕ) + 1)) δ i))
    (fun i => ((val_ne_zero_lem_8 : ℝ) + κ) * M + (E ((i : ℕ) + 1) : ℝ) * (((d : ℝ) - 1) * M))
    fun i _ => witt_subspace_mem_lem_394 (add_le_add_left (hδ i) _) (matrix_linear_mem_lem_214 ω val_ne_zero_lem_8 (E ((i : ℕ) + 1)) δ i ha)
  refine witt_subspace_mem_lem_394 (le_of_eq ?_) (witt_subspace_mem_lem_190 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, sum_le_lem_1536,
    sum_lt_lem_12 hj (fun i => (E (i + 1) : ℝ) * (((d : ℝ) - 1) * M)), ← Finset.sum_mul]
  ring

end WittSubspaceWeightsNs4

theorem sum_le_lem_74 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j + 1 ≤ d) :
    d * (wittSubspaceDef_772 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), absDef_218 d q s l m κ (i + 1) ≤
      IsCardLePred44 d q r s l m κ := by
  set P := (8 * d) ^ d * absDef_384 q s l m κ with h_step_hyp_50862
  have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ (8 * d) ^ d := Nat.one_le_pow _ _ (by omega)
  have hK : wittSubspaceDef_772 q s l m + κ ≤ P := by
    have : wittSubspaceDef_772 q s l m + κ ≤ absDef_384 q s l m κ := by unfold absDef_384; omega
    exact this.trans (Nat.le_mul_of_pos_left _ deriv_coeff_nat_deg_le_lem_6)
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (j + 1), absDef_218 d q s l m κ (i + 1) ≤ P := fun i hi => by
    have hi' : i + 1 ≤ d := by have := Finset.mem_range.1 hi; omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi')
  have hS : ∑ i ∈ Finset.range (j + 1), absDef_218 d q s l m κ (i + 1) ≤ d * P := by
    refine (Finset.sum_le_card_nsmul _ _ _ h_abs_hyp_36).trans ?_
    rw [Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hj
  have hlast : absDef_218 d q s l m κ (d + 1) = 8 * d * P := by
    simp only [absDef_218, h_step_hyp_50862, pow_succ]
    ring
  have hqr : 1 ≤ q * r ^ 4 := Nat.mul_le_mul hq (Nat.one_le_pow _ _ (by omega))
  have h_eq_hyp_6070 : 100 * d * q * r ^ 4 * absDef_218 d q s l m κ (d + 1) ≤ IsCardLePred44 d q r s l m κ := by
    unfold IsCardLePred44
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hsub : (d - 1) * ∑ i ∈ Finset.range (j + 1), absDef_218 d q s l m κ (i + 1) ≤ d * (d * P) :=
    Nat.mul_le_mul (Nat.sub_le d 1) hS
  have hdP : d * P + d * (d * P) ≤ 100 * d * q * r ^ 4 * (8 * d * P) := by
    have e1 : d * P ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have e2 : d * (d * P) ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have matrix_linear_eq_lem_9940 : 2 * (d * (8 * d * P)) ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) :=
      Nat.mul_le_mul_right _ (by omega)
    calc d * P + d * (d * P) ≤ 2 * (d * (8 * d * P)) := by omega
      _ ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) := matrix_linear_eq_lem_9940
      _ = 100 * d * q * r ^ 4 * (8 * d * P) := by ring
  rw [hlast] at h_eq_hyp_6070
  calc d * (wittSubspaceDef_772 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), absDef_218 d q s l m κ (i + 1)
      ≤ d * P + d * (d * P) := Nat.add_le_add (Nat.mul_le_mul_left _ hK) hsub
    _ ≤ _ := hdP.trans h_eq_hyp_6070

end MatrixLinearNs284

open MatrixLinearNs284 in
theorem matrix_linear_exists_lem_148 : MatrixLinearNs284 := by
  intro q s l m κ d r hd hq hr p _ K _ h δ hh τ hτ j hj1 h_lt_hyp_170
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have H := sum_mem_of_mvpoly_poly_lem_120 (p := p) (K := K) (r := r) (m := m) (1 : CoreArithmeticNs2806 r × Fin d → ℝ) zero_le_one
      (wittSubspaceDef_772 q s l m) κ (absDef_218 d q s l m κ) h δ hh (fun _ => le_rfl) (fun _ => le_rfl) h_lt_hyp_170
    refine witt_subspace_mem_lem_394 ?_ H
    have hN := sum_le_lem_74 (s := s) (l := l) (m := m) (κ := κ) hd hq hr (j := j) h_lt_hyp_170
    have hR : ((d * (wittSubspaceDef_772 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), absDef_218 d q s l m κ (i + 1) : ℕ) :
        ℝ) ≤ (IsCardLePred44 d q r s l m κ : ℝ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub hd] at hR
    linarith
  · have hM : 0 ≤ wittSubspaceDef_260 q r τ := (hτ _).trans (le_max_left _ _)
    have H := sum_mem_of_mvpoly_poly_lem_120 (p := p) (K := K) (d := d) (r := r) (m := m) (fun x => τ x.1) hM
      (wittSubspaceDef_772 q s l m) κ (absDef_218 d q s l m κ) h δ hh (fun _ => le_max_left _ _)
      (fun _ => (le_max_left _ _).trans (le_max_right _ _)) h_lt_hyp_170
    refine witt_subspace_mem_lem_394 (le_of_eq ?_) H
    simp only [absDef_528]

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
