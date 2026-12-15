import Proofs.MatrixLinear.AMatrixLinearLePart2
import Proofs.CoreArithmetic.WittSubspaceNs70CoreArithmeticLe

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

section alg
variable {K : Type} [Field K] {d r : ℕ}

def coeff_prod_eq_lem (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K :=
  if j ≤ (i : ℕ) then mvpolyPolyMvpolyDef_162 K d r h i else matrixLinearDef_94 K d r κ δ i

theorem prod_eq_of_mvpoly_poly_lem_22 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    IsMvpolyPolyProdLePred K d r h κ δ j = ∏ i, coeff_prod_eq_lem (r := r) h κ δ j i := by
  unfold IsMvpolyPolyProdLePred coeff_prod_eq_lem
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem prod_mem_of_mvpoly_poly_lem_20 (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    IsMvpolyPolyProdLePred K d r h κ δ j = mvpolyPolyMvpolyDef_162 K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, coeff_prod_eq_lem (r := r) h κ δ j i ∧
    IsMvpolyPolyProdLePred K d r h κ δ (j + 1) = matrixLinearDef_94 K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, coeff_prod_eq_lem (r := r) h κ δ j i := by
  constructor
  · rw [prod_eq_of_mvpoly_poly_lem_22, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [coeff_prod_eq_lem]
  · rw [prod_eq_of_mvpoly_poly_lem_22, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [coeff_prod_eq_lem]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have coeff_ne_zero_of_val_lem : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [coeff_prod_eq_lem]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

theorem mvpoly_poly_card_le_lem_20 (s : Finset (Fin d)) (y : ArtinGaloisFramesNs r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem tot_deg_le_of_mvpoly_poly_lem_152 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (mvpolyPolyMvpolyDef_162 K d r h i).totalDegree ≤ δ := by
  have H : (mvpolyPolyMvpolyDef_162 K d r h i).IsHomogeneous (1 * δ) := by
    unfold mvpolyPolyMvpolyDef_162
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

theorem tot_deg_le_lem_206 (κ δ : ℕ) (i : Fin d) :
    (matrixLinearDef_94 K d r κ δ i).totalDegree ≤ δ + mvpolyPolyDef_1000 d κ i + mvpolyPolyDef_1000 d κ i * d := by
  unfold matrixLinearDef_94
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvpoly_poly_card_le_lem_20 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)

end alg

theorem matrix_linear_mem_of_mvpoly_poly_lem_50 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    IsPolynomialRingsExistsPred102 p dep K f ∈ IsSubmoduleAbsLePred p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine supp_iff_lem_50.2 fun b hb => ?_
  rw [supp_iff_lem_32.1 (witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem matrix_linear_le_lem_954 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * SchemesCurvesNs400 d κ j) + SchemesCurvesNs400 d κ (j + 1) * d + 3 * SchemesCurvesNs400 d κ (j + 1) + κ ≤ polynomial_rings_eq_lem_3802 d r s l m κ / 2 := by
  have hG : SchemesCurvesNs400 d κ (j + 1) = 8 * d * SchemesCurvesNs400 d κ j := by unfold SchemesCurvesNs400; ring
  have IsSumExistsPred28 := core_arithmetic_le_lem_6502 hd κ j
  have hmono := core_arithmetic_le_lem_1054 hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h_step_hyp_62032 : 50 * d * SchemesCurvesNs400 d κ (d + 1) ≤ polynomial_rings_eq_lem_3802 d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (SchemesCurvesNs400 d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * SchemesCurvesNs400 d κ (d + 1) ≤ polynomial_rings_eq_lem_3802 d r s l m κ := by
      unfold polynomial_rings_eq_lem_3802
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * SchemesCurvesNs400 d κ (d + 1) * 2 = 100 * d * 1 * SchemesCurvesNs400 d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * SchemesCurvesNs400 d κ j ≤ SchemesCurvesNs400 d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : SchemesCurvesNs400 d κ (j + 1) ≤ d * SchemesCurvesNs400 d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have h_le_hyp_6002 := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith

theorem matrix_linear_eq_lem_9406 : IsMvpolyPolySubmoduleNeZeroPred := by
  intro core_arithmetic_eq_lem_21646 h_step_hyp_57370 h_le_hyp_4022 s l m κ d r k hd hr hl hk p _ hkp h δ infPlaceFinPlaceDiscrDef hh hδ j hj
  have hB := matrix_linear_le_lem_954 hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    h_le_hyp_4022 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h δ (SchemesCurvesNs400 d κ (j + 1)) ⟨j, hj⟩ infPlaceFinPlaceDiscrDef hh
  obtain ⟨h_le_hyp_7938, h_step_hyp_47136⟩ := prod_mem_of_mvpoly_poly_lem_20 (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with matrix_linear_eq_zero_lem_1390
  set G := SchemesCurvesNs400 d κ (j + 1) with h_step_hyp_17858
  set R := ∏ i ∈ Finset.univ.erase i0, coeff_prod_eq_lem (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0,
    (X (ArtinGaloisFramesNs.c, i') : MvPolynomial (ArtinGaloisFramesNs r × Fin d) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p))) ^ G with hC'
  have hmi : matrixLinearDef_94 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r κ δ i0 = X (ArtinGaloisFramesNs.c, i0) ^ δ * X (ArtinGaloisFramesNs.m, i0) ^ G * C' := rfl
  have polyCoeffSumDef_2 : (X (ArtinGaloisFramesNs.c, i0) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) ^ G * C' =
      (∏ i, X (ArtinGaloisFramesNs.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (ArtinGaloisFramesNs.c, i) : MvPolynomial (ArtinGaloisFramesNs r × Fin d) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p))) (Finset.mem_univ i0))
  have key : IsMvpolyPolyProdLePred (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h κ δ (j + 1) =
      IsMvpolyPolyProdLePred (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h κ δ j * (C' * Q₁) + (∏ i, X (ArtinGaloisFramesNs.c, i)) ^ G * (R * Q₂) +
      mvpolyPolyDef_1310 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r 4 i0 * (R * C' * Q₃) + mvpolyPolyDef_1310 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r 5 i0 * (R * C' * Q₄) := by
    rw [h_step_hyp_47136, h_le_hyp_7938, hmi, hE, ← polyCoeffSumDef_2]; ring
  have schemes_curves_mem_lem_272 : 1 ≤ k := by
    have := (core_arithmetic_le_lem_5746 s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (mvpolyPolyDef_1310 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r t i0) ∈
      submoduleDef_148 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k := by
    intro t
    have a1 := core_arithmetic_eq_lem_21646 p r m k t schemes_curves_mem_lem_272
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := h_step_hyp_57370 p d r m k i0
    have a2 := mvpoly_poly_eq_lem_1986 (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, polynomial_rings_eq_lem_4406] at a2
    exact a2
  have h_step_hyp_11156 : ∀ i : Fin d, (coeff_prod_eq_lem (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * SchemesCurvesNs400 d κ j := by
    intro i
    unfold coeff_prod_eq_lem
    split_ifs with hji
    · exact (tot_deg_le_of_mvpoly_poly_lem_152 h hh i).trans (by omega)
    · refine (tot_deg_le_lem_206 κ δ i).trans ?_
      have : mvpolyPolyDef_1000 d κ i ≤ SchemesCurvesNs400 d κ j := core_arithmetic_le_lem_1054 hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold mvpolyPolyDef_1000 at *
      nlinarith
  have h_step_hyp_33862 : R.totalDegree ≤ d * (κ + (d + 1) * SchemesCurvesNs400 d κ j) := by
    refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h_step_hyp_11156 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have h_eq_hyp_7304 : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvpoly_poly_card_le_lem_20 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : ArtinGaloisFramesNs r × Fin d, 1 ≤ primeDef_68 d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (ArtinGaloisFramesNs r × Fin d) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p),
      y.totalDegree ≤ polynomial_rings_eq_lem_3802 d r s l m κ / 2 →
      IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ y ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 ((polynomial_rings_eq_lem_3802 d r s l m κ / 2 : ℕ) : ℝ) :=
    fun y hy => matrix_linear_mem_of_mvpoly_poly_lem_50 h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega

end Arithmetic2.A
