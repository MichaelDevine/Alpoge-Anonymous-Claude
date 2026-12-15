module
public import Proofs.MatrixLinear.WittSubspaceNs1056MatrixLinearNs2316

public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace MatrixLinearNs2316

section WittSubspaceWeightsNs4
variable {K : Type} [Field K] {d r : ℕ}

def mvpolyPolyDef_6 (val_ne_zero_lem_8 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) (i : Fin d) :
    MvPolynomial (CoreArithmeticNs2806 r × Fin d) K :=
  if j ≤ (i : ℕ) then mvpolyPolyMvpolyDef_404 K d r val_ne_zero_lem_8 h i else matrixLinearDef_94 K d r val_ne_zero_lem_8 (E ((i : ℕ) + 1)) δ i

theorem prod_eq_of_mvpoly_poly_lem_24 (val_ne_zero_lem_8 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    IsMvpolyPolyProdLePred K d r val_ne_zero_lem_8 E h δ j = ∏ i, mvpolyPolyDef_6 (r := r) val_ne_zero_lem_8 E h δ j i := by
  unfold IsMvpolyPolyProdLePred mvpolyPolyDef_6
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem prod_mem_of_mvpoly_poly_lem_30 (val_ne_zero_lem_8 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) {j : ℕ}
    (hj : j < d) :
    IsMvpolyPolyProdLePred K d r val_ne_zero_lem_8 E h δ j = mvpolyPolyMvpolyDef_404 K d r val_ne_zero_lem_8 h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvpolyPolyDef_6 (r := r) val_ne_zero_lem_8 E h δ j i ∧
      IsMvpolyPolyProdLePred K d r val_ne_zero_lem_8 E h δ (j + 1) = matrixLinearDef_94 K d r val_ne_zero_lem_8 (E (j + 1)) δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvpolyPolyDef_6 (r := r) val_ne_zero_lem_8 E h δ j i := by
  refine ⟨?_, ?_⟩ <;> rw [prod_eq_of_mvpoly_poly_lem_24, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  · simp [mvpolyPolyDef_6]
  · congr 1
    · simp [mvpolyPolyDef_6]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have coeff_ne_zero_of_val_lem : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [mvpolyPolyDef_6]
      by_cases h1 : j ≤ (i : ℕ)
      · simp [h1, show j + 1 ≤ (i : ℕ) by omega]
      · simp [h1, show ¬j + 1 ≤ (i : ℕ) by omega]

theorem tot_deg_le_of_mvpoly_poly_lem_112 {σ : Type} {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem mvpoly_poly_tot_deg_le_lem_202 {σ : Type} (c : K) (n : ℕ) : (C c ^ n : MvPolynomial σ K).totalDegree ≤ 0 := by
  rw [← map_pow, totalDegree_C]

theorem tot_deg_le_of_mvpoly_poly_lem_160 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (mvpolyPolyMvpolyDef_162 K d r h i).totalDegree ≤ δ i := by
  have e : mvpolyPolyMvpolyDef_162 K d r h i = rename ![(CoreArithmeticNs2806.coreArithmeticDef_472, i), (CoreArithmeticNs2806.mvpolyPolyDerivDef, i)] (h i) := by
    unfold mvpolyPolyMvpolyDef_162
    congr 1
    exact algHom_ext fun k => by fin_cases k <;> simp
  rw [e]
  refine (totalDegree_rename_le _ _).trans ?_
  by_cases h0 : h i = 0
  · simp [h0]
  · exact (hh.totalDegree h0).le

theorem mvpoly_poly_tot_deg_le_lem_32 (s : Finset (Fin d)) :
    (∏ i ∈ s, (X (CoreArithmeticNs2806.coreArithmeticDef_472, i) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans ?_
  · rw [totalDegree_X]
  · simpa using Finset.card_le_univ s

theorem tot_deg_le_of_mvpoly_poly_lem_174 (val_ne_zero_lem_8 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (i : Fin d)
    (hh : (h i).IsHomogeneous (δ i)) : (mvpolyPolyMvpolyDef_404 K d r val_ne_zero_lem_8 h i).totalDegree ≤ val_ne_zero_lem_8 + δ i :=
  tot_deg_le_of_mvpoly_poly_lem_112 (totalDegree_X_pow _ _).le (tot_deg_le_of_mvpoly_poly_lem_160 h δ i hh)

theorem tot_deg_le_lem_134 (val_ne_zero_lem_8 e : ℕ) (δ : Fin d → ℕ) (i : Fin d) :
    (matrixLinearDef_94 K d r val_ne_zero_lem_8 e δ i).totalDegree ≤ val_ne_zero_lem_8 + δ i + e * d :=
  tot_deg_le_of_mvpoly_poly_lem_112 (totalDegree_X_pow _ _).le
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvpoly_poly_tot_deg_le_lem_32 _)))

end WittSubspaceWeightsNs4

theorem matrix_linear_mem_of_mvpoly_poly_lem_12 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ} (hf : f.totalDegree ≤ n) :
    IsPolynomialRingsExistsPred102 p dep K f ∈ IsSubmoduleAbsLePred p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine supp_iff_lem_50.2 fun b hb => ?_
  rw [supp_iff_lem_32.1 (witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem witt_subspace_le_lem_780 (q s l m κ d r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j < d) :
    wittSubspaceDef_772 q s l m ≤ absDef_384 q s l m κ ∧ κ + 1 ≤ absDef_384 q s l m κ ∧
      absDef_384 q s l m κ ≤ absDef_218 d q s l m κ (j + 1) ∧
      (∀ i < j, absDef_218 d q s l m κ (i + 1) ≤ absDef_218 d q s l m κ (j + 1)) ∧
      8 * d * absDef_218 d q s l m κ (j + 1) ≤ absDef_218 d q s l m κ (d + 1) ∧
      50 * d * absDef_218 d q s l m κ (d + 1) ≤ IsCardLePred44 d q r s l m κ / 2 := by
  have h_dvd_hyp_98 : 1 ≤ 8 * d := by omega
  refine ⟨by unfold absDef_384; omega, by unfold absDef_384; omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · simp only [absDef_218]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos h_dvd_hyp_98)
  · simp only [absDef_218]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_dvd_hyp_98 (by omega))
  · simp only [absDef_218]
    calc 8 * d * ((8 * d) ^ (j + 1) * absDef_384 q s l m κ) = (8 * d) ^ (j + 2) * absDef_384 q s l m κ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h_dvd_hyp_98 (by omega))
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    unfold IsCardLePred44
    calc 50 * d * absDef_218 d q s l m κ (d + 1) * 2 = 100 * d * 1 * absDef_218 d q s l m κ (d + 1) := by ring
      _ ≤ 100 * d * (q * r ^ 4) * (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr) (Nat.le_add_left _ _)
      _ = _ := by ring

theorem matrix_linear_mem_of_prime_lem_18 (core_arithmetic_eq_lem_21646 : ArtinGaloisNs2116) (h_step_hyp_41018 : WittSubspaceNs1074) (p : ℕ) [Fact p.Prime] (d q r m k K' : ℕ)
    (hk : 1 ≤ k) (L : SchemesCurvesNs564 p (MatrixLinearNs370.AlgClosureLoc6 p) d q) (i : Fin d) :
    IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) _ (mvpolyPolyDef_144 (MatrixLinearNs370.AlgClosureLoc6 p) d r (mvpolyPolyDef_18 p (MatrixLinearNs370.AlgClosureLoc6 p) m (L.witt_fld_2 i 2)) i) ∈
      submoduleDef_148 p (MatrixLinearNs370.AlgClosureLoc6 p) d r m k (L.primePrimeDef r K') := by
  obtain ⟨mvpoly_poly_coeff_eq_lem_106, h_step_hyp_40868, -⟩ := h_step_hyp_41018 p (MatrixLinearNs370.AlgClosureLoc6 p) d r m k (L.primePrimeDef r K') i
  have e : mvpolyPolyDef_144 (MatrixLinearNs370.AlgClosureLoc6 p) d r (mvpolyPolyDef_18 p (MatrixLinearNs370.AlgClosureLoc6 p) m (L.witt_fld_2 i 2)) i =
      rename (fun y => (y, i)) (map (mvpolyPolyDef_18 p (MatrixLinearNs370.AlgClosureLoc6 p) m) (L.primePrimeDef r K' i 4)) := by
    simp [mvpolyPolyDef_144, SchemesCurvesNs564.primePrimeDef, mvpolyPolyAbsDef_2]
  rw [e, ← h_step_hyp_40868]
  exact mvpoly_poly_coeff_eq_lem_106 (Submodule.mem_map_of_mem (core_arithmetic_eq_lem_21646 p (MatrixLinearNs370.AlgClosureLoc6 p) r m k (L.primePrimeDef r K' i) 4 hk))

end MatrixLinearNs2316

open MatrixLinearNs2316 in
theorem matrix_linear_eq_lem_3516 : MatrixLinearNs2316 := by
  intro core_arithmetic_eq_lem_21646 h_step_hyp_41018 h_le_hyp_4022 q s l m κ d r k hd hq hr hk p _ hkp L h δ hh j hj
  obtain ⟨h_step_hyp_46810, h_step_hyp_27266, h_le_hyp_7698, h_lt_hyp_2190, h_step_hyp_40434, hN⟩ := witt_subspace_le_lem_780 q s l m κ d r hd hq hr hj
  set i0 : Fin d := ⟨j, hj⟩
  set AlgClosureLoc6 := MatrixLinearNs370.AlgClosureLoc6 p
  set absAbsDef_14 := wittSubspaceDef_772 q s l m
  set E := absDef_218 d q s l m κ (j + 1)
  set G' := absDef_218 d q s l m κ (d + 1)
  set B := absDef_384 q s l m κ
  set N := IsCardLePred44 d q r s l m κ / 2
  set c := mvpolyPolyDef_18 p AlgClosureLoc6 m (L.witt_fld_2 i0 2)
  have hc : c ≠ 0 := ((L.poly_coeff_val_iff_lem i0 2).map (mvpolyPolyDef_18 p AlgClosureLoc6 m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := h_le_hyp_4022 AlgClosureLoc6 d r h δ E c i0 (hh i0).1 (hh i0).2.1 hc
  obtain ⟨h_le_hyp_7938, h_step_hyp_47136⟩ := prod_mem_of_mvpoly_poly_lem_30 (K := AlgClosureLoc6) (r := r) absAbsDef_14 (absDef_218 d q s l m κ) h δ hj
  set R := ∏ i ∈ Finset.univ.erase i0, mvpolyPolyDef_6 (K := AlgClosureLoc6) (r := r) absAbsDef_14 (absDef_218 d q s l m κ) h δ j i
  set P := ∏ i ∈ Finset.univ.erase i0, (X (CoreArithmeticNs2806.coreArithmeticDef_472, i) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) AlgClosureLoc6) with hP
  set a := (X (CoreArithmeticNs2806.coreArithmeticDef_472, i0) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) AlgClosureLoc6) with ha
  set u := (C c⁻¹ ^ E : MvPolynomial (CoreArithmeticNs2806 r × Fin d) AlgClosureLoc6) with hu
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, (X (CoreArithmeticNs2806.coreArithmeticDef_472, i) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) AlgClosureLoc6)) ^ E = a ^ E * P ^ E := by
    rw [← mul_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hu1 : u * C c ^ E = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : IsMvpolyPolyProdLePred AlgClosureLoc6 d r absAbsDef_14 (absDef_218 d q s l m κ) h δ (j + 1) =
      IsMvpolyPolyProdLePred AlgClosureLoc6 d r absAbsDef_14 (absDef_218 d q s l m κ) h δ j * (u * P ^ E * Q₁) +
        (∏ i, (X (CoreArithmeticNs2806.coreArithmeticDef_472, i) : MvPolynomial (CoreArithmeticNs2806 r × Fin d) AlgClosureLoc6)) ^ E * (u * a ^ absAbsDef_14 * R * Q₂) +
        mvpolyPolyDef_144 AlgClosureLoc6 d r c i0 * (u * a ^ absAbsDef_14 * P ^ E * R * Q₃) := by
    rw [h_step_hyp_47136, h_le_hyp_7938, mvpoly_poly_tot_deg_le_lem_206]
    simp only [matrixLinearDef_94, mvpolyPolyMvpolyDef_404]
    rw [← hP, ← ha]
    linear_combination (u * (a ^ absAbsDef_14 * P ^ E * R)) * hE - (a ^ δ i0 * (a ^ absAbsDef_14 * P ^ E * R)) * hu1
  have hδ : δ i0 ≤ κ := (hh i0).2.2
  have hfac : ∀ i : Fin d, (mvpolyPolyDef_6 (K := AlgClosureLoc6) (r := r) absAbsDef_14 (absDef_218 d q s l m κ) h δ j i).totalDegree ≤
      2 * B + E * d := by
    intro i
    have hi := (hh i).2.2
    unfold mvpolyPolyDef_6
    split_ifs with hji
    · have := tot_deg_le_of_mvpoly_poly_lem_174 (r := r) absAbsDef_14 h δ i (hh i).2.1
      nlinarith
    · have e1 := tot_deg_le_lem_134 (K := AlgClosureLoc6) (r := r) absAbsDef_14 (absDef_218 d q s l m κ ((i : ℕ) + 1)) δ i
      have e2 := Nat.mul_le_mul_right d (h_lt_hyp_2190 i (by omega))
      omega
  have h_step_hyp_33862 : R.totalDegree ≤ 2 * (d * B) + d * (E * d) := by
    rw [show 2 * (d * B) + d * (E * d) = d * (2 * B + E * d) by ring]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hfac i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have h_eq_hyp_4996 : (P ^ E).totalDegree ≤ E * d :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (mvpoly_poly_tot_deg_le_lem_32 _))
  have haK : (a ^ absAbsDef_14).totalDegree ≤ absAbsDef_14 := (totalDegree_X_pow _ _).le
  have hu0 : u.totalDegree ≤ 0 := mvpoly_poly_tot_deg_le_lem_202 _ _
  have h_le_hyp_8450 : E ≤ G' := (Nat.le_mul_of_pos_left E (by omega)).trans h_step_hyp_40434
  have h_le_hyp_2024 : B ≤ G' := h_le_hyp_7698.trans h_le_hyp_8450
  have h_tot_deg_le_hyp_34 : E * d ≤ G' :=
    ((Nat.mul_le_mul_left E (show d ≤ 8 * d by omega)).trans (le_of_eq (by ring))).trans h_step_hyp_40434
  have h_le_hyp_6002 : d * (E * d) ≤ d * G' := Nat.mul_le_mul_left d h_tot_deg_le_hyp_34
  have h_step_hyp_38314 : d * B ≤ d * G' := Nat.mul_le_mul_left d h_le_hyp_2024
  have h_le_hyp_9870 : G' ≤ d * G' := Nat.le_mul_of_pos_left _ hd
  have hN' : 50 * (d * G') ≤ N := (le_of_eq (by ring)).trans hN
  have h0 : ∀ y : CoreArithmeticNs2806 r × Fin d, 1 ≤ wittSubspaceDef_56 d r m y := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (CoreArithmeticNs2806 r × Fin d) AlgClosureLoc6, y.totalDegree ≤ N →
      IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) _ y ∈ IsSubmoduleAbsLePred p (wittSubspaceDef_56 d r m) _ 1 (N : ℝ) := fun y hy => matrix_linear_mem_of_mvpoly_poly_lem_12 h0 y hy
  have schemes_curves_mem_lem_272 : 1 ≤ k := by
    have : 1 ≤ B := by omega
    have : 1 ≤ G' := by omega
    have : 50 * d * G' ≤ IsCardLePred44 d q r s l m κ := hN.trans (Nat.div_le_self _ _)
    have : 1 ≤ d * G' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : 50 * d * G' = 50 * (d * G') := by ring
    omega
  rw [key, map_add, map_add]
  refine add_mem (add_mem ?_ ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := tot_deg_le_of_mvpoly_poly_lem_112 (tot_deg_le_of_mvpoly_poly_lem_112 hu0 h_eq_hyp_4996) h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · have := tot_deg_le_of_mvpoly_poly_lem_112 (tot_deg_le_of_mvpoly_poly_lem_112 (tot_deg_le_of_mvpoly_poly_lem_112 hu0 haK) h_step_hyp_33862) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (matrix_linear_mem_of_prime_lem_18 core_arithmetic_eq_lem_21646 h_step_hyp_41018 p d q r m k _ schemes_curves_mem_lem_272 L i0))
  · have := tot_deg_le_of_mvpoly_poly_lem_112 (tot_deg_le_of_mvpoly_poly_lem_112 (tot_deg_le_of_mvpoly_poly_lem_112 (tot_deg_le_of_mvpoly_poly_lem_112 hu0 haK) h_eq_hyp_4996) h_step_hyp_33862) h3
    omega

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
