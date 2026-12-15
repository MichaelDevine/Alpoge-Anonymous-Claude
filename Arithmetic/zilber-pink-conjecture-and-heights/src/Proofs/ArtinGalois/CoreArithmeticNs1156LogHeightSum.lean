import Mathlib
import Proofs.AbelianHeights.PolynomialRingsNs1492PrimeSpectrumIdeal
import Proofs.ArtinGalois.PolynomialRingsNs1492MvpolyPolySum
import Proofs.AbelianHeights.GLogHeightFinrank
import Proofs.WittSubspace.WittSubspaceNs956InfPlaceFin
import Proofs.WittSubspace.WittSubspaceNs944LogHeightFinrank
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs598ProdMem244
import Proofs.CoreArithmetic.CoreArithmeticNs1478CoreArithmeticExists
import Proofs.ArtinGalois.ArtinGaloisNs1972ArtinGaloisLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1492.CoreArithmeticNs1156

noncomputable section

theorem log_height_sum_le_lem_20 {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (ξ : ι → K) :
    Height.logHeight (AbelianHeightsNs446.G.wittSubspaceDef_482 ξ) ≤ ∑ i, Height.logHeight₁ (ξ i) := by
  classical
  have hx : ∀ a : ι, (![ξ a, 1] : Fin 2 → K) ≠ 0 := fun a h => by simpa using congrFun h 1
  have h_exists_hyp_210 := Height.logHeight_fun_prod_eq (x := fun a : ι => (![ξ a, 1] : Fin 2 → K)) hx
  let f : Option ι → (ι → Fin 2) := fun o => o.elim (fun _ => 1) (fun i a => if a = i then 0 else 1)
  have hcomp : AbelianHeightsNs446.G.wittSubspaceDef_482 ξ =
      (fun I : ι → Fin 2 => ∏ a, (fun a : ι => (![ξ a, 1] : Fin 2 → K)) a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [AbelianHeightsNs446.G.wittSubspaceDef_482, f]
    | some i => simp [AbelianHeightsNs446.G.wittSubspaceDef_482, f, apply_ite, Finset.prod_ite_eq']
  rw [hcomp]
  calc _ ≤ _ := Height.logHeight_comp_le f _
    _ = ∑ a, Height.logHeight ((fun a : ι => (![ξ a, 1] : Fin 2 → K)) a) := h_exists_hyp_210
    _ = ∑ a, Height.logHeight₁ (ξ a) := by simp [Height.logHeight₁_eq_logHeight]

theorem artin_galois_eq_lem_2080 : PolynomialRingsNs1492.MatrixLinearNs1630 := by
  intro F _ _ _
  classical
  let φ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hφ : ∀ x : F, AbelianHeightsNs446.affineHeight (φ x) = AbelianHeightsNs446.affineHeight x := fun x => AbelianHeightsNs446.G.abelian_heights_eq_lem_3204 F ℂ (φ : F →+* ℂ) x
  have halg : ∀ x : F, IsAlgebraic ℚ (φ x) := fun x => (Algebra.IsAlgebraic.isAlgebraic x).algHom φ
  obtain ⟨h_step_hyp_43778, h_step_hyp_35252, h_step_hyp_44160, -, -, -⟩ := TensorLiouvilleNs66.PolynomialRingsNs1996.witt_subspace_eq_lem_2658
  have h_step_hyp_4638 : AbelianHeightsNs446.affineHeight (1 : ℂ) = 0 := by
    have h := h_step_hyp_44160 1 2 isAlgebraic_one
    rw [one_zpow] at h
    norm_num at h
    linarith
  have h_step_hyp_6284 : AbelianHeightsNs446.affineHeight (-1 : ℂ) = 0 := by
    have h := h_step_hyp_44160 (-1) 2 (by simpa using halg (-1))
    have e : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
    rw [e, h_step_hyp_4638] at h
    norm_num at h
    linarith
  have h_step_hyp_35860 : AbelianHeightsNs446.affineHeight (1 : F) = 0 := by rw [← hφ, map_one, h_step_hyp_4638]
  have hmul : ∀ u v : F, AbelianHeightsNs446.affineHeight (u * v) ≤ AbelianHeightsNs446.affineHeight u + AbelianHeightsNs446.affineHeight v := by
    intro u v
    have h := h_step_hyp_43778 (φ u) (φ v) (halg u) (halg v)
    rw [← map_mul, hφ, hφ, hφ] at h
    exact h
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (u : F) (r : ℤ), AbelianHeightsNs446.affineHeight (u ^ r) = |(r : ℝ)| * AbelianHeightsNs446.affineHeight u := by
    intro u r
    have h := h_step_hyp_44160 (φ u) r (halg u)
    rw [← map_zpow₀, hφ, hφ] at h
    exact h
  have hnn : ∀ x : F, 0 ≤ AbelianHeightsNs446.affineHeight x := fun x => TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs1972.witt_subspace_le_lem_404 x
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ {ι : Type} (s : Finset ι) (g : ι → F),
      AbelianHeightsNs446.affineHeight (∏ i ∈ s, g i) ≤ ∑ i ∈ s, AbelianHeightsNs446.affineHeight (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [h_step_hyp_35860]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact le_trans (hmul _ _) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    refine ⟨hnn u, hmul u v, ?_, ?_, deriv_coeff_nat_deg_le_lem_6 u⟩
    · have e2 : AbelianHeightsNs446.affineHeight ((φ v)⁻¹) = AbelianHeightsNs446.affineHeight v := by
        have h := h_step_hyp_44160 (φ v) (-1) (halg v)
        rw [zpow_neg_one] at h
        rw [h, hφ]
        norm_num
      have h := h_step_hyp_43778 (φ u) ((φ v)⁻¹) (halg u) (by rw [← map_inv₀]; exact halg v⁻¹)
      rw [e2, hφ, ← map_inv₀, ← map_mul, hφ, ← div_eq_mul_inv] at h
      exact h
    · have h := h_step_hyp_35252 (φ u) (-1) (halg u) (by simpa using halg (-1))
      have e : φ u + -1 = φ (u - 1) := by simp [sub_eq_add_neg]
      rw [e, hφ, hφ, h_step_hyp_6284] at h
      have := Real.log_two_lt_d9
      linarith
  · intro ι _ y G
    let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
    haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    haveI : NumberField K := {}
    let ξ : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have h_eq_hyp_3178 : y = algebraMap K F ∘ ξ := rfl
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : AbelianHeightsNs446.affineHeight (MvPolynomial.aeval y G) = AbelianHeightsNs446.affineHeight (MvPolynomial.aeval ξ G) := by
      rw [h_eq_hyp_3178, MvPolynomial.aeval_algebraMap_apply]
      exact AbelianHeightsNs446.G.abelian_heights_eq_lem_3204 K F (algebraMap K F) _
    have hξ : ∀ i, AbelianHeightsNs446.affineHeight (ξ i) = AbelianHeightsNs446.affineHeight (y i) := fun i =>
      (AbelianHeightsNs446.G.abelian_heights_eq_lem_3204 K F (algebraMap K F) (ξ i)).symm
    have val_fld_4214 := AbelianHeightsNs446.G.witt_subspace_eq_zero_lem_32 K ι G ξ
    rw [AbelianHeightsNs446.G.abelian_heights_eq_lem_2766 K] at val_fld_4214
    have hpj := log_height_sum_le_lem_20 ξ
    have hsum : ∑ i, Height.logHeight₁ (ξ i) = (Module.finrank ℚ K : ℝ) * PolynomialRingsNs1492.primeDef_4 y := by
      unfold PolynomialRingsNs1492.primeDef_4
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [AbelianHeightsNs446.G.abelian_heights_eq_lem_2766 K, hξ]
    have diff_on_diff_exists_lem_8 : Real.log (AbelianHeightsNs446.G.mvpolyPolySuppDef_6 G : ℝ) ≤ (AbelianHeightsNs446.G.mvpolyPolySuppDef_6 G : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    have IsPolyCoeffNatDegLePred6 : (0 : ℝ) ≤ (G.totalDegree : ℝ) := Nat.cast_nonneg _
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    have h1 : (Module.finrank ℚ K : ℝ) * AbelianHeightsNs446.affineHeight (MvPolynomial.aeval ξ G) ≤
        (Module.finrank ℚ K : ℝ) * ((G.totalDegree : ℝ) * PolynomialRingsNs1492.primeDef_4 y + (AbelianHeightsNs446.G.mvpolyPolySuppDef_6 G : ℝ)) := by
      have h2 : (G.totalDegree : ℝ) * Height.logHeight (AbelianHeightsNs446.G.wittSubspaceDef_482 ξ) ≤
          (G.totalDegree : ℝ) * ((Module.finrank ℚ K : ℝ) * PolynomialRingsNs1492.primeDef_4 y) := by
        rw [← hsum]; exact mul_le_mul_of_nonneg_left hpj IsPolyCoeffNatDegLePred6
      have h3 : (Module.finrank ℚ K : ℝ) * Real.log (AbelianHeightsNs446.G.mvpolyPolySuppDef_6 G : ℝ) ≤
          (Module.finrank ℚ K : ℝ) * (AbelianHeightsNs446.G.mvpolyPolySuppDef_6 G : ℝ) :=
        mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hd.le
      nlinarith
    exact le_of_mul_le_mul_left h1 hd
  · intro ι _ y a T ha
    unfold PolynomialRingsNs1492.mvpolyPolySumDef_62 PolynomialRingsNs1492.primeDef_4
    calc AbelianHeightsNs446.affineHeight (∏ i, y i ^ a i) ≤ ∑ i, AbelianHeightsNs446.affineHeight (y i ^ a i) := mvpoly_poly_tot_deg_le_lem_206 _ _
      _ = ∑ i, |(a i : ℝ)| * AbelianHeightsNs446.affineHeight (y i) := Finset.sum_congr rfl fun i _ => deriv_coeff_nat_deg_le_lem_6 _ _
      _ ≤ ∑ i, T * AbelianHeightsNs446.affineHeight (y i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hnn _)
      _ = T * ∑ i, AbelianHeightsNs446.affineHeight (y i) := (Finset.mul_sum _ _ _).symm
  · intro n y a H Q hy h_eq_hyp_1518 ha0 polynomial_rings_lt_lem_106 hQ
    let P : Fin 0 ⊕ Fin n → ℂ := fun s => Sum.elim (fun i : Fin 0 => Fin.elim0 i) (fun j => φ (y j)) s
    have h_step_hyp_54458 : ∀ j, P (Sum.inr j) = φ (y j) := fun j => rfl
    have h_step_hyp_56252 : ∀ b : Fin n → ℤ, TensorLiouvilleNs66.idealProdDef b P = φ (PolynomialRingsNs1492.mvpolyPolySumDef_62 b y) := by
      intro b
      unfold TensorLiouvilleNs66.idealProdDef PolynomialRingsNs1492.mvpolyPolySumDef_62
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [h_step_hyp_54458, map_zpow₀]
    have hP0 : ∀ j, P (Sum.inr j) ≠ 0 := fun j => by
      rw [h_step_hyp_54458]; exact (map_ne_zero φ).mpr (hy j)
    have h_step_hyp_26098 : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => by rw [h_step_hyp_54458]; exact halg _
    have h_step_hyp_35220 : ∀ j, AbelianHeightsNs446.affineHeight (P (Sum.inr j)) ≤ H := fun j => by rw [h_step_hyp_54458, hφ]; exact h_eq_hyp_1518 j
    have hPa : TensorLiouvilleNs66.idealProdDef a P = 1 := by rw [h_step_hyp_56252, polynomial_rings_lt_lem_106, map_one]
    refine ⟨?_, ?_⟩
    · obtain ⟨b, polynomial_rings_eq_lem_496, h_eq_hyp_9456, hbz, -, h_tendsto_hyp_68⟩ :=
        TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs1972.artin_galois_eq_lem_10052 0 n P a H Q hP0 h_step_hyp_26098 h_step_hyp_35220 ha0 hPa hQ
      refine ⟨b, polynomial_rings_eq_lem_496, h_eq_hyp_9456, hbz, ?_⟩
      rw [h_step_hyp_56252, hφ] at h_tendsto_hyp_68
      exact h_tendsto_hyp_68
    · intro h_le_hyp_2238
      let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
      haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
        (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
      let K' : IntermediateField ℚ ℂ := K.map φ
      let eK : K ≃ₐ[ℚ] K' := IntermediateField.equivMap K φ
      haveI : FiniteDimensional ℚ K' := LinearEquiv.finiteDimensional eK.toLinearEquiv
      have hr : Module.finrank ℚ K' = PolynomialRingsNs1492.matrix_linear_le_lem_12 y := (LinearEquiv.finrank_eq eK.toLinearEquiv).symm
      have h_step_hyp_56518 : ∀ j, P (Sum.inr j) ∈ K' := fun j => by
        rw [h_step_hyp_54458]
        exact ⟨y j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩, rfl⟩
      obtain ⟨c, hc0, hc1, hcb, hcz, -⟩ :=
        TensorLiouvilleNs66.PolynomialRingsNs1996.ArtinGaloisNs1972.combinatorics_graph_eq_lem_1598 TensorLiouvilleNs66.PolynomialRingsNs1996.matrix_linear_eq_lem_7998 TensorLiouvilleNs66.PolynomialRingsNs1996.abelian_heights_eq_lem_1568 0 n P a H Q (PolynomialRingsNs1492.matrix_linear_le_lem_12 y) K'
          inferInstance hr.le h_step_hyp_56518 hP0 h_step_hyp_35220 ha0 hPa hQ h_le_hyp_2238
      refine ⟨c, hc0, ?_, hcb, hcz⟩
      rw [h_step_hyp_56252] at hc1
      exact φ.toRingHom.injective (by simpa using hc1)

end

end PolynomialRingsNs1492.CoreArithmeticNs1156
