import Proofs.ArtinGalois.QMatrixLinearNs942
import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.ArtinGalois.ArtinGaloisNs1354MatrixLinearEq
import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.CoreArithmetic.CoreArithmeticNs186PolyIdealPrime
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.PolynomialRings.MatrixLinearNs972ConvexMeasureExists
import Proofs.ArtinGalois.FArtinGaloisEq
import Proofs.MatrixLinear.MatrixLinearNs2288MatrixLinearEq
import Proofs.MatrixLinear.USubmoduleEqZero
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixSumProd

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.Q
open PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs2232 PureShimura.Top.MatrixLinearNs2288 Matrix MvPolynomial PureShimuraBounds.K MatrixLinearNs1292
variable {D H : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y z : IsPolynomialRingsEqPred490 D.n ℝ} {α : Matrix (Fin D.n) (Fin H.n) ℚ} {R : ℕ}

theorem submodule_le_lem_64 {x x'} (a : x ∈ U) (b : x' ∈ U) : ad D.L ℚ x *ᵥ x' ∈ D.deriv_sum_eq_of_coeff_lem U := Submodule.subset_span ⟨x, a, x', b, rfl⟩
theorem det_norm_le_of_matrix_card_lem (h : D.Sub U) : D.deriv_sum_eq_of_coeff_lem U ≤ U := Submodule.span_le.2 (by rintro _ ⟨x, a, x', b, rfl⟩; exact h x a x' b)
theorem matrix_linear_eq_lem_11252 : ∀ x ∈ matrixLinearDef_666 U, ∀ x' ∈ matrixLinearDef_666 U, ad D.L ℝ x *ᵥ x' ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem U) := matrix_linear_mem_of_submodule_lem_100 fun _ a _ b => submodule_iff_lem_144 (submodule_le_lem_64 a b)
theorem matrix_linear_exists_lem_538 (h : D.ConvexMeasureNs1540 U y) : D.ArtinGaloisNs1668 (D.deriv_sum_eq_of_coeff_lem U) y :=
  ⟨h.1, fun _ a _ b => submodule_le_lem_64 (det_norm_le_of_matrix_card_lem h.2.1 a) (det_norm_le_of_matrix_card_lem h.2.1 b), fun _ a => matrix_linear_eq_lem_11252 y h.2.2 _ (submodule_iff_lem_144 (det_norm_le_of_matrix_card_lem h.2.1 a))⟩
theorem matrix_linear_exists_lem_22 (h : D.ConvexMeasureNs1540 U y) {x} (a : x ∈ U) : ∃ v ∈ D.deriv_sum_eq_of_coeff_lem U, ∀ u ∈ U, ad D.L ℚ u *ᵥ x = ad D.L ℚ u *ᵥ v := by
  obtain ⟨v, v1, v2⟩ := complex_analytic_exists_of_submodule_lem (D.deriv_sum_eq_of_coeff_lem U) (fun w => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 (matrix_linear_exists_lem_538 h)) x
  refine ⟨v, v1, fun u b => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (WittSubspaceNs26.matrix_linear_eq_zero_lem_812 (abelian_heights_eq_lem_404 h)
    (h.2.1 u b _ (sub_mem a (det_norm_le_of_matrix_card_lem h.2.1 v1))) fun c q => ?_))⟩
  rw [matrix_eq_lem_1636, v2 _ (submodule_le_lem_64 b q), neg_zero]
theorem mvpoly_poly_det_exists_lem_2 (h : D.ConvexMeasureNs1540 U y) : D.deriv_sum_eq_of_coeff_lem (D.deriv_sum_eq_of_coeff_lem U) = D.deriv_sum_eq_of_coeff_lem U := (det_norm_le_of_matrix_card_lem (matrix_linear_exists_lem_538 h).2.1).antisymm (Submodule.span_le.2 (by
  rintro _ ⟨x, a, x', b, rfl⟩
  obtain ⟨v, v1, v2⟩ := matrix_linear_exists_lem_22 h a
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := matrix_linear_exists_lem_22 h b
  rw [complexAnalyticDef_38 x a, matrix_eq_lem_1910, v2 w (det_norm_le_of_matrix_card_lem h.2.1 abelianHeightsDef_260)]
  exact neg_mem (submodule_le_lem_64 abelianHeightsDef_260 v1)))
theorem IsAbsExistsPred156 (h : D.ConvexMeasureNs1540 U y) (hq : ∀ x, α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α) (hr : ∀ x, submoduleMatrixMatrixDef_2 α * ad H.L ℝ x = ad D.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ x) * submoduleMatrixMatrixDef_2 α)
    (e : D.deriv_sum_eq_of_coeff_lem U = Submodule.map α.mulVecLin ⊤) (z : ad D.L ℝ (y - submoduleMatrixMatrixDef_2 α *ᵥ H.y₀) * submoduleMatrixMatrixDef_2 α = 0) :
    MatrixLinearNs898 H D α (y - submoduleMatrixMatrixDef_2 α *ᵥ H.y₀) ∧ IsAbsExistsPred6 D.L D.y₀ U = (submoduleMatrixMatrixDef_2 α *ᵥ · + (y - submoduleMatrixMatrixDef_2 α *ᵥ H.y₀)) '' H.X := by
  have x0 : H.y₀ ∈ H.X := mem_connectedComponentIn H.mem
  have finrank_exists_lem_34 : ∀ x, x ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem U) ↔ ∃ z, submoduleMatrixMatrixDef_2 α *ᵥ z = x := fun x => by
    rw [e, submodule_mem_lem_98]; exact exists_congr fun z => and_iff_right matrix_linear_mem_lem_2534
  have le : ∀ x, submoduleMatrixMatrixDef_2 α *ᵥ x ∈ matrixLinearDef_666 U := fun x => matrix_linear_iff_lem_238.2 (det_norm_le_of_matrix_card_lem h.2.1) ((finrank_exists_lem_34 _).2 ⟨x, rfl⟩)
  have k : ∀ Y, submoduleMatrixMatrixDef_2 α *ᵥ NormedSpace.exp (ad H.L ℝ Y) *ᵥ H.y₀ + (y - submoduleMatrixMatrixDef_2 α *ᵥ H.y₀) = NormedSpace.exp (ad D.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ Y)) *ᵥ y := fun Y => by
    have := linear_recurrence_eq_lem_504 (V := ⊤) (A := ad H.L ℝ Y) (y := H.y₀) (α := submoduleMatrixMatrixDef_2 α) (A' := ad D.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ Y)) (y' := y) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by
        rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, sub_eq_zero, ← hr] at z
        rw [matrix_eq_lem_1910, matrix_eq_lem_1910 (submoduleMatrixMatrixDef_2 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec, z])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    rw [← this]; abel
  have mem : ∀ x ∈ H.X, submoduleMatrixMatrixDef_2 α *ᵥ x + (y - submoduleMatrixMatrixDef_2 α *ᵥ H.y₀) ∈ D.X := fun x p => by
    obtain ⟨Y, -, -, rfl⟩ := matrix_linear_exists_of_submodule_lem_46 (V := ⊤) x0 (fun _ _ _ _ => trivial) (fun _ _ => trivial) p trivial
    exact k Y ▸ cont_mem_lem_18 _ h.1
  refine ⟨⟨hq, ⟨z, Top.U.submodule_eq_zero_lem_50.2 fun φ ψ => ?_⟩, mem⟩, Set.Subset.antisymm (fun x p => ?_)
    (Set.image_subset_iff.2 fun x p => ⟨mem x p, add_mem (le x) (sub_mem h.2.2 (le _))⟩)⟩
  · have m := matrix_linear_iff_lem_1258.1 (sub_mem h.2.2 (le H.y₀))
    obtain ⟨v, v1, v2⟩ := matrix_linear_exists_lem_22 h (m ψ)
    obtain ⟨w, o⟩ := (finrank_exists_lem_34 _).1 (submodule_iff_lem_144 v1)
    rw [v2 _ (m φ), ← submodule_mem_lem_92, ← o, mulVec_mulVec, z, zero_mulVec]
    exact funext fun _ => map_zero φ
  · obtain ⟨Y, a, b, rfl⟩ := matrix_linear_exists_of_submodule_lem_46 h.1 (matrix_linear_iff_lem_510 h.2.1) (matrix_linear_iff_lem_510 h.2.1 y h.2.2) p.1 (sub_mem p.2 h.2.2)
    obtain ⟨Y, rfl⟩ := (finrank_exists_lem_34 Y).1 (neg_mem_iff.1 (matrix_linear_iff_lem_1210.1 b ▸ matrix_linear_eq_lem_11252 y h.2.2 _ (matrix_linear_iff_lem_510 h.2.1 y h.2.2 Y a)))
    exact ⟨_, cont_mem_lem_18 Y x0, k Y⟩
theorem mvpoly_poly_le_of_submodule_lem (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (sp : IsMvpolyPolyExistsPred266) : IsArtinGaloisEqPred2206 := fun F g matrixLinearDef_1370 sub D R U sd u s ⟨y, core_arithmetic_le_lem_1694⟩ => by
  have sl := (artin_galois_iff_lem_370.1 sd).1
  obtain ⟨-, -, u1, -, -, m, φ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := (matrixLinearDef_1370 D R U U sl).2.2.2 u
  have finrank_exists_lem_34 : ∀ x, x ∈ matrixLinearDef_666 U ↔ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x := fun x => by
    rw [matrix_linear_eq_lem_5110 core_arithmetic_ne_zero_lem_70, submodule_mem_lem_98, submodule_matrix_iff_lem_26]; exact exists_congr fun z => and_iff_right matrix_linear_mem_lem_2534
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_1832 g sd.1
  have : complexAnalyticDef_62 (coreArithmeticDef_1832 g sd.1) D 0 := ⟨sd⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g sd.1) m 0 := ⟨p1.ge.trans (φ.rank_le_height.trans sd.2.1.1)⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_1832 g sd.1) (φ.map (Int.cast : ℤ → ℝ)) 1 := ⟨fun j => coeff_ne_zero_lem_18 (Int.castRingHom ℝ) (p2 j.1 j.2.1)⟩
  obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, h_val_hyp_172⟩ := (PolynomialRingsNs736.ncard_abs_exists_lem_8 (S := fun x => x ∈ D.X ∧ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x) (artin_galois_le_lem_900 g sd.1 60)
    (absDef (coreArithmeticDef_1832 g sd.1) _ 60) (matrix_linear_prop_lem_1002 (coreArithmeticDef_1832 g sd.1) 60) ⟨core_arithmetic_le_lem_1694.1, (finrank_exists_lem_34 y).1 core_arithmetic_le_lem_1694.2⟩).1
  have h : D.ConvexMeasureNs1540 U y := ⟨core_arithmetic_le_lem_1694, s, (finrank_exists_lem_34 y).2 y2⟩
  replace h_val_hyp_172 : LinearRecurrenceNs128 (F^[61] R) y := (matrix_linear_iff_lem_164.1 h_val_hyp_172).mono ((artin_galois_le_lem_1810 g _).trans (Function.iterate_succ_apply' F 60 R).ge)
  obtain ⟨H, φ, inj, hom, la, z⟩ := artin_galois_eq_lem_9060 core_arithmetic_le_lem_6338 sp (matrix_linear_exists_lem_538 h) (mvpoly_poly_det_exists_lem_2 h)
  have e : D.deriv_sum_eq_of_coeff_lem U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (matrix_linear_eq_lem_5110 la).trans (Submodule.map_top _)
  have hq := matrix_linear_eq_lem_1280 hom ℚ
  rw [← submodule_matrix_iff_lem_26] at z
  obtain ⟨H', β, β', ψ, mvpoly_poly_eq_lem_1986, -, -, -, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982⟩ := sub D H _ (φ.map Int.cast) y (sl.mono (up g R 0 61)) (ArtinGaloisNs1354.artinGaloisDef_56 (matrix_linear_eq_zero_of_inj_lem_4 inj)) hq
    (e ▸ u1.mono (up g R 1 61)) h_val_hyp_172 z
  rw [← e] at h_eq_hyp_6982
  have hom' : ∀ x, ψ.map (Int.cast : ℤ → ℚ) * ad H'.L ℚ x = ad D.L ℚ (ψ.map (Int.cast : ℤ → ℚ) *ᵥ x) * ψ.map (Int.cast : ℤ → ℚ) := fun x => by
    rw [val_fld_2352, Matrix.mul_assoc, mvpoly_poly_eq_lem_1986.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]
  have l : ∀ k, k ≤ 38 → F^[k] (F^[61] R) ≤ IsCombinatoricsGraphLePred60 F R := fun k l => (Function.iterate_add_apply F k 61 R).ge.trans (up g R _ 99)
  obtain ⟨s1, s2⟩ := artin_galois_iff_lem_370.1 core_arithmetic_le_lem_4402
  refine ⟨H', ψ.map Int.cast, _, artin_galois_eq_lem_10188 (l 1 (by omega)) core_arithmetic_le_lem_4402, (val_fld_2500.map (Int.castRingHom ℚ)).mono (l 1 (by omega)), matrix_linear_iff_lem_164.2 fun k =>
    PolynomialRingsNs274.polynomial_rings_le_lem_1476 (artin_galois_eq_lem_6822 g (abs_lt_lem_418 g s1.1) (h_val_hyp_172.mono (up g _ 0 2) k) (matrix_card_le_lem_38 g s1.1 ((Fintype.card_fin _).trans_le s1.2.1)
      ((val_fld_2500.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) s2 k)) (l 3 (by omega)), IsAbsExistsPred156 h hom' (fun x => ?_) (matrix_linear_eq_lem_5110 h_eq_hyp_6982) ?_⟩
  · induction (matrix_linear_mem_lem_2534 : x ∈ matrixLinearDef_666 ⊤) using Submodule.span_induction with
    | mem _ h => obtain ⟨x, -, rfl⟩ := h; rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, hom']
    | zero => simp [sum_eq_zero_lem_176]
    | add x y _ _ a b => rw [matrix_linear_eq_lem_7480, mulVec_add, matrix_linear_eq_lem_7480, Matrix.mul_add, Matrix.add_mul, a, b]
    | smul c x _ a => rw [matrix_linear_eq_zero_lem_1314, mulVec_smul, matrix_linear_eq_zero_lem_1314, Matrix.mul_smul, Matrix.smul_mul, a]
  · rw [val_fld_2352, matrix_eq_lem_2850, ← mulVec_mulVec, ← Matrix.mul_assoc, show submoduleMatrixMatrixDef_2 β *ᵥ _ = _ from polynomial_rings_exists_lem_690]
    exact (congrArg (· * submoduleMatrixMatrixDef_2 β) z).trans (Matrix.zero_mul _)

theorem matrix_linear_eq_lem_11758 {t : matrixLinearDef_768 D.n} (a : IsMatrixLinearEqPred634 D.L D.y₀ t) (h : MatrixLinearNs898 H D α z) :
    MatrixLinearNs898 H D (artinGaloisDef_1108 ℚ t * α) (arithmeticAction t z) ∧ ∀ x, submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ t * α) *ᵥ x + arithmeticAction t z = arithmeticAction t (submoduleMatrixMatrixDef_2 α *ᵥ x + z) := by
  have e : submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ t) = artinGaloisDef_1108 ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ t * α) *ᵥ x + arithmeticAction t z = arithmeticAction t (submoduleMatrixMatrixDef_2 α *ᵥ x + z) := fun x => by
    rw [matrix_eq_lem_2850, e, ← mulVec_mulVec]; exact (mulVec_add _ _ _).symm
  refine ⟨⟨fun x => by rw [Matrix.mul_assoc, h.lie, ← Matrix.mul_assoc, matrix_linear_eq_lem_11240 a, mulVec_mulVec, Matrix.mul_assoc], ⟨?_, Top.U.submodule_eq_zero_lem_50.2 fun φ ψ => ?_⟩,
    fun x u => k x ▸ a.2.le ⟨_, h.mem x u, rfl⟩⟩, k⟩
  · rw [matrix_eq_lem_2850, e, ← Matrix.mul_assoc, show ad D.L ℝ (arithmeticAction t z) * artinGaloisDef_1108 ℝ t = _ from (matrix_linear_eq_lem_11240 a z).symm, Matrix.mul_assoc, h.cen.1, Matrix.mul_zero]
  · rw [show arithmeticAction t z = submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ t) *ᵥ z from e ▸ rfl, matrix_iff_lem_134, matrix_iff_lem_134, mulVec_mulVec, ← matrix_linear_eq_lem_11240 a, ← mulVec_mulVec, Top.U.submodule_eq_zero_lem_50.1 h.cen.2,
      mulVec_zero]
variable (lv : PureShimura.F.CanonicalHeights) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734)
include lv
theorem artin_galois_eq_lem_3910 {M Γ} (M0 : 0 < M) (u : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ) (v : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) : SchemesCurvesGaloisNs D.L D.y₀ Γ := let ⟨_, T, _, h⟩ := PureShimuraBounds.F.index (D := D) lv M0
  ⟨fun _ g => AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv (v g), T, T.finite_toSet, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩
include polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem
theorem val_mem_lem (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) : IsMatrixLinearEqPred1446 := fun D M Γ M0 u v S V W o l => by
  obtain ⟨n, -⟩ := deriv_norm_integral_le_lem D Γ (artin_galois_eq_lem_3910 lv M0 u v)
  obtain ⟨-, -, -, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, Set.subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  have e : Subvariety D.L D.y₀ Γ = MatrixLinearNs2372.F.Subvariety D.X (AbelianHeightsNs16.matrixMatrixDef_114 D Γ) := by
    unfold Subvariety; rw [show Closed2 D.L D.y₀ Γ = _ from funext fun W => propext (polynomial_rings_iff_lem_218 D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = MatrixLinearNs2372.F.dim D.X (AbelianHeightsNs16.matrixMatrixDef_114 D Γ) := by unfold dim chains_2; rw [e]; rfl
  have p := (convexMeasureDef_106 W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, WittSubspaceNs904 D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨S, l.1.1, b.trans Set.inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, WittSubspaceNs904 D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := polynomial_rings_not_lem_24 _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold defect at *
  omega
theorem mvpoly_poly_exists_lem_76 (matrixDef_896 : MvpolyPolyCoeffStruct26) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) : IsArtinGaloisEqPred1528 := fun F g re mvpoly_poly_le_of_submodule_lem D C M R sd core_arithmetic_le_lem_4224 l Γ u v S ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, e⟩ => by
  obtain ⟨Y, nm, rfl, -⟩ := core_arithmetic_le_lem_4224.matrix_linear_ne_zero_lem_22 core_arithmetic_le_lem_4224
  have g' := g.toPolynomialRingsNs712
  have mvpoly_poly_ideal_mem_lem_34 : WittSubspaceNs628 R (Submodule.span ℚ (submoduleDef_248 '' B)) := Submodule.span_mono (Set.forall_mem_image.2 fun a h => ⟨Submodule.subset_span ⟨a, h, rfl⟩,
    fun i => PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (by exact_mod_cast mvpoly_poly_eq_lem_1986 a h i) (MatrixLinearNs1292.polynomial_rings_eq_lem_4406 sd.1)⟩)
  change D.Sub (Submodule.span ℚ (submoduleDef_248 '' B)) at polynomial_rings_eq_lem_4406
  change S = abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 D.L D.y₀ (Submodule.span ℚ (submoduleDef_248 '' B))) at e
  generalize Submodule.span ℚ (submoduleDef_248 '' B) = U at *
  subst e
  have b := artin_galois_le_lem_900 g' sd.1
  rcases (IsAbsExistsPred6 D.L D.y₀ U).eq_empty_or_nonempty with o | o
  · refine ⟨{1}, fun P p => p ▸ ⟨totalDegree_one.le.trans (Nat.zero_le _), fun m => ?_⟩, by simp [o, abelian_heights_le_lem_94]⟩
    classical
    rw [coeff_one]
    split_ifs
    exacts [mvpoly_poly_iff_lem_86 (b 99), PolynomialRingsNs274.polynomial_rings_le_lem_102 (MatrixLinearNs1292.polynomial_rings_eq_lem_4406 (b 99))]
  have c := (matrixDef_896 D M _ _ _ l.1 l.2.1 ((Y.C D).base M l.1 l.2.1).1 _).2 (And.imp_right (fun e => AbelianHeightsNs16.artin_galois_eq_lem_3646.2 fun γ h => AbelianHeightsNs16.artin_galois_eq_lem_3646.1 e γ (u h))
    (((mvpolyPolyIdealDef_138 D Γ v).2.1 _).1 ((polynomial_rings_iff_lem_218 D Γ v _).1 ((deriv_norm_integral_le_lem D Γ (artin_galois_eq_lem_3910 lv l.1 u v)).2.2.1 _ ⟨U, polynomial_rings_eq_lem_4406, o, rfl⟩).1)))
  obtain ⟨H, α, z, h1, h2, h3, h4, h5⟩ := mvpoly_poly_le_of_submodule_lem D R U sd mvpoly_poly_ideal_mem_lem_34 polynomial_rings_eq_lem_4406 o
  have n := (Fintype.card_fin _).trans_le (sd.2.1.1.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g' R))
  have sqrtNormIntegralDef : ConvexMeasureSitesNs M (F^[2] R) := ⟨l.1, l.2.1, l.2.2.trans (up g' R 0 2)⟩
  have polynomial_rings_eq_lem_5618 := artin_galois_eq_lem_10188 (up g' R 0 2) sd
  have abs_mem_lem_350 := artin_galois_eq_lem_10188 (up g' R 1 2) h1
  have r1 := (nm.nm D M _ polynomial_rings_eq_lem_5618 sqrtNormIntegralDef).r.trans (g.linear_recurrence_eq_lem_96 _)
  have d : IsArtinGaloisEqPred1512 (A 30 (F^[3] R)) (IsPolynomialRingsExistsPred280 (abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 D.L D.y₀ U)) ((Y.C D).θ M) ((Y.C D).θ M)) := by
    rintro _ _ _ q w ⟨_, ⟨γ, a, x, m, rfl⟩, s, s', s0, s1, rfl⟩
    obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (v a)
    obtain ⟨x, x1, rfl⟩ := h5.le m
    obtain ⟨p1, p2⟩ := matrix_linear_eq_lem_11758 (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv t2) h4
    have sg : CoreArithmeticNs3798 (F R) t.1 := fun i j => PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (t1 i j).1 (MatrixLinearNs1292.polynomial_rings_eq_lem_4406 (b 1))
    have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_2880 (b 3)
    have : CoreArithmeticNs1070 (coreArithmeticDef_2880 (b 3)) ((Y.C D).r M) 0 := ⟨r1⟩
    have : CoreArithmeticNs1070 (coreArithmeticDef_2880 (b 3)) ((Y.C H).r M) 0 := ⟨(nm.nm H M _ abs_mem_lem_350 sqrtNormIntegralDef).r.trans (g.linear_recurrence_eq_lem_96 _)⟩
    have : CoreArithmeticNs1070 (coreArithmeticDef_2880 (b 3)) (F (F^[2] R)) 0 := ⟨le_rfl⟩
    have dg := PureShimuraBounds.F.artin_galois_le_lem_1798 (nm.matrixLinearDef_1292 H D (artinGaloisDef_1108 ℚ t * α) (arithmeticAction t z) M M _ abs_mem_lem_350 polynomial_rings_eq_lem_5618 sqrtNormIntegralDef sqrtNormIntegralDef (coeff_exists_lem_14 g' (b 1) n (sg.map (Int.castRingHom ℚ)) h2)
      (matrix_linear_iff_lem_164.2 (matrix_card_le_lem_38 g' (b 1) n (sg.map (Int.castRingHom ℝ)) (matrix_linear_iff_lem_164.1 h3))) p1) (g.linear_recurrence_eq_lem_96 _)
    simp only [p2] at dg
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 (b 3)) dg).comp
    obtain ⟨k, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ := (((Y.C D).base M l.1 l.2.1).1.sep _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv t2 m.1) _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 lv (v a) m.1)).2
      ⟨_, PureShimuraBounds.F.norm_integral_eq_of_measurable_lem lv t t2 _ matrix_linear_le_lem_2088, by rw [← AbelianHeightsNs16.core_arithmetic_eq_lem_24950, inv_mul_cancel_right, mul_inv_cancel_left]⟩
    obtain ⟨_, ⟨x', core_arithmetic_le_lem_5742, _, j, -, ideal_zmod_eventually_lem, i⟩, c, c0, i'⟩ := (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 (b 3)) 30 : IsArtinGaloisEqPred1512 _ fun p : (_ → ℂ) × (_ → ℂ) => ∃ a, IsPolynomialRingsExistsPred280 H.X ((Y.C H).θ M)
      (fun x => (Y.C D).θ M (arithmeticAction t (submoduleMatrixMatrixDef_2 α *ᵥ x + z))) (a, p.1) ∧ ∃ c : ℂ, ¬ c = 0 ∧ p.2 = c • p.1) _ _ _ q w
      ⟨_, ⟨x, x1, 1, s * k, one_ne_zero, mul_ne_zero s0 linear_recurrence_eq_lem_476, Prod.ext rfl (by rw [mul_smul, ← linear_recurrence_eq_lem_486])⟩, s' / s, div_ne_zero s1 s0, by
        rw [smul_smul, div_mul_cancel₀ _ s0]⟩
    replace i := congrArg Prod.snd i
    exact ⟨_, ⟨t, by simpa using mul_mem a (inv_mem (u matrix_linear_le_lem_2088)), _, h5.ge ⟨x', core_arithmetic_le_lem_5742, rfl⟩, rfl⟩, j, c * j, ideal_zmod_eventually_lem, mul_ne_zero c0 ideal_zmod_eventually_lem,
      Prod.ext i (i'.trans (by rw [mul_smul]; exact congrArg _ i))⟩
  obtain ⟨T, t, e⟩ := c
  refine ⟨{G | PolynomialRingsNs8 (A 11 (A 30 (F^[3] R))) G ∧ ∀ y ∈ abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 D.L D.y₀ U), ∀ s : ℂ, s ≠ 0 → eval (s • (Y.C D).θ M y) G = 0},
    fun P p => MatrixLinearNs1644.mvpoly_poly_inj_le_lem p.1 ?_, Set.Subset.antisymm (fun y a => ⟨(e.le a).1, fun P p => MatrixLinearNs1644.polynomial_rings_eq_zero_of_mvpoly_poly_lem_64 (p.2 y a)⟩) fun y a => e.ge ⟨a.1, fun f o => ?_⟩⟩
  · rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860]
    exact (core_arithmetic_le_lem_2526 g' (n := 5) (by omega) _).trans ((Function.iterate_add_apply F 5 3 R).ge.trans (up g' R 8 99))
  · obtain ⟨j, P, p, -, rfl⟩ := t o
    exact PureShimuraBounds.F.artin_galois_eq_zero_of_mvpoly_poly_lem_72 (CoreArithmeticNs186.matrix_linear_eq_of_mvpoly_poly_lem_274 ℂ) CoreArithmeticNs186.polyIdealPrimeDef (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (b 3)) le_rfl (ArtinGaloisNs2270.IsIdealAbsExistsPred r1) d _ (fun G x w => one_smul ℂ ((Y.C D).θ M y) ▸ a.2 G ⟨x, w⟩ 1) j P p
      fun y w => (e.le w).2 _ o

end PureShimuraBounds.Q
