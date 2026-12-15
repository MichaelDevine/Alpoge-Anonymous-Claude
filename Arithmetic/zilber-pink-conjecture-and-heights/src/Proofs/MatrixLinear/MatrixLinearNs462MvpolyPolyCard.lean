import Proofs.MatrixLinear.MatrixLinearNs462IdealPrimeSurj

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs462
open PureShimura PureShimura.L Matrix Finset PureShimuraBounds.PolynomialRingsNs274
open PureShimura.Top.U hiding CoreArithmeticNs3798
open PureShimura.W (coreArithmeticDef_224)
variable {F G : Sc} {R n m k : ℕ}
theorem mvpoly_poly_card_le_lem_2 (x : IsPolynomialRingsEqPred490 n ℚ) : ∃ (d : ℚ) (z : IsPolynomialRingsEqPred490 n ℤ), d ≠ 0 ∧ submoduleDef_248 z = d • x := by
  obtain ⟨⟨d, p⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z e using h
  exact ⟨d, z, Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero p), funext fun i => (e i).trans (zsmul_eq_mul _ _)⟩
theorem IsAbsPropPred2 (φ : Matrix (Fin n) (Fin m) ℤ) (z : IsPolynomialRingsEqPred490 m ℤ) : submoduleDef_248 (φ *ᵥ z) = φ.map (Int.cast : ℤ → ℚ) *ᵥ submoduleDef_248 z :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec φ z i
theorem matrix_sum_eq_zero_lem_8 (L : MatrixMatrixSumStruct n) (x : IsPolynomialRingsEqPred490 n ℤ) : ad L ℚ (submoduleDef_248 x) = (ad L ℤ x).map (Int.cast : ℤ → ℚ) :=
  Matrix.ext fun _ _ => by
    simp only [ad, submoduleDef_248, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem inj {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] {φ : Matrix (Fin n) (Fin m) S} (h : φ.rank = m) :
    LinearMap.ker φ.mulVecLin = ⊥ := by
  have := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← rank, h, Module.finrank_fin_fun] at this
  exact Submodule.finrank_eq_zero.1 (by omega)
theorem artin_galois_eq_lem_6632 {φ : Matrix (Fin n) (Fin m) ℚ} (h : LinearMap.ker φ.mulVecLin = ⊥) : ∃ ψ : Matrix (Fin m) (Fin n) ℚ, ψ * φ = 1 :=
  (φ.mulVecLin.exists_leftInverse_of_injective h).elim fun ψ e => ⟨LinearMap.toMatrix' ψ, ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e _⟩
theorem computable_abs_exists_lem {φ : Matrix (Fin n) (Fin m) ℚ} {χ : Matrix (Fin n) (Fin k) ℚ} {ψ : Matrix (Fin m) (Fin n) ℚ} (e : ψ * φ = 1)
    (h : ∀ i, ∃ y, φ *ᵥ y = χ *ᵥ Pi.single i 1) :
    φ * (ψ * χ) = χ := ext_of_mulVec_single fun i => (h i).elim fun y q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← q, mulVec_mulVec y, e, one_mulVec]
theorem det_card_le_of_matrix_lem_40 (l : SumStruct4 F) (h : ArtinGaloisNs3068 F G) (matrixLinearDef_1370 : CoreArithmeticNs3092 F) : IsMatrixExistsPred66 G := by
  intro D H R φ y s h_step_hyp_30392 logHeightFinrankDef_2 mvpoly_poly_ideal_mem_lem_34 IsMatrixSumEqPred2 e
  have g := h.1
  have b := s.1
  obtain ⟨m, χ, h_step_hyp_41522, h_step_hyp_36268, hχ⟩ := ((matrixLinearDef_1370 D R _ ⊥ s).2.2.2 mvpoly_poly_ideal_mem_lem_34).2.2.2.2.2
  obtain ⟨ψ, a⟩ := artin_galois_eq_lem_6632 (inj h_step_hyp_30392)
  obtain ⟨ω, a'⟩ : ∃ ω : Matrix (Fin m) (Fin D.n) ℚ, ω * χ.map (Int.cast : ℤ → ℚ) = 1 := artin_galois_eq_lem_6632 (LinearMap.ker_eq_bot'.2 fun x q => by
    obtain ⟨d, z, d0, p⟩ := mvpoly_poly_card_le_lem_2 x
    obtain rfl := LinearMap.ker_eq_bot'.1 (inj h_step_hyp_41522) z (funext fun i => Int.cast_eq_zero.1 (congrFun
      ((IsAbsPropPred2 χ z).trans (show _ = (0 : IsPolynomialRingsEqPred490 _ ℚ) by rw [p, mulVec_smul]; exact smul_eq_zero_of_right d q)) i))
    exact (smul_eq_zero_iff_right d0).1 (p.symm.trans (funext fun _ => Int.cast_zero)))
  have c1 : ∀ i, submoduleDef_248 (Pi.single i 1 : IsPolynomialRingsEqPred490 m ℤ) = Pi.single i 1 := fun i => funext fun j => by simp [submoduleDef_248, Pi.single_apply]
  have f1 : φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = χ.map (Int.cast : ℤ → ℚ) := computable_abs_exists_lem a fun i => by rw [← c1, ← IsAbsPropPred2]; exact (hχ _).2 ⟨_, rfl⟩
  have f2 : χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = φ := computable_abs_exists_lem a' fun i => by
    obtain ⟨d, z, d0, p⟩ := mvpoly_poly_card_le_lem_2 (φ *ᵥ Pi.single i 1)
    obtain ⟨w, rfl⟩ := (hχ z).1 ⟨d • Pi.single i 1, (mulVec_smul _ _ _).trans p.symm⟩
    exact ⟨d⁻¹ • submoduleDef_248 w, by rw [mulVec_smul, ← IsAbsPropPred2, p, inv_smul_smul₀ d0]⟩
  have a1 : ψ * χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = 1 := by rw [Matrix.mul_assoc, f2, a]
  have a2 : ω * φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = 1 := by rw [Matrix.mul_assoc, f1, a']
  generalize ψ * χ.map (Int.cast : ℤ → ℚ) = β at f1 a1 a2
  have w : ∀ i, φ *ᵥ β *ᵥ Pi.single i 1 = submoduleDef_248 (χ *ᵥ Pi.single i 1) := fun i => by rw [mulVec_mulVec, f1, IsAbsPropPred2, c1]
  have submoduleDef_176 : ∀ i k j, ∃ z : ℤ, (z : ℚ) = ((ω * φ) *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := fun i k j => by
    have q : φ *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1 = submoduleDef_248 (ad D.L ℤ (χ *ᵥ Pi.single i 1) *ᵥ χ *ᵥ Pi.single j 1) := by
      rw [MatrixLinearNs2806.matrix_linear_le_of_matrix_lem_2 logHeightFinrankDef_2, w, w, IsAbsPropPred2 (ad _ _ _), matrix_sum_eq_zero_lem_8]
    obtain ⟨z, u⟩ := (hχ _).1 ⟨_, q⟩
    exact ⟨z k, by rw [← mulVec_mulVec, q, u, IsAbsPropPred2, mulVec_mulVec, a', one_mulVec]; rfl⟩
  obtain ⟨L, p, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, sumDef_200, -, -⟩ := polynomial_rings_prop_of_matrix_det_lem_6 H a1 a2 submoduleDef_176
  have submodule_iff_lem_122 : m ≤ R := (artinGaloisDef_56 a').2.trans s.2.1
  have lq : MatrixLinearNs2806 L D.L (φ * β) := MatrixLinearNs2806.mul (L' := H.L) core_arithmetic_le_lem_4728.2.2.1 logHeightFinrankDef_2
  have lc : MatrixLinearNs2806 L D.L (mvpolyPolyMvpolyDef_106 ℂ (φ * β)) := lq.matrix_det_eq_lem_2 ℂ
  have sc : CoreArithmeticNs3798 (F R) (mvpolyPolyMvpolyDef_106 ℂ (φ * β)) := by rw [f1]; exact (h_step_hyp_36268.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ)
  have nR : Fintype.card (Fin D.n) ≤ F^[2] R := coeff_eq_lem_6 (s.2.1.trans (up g R 0 2))
  have u : ∀ w w', LinearRecurrenceNs128 (F R) w' → mvpolyPolyMvpolyDef_106 ℂ (φ * β) * ad L ℂ w = ad D.L ℂ w' * mvpolyPolyMvpolyDef_106 ℂ (φ * β) → CoreArithmeticNs3798 (F^[4] R) (ad L ℂ w) := fun w w' o q i j =>
    cont_eq_zero_lem (F := F) l (artin_galois_le_lem_900 g b 3) (submodule_iff_lem_122.trans (up g R 0 3)) (x := (ad L ℂ w · j)) (Function.LeftInverse.injective (g := (mvpolyPolyMvpolyDef_106 ℂ ω).mulVec) fun z => by
      rw [mulVec_mulVec, ← matrix_eq_lem_2100, f1, a', matrix_eq_lem_1778, one_mulVec]) (sc.mono (up g R 1 3)) (fun t => (congrArg (PolynomialRingsNs410 _) (congrFun (congrFun q t) j)).mpr
        (coeff_exists_lem_14 (F := F) g (artin_galois_le_lem_900 g b 2) nR (matrix_eq_lem_2300 (F := F) g (s.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) o) (sc.mono (up g R 1 2)) t j)) i
  have sl : PolynomialRingsNs1906 (F^[4] R) L := ⟨artin_galois_le_lem_900 g b _, submodule_iff_lem_122.trans (up g R 0 4), fun i k j => abs_le_lem_750 (polynomial_rings_eq_of_coeff_lem_18 (Int.castRingHom ℂ) Int.cast_injective (by
    simpa [ad, Pi.single_apply] using u (Pi.single i 1) _ (by rw [mulVec_single_one]; exact fun t => sc t i) (lc _) k j))⟩
  have r : mvpolyPolyMvpolyDef_106 ℝ (φ * β) * ad L ℝ (submoduleMatrixMatrixDef_2 (ω * φ) *ᵥ H.y₀) = ad D.L ℝ y * mvpolyPolyMvpolyDef_106 ℝ (φ * β) := by
    rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, sub_eq_zero] at e
    rw [lq.matrix_det_eq_lem_2 ℝ, matrix_eq_lem_2100, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * mvpolyPolyMvpolyDef_106 ℝ β) ((congrArg (fun v => ad D.L ℝ (mvpolyPolyMvpolyDef_106 ℝ φ *ᵥ v) * mvpolyPolyMvpolyDef_106 ℝ φ) sumDef_200).trans e.symm)
  have r' : mvpolyPolyMvpolyDef_106 ℂ (φ * β) * ad L ℂ (mvpoly_poly_eq_lem_10 (submoduleMatrixMatrixDef_2 (ω * φ) *ᵥ H.y₀)) = ad D.L ℂ (mvpoly_poly_eq_lem_10 y) * mvpolyPolyMvpolyDef_106 ℂ (φ * β) := by
    rw [matrix_eq_lem_400, matrix_eq_lem_400, show mvpolyPolyMvpolyDef_106 ℂ (φ * β) = (mvpolyPolyMvpolyDef_106 ℝ (φ * β)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [mvpolyPolyMvpolyDef_106]]
    exact Matrix.map_mul.symm.trans ((congrArg (fun M => M.map Complex.ofRealHom) r).trans Matrix.map_mul)
  have h_step_hyp_5202 : LinearRecurrenceNs128 (G R) (mvpoly_poly_eq_lem_10 (submoduleMatrixMatrixDef_2 (ω * φ) *ᵥ H.y₀)) := (matrix_linear_eq_lem_342 l sl p (u _ _ (LinearRecurrenceNs128.mono (witt_subspace_le_of_fin_place_ideal_lem_2 g R) fun t => coeff_ne_zero_lem_18 Complex.ofRealHom (IsMatrixSumEqPred2 t)) r')).mono
    (h.mvpoly_poly_tot_deg_ne_zero_lem R 5)
  have sd : ArtinGaloisNs818 ⟨m, L, _, p⟩ (G R) := artin_galois_iff_lem_370.2 ⟨sl.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 4), fun i => polynomial_rings_eq_of_coeff_lem_18 Complex.ofRealHom Complex.ofReal_injective (h_step_hyp_5202 i)⟩
  exact ⟨⟨m, L, _, p⟩, β, ω * φ, χ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, a1, a2, sumDef_200, sd, h_step_hyp_36268.mono (h.mvpoly_poly_tot_deg_ne_zero_lem R 1), f1.symm, hχ⟩
theorem matrix_linear_eq_lem_8274 (h : ArtinGaloisNs3068 F G) : IsMatrixLinearExistsPred164 G := by
  intro R m H b hm s
  have g := h.1
  obtain ⟨D, ι, π, d⟩ := matrix_linear_exists_lem_946 H
  let e := (finSigmaFinEquiv (n := fun j => (H j).n)).symm
  obtain ⟨β, β', e1, e2⟩ : ∃ (β : Matrix _ _ ℚ) (β' : Matrix _ _ ℚ), (∀ x a, β x a = ι (e a).1 x (e a).2) ∧ ∀ a x, β' a x = π (e a).1 (e a).2 x :=
    ⟨of _, of _, fun _ _ => rfl, fun _ _ => rfl⟩
  have o : ∀ i j k l, (π i * ι j) k l = if (⟨i, k⟩ : Σ j, Fin (H j).n) = ⟨j, l⟩ then 1 else 0 := fun i j k l => by
    obtain rfl | q := eq_or_ne j i
    · simp [(d.matrix_linear_le_lem_2338 j).one, one_apply]
    · rw [d.matrix_linear_eq_lem_5210 i j q, if_neg fun u => q (congrArg Sigma.fst u).symm]; rfl
  have a : β * β' = 1 := d.sum ▸ Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, Matrix.sum_apply]
    exact (e.sum_comp fun p => ι p.1 x p.2 * π p.1 p.2 y).trans (Fintype.sum_sigma _)
  have a' : β' * β = 1 := Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, one_apply, ← e.injective.eq_iff]; exact o _ _ _ _
  have z : ∀ P : ℚ → Prop, P 0 → P 1 → ∀ j x k, P ((β' * ι j) x k) ∧ P ((π j * β) k x) := fun P p q j x k => by
    simp only [mul_apply, e1, e2]
    constructor <;> rw [← mul_apply, o] <;> split_ifs <;> assumption
  have c : ∀ i k j, (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k =
      (β' * ι (e i).1 * ((H (e i).1).L.c (e i).2).map (Int.cast : ℤ → ℚ) * (π (e i).1 * β) : Matrix _ _ ℚ) k j := fun i k j => by
    rw [show β *ᵥ Pi.single i 1 = ι (e i).1 *ᵥ Pi.single (e i).2 1 from funext fun x => by simp [e1], (d.matrix_linear_le_lem_2338 _).inc,
      show ad (H (e i).1).L ℚ (Pi.single (e i).2 1) = ((H (e i).1).L.c (e i).2).map Int.cast by simp [ad, Pi.single_apply],
      mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
    simp only [Matrix.mul_assoc]; rfl
  have core_arithmetic_eq_of_matrix_lem_184 := z (· ∈ (Int.castRingHom ℚ).range) (zero_mem _) (one_mem _)
  have IsSchemesCurvesNeZeroPred10 := z (PolynomialRingsNs410 R) (polynomial_rings_le_lem_102 (polynomial_rings_eq_lem_4406 b)) (mvpoly_poly_iff_lem_86 b)
  obtain ⟨L, p, -, -, y, t, hc⟩ := polynomial_rings_prop_of_matrix_det_lem_6 D a a' fun i k j => by
    rw [c, mul_apply]
    refine (Int.castRingHom ℚ).mem_range.1 (sum_mem fun u _ => mul_mem ?_ (core_arithmetic_eq_of_matrix_lem_184 _ _ _).2)
    rw [mul_apply]
    exact sum_mem fun v _ => mul_mem (core_arithmetic_eq_of_matrix_lem_184 _ _ _).1 ((Int.castRingHom ℚ).mem_range_self _)
  refine ⟨⟨_, L, _, p⟩, fun j => β' * ι j, fun j => π j * β, ⟨fun j => ⟨?_, fun x => ?_, t.matrix_linear_iff_of_submodule_lem_24.mul (d.matrix_linear_le_lem_2338 j).matrix_linear_iff_of_submodule_lem_24⟩, ?_, fun i j q => ?_,
    fun j => ?_⟩, artin_galois_eq_lem_10188 (h.mvpoly_poly_tot_deg_ne_zero_lem R 2) (artin_galois_iff_lem_370.2 ⟨⟨artin_galois_le_lem_900 g b _, ?_, fun i k j => matrixMatrixDef_106 ((hc i k j).trans (c i k j)) ?_⟩, fun i => ?_⟩),
    fun j => ⟨fun x k => polynomial_rings_le_lem_1476 (IsSchemesCurvesNeZeroPred10 j x k).1 (h.mvpoly_poly_tot_deg_ne_zero_lem R 0), fun k x => polynomial_rings_le_lem_1476 (IsSchemesCurvesNeZeroPred10 j x k).2 (h.mvpoly_poly_tot_deg_ne_zero_lem R 0)⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, (d.matrix_linear_le_lem_2338 j).one]
  · simp only [← mulVec_mulVec, t.inc, (d.matrix_linear_le_lem_2338 j).inc, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, d.sum, Matrix.one_mul, Matrix.mul_one, a']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, d.matrix_linear_eq_lem_5210 i j q]
  · exact (congrArg (· *ᵥ _) (matrix_eq_lem_2100 (R := ℝ) _ _)).trans ((mulVec_mulVec _ _ _).symm.trans ((congrArg _ y).trans (d.sumDef_200 j)))
  · exact (Finset.sum_le_card_nsmul _ _ R fun j _ => (s j).2.1.1).trans ((tensor_liouville_le_lem_8 (coeff_eq_lem_6 hm) le_rfl).trans ((artin_galois_le_lem_2222 g b (k := 1)).trans (up g R 1 2)))
  · exact coeff_exists_lem_14 (F := F) g (abs_lt_lem_418 g b) (coeff_eq_lem_6 ((s _).2.1.1.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R))) (coeff_exists_lem_14 g b (coeff_eq_lem_6 (s _).2.1.1) (fun x k => (IsSchemesCurvesNeZeroPred10 _ x k).1)
      fun u v => polynomial_rings_le_of_abs_lem_8 ((s _).2.1.2 _ u v) (polynomial_rings_eq_lem_4406 b)) (fun k x => polynomial_rings_le_lem_1476 (IsSchemesCurvesNeZeroPred10 _ x k).2 (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) k j
  · have : (submoduleMatrixMatrixDef_2 β' *ᵥ D.y₀) i = (H (e i).1).y₀ (e i).2 := by
      rw [← d.sumDef_200 (e i).1]; simp only [mulVec, dotProduct, submoduleMatrixMatrixDef_2, map_apply, e2]
    exact (congrArg (PolynomialRingsNs410 _) this).mpr (polynomial_rings_le_lem_1476 ((artin_galois_iff_lem_370.1 (s _)).2 _) (up g R 0 2))
end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs462
