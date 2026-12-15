import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.PolynomialRings.ProjectiveVarietiesCoeffEqZero
import Proofs.CoreArithmetic.CoreArithmeticNs2340MatrixLinearMem
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.PolynomialRingsNs2256 Matrix

namespace ProjectiveVarieties

namespace CoreArithmeticNs2340

theorem push {E L : Type} [Field E] [Field L] (f : E →+* L) {p m : ℕ} (O : ValuationSubring L) {τ₀ : Fin p → E} {τ : Fin p → L}
    (hτ : ∀ a, f (τ₀ a) = τ a) {π : (Fin m → Fin p) → E} {M' M : Matrix (Fin p) (Fin p) E} (h : M' * M = 1)
    (q : ∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ₀ i * convexMeasureDef_624 π (fun t => M' (I t)) ∈ O.comap f) :
    M'.map f * (Mᵀ.map f)ᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 (f ∘ π) (fun t => M'.map f (I t)) ∈ O := by
  refine ⟨(Matrix.map_mul (L := M') (M := M) (f := f)).symm.trans (by rw [h, Matrix.map_one _ f.map_zero f.map_one]), fun i I => ?_⟩
  have := ValuationSubring.mem_comap.1 (q i I)
  rw [map_mul, artin_galois_eq_lem_3136, funext hτ, convexMeasureDef_624, map_sum] at this
  simp only [map_mul, map_prod] at this
  exact this

theorem ideal_exists_of_prime_lem (o : CoreArithmeticNs14) (co : IsMatrixExistsPred146) {r n n' d a₀ b₀ p : ℕ} (E L J : Type) [Field E] [Field L] [Algebra AlgebraicNumbers E] [Algebra AlgebraicNumbers L]
    [Algebra E L] [IsScalarTower AlgebraicNumbers E L] [Finite J] (τ : Fin p → L) (F : PolynomialRingsNs1434 r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : PolynomialRingsNs1434 r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField AlgebraicNumbers E).FG) (ha : 0 < a₀) (hb : 0 < b₀) (hp : 0 < p) (polynomial_rings_eq_lem_3548 : AlgebraicIndependent AlgebraicNumbers τ)
    (matrix_linear_le_lem_2338 : ComplexAnalyticNs74 n' d a₀ b₀ F) (convex_measure_eq_lem_4656 : ∀ (D : Derivation AlgebraicNumbers L L) Y, mvpolyPolySuppDef_76 D F = derivSumMatrixDef Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation AlgebraicNumbers L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over AlgebraicNumbers O →
      (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
        (∀ (D : Derivation AlgebraicNumbers L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
          ∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 π (fun t => M' (I t)) ∈ O) ∧
      ∀ j, ArtinGaloisNs3078 (n - (n' + 1)) d O (matrixSumMatrixDef_20 (h j).val F) → ∃ (α : Fin p → ConvexMeasureNs106 r n →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
        M' * Mᵀ = 1 ∧ (∀ (D : Derivation AlgebraicNumbers L L) b, ∑ a, M b a * D (τ a) = D ((matrixSumMatrixDef_20 (h j).val F).coeff (α b))) ∧
          ∀ i (I : Fin m → Fin p), mvpoly_poly_eq_lem τ i * convexMeasureDef_624 π (fun t => M' (I t)) ∈ O := by
  have artin_galois_eq_lem_276 := o.val_fld_4424
  have artin_galois_le_lem_2234 := o.matrixSumMatrixDef_20
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers E).injective
  obtain ⟨e⟩ := o.val_fld_3862 r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (artin_galois_eq_lem_276 AlgebraicNumbers L).2.2 E
  have kill : ∀ D : Derivation AlgebraicNumbers E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have h_step_hyp_46288 : AlgebraicIndependent AlgebraicNumbers τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom AlgebraicNumbers E L) (by
    have : (IsScalarTower.toAlgHom AlgebraicNumbers E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis AlgebraicNumbers τ₀ := polynomial_rings_prop_lem_560 h_step_hyp_46288 fun y => ((artin_galois_eq_lem_276 AlgebraicNumbers E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (artin_galois_eq_lem_276 AlgebraicNumbers E).2.1 p τ₀ h_step_hyp_46288
  have h_step_hyp_56458 : ComplexAnalyticNs74 n' d a₀ b₀ F₀ := ((o.val_fld_1050 r n n' d a₀ b₀ E F₀).2 L (algebraMap E L)).1 (by rwa [hF])
  have mp := fun P : PolynomialRingsNs1434 r n E => (artin_galois_le_lem_2234 r n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : PolynomialRingsNs1434 r n E), IsSuppSubsetPred d P →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (mvpolyPolyMatrixDef_16 (map (algebraMap E L) P) (e.φ l)) = 1) → ArtinGaloisNs3078 (n - (n' + 1)) d (O.comap (algebraMap E L)) P := by
    intro O P hP h1 ⟨l, hl⟩
    refine (e.good E _ P hP).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact val_eq_lem_164 O _ _ hl
  have h_step_hyp_46750 : ∀ (D : Derivation AlgebraicNumbers E E) Y, mvpolyPolySuppDef_76 D F₀ = derivSumMatrixDef Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : mvpolyPolySuppDef_76 D' F = map (algebraMap E L) (mvpolyPolySuppDef_76 D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((artin_galois_le_lem_2234 r n L F).2.2.2.2.2.2.2.2.2 AlgebraicNumbers D').1, coeff_map, ((artin_galois_le_lem_2234 r n E F₀).2.2.2.2.2.2.2.2.2 AlgebraicNumbers D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, convex_measure_eq_lem_4656 D' _ e1 a, map_zero]
  obtain ⟨m, π, hs, H⟩ := co r n n' d a₀ b₀ p E τ₀ δ F₀ ha hb ⟨fg, tb, hδ⟩ h_step_hyp_56458 h_step_hyp_46750 J h₀ hp
  refine ⟨m, algebraMap E L ∘ π, fun z => hs (funext fun I => (map_eq_zero _).1 (congrFun z I)), fun O hO => ?_⟩
  have h_le_hyp_7466 : Over AlgebraicNumbers (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, M', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, H2⟩ := H _ h_le_hyp_7466
  refine ⟨⟨fun b => algebraMap E L (z b), _, _, (push _ O hτ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38).1, fun D b => ?_, (push _ O hτ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38).2⟩, fun j hj => ?_⟩
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (matrixSumMatrixDef_20 (h₀ j).val F₀) = matrixSumMatrixDef_20 (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((artin_galois_le_lem_2234 r n L F).2.2.2.1 d matrix_linear_le_lem_2338.matrix_linear_eq_zero_lem_420).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, M', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := H2 j (down O _ (((artin_galois_le_lem_2234 r n E F₀).2.2.2.1 d h_step_hyp_56458.matrix_linear_eq_zero_lem_420).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, _, _, (push _ O hτ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38).1, fun D b => ?_, (push _ O hτ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38).2⟩
    rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, hτ]

end CoreArithmeticNs2340

theorem polynomial_rings_eq_lem_3286 : CoreArithmeticNs14 → IsMatrixExistsPred146 → IsMatrixLinearExistsPred228 := by
  intro o co r n n' d a₀ b₀ p L J _ _ _ _ τ F h ha hb hp polynomial_rings_eq_lem_3548 matrix_linear_le_lem_2338 convex_measure_eq_lem_4656 gen
  obtain ⟨_⟩ := CoreArithmeticNs2340.IsCoreArithmeticEqPred10 L
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := PolynomialRingsNs1912.coeff_eq_zero_of_mvpoly_poly_lem_50 (k := AlgebraicNumbers) τ F h
  obtain ⟨m, π, h_eq_hyp_8246, H⟩ := CoreArithmeticNs2340.ideal_exists_of_prime_lem o co E L J τ F h τ₀ F₀ h₀ hτ hF hh fg ha hb hp (CoreArithmeticNs2340.propIndicator AlgebraicNumbers polynomial_rings_eq_lem_3548) matrix_linear_le_lem_2338
    (fun D Y e a => by
      obtain ⟨D', q⟩ := CoreArithmeticNs2340.ideal_prime_eq_zero_lem AlgebraicNumbers D
      exact (q _).symm.trans (convex_measure_eq_lem_4656 D' Y (Eq.trans (by simp only [mvpolyPolySuppDef_76, q]) e) a)) fun D hD y => by
      obtain ⟨D', q⟩ := CoreArithmeticNs2340.ideal_prime_eq_zero_lem AlgebraicNumbers D
      obtain ⟨g1, g2⟩ := gen D' fun a => (q _).trans (hD a)
      refine kill D hD (fun α => ?_) (fun j i i' => (q _).symm.trans (g2 j i i')) y
      rw [← q, ← ((o.matrixSumMatrixDef_20 r n L F).2.2.2.2.2.2.2.2.2 ℚ D').1, g1]
      simp
  refine ⟨m, π, h_eq_hyp_8246, fun O hO => ?_⟩
  obtain ⟨⟨z, M, M', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩, H2⟩ := H O (CoreArithmeticNs2340.matrix_linear_mem_lem_1994 AlgebraicNumbers hO)
  refine ⟨⟨z, M, M', matrix_linear_mem_lem_1776, fun D b => ?_, matrix_linear_mem_lem_616⟩, fun j hj => ?_⟩
  · obtain ⟨D', q⟩ := CoreArithmeticNs2340.up AlgebraicNumbers o.val_fld_4424 D
    simpa only [q] using matrix_linear_ne_zero_lem_38 D' b
  · obtain ⟨α, M, M', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := H2 j hj
    refine ⟨α, M, M', matrix_linear_mem_lem_1776, fun D b => ?_, matrix_linear_mem_lem_616⟩
    obtain ⟨D', q⟩ := CoreArithmeticNs2340.up AlgebraicNumbers o.val_fld_4424 D
    simpa only [q] using matrix_linear_ne_zero_lem_38 D' b

end ProjectiveVarieties
