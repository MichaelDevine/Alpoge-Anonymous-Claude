import Proofs.MatrixLinear.MatrixLinearNs62CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs62
open Matrix MatrixLinearNs2860
open L (MatrixLinearNs2814 matrixDef_478 matrix_eq_lem_1910 convex_measure_iff_lem_52 det_ne_zero_lem_14 matrix_linear_eq_lem_12614 mvpoly_poly_coeff_eq_lem_76)
open PolynomialRingsNs606 (coreArithmeticDef_62 prod_eq_of_matrix_sum_lem CoreArithmeticNs638 IsMatrixLtPred28)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
section
variable {n m : ℕ} {U : MatrixLinearNs1520 n}
def matrix_linear_eq_lem_11738 (n : ℕ) : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem submodule_le_lem_38 {P : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} : core_arithmetic_le_lem U ≤ P ↔ ∀ a ∈ U, matrix_linear_eq_lem_11738 n a ∈ P := Submodule.span_le.trans Set.image_subset_iff
theorem matrix_mem_lem_220 (A : Matrix (Fin m) (Fin n) ℚ) (a : IsPolynomialRingsEqPred490 n ℚ) : polynomial_rings_eq_of_matrix_lem_166 A *ᵥ matrix_linear_eq_lem_11738 n a = matrix_linear_eq_lem_11738 m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem matrix_linear_mem_of_matrix_lem_24 {V : MatrixLinearNs1520 m} {A : Matrix (Fin m) (Fin n) ℚ} (h : ∀ a ∈ U, A *ᵥ a ∈ V) : ∀ a ∈ core_arithmetic_le_lem U, polynomial_rings_eq_of_matrix_lem_166 A *ᵥ a ∈ core_arithmetic_le_lem V :=
  (submodule_le_lem_38 (P := (core_arithmetic_le_lem V).comap (polynomial_rings_eq_of_matrix_lem_166 A).mulVecLin)).2 fun a u => show polynomial_rings_eq_of_matrix_lem_166 A *ᵥ matrix_linear_eq_lem_11738 n a ∈ core_arithmetic_le_lem V by
    rw [matrix_mem_lem_220]
    exact submodule_le_lem_38.1 le_rfl _ (h a u)
theorem matrix_linear_mem_lem_1146 (σ : ℂ ≃+* ℂ) : ∀ x ∈ core_arithmetic_le_lem U, σ ∘ x ∈ core_arithmetic_le_lem U := fun _ h =>
  convex_measure_iff_lem_52.2 fun φ => convex_measure_iff_lem_52.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem submodule_eq_zero_lem_22 {L : MatrixMatrixSumStruct n} {ε : CoreArithmeticNs1920 n ℂ} (h : ε ∈ cen L ℂ) (a : IsPolynomialRingsEqPred490 n ℂ) : ad L ℂ (ε *ᵥ a) = ε * ad L ℂ a := ext_iff_mulVec.2 fun b => by
  rw [matrix_eq_lem_1910, mulVec_mulVec, ← h b, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 a, mulVec_neg]
theorem matrix_linear_eq_lem_2678 {L : MatrixMatrixSumStruct n} {ε : CoreArithmeticNs1920 n ℂ} (h : ε ∈ cen L ℂ) : εᵀ * matrix_linear_mem_lem_2370 L ℂ = matrix_linear_mem_lem_2370 L ℂ * ε := mvpoly_poly_coeff_eq_lem_76 fun a b => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a εᵀ, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, submodule_eq_zero_lem_22 h, submodule_eq_zero_lem_22 h, ← mul_assoc, h a]
end
section
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {e : CoreArithmeticNs1920 D.n ℂ}
theorem matrix_linear_mem_lem_1064 {ω : CoreArithmeticNs1920 D.n ℚ} (h : ω ∈ W.IsMvpolyPolyExistsPred54 D) : polynomial_rings_eq_of_matrix_lem_166 ω ∈ cen D.L ℂ := matrix_linear_eq_zero_lem_1100 fun a => by
  have : (ω * _).map (Rat.castHom ℂ) = (_ * ω).map (Rat.castHom ℂ) := congrArg (·.map (Rat.castHom ℂ)) (h (artinGaloisDef_98 ℚ a))
  rwa [Matrix.map_mul, Matrix.map_mul, matrix_eq_lem_1200, matrix_prime_exists_of_zmod_lem] at this
theorem matrix_linear_le_of_card_lem_2 {P : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} : core_arithmetic_le_lem (coreArithmeticDef_62 D U) ≤ P ↔ ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∀ a ∈ core_arithmetic_le_lem U, polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ a ∈ P :=
  ⟨fun h ω u a m => h (matrix_linear_mem_of_matrix_lem_24 (V := coreArithmeticDef_62 D U) (fun a m => Submodule.subset_span (by exact ⟨ω, u, a, m, rfl⟩)) a m), fun h => submodule_le_lem_38.2
    ((Submodule.span_le (p := (P.restrictScalars ℚ).comap (matrix_linear_eq_lem_11738 D.n))).2 fun _ ⟨ω, u, a, m, q⟩ =>
      show matrix_linear_eq_lem_11738 D.n _ ∈ P by
        rw [q, ← matrix_mem_lem_220]
        exact h ω u _ (submodule_le_lem_38.1 le_rfl a m))⟩
theorem mvpoly_poly_coeff_lt_lem_20 {k : GL (Fin D.n) ℂ} (a : k ∈ G D.L ℂ) (h : ∀ a ∈ core_arithmetic_le_lem U, k.1 *ᵥ a ∈ core_arithmetic_le_lem U) : ∀ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), k.1 *ᵥ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U) :=
  (matrix_linear_le_of_card_lem_2 (P := (core_arithmetic_le_lem (coreArithmeticDef_62 D U)).comap k.1.mulVecLin)).2 fun ω u x m => show k.1 *ᵥ polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ x ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U) by
    rw [mulVec_mulVec, ← (submodule_iff_lem_66.1 a).2 _ (matrix_linear_mem_lem_1064 u), ← mulVec_mulVec]
    exact matrix_linear_le_of_card_lem_2.1 le_rfl ω u _ (h x m)
theorem core_arithmetic_eq_lem_20546 (h : CoreArithmeticNs638 D U e) : SchemesCurvesNs410 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)) e := ⟨h.1, h.2.1, fun x => h.2.2.1.2.1 ⟨x, rfl⟩,
  (submodule_le_lem_38 (P := (LinearMap.mulRight ℂ e ∘ₗ LinearMap.mulLeft ℂ e ∘ₗ matrixDef_478 D.L ℂ).eqLocus (LinearMap.mulRight ℂ e ∘ₗ matrixDef_478 D.L ℂ))).2
    fun a m => show e * ad D.L ℂ (matrix_linear_eq_lem_11738 _ a) * e = ad D.L ℂ (matrix_linear_eq_lem_11738 _ a) * e from ext_iff_mulVec.2 fun x => by
      obtain ⟨y, q⟩ := h.2.2.1.2.2 a m _ ⟨x, rfl⟩
      rw [show ad D.L ℂ (matrix_linear_eq_lem_11738 _ a) = polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℚ a) from matrix_sum_eq_lem_132 (Rat.castHom ℂ) a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        ← show e *ᵥ y = polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℚ a) *ᵥ e *ᵥ x from q, mulVec_mulVec, h.1]⟩
end
theorem det_eq_lem_142 : IsMatrixLinearMemPred56 := fun D D' => ⟨0, fun c _ => ⟨(2 * c + 1) ^ D.n * ((Module.finrank ℂ (CoreArithmeticNs1920 D.n ℂ)).factorial *
    (Module.finrank ℂ (CoreArithmeticNs1920 D'.n ℂ)).factorial), fun i q s τ l hl Γ _ ρ ρ' ϱ galois_mem_lem_4 h => by
  obtain ⟨-, -, -, abelianHeightsDef_526, -, -, N, -, core_arithmetic_eq_lem_4396⟩ := τ.pl l hl
  intro Γ₁
  have abs_exists_lem_364 : ∀ g, (∀ a ∈ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D i.U i.t), (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (ϱ g)).1 *ᵥ a = a) →
      mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (ϱ g) ∈ ⨅ a ∈ core_arithmetic_le_lem (prod_eq_of_matrix_sum_lem D i.U i.t), abs_exists_lem a := fun g f =>
    Subgroup.mem_iInf.2 fun a => Subgroup.mem_iInf.2 fun m => artin_galois_iff_lem_228.2 (f a m)
  have tor : ∀ (𝔱 : MatrixLinearNs1520 D.n) (R : MatrixLinearNs932 D.L (core_arithmetic_le_lem 𝔱)) w, R.PolynomialRingsNs1906 i.e → prod_eq_of_matrix_sum_lem D i.U i.t ≤ 𝔱 → w ∈ core_arithmetic_le_lem 𝔱 → (∀ j,
      MatrixLinearExpansionNs (τ.v l).toVal (τ.r l) (lo D.L w j) (lo D.L τ.h j) ∧ MatrixLinearExpansionNs (τ.v l).toVal (τ.r l) (lo D.L τ.h j) (lo D.L w j)) →
      (∀ g, IsMatrixLtPred28 𝔱 (ρ g)) → Γ₁.index = 1 := fun 𝔱 R w sl le m N f => Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => by
    have a := tensorKronecker h (τ.v l) g
    have t := polynomial_rings_exists_lem h (τ.v l) g (f g)
    refine ⟨⟨⟨a.1, combinatorics_graph_iff_lem_98.2 ?_⟩, abs_exists_lem_364 g fun a m => t a (submodule_le_lem_38.2 (fun a m => submodule_le_lem_38.1 le_rfl a (le m)) m)⟩,
      abs_ne_zero_lem_140 abelianHeightsDef_526.le N a (artin_galois_iff_lem_228.2 (t w m))⟩
    rintro _ ⟨σ, rfl⟩
    refine matrix_linear_mem_lem_14 R (fun x u => ?_) (submodule_iff_lem_66.1 a.1).1 t
    rw [← core_arithmetic_eq_lem_12940 σ x, matrix_linear_eq_lem_5768, matrix_mem_lem_18, matrix_mem_lem_18, sl.1 _ (matrix_linear_mem_lem_1146 _ _ u)])
  have one : Γ₁.index = 1 → Γ₁.index ≠ 0 ∧ Γ₁.index ≤ (2 * c + 1) ^ D.n * ((Module.finrank ℂ (CoreArithmeticNs1920 D.n ℂ)).factorial *
      (Module.finrank ℂ (CoreArithmeticNs1920 D'.n ℂ)).factorial) := fun e => by
    rw [e]
    exact ⟨one_ne_zero, Nat.succ_le_of_lt (by positivity)⟩
  obtain ⟨det_le_lem_16, le', mvpolyPolyIdealDef_138, sl, sl', -⟩ := s.det_le_lem_16
  obtain f | f | ⟨rep, f⟩ := galois_mem_lem_4.2
  · exact one (tor _ s.R τ.h sl det_le_lem_16.mu.2.2.2.2.2 τ.submoduleDef_184.mem.1 (fun _ => ⟨sum_ne_zero_of_abs_lem abelianHeightsDef_526.le _, sum_ne_zero_of_abs_lem abelianHeightsDef_526.le _⟩) f)
  · exact one (tor _ s.R' τ.hw sl' le' τ.submoduleDef_184.w.1 N f)
  obtain ⟨h_step_hyp_29182, h'⟩ := ex l rep
  have absDef_436 := s.hy.2.2.1
  have d : (matrix_linear_mem_lem_2370 D.L ℂ).det ≠ 0 := det_ne_zero_lem_14 D.mem
  have matrix_deriv_coeff_eq_lem := fun g => matrix_linear_le_lem_378 h (τ.v l) g (f g).1
  have abs_exists_lem_148 := fun g => abs_exists_lem_148 h (τ.v l) g h' (f g).2.2
  have ca' : ∀ g, ∀ a ∈ core_arithmetic_le_lem i.U', (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (h_step_hyp_29182 g)).1 *ᵥ a ∈ core_arithmetic_le_lem i.U' := fun g =>
    (submodule_le_lem_38 (P := (core_arithmetic_le_lem i.U').comap (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (h_step_hyp_29182 g)).1.mulVecLin)).2 fun a m => by
      obtain ⟨b, u, rfl⟩ := absDef_436.iso.1.ge m
      have u' := submodule_le_lem_38.1 le_rfl b u
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, ← matrix_mem_lem_220, abs_exists_lem_148 g _ u']
      exact matrix_linear_mem_of_matrix_lem_24 (fun a m => absDef_436.iso.1.le ⟨a, m, rfl⟩) _ (matrix_deriv_coeff_eq_lem g _ u')
  obtain ⟨A, PolynomialRingsNs498, A1, A2⟩ := artin_galois_exists_of_submodule_lem d ((Units.coeHom _).comp ((mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)).comp ϱ)) (fun g => (submodule_iff_lem_66.1 (tensorKronecker h _ g).1).1)
    fun g => mvpoly_poly_coeff_lt_lem_20 (tensorKronecker h _ g).1 (matrix_deriv_coeff_eq_lem g)
  obtain ⟨B, constantZero, WittSubspaceNs1172, SchemesCurvesNs650⟩ := artin_galois_exists_of_submodule_lem (det_ne_zero_lem_14 D'.mem) ((Units.coeHom _).comp ((mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)).comp h_step_hyp_29182)) (fun g => (submodule_iff_lem_66.1 (tensorKronecker h' _ g).1).1)
    fun g => mvpoly_poly_coeff_lt_lem_20 (tensorKronecker h' _ g).1 (ca' g)
  have polynomial_rings_mem_lem_312 := matrix_linear_eq_lem_10052 mvpolyPolyIdealDef_138.1 (core_arithmetic_eq_lem_20546 absDef_436.fac.1)
  have ce : ∀ g ∈ A, i.e * (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (ϱ g)).1 = (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (ϱ g)).1 * i.e := fun g m => A2 g m _ polynomial_rings_mem_lem_312
  have h_mem_hyp_3896 : ∀ g ∈ B, i.e' * (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (h_step_hyp_29182 g)).1 = (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (h_step_hyp_29182 g)).1 * i.e' := fun g m =>
    SchemesCurvesNs650 g m _ (matrix_linear_eq_lem_10052 mvpolyPolyIdealDef_138.2.1 (core_arithmetic_eq_lem_20546 absDef_436.fac.2))
  have complexAnalyticDef_42 : i.ψ * s.ε = i.ψ := by
    rw [← absDef_436.psi.1, Matrix.mul_assoc, swap d mvpolyPolyIdealDef_138.1.2.1 (matrix_linear_eq_lem_2678 det_le_lem_16.fa.2.2.1) det_le_lem_16.fa.2.1]
  have eq : ∀ g ∈ A ⊓ B, ∀ y, i.ψ *ᵥ (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (ϱ g)).1 *ᵥ y = (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (h_step_hyp_29182 g)).1 *ᵥ i.ψ *ᵥ y := fun g m y => by
    have := (matrix_linear_le_of_card_lem_2 (P := (i.ψ.mulVecLin ∘ₗ (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (ϱ g)).1.mulVecLin).eqLocus
      ((mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (h_step_hyp_29182 g)).1.mulVecLin ∘ₗ i.ψ.mulVecLin))).2 (fun ω u a v => ?_) (polynomial_rings_mem_lem_312.1.2.2.1 y)
    · replace this : i.ψ *ᵥ (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (ϱ g)).1 *ᵥ i.e *ᵥ y = (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (h_step_hyp_29182 g)).1 *ᵥ i.ψ *ᵥ i.e *ᵥ y := this
      rwa [mulVec_mulVec y, ← ce g m.1, ← mulVec_mulVec, mulVec_mulVec _ i.ψ i.e, mulVec_mulVec _ i.ψ i.e, absDef_436.psi.1] at this
    · obtain ⟨z, hz⟩ := det_le_lem_16.fa.2.2.2 _ (matrix_linear_mem_lem_1064 u)
      have k : ∀ b, i.ψ *ᵥ polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ b = z • i.ψ *ᵥ b := fun b => by
        rw [mulVec_mulVec, ← complexAnalyticDef_42, Matrix.mul_assoc, hz, Matrix.mul_smul, smul_mulVec]
      show i.ψ *ᵥ (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (ϱ g)).1 *ᵥ polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ a = (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) (h_step_hyp_29182 g)).1 *ᵥ i.ψ *ᵥ polynomial_rings_eq_of_matrix_lem_166 ω *ᵥ a
      rw [mulVec_mulVec a, ← (submodule_iff_lem_66.1 (tensorKronecker h _ g).1).2 _ (matrix_linear_mem_lem_1064 u), ← mulVec_mulVec, k, k, mulVec_smul, absDef_436.psi.2 _ (matrix_deriv_coeff_eq_lem g a v),
        absDef_436.psi.2 a v, ← abs_exists_lem_148 g a v, mulVec_mulVec _ i.e', h_mem_hyp_3896 g m.2, ← mulVec_mulVec]
  obtain ⟨matrixLinearDef_1086, IsCoreArithmeticLePred400⟩ := core_arithmetic_eq_lem_4396 ((A ⊓ B).map ((mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)).comp ϱ)) ⟨by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨tensorKronecker h _ g, combinatorics_graph_iff_lem_98.2 fun z u => u ▸ ce g m.1⟩, by
    rintro _ ⟨g, m, rfl⟩ y r b j
    have := (int h' (τ.v l) g).suppCoeffDef b one_pos.le (((τ.v l).ν.nonneg _).trans (b j)) j
    rwa [one_mul, ← eq g m] at this⟩
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right] at matrixLinearDef_1086 IsCoreArithmeticLePred400
  have val_iff_lem_160 := Subgroup.index_dvd_of_le (K := Γ₁) (H := (CoreArithmeticNs2718 D.L (τ.v l).toVal τ.h (τ.r l)).comap ((mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)).comp ϱ) ⊓ (A ⊓ B))
    fun g m => ⟨⟨⟨(tensorKronecker h _ g).1, combinatorics_graph_iff_lem_98.2 (by
      rintro _ ⟨σ, rfl⟩
      exact A2 g m.2.1 _ (polynomial_rings_mem_lem_312.map σ matrix_linear_mem_lem_1146))⟩, abs_exists_lem_364 g (polynomial_rings_exists_lem h _ g (f g).2.1)⟩, m.1⟩
  rw [← Subgroup.relIndex_mul_index inf_le_right] at val_iff_lem_160
  have ne := mul_ne_zero matrixLinearDef_1086 (Subgroup.index_inf_ne_zero PolynomialRingsNs498 constantZero)
  exact ⟨ne_zero_of_dvd_ne_zero ne val_iff_lem_160, (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) val_iff_lem_160).trans
    (Nat.mul_le_mul IsCoreArithmeticLePred400 (Subgroup.index_inf_le.trans (Nat.mul_le_mul A1 WittSubspaceNs1172)))⟩⟩⟩
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs62
