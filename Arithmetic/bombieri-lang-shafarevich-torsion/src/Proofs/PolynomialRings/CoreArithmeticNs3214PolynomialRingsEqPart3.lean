import Proofs.ConvexMeasure.CoreArithmeticNs3214Size
set_option autoImplicit false

open MvPolynomial
open scoped InnerProductSpace
namespace SmoothHypersurfaces.CoreArithmeticNs3214
theorem polynomial_rings_eq_lem_3368 : CoreArithmeticNs498 → MatrixLinearStruct254 → InjStruct68 → MatrixLinearStruct124 → MatrixLinearStruct292 → MatrixLinearStruct206 → PlaquetteModels → IsNormExistsPred74 → IsConvexMeasureExistsPred10 := by
  intro cm sq h_step_hyp_9448 matrixLinearDef_1582 core_arithmetic_prop_lem_698 om dg cr n
  obtain ⟨V, _, _, _, ε, ε', v, matrix_linear_le_lem_378, v1, core_arithmetic_eq_lem_15176⟩ := cr n
  obtain ⟨S, _, _, co, s⟩ := sq (Fin n ⊕ Fin n) V
  obtain ⟨inj, ⟨c, c', π, o⟩, mvpoly_poly_le_of_submodule_lem⟩ := h_step_hyp_9448 _ V S co s
  choose L hL using mvpoly_poly_le_of_submodule_lem
  have al := matrixLinearDef_1582 _ V S co c c' π s o
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := dg _ V S co c c' π v s o
  have ext : ∀ X Y : Module.End ℂ S, (∀ u α, co (X u) α = co (Y u) α) → X = Y := fun X Y h => LinearMap.ext fun u => inj (funext (h u))
  have L2 : ∀ A B, L A * L B + L B * L A = L (A * B + B * A) := fun A B => ext _ _ fun u α => by simp [hL]
  have h_eq_hyp_7516 : L 0 = 0 := ext _ _ fun u α => by simp [hL]
  have L1 : L 1 = 1 := ext _ _ fun u α => by simp [hL]
  have PolynomialRingsNs2010 : ∀ A j, Commute (L A) (c j) ∧ Commute (L A) (c' j) := fun A j => ⟨ext _ _ fun u α => by simp [hL, o.down], ext _ _ fun u α => by simp [hL, o.up]⟩
  have cc : ∀ i j, i ≠ j → Commute (c i) (c' j) := fun i j h => sub_eq_zero.1 ((al.prop_fld_104 i j).trans (if_neg h))
  obtain ⟨m, hm⟩ := cm _ _ (fun i => c' (.inl i) + c (.inr i)) fun i j =>
    ((al.comm' _ _).add_right (cc _ _ Sum.inr_ne_inl).symm).add_left ((cc _ _ Sum.inr_ne_inl).add_right (al.comm _ _))
  obtain ⟨m', hm'⟩ := cm _ _ (fun i => c (.inl i) + c' (.inr i)) fun i j =>
    ((al.comm _ _).add_right (cc _ _ Sum.inl_ne_inr)).add_left ((cc _ _ Sum.inl_ne_inr).symm.add_right (al.comm' _ _))
  obtain ⟨w, hw⟩ := (s.range (Pi.single 0 v)).2 fun j => (hasSum_single 0 fun α h => by simp [h]).summable
  have ad : ∀ g u u', ⟪m g u, u'⟫_ℂ = ⟪u, m' (map (starRingEnd ℂ) g) u'⟫_ℂ := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => exact fun u u' => by rw [map_C, algHom_C, algHom_C, Module.algebraMap_end_apply, Module.algebraMap_end_apply, inner_smul_left, inner_smul_right]
    | add g h a b => exact fun u u' => by simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, a, b]
    | mul_X g i a =>
      intro u u'
      rw [map_mul, map_mul, map_X, mul_comm _ (X i), map_mul, hm, hm', Module.End.mul_apply, Module.End.mul_apply, a, LinearMap.add_apply, LinearMap.add_apply,
        inner_add_left, inner_add_right, al.adj _ u, (al.adj _).symm u]
  refine ⟨S, inferInstance, inferInstance, ⟨c, c', fun i => L (ε i), fun i => L (ε' i), π, m, fun g => m' (map (starRingEnd ℂ) g), w, l, al, core_arithmetic_prop_lem_698 _ V S co c c' π s o,
    om _ V S co c c' π s o, ⟨fun i u u' => (s.inner _ _).unique ?_, fun i j => by rw [L2, matrix_linear_le_lem_378.anti, h_eq_hyp_7516], fun i j => by rw [L2, matrix_linear_le_lem_378.prop_fld_626, h_eq_hyp_7516], fun i j => ?_⟩,
    fun i j => ⟨(PolynomialRingsNs2010 _ j).1, (PolynomialRingsNs2010 _ j).2, PolynomialRingsNs2010 _ j⟩, hm, ad, fun i => inj (funext fun α => ?_), fun i => inj (funext fun α => ?_), (l1 w).unique ?_,
    fun i u => (l1 _).unique ?_, sqrtNormIntegralDef⟩⟩
  · simpa only [hL, matrix_linear_le_lem_378.adj i _ _] using s.inner u (L (ε' i) u')
  · rw [L2, matrix_linear_le_lem_378.matrix_linear_le_lem_378]
    split_ifs
    exacts [L1, h_eq_hyp_7516]
  · rw [o.down, hw, Pi.single_eq_of_ne fun h => by simpa using congrFun h i]
    simp
  · by_cases h : α = 0 <;> simp [hL, hw, h, (core_arithmetic_eq_lem_15176 i).2]
  · have := hasSum_single (f := fun α : Fin n → ℕ => ⟪v, co w (Sum.elim α α)⟫_ℂ) 0 fun α h => by
      rw [hw, Pi.single_eq_of_ne fun e => h (funext fun i => congrFun e (.inl i)), inner_zero_right]
    simpa [hw, v1] using this
  · simp only [hL, ← (matrix_linear_le_lem_378.adj _).symm v, (core_arithmetic_eq_lem_15176 i).1, inner_zero_left]
    exact hasSum_zero
end SmoothHypersurfaces.CoreArithmeticNs3214
