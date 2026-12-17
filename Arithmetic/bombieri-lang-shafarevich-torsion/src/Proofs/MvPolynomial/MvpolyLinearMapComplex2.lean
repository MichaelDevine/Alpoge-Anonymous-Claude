import Proofs.Measure.MeasureIntegrableIntegral
set_option autoImplicit false

open MvPolynomial
open scoped InnerProductSpace
namespace aux_sym_4033.aux_sym_8701
theorem aux_lem_15279 : AuxNs958 → linearMapComplexInnerProdDef_3 → linearMapComplexInnerProdDef_5 → linearMapComplexInnerProdDef → linearMapComplexInnerProdDef_4 → linearMapComplexInnerProdDef_2 → AuxNs385 → complexInnerProdNormDef_9 → auxDef_520 := by
  intro cm sq h_step_8300 aux_sym_10762 aux_sym_2141 om dg cr n
  obtain ⟨V, _, _, _, ε, ε', v, aux_sym_1814, v1, aux_sym_6589⟩ := cr n
  obtain ⟨S, _, _, co, s⟩ := sq (Fin n ⊕ Fin n) V
  obtain ⟨inj, ⟨c, c', π, o⟩, aux_sym_4565⟩ := h_step_8300 _ V S co s
  choose L hL using aux_sym_4565
  have al := aux_sym_10762 _ V S co c c' π s o
  obtain ⟨l, l1, aux_sym_1247⟩ := dg _ V S co c c' π v s o
  have ext : ∀ X Y : Module.End ℂ S, (∀ u α, co (X u) α = co (Y u) α) → X = Y := fun X Y h => LinearMap.ext fun u => inj (funext (h u))
  have L2 : ∀ A B, L A * L B + L B * L A = L (A * B + B * A) := fun A B => ext _ _ fun u α => by simp [hL]
  have h_step_43083 : L 0 = 0 := ext _ _ fun u α => by simp [hL]
  have L1 : L 1 = 1 := ext _ _ fun u α => by simp [hL]
  have aux_sym_9593 : ∀ A j, Commute (L A) (c j) ∧ Commute (L A) (c' j) := fun A j => ⟨ext _ _ fun u α => by simp [hL, o.down], ext _ _ fun u α => by simp [hL, o.up]⟩
  have cc : ∀ i j, i ≠ j → Commute (c i) (c' j) := fun i j h => sub_eq_zero.1 ((al.fld_115 i j).trans (if_neg h))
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
  refine ⟨S, inferInstance, inferInstance, ⟨c, c', fun i => L (ε i), fun i => L (ε' i), π, m, fun g => m' (map (starRingEnd ℂ) g), w, l, al, aux_sym_2141 _ V S co c c' π s o,
    om _ V S co c c' π s o, ⟨fun i u u' => (s.inner _ _).unique ?_, fun i j => by rw [L2, aux_sym_1814.anti, h_step_43083], fun i j => by rw [L2, aux_sym_1814.aux_sym_3280, h_step_43083], fun i j => ?_⟩,
    fun i j => ⟨(aux_sym_9593 _ j).1, (aux_sym_9593 _ j).2, aux_sym_9593 _ j⟩, hm, ad, fun i => inj (funext fun α => ?_), fun i => inj (funext fun α => ?_), (l1 w).unique ?_,
    fun i u => (l1 _).unique ?_, aux_sym_1247⟩⟩
  · simpa only [hL, aux_sym_1814.adj i _ _] using s.inner u (L (ε' i) u')
  · rw [L2, aux_sym_1814.aux_sym_1814]
    split_ifs
    exacts [L1, h_step_43083]
  · rw [o.down, hw, Pi.single_eq_of_ne fun h => by simpa using congrFun h i]
    simp
  · by_cases h : α = 0 <;> simp [hL, hw, h, (aux_sym_6589 i).2]
  · have := hasSum_single (f := fun α : Fin n → ℕ => ⟪v, co w (Sum.elim α α)⟫_ℂ) 0 fun α h => by
      rw [hw, Pi.single_eq_of_ne fun e => h (funext fun i => congrFun e (.inl i)), inner_zero_right]
    simpa [hw, v1] using this
  · simp only [hL, ← (aux_sym_1814.adj _).symm v, (aux_sym_6589 i).1, inner_zero_left]
    exact hasSum_zero
end aux_sym_4033.aux_sym_8701
