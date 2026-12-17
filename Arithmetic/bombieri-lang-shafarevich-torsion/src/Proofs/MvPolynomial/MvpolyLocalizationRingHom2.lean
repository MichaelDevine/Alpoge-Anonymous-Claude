import Proofs.General.AuxDefs10
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly76
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe7

set_option autoImplicit false
open MvPolynomial aux_sym_7646.D.aux_sym_2948

namespace aux_sym_7646.D

theorem aux_lem_27906 : AuxStruct216 → mvpolyAevalDef_11 → auxDef_6096 := by
  classical
  intro _ h_step_2333 μ ι K _ _ _ s a ψ Γ T ac fg Y aux_sym_7730 R h
  obtain ⟨U, s1, s2, aux_sym_7098⟩ := aux_sym_4033.aux_sym_8796.AuxNs334 (Φ := fun P u => ∃ c : Finset Y, ∀ S, mvpolyFinsetDef_15 a ψ Γ T S → (∀ y ∈ S, aux_sym_7730 y) → (∀ y ∈ S, ∀ Q ∈ P, aeval y Q = 0) →
    ∀ y ∈ S, aeval y u ≠ 0 → ∃ z ∈ c, R y z) fun E _ _ x t => by
      rcases h E x t with ⟨u, u0, k⟩ | ⟨p, τ, aux_sym_4565, k⟩
      · exact ⟨u, u0, ∅, fun S _ pr sl y m n => (k y (sl y m) n (pr y m)).elim⟩
      obtain ⟨u₁, u₀, w, a0, a1, aux_sym_4494⟩ := h_step_2333 μ ι K s a ψ Γ T ac fg E p x τ t aux_sym_4565
      obtain ⟨u, u0, k⟩ := k u₀ w a1
      choose c hc using k
      refine ⟨u * (u₁ * u₀), by rw [map_mul]; exact mul_ne_zero u0 a0, aux_sym_4494.toFinset.biUnion c, fun S o pr sl y m n => ?_⟩
      rw [map_mul, mul_ne_zero_iff] at n
      obtain ⟨z, b, r⟩ := hc (fun i => aeval y (w i) / aeval y u₀) y (sl y m)
        (by rw [map_mul] at n ⊢; exact mul_ne_zero n.1 (right_ne_zero_of_mul n.2)) (pr y m) fun _ => rfl
      exact ⟨z, Finset.mem_biUnion.2 ⟨_, aux_sym_4494.mem_toFinset.2 ⟨S, o, sl, y, m, n.2, fun _ => rfl⟩, b⟩, r⟩
  choose! c hc using s2
  refine ⟨s1.toFinset.biUnion c, fun S o pr => ?_⟩
  obtain ⟨y, m, -⟩ := o.2 ⊤ fun t _ => ValuationSubring.mem_top t
  obtain ⟨L, _, k, aux_sym_10199⟩ : ∃ (L : Type) (_ : Field L) (k : MvPolynomial μ K →+* L), Function.Injective k :=
    ⟨FractionRing (MvPolynomial μ K), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
  have := ((k.comp C).charZero_iff (k.comp C).injective).1 inferInstance
  have e : ∀ Q : MvPolynomial ι ℚ, aeval (fun i => k (G a y (X i))) Q = k (G a y Q) := fun Q => DFunLike.congr_fun
    (ringHom_ext' (f := (aeval fun i => k (G a y (X i)) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom) (g := k.comp (G a y)) (RingHom.ext_rat _ _)
      fun i => aeval_X (R := ℚ) (fun i => k (G a y (X i))) i) Q
  obtain ⟨q, aux_sym_3042, aux_sym_1323, aux_sym_1492⟩ := aux_sym_7098 L fun i => k (G a y (X i))
  simp only [e, ne_eq, map_eq_zero_iff k aux_sym_10199] at aux_sym_1323 aux_sym_1492
  obtain ⟨γ, g, n⟩ := not_forall₂.1 (mt (aux_lem_168 ac.dense) aux_sym_1492)
  obtain ⟨z, b, r⟩ := hc q aux_sym_3042 S o pr (fun y' m' Q u => ((o.1 y m).2 y' m').elim fun δ d =>
    (congrArg (aeval · Q) d).trans ((ev a y δ Q).symm.trans ((congrArg _ (aux_sym_1323 Q u)).trans (map_zero _)))) _ ((o.1 y m).1 γ g) ((ev a y _ _).symm.trans_ne n)
  exact ⟨_, (o.1 y m).1 γ g, z, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 aux_sym_3042, b⟩, r⟩

end aux_sym_7646.D
