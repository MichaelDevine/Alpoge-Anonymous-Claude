import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEq6

set_option autoImplicit false
namespace AuxNs2186.AuxNs907
open MvPolynomial
theorem aux_sym_265 {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K} (h : aux_sym_10496 m κ ξ η f) :
    aux_sym_10496 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f) := ⟨h.1, h.2.1, (map_ne_zero φ).2 h.2.2.1, fun o => ⟨(Sum.comp_elim φ κ (η ∘ .inr)).subst (motive := fun y => aux_sym_4033.aux_sym_7037.aux_sym_9507 C y (φ (η o))) (aux_sym_299 φ (h.2.2.2.1 o).1),
      (Sum.comp_elim φ κ ξ).subst (motive := fun y => aux_sym_4033.aux_sym_7037.auxDef_11332 C y (φ (η o))) (aux_sym_10745 φ (h.2.2.2.1 o).2)⟩, fun o => (Sum.comp_elim φ κ η).subst (motive := fun y => aux_sym_4033.aux_sym_7037.auxDef_11332 C y (φ (f o))) (aux_sym_10745 φ (h.2.2.2.2 o))⟩
theorem snd (aux_sym_3076 : AuxNs2186.computableDef_140) (aux_sym_6591 : AuxNs2186.auxDef_12418) (lq : AuxNs2186.aux_sym_9037) (aux_sym_1776 : AuxNs2186.auxDef_13312) (aux_sym_1916 : AuxNs2186.mvpolyAlgHomComplexDef_6) (aux_sym_2392 : AuxNs2186.algHomDef_225) : AuxNs2186.auxDef_12220 := fun qs => by
  obtain ⟨E, aux_sym_9789, lq⟩ := lq
  obtain ⟨R, kl⟩ := aux_sym_3076 E aux_sym_9789
  refine (qs E R kl).imp fun c h => ⟨h.1, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f ⟨φ⟩ l aux_sym_572 Ω _ _ ρ e p g => ?_⟩
  let χ : K →+* ℂ := φ.comp j
  let ψ : k →+* ℂ := χ.comp (algebraMap k K)
  have h_step_11656 : ψ = φ.comp (algebraMap k L) := RingHom.ext fun a => congrArg φ (j.commutes a)
  have H : aux_sym_10496 m (ψ ∘ κ) (φ ∘ ξ) (χ ∘ η) (χ ∘ f) := by
    rw [h_step_11656]
    exact aux_sym_265 φ aux_sym_572.2.2.2.1
  obtain ⟨n, ln, o⟩ := h.2 σ m C N s r _ (ψ ∘ ρ ∘ e) _ _ _ H l
  have aux_sym_5223 : Sum.elim (ψ ∘ κ) (pre (ψ ∘ ρ ∘ e) n) = ψ ∘ Sum.elim κ (pre (ρ ∘ e) n) := (Sum.comp_elim ψ κ (pre (ρ ∘ e) n)).symm
  have aux_sym_2 : ∀ i, aux_sym_283 N (ψ ∘ κ) (ψ ∘ ρ ∘ e) i = ψ ∘ aux_sym_283 N κ (ρ ∘ e) i := fun i => funext fun _ => by simp only [aux_sym_283, Function.comp, map_sum, map_mul]
  have cf := (aux_sym_1916 k K χ _ (Sum.elim κ (pre (ρ ∘ e) n))).2
  have e0 := fun x Q => aux_sym_8264 (ι := Fin N) ψ (ψ := ψ) (RingHom.comp_id ψ).symm x Q
  simp only [AuxStruct21, aux_sym_5223, aux_sym_2] at o
  obtain ⟨A, a, b, o⟩ | ⟨u, o⟩ | ⟨P, b, o⟩ | ⟨b, -, a, o⟩ := o
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [aux_sym_572.2.2.1.eq_zero_of_aeval_eq_zero Q ((aux_sym_8264 χ rfl _ Q).1 ((congrArg (eval · _) (funext fun i => map_div₀ χ _ _)).trans o)), map_zero]
  · exact (aux_sym_572.2.2.2.2 u (aux_sym_2392 k K χ _ _ s r η n m (f u) aux_sym_572.1 aux_sym_572.2.1 o)).elim
  · obtain ⟨Q, d, rfl⟩ := (cf _).1 n P b
    obtain ⟨a, i, -, o⟩ | ⟨a, o⟩ := o
    · exact (o ((e0 _ Q).2 (g i ((aux_sym_8264 φ h_step_11656 ξ Q).1 a)))).elim
    · exact ⟨n, ln, Q, fun z => a ((aux_sym_8264 φ h_step_11656 ξ Q).2 z), d, fun i w => (e0 _ Q).1 (o i w)⟩
  · rw [((kl.2 b).1 n).resolve_left a] at o
    exact ((aux_sym_1776 E Ω ℂ (ψ.comp ρ) e).1 b n o (aux_sym_6591 E Ω ℚ (fun S => (p S).map fun f => f.toRingHom.toRatAlgHom) lq)).elim
end AuxNs2186.AuxNs907
