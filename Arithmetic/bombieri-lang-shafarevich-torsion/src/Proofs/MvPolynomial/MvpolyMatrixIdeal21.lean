import Proofs.NumberField.NumberFieldMvpolyIdeal3
import Proofs.Valuation.ValuationMvpolyMatrixEq2
set_option autoImplicit false

open MvPolynomial
namespace aux_sym_7646.F
theorem aux_sym_3272.aux_sym_297 {N n : ℕ} {K : Type} [Field K] {I : Ideal (aux_sym_123 N K)} (h : SmoothCaseInternal.aux_decl_873 n I) (s : aux_decl_279 I = I) : I.IsPrime ∧ ∀ l, X l ∉ I := by
  obtain ⟨P, p, m, z⟩ := h.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (aux_sym_123 N K) from RingHom.ext map_id, Ideal.map_id] at m
  obtain rfl : P = I := (Ideal.ext m).trans s
  exact ⟨p, fun l u => X_ne_zero l (z _ u (isHomogeneous_X K l))⟩
theorem aux_lem_28876 : AuxStruct136 → AuxNs228 := by
  intro o N n K _ _ O π I _ _ aux_sym_10448 st _ h_step_29777 g aux_sym_4494 k _ φ x x0 hx
  choose e f hf h using aux_sym_4494.2
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin N) (Fin N) O, γ.map O.subtype = g.val := ⟨fun i j => ⟨_, aux_sym_4494.1 i j⟩, rfl⟩
  obtain ⟨-, m, -, s, -⟩ := o.move N K I g
  have _i := (aux_sym_3272.aux_sym_297 (((o.aux_sym_8186 N n K I).2 aux_sym_10448).1 g) (s.trans (congrArg (move g) st))).1
  have c : ∀ p, map O.subtype (aux_sym_4033.subst γ p) = aux_sym_4033.subst g.val (map O.subtype p) := fun p => by rw [← hγ]; exact ((o.subst N O p).2.2.2.2.2.1 K O.subtype).1 γ
  refine aux_sym_3272.aux_decl_21 (J := I.comap (map O.subtype)) γ e f hf (fun p => by rw [Ideal.mem_comap, Ideal.mem_comap, c, m]) (fun i l => ?_)
    (fun l u => (aux_sym_3272.aux_sym_297 aux_sym_10448 st).2 l (by rwa [Ideal.mem_comap, map_X] at u)) φ x0 hx (h_step_29777 k φ _)
  have q := (m _).2 (h i l)
  have u : aux_sym_4033.subst g.val (∑ j, C ((g⁻¹).val i j) * X j) = X i := by
    rw [show (∑ j, C ((g⁻¹).val i j) * X j : aux_sym_123 N K) = aux_sym_4033.subst (g⁻¹).val (X i) by rw [aux_sym_4033.subst, aeval_X], (o.subst N K _).2.1, Units.inv_mul, (o.subst N K _).1]
  rw [aux_sym_4033.subst, map_sub, map_mul, map_pow, show aeval _ (∑ j, C ((g⁻¹).val i j) * X j) = X i from u] at q
  rw [Ideal.mem_comap, map_sub, map_mul, map_pow, c, c, map_X, map_X]
  exact q
end aux_sym_7646.F
