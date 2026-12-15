import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset Polynomial IntermediateField
open scoped NNReal Classical

namespace ArtinGaloisNs644

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem polynomial_rings_le_lem_78 (t : Ω) (hb : CoreArithmeticValuesNs L t) (δ : Derivation ℤ Ω Ω)
    (hL : ∀ c, δ (algebraMap L Ω c) = 0) (ht : δ t = 0) (x : Ω) : δ x = 0 := by
  have := hb.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero L⟮t⟯ := (algebraMap L⟮t⟯ Ω).charZero
  have := hb.alg
  let S : IntermediateField L Ω :=
    { carrier := {x | δ x = 0}
      mul_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => show δ (a * b) = 0 by
        rw [δ.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => show δ (a + b) = 0 by
        rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := hL
      inv_mem' := fun a (ha : δ a = 0) => show δ a⁻¹ = 0 by
        rw [δ.leibniz_inv, ha, smul_zero] }
  have hle : L⟮t⟯ ≤ S := IntermediateField.adjoin_simple_le_iff.2 ht
  have hK : ∀ y : L⟮t⟯, δ (algebraMap L⟮t⟯ Ω y) = 0 := fun y => hle y.2
  let D : Derivation L⟮t⟯ Ω Ω := Derivation.mk' ⟨⟨fun y => δ y, fun a b => map_add δ a b⟩, fun k y => by
    simp only [Algebra.smul_def, δ.leibniz, hK, Algebra.algebraMap_self, RingHom.id_apply,
      mul_zero, add_zero]⟩
    fun a b => δ.leibniz a b
  have hsep : (minpoly L⟮t⟯ x).Separable := Algebra.IsSeparable.isSeparable L⟮t⟯ x
  have h0 := D.map_aeval (minpoly L⟮t⟯ x) x
  rw [minpoly.aeval, map_zero] at h0
  have coeff_ne_zero_of_val_lem := hsep.aeval_derivative_ne_zero (minpoly.aeval L⟮t⟯ x)
  have h1 : aeval x (derivative (minpoly L⟮t⟯ x)) * δ x = 0 := by
    rw [← smul_eq_mul]; exact h0.symm
  exact (mul_eq_zero.1 h1).resolve_left coeff_ne_zero_of_val_lem

theorem finrank_abs_zmod_ne_zero_lem (t : Ω) (hb : CoreArithmeticValuesNs L t) (N : CoreArithmeticNs172 L t) (c : Ω) (h : ∀ γ : Ω ≃ₐ[N.1] Ω, γ c = c) :
    c ∈ N.1 := by
  have := hb.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have : CharZero N.1 := (algebraMap N.1 Ω).charZero
  have := hb.alg
  have := hb.closed
  have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
  have : Normal N.1 Ω :=
    normal_iff.2 fun x => ⟨(Algebra.IsAlgebraic.isAlgebraic x).isIntegral, IsAlgClosed.splits _⟩
  have : IsGalois N.1 Ω := ⟨⟩
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := N.1) c).2 h)
  exact y.2

end ArtinGaloisNs644

theorem artin_galois_eq_lem_7488 : IsMatrixLinearEqPred1326 := by
  intro _ L Ω _ _ _ t hb N
  refine ⟨ArtinGaloisNs644.finrank_abs_zmod_ne_zero_lem t hb N, fun d hd h_finrank_le_hyp_120 => ?_⟩
  have h_step_hyp_54414 : ∀ c, algebraMap L Ω c ∈ N.1 := fun c =>
    N.1.algebraMap_mem ⟨algebraMap L Ω c, IntermediateField.algebraMap_mem _ c⟩
  have h_eq_hyp_1834 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hcomm : ∀ (γ : Ω ≃ₐ[N.1] Ω) c, d (γ c) = γ (d c) := by
    intro γ
    have hfix : ∀ a ∈ N.1, γ a = a := fun a ha => γ.commutes ⟨a, ha⟩
    have h_val_hyp_268 : ∀ a ∈ N.1, γ.symm a = a := fun a ha => γ.symm_apply_eq.2 (hfix a ha).symm
    let h_step_hyp_51718 : Derivation ℤ Ω Ω := Derivation.mk' ⟨⟨fun x => γ.symm (d (γ x)), fun x y => by simp⟩,
      fun n x => by simp⟩ fun x y => by
        change γ.symm (d (γ (x * y))) = x * γ.symm (d (γ y)) + y * γ.symm (d (γ x))
        rw [map_mul, d.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, γ.symm_apply_apply,
          γ.symm_apply_apply]
    have h_ne_hyp_162 : ∀ x, h_step_hyp_51718 x = γ.symm (d (γ x)) := fun x => rfl
    have key := ArtinGaloisNs644.polynomial_rings_le_lem_78 t hb (h_step_hyp_51718 - d) (fun c => by
      obtain ⟨c', hc'⟩ := h_finrank_le_hyp_120 c
      rw [Derivation.coe_sub, Pi.sub_apply, h_ne_hyp_162, hfix _ (h_step_hyp_54414 c), hc', h_val_hyp_268 _ (h_step_hyp_54414 c'), sub_self]) (by
      rw [Derivation.coe_sub, Pi.sub_apply, h_ne_hyp_162, hfix _ h_eq_hyp_1834]
      rcases hd with h | h <;> simp [h])
    intro c
    have h2 := key c
    rw [Derivation.coe_sub, Pi.sub_apply, h_ne_hyp_162, sub_eq_zero] at h2
    exact γ.symm_apply_eq.1 h2
  refine ⟨fun c hc => ArtinGaloisNs644.finrank_abs_zmod_ne_zero_lem t hb N (d c) fun γ => ?_, hcomm⟩
  rw [← hcomm γ c, show γ c = c from γ.commutes ⟨c, hc⟩]

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
