import Proofs.General.AuxDefs4
import Proofs.Galois.GaloisNumberFieldMvpoly

set_option autoImplicit false
namespace aux_sym_7646
open MvPolynomial

theorem aux_lem_29079 : AuxStruct3 → intermediateFieldAlgHomCoeffDef → intermediateFieldMvpolyIdealDef_10 := by
  intro o fb N n d a b K _ _ I 𝒯 a0 aux_sym_3389 aux_sym_1403 ln fin aux_sym_8744
  have aux_sym_8265 := o.fld_484
  rcases o.aux_sym_7134 N n d a b K I a0 aux_sym_1403 ln with rfl | ⟨t, -, F, aux_sym_3431, rfl⟩
  · refine ⟨0, 0, Fin.elim0, fun _ => 1, 1, ∅, algebraicIndependent_empty_type, fun z => one_ne_zero (congrFun z Fin.elim0), fun _ h => h.elim, fun f => ?_,
      fun O _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i J => ?_⟩⟩
    · have s0 : aux_decl_279 (⊥ : Ideal (aux_sym_123 N K)) = ⊥ := le_bot_iff.1 fun f h => (aux_sym_1403.cut f).2 ((o.sat N K ⊥).2.2.1 _ bot_le h)
      have s1 := (o.field N K (AlgebraicClosure K) ⊥).2.1
      rw [s0, Ideal.map_bot] at s1
      rw [(o.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
      exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
    · refine O.mul_mem _ _ ?_ (by simpa [aux_decl_828] using O.one_mem)
      refine Fin.cases ?_ (fun i => i.elim0) i
      exact O.one_mem
  obtain ⟨q, q0, hq⟩ := o.fld_2401 t N d
  have h_step_32418 := ((aux_sym_8265 t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 aux_sym_3431
  obtain ⟨p, m, τ, π, h, h1, h2, h3, h4⟩ := fb t N n d a b K F 𝒯 a0 aux_sym_3389 aux_sym_3431 fin fun T hT O hO h_step_21574 => by
    obtain ⟨g₁, m₁⟩ := aux_sym_8744 T hT O hO h_step_21574
    obtain ⟨r₁, i₁⟩ := ((aux_sym_8265 t N n d a b K F).1 aux_sym_3431).1 g₁
    obtain ⟨u, pu⟩ := ((o.fld_135 t N n d a b K O _ r₁.aux_sym_3079).1 r₁.ne).1
    obtain ⟨r₂, i₂⟩ := ((aux_sym_8265 t N n d a b K _).1 r₁).2.1 u
    have v : O.valuation (q : K) = 1 := (aux_sym_4033.AuxNs4685.aux_iff_lem_231 O _).2 ⟨Nat.cast_ne_zero.2 q0.ne', natCast_mem O q, by simpa using hO (q : ℚ)⁻¹⟩
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos aux_sym_3431.pos)
    have aux_sym_9724 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos aux_sym_3431.pos).ne'])
    refine ⟨_, Units.mk0 ρ aux_sym_9724 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
      hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
    rw [map_mul, map_C, ((o.aux_sym_6299 t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
    exact (((o.aux_sym_6299 t N _ _).2.2.2.1 d h_step_32418.aux_sym_3079).2.1 ρ _).symm
  obtain ⟨j, -, hj⟩ := (o.aux_sym_6351 t N d).1
  refine ⟨p, m, τ, π, h, Set.range (aux_sym_6351 d (aux_sym_6299 h.val (map (algebraMap K (AlgebraicClosure K)) F))), h1, h2, ?_, fun f => ?_, h4⟩
  · rintro _ ⟨β, rfl⟩ α
    rw [hj]
    exact h3 _
  · have e₁ : aux_sym_6351 d (map (algebraMap K (AlgebraicClosure K)) F) = aux_sym_10091 (algebraMap K _) (aux_sym_6351 d F) :=
      _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, aux_sym_10091, coeff_map, coeff_map, hj]
    have e₂ : (aux_sym_407 d F).map (map (algebraMap K (AlgebraicClosure K))) = aux_sym_407 d (map (algebraMap K (AlgebraicClosure K)) F) := by
      rw [aux_sym_407, aux_sym_407, e₁, ((o.gen N K _ (aux_sym_6351 d F)).2.2.2 _ _).1, (o.field N K _ _).2.1]
    rw [e₂, ← (((aux_sym_8265 t N n d a b _ _).1 h_step_32418).1 h).2]
    exact Iff.rfl

end aux_sym_7646
