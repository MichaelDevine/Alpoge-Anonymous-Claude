import Proofs.Derivation.DerivationMvpolyMatrix23
import Proofs.IntermediateField.IntermediateFieldMod8

set_option autoImplicit false
namespace aux_sym_7646
open MvPolynomial

theorem aux_lem_20376 : AuxStruct206 → ringHomDef_35 → algHomComapDef → auxDef_10600 → idealCardDef_3 → auxDef_10248 → AuxNs1184 → aux_sym_4033.aux_sym_8954 →
    ∀ a b, 0 < a → AuxNs643 a b → mvpolyAlgHomComplexDef_13 a b := by
  intro aux_sym_6199 aux_sym_8265 fl fg aux_sym_7426 co fb aux_sym_5923 a b a0 hm N n d M s e k K _ _ _ _ x g I hx _ aux_sym_1403 ln aux_sym_8744
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  rcases aux_sym_7426 N n d a b K I a0 aux_sym_1403 ln with rfl | ⟨t, -, F, aux_sym_3431, rfl⟩
  · refine Or.inl ⟨1, ∅, fun _ h => h.elim, fun f => ?_⟩
    have s0 : aux_decl_279 (⊥ : Ideal (aux_sym_123 N K)) = ⊥ := le_bot_iff.1 fun f h => (aux_sym_1403.cut f).2 ((aux_sym_6199.sat N K ⊥).2.2.1 _ bot_le h)
    have s1 := (aux_sym_6199.field N K (AlgebraicClosure K) ⊥).2.1
    rw [s0, Ideal.map_bot] at s1
    rw [(aux_sym_6199.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
    exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
  obtain ⟨c, θ, aux_sym_5495, tr⟩ := hm N n d (AuxStruct7 t N d)
  obtain ⟨𝒞, hC⟩ := co t N n d a b θ tr
  obtain ⟨q, q0, hq⟩ := fg t N d
  have h_step_32418 := ((aux_sym_8265 t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 aux_sym_3431
  have key := aux_sym_4033.AuxNs1218.aux_iff_lem_2041 e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb t N n d a b c θ 𝒞 aux_sym_5495 k K F _ ((hC K F).2 aux_sym_3431) (aux_sym_4033.AuxNs1218.aux_lem_30178 e x fun l => aeval x (g l))
    fun T hT O hO h_step_21574 => by
      obtain ⟨g₁, m₁⟩ := aux_sym_8744 O hO ((key O).1 ⟨T, hT, h_step_21574⟩)
      obtain ⟨r₁, i₁⟩ := ((aux_sym_8265 t N n d a b K F).1 aux_sym_3431).1 g₁
      obtain ⟨u, pu⟩ := ((fl t N n d a b K O _ r₁.aux_sym_3079).1 r₁.ne).1
      obtain ⟨r₂, i₂⟩ := ((aux_sym_8265 t N n d a b K _).1 r₁).2.1 u
      have v : O.valuation (q : K) = 1 := by
        have z : (q : K) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
        have w := (aux_sym_4033.AuxNs1218.aux_iff_lem_1892 O z one_ne_zero).2 (by simpa using hO (q : k)⁻¹)
        rw [div_one] at w
        exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) w
      obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos aux_sym_3431.pos)
      have aux_sym_9724 : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos aux_sym_3431.pos).ne'])
      refine ⟨_, Units.mk0 ρ aux_sym_9724 • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
        hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
      rw [map_mul, map_C, ((aux_sym_6199.aux_sym_6299 t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
      exact (((aux_sym_6199.aux_sym_6299 t N _ _).2.2.2.1 d h_step_32418.aux_sym_3079).2.1 ρ _).symm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨j, -, hj⟩ := (aux_sym_6199.aux_sym_6351 t N d).1
    refine Or.inl ⟨h, Set.range (aux_sym_6351 d (aux_sym_6299 h.val (map (algebraMap K (AlgebraicClosure K)) F))), ?_, fun f => ?_⟩
    · rintro _ ⟨β, rfl⟩ α
      rw [hj]
      exact aux_sym_4033.AuxNs1218.aux_lem_2098 _ _ (h3 _)
    · have e₁ : aux_sym_6351 d (map (algebraMap K (AlgebraicClosure K)) F) = aux_sym_10091 (algebraMap K _) (aux_sym_6351 d F) :=
        _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, aux_sym_10091, coeff_map, coeff_map, hj]
      have e₂ : (aux_sym_407 d F).map (map (algebraMap K (AlgebraicClosure K))) = aux_sym_407 d (map (algebraMap K (AlgebraicClosure K)) F) := by
        rw [aux_sym_407, aux_sym_407, e₁, ((aux_sym_6199.gen N K _ (aux_sym_6351 d F)).2.2.2 _ _).1, (aux_sym_6199.field N K _ _).2.1]
      rw [e₂, ← (((aux_sym_8265 t N n d a b _ _).1 h_step_32418).1 h).2]
      exact Iff.rfl
  refine Or.inr ⟨p, m, τ, fun i => f * aux_sym_4033.aux_sym_62 τ i, hp, (aux_sym_5923 k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, aux_sym_10106⟩ := h4 O hO
  obtain ⟨t, c, z, h7, h_step_21241, h_step_256⟩ := (aux_sym_5923 k K p m τ (f * aux_sym_4033.aux_sym_62 τ i)).2 O _ ρ hO h5 (aux_sym_10106 i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(h_step_21241 a e i).1, fun hb => (h_step_21241 a e i).2 ((key O).2 hb)⟩, h_step_256⟩

end aux_sym_7646
