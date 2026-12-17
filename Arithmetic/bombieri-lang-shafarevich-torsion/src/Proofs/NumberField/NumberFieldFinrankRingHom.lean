import Proofs.NumberField.NumberFieldMatrixFinrankLe11
import Proofs.Computability.Computable6

namespace AuxNs4304.AuxNs237

open SchemeGaloisNs NumberField Module

theorem AuxNs1695.aux_decl_408 {β n S : ℕ} (s : AuxNs1695 β n S) : aux_sym_388 β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ)
  have key (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (hd : finrank ℚ K ≤ min β n) (aux_sym_8326 : (discr K).natAbs ≤ n)
      (good : auxDef_3244 β n A) (F : AuxNs4899 A e (dim A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (aux_lem_23764 K).1
    have ⟨_, hE, inv⟩ := s.aux_sym_7840 K A e _ F d₁ good.1 ⟨d₃, aux_sym_8326⟩ good.2 χ hχ
    show ∃ X, F.AuxNs151 X ∧ _ from (F.aux_lem_19667 hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.aux_sym_6539 (auxDef_9565 β (auxDef_9525 β S).factorial) K A e _ F d₁ good.1 ⟨d₃, aux_sym_8326⟩ good.2 _
        (auxDef_9565 (dim A) (auxDef_9525 β S).factorial) X (by unfold auxDef_9565 auxDef_1742; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (aux_le_lem_9293 (by positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.aux_sym_7840, fun K _ A hd aux_sym_8326 good => ?_, fun K _ A hn hd aux_sym_8326 good => ?_, s.aux_decl_356⟩
  all_goals
    obtain ⟨F⟩ := ((aux_lem_23764 K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd aux_sym_8326 good F
  · unfold auxDef_12437
    exact cover.le_of_finrank_ring_hom_lem_5 aux_lem_23764 aux_lem_28313 good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ := aux_lem_11746 aux_lem_23764 aux_lem_28313 aux_lem_24394 aux_lem_12097 cover good.1 hn
      (le_min_iff.1 hd).2 ((aux_lem_26626 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans aux_sym_8326)) ⟨le_rfl, good.2⟩ c₀ h low rfl rfl
    simp only [auxDef_13821]
    exact ⟨m, C, p, q, u⟩

theorem aux_lem_29918 (b S : ℕ) : 9 ∣ (auxDef_9525 b S).factorial := by
  unfold auxDef_9525 auxDef_3869 auxDef_2535
  generalize auxDef_3089 _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem aux_lem_4666 : auxDef_10899 := fun e _ h _ _ _ p =>
  (aux_sym_10555 (aux_lem_26885 h) (aux_lem_14773 e) p).aux_decl_408

end AuxNs4304.AuxNs237
