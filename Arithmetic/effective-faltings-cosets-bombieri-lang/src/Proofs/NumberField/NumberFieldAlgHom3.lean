import Proofs.NumberField.NumberFieldMvpolyPolyEqZero4
import Proofs.NumberField.NumberFieldMatrixFinrankNeZero4

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

open NumberField AuxNs237

theorem aux_lem_31632 {β S : ℕ → ℕ} (s : ∀ n, AuxNs1695 (β n) n (S n)) :
    numberFieldFinrankDef_71 β (fun n => (auxDef_9525 (β n) (S n)).factorial) fun n k =>
      auxDef_13999 (β n) n (S n) k := by
  intro K _ n A k R ζ hn hd aux_sym_8326 ⟨d₂, good⟩ k₀ dvd root
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) aux_sym_8326
  have : NeZero (aux_sym_608 (auxDef_10826 A) k) :=
    ⟨by unfold aux_sym_608 auxDef_1742; positivity⟩
  obtain ⟨e, he⟩ := ring_hom_complex_iff_lem.1 root
  obtain ⟨F⟩ := ((aux_lem_23764 K).2 A e).1
  obtain ⟨χ, hχ⟩ := (aux_lem_23764 K).1
  obtain ⟨_, hE, inv⟩ := (s n).aux_sym_7840 K A e _ F d₁ d₂ hK good χ hχ
  obtain ⟨Y, cover⟩ := F.aux_lem_19667 hχ hE (Nat.factorial_ne_zero _) inv
  beta_reduce at dvd ⊢
  generalize (auxDef_9525 (β n) (S n)).factorial = q at *
  obtain ⟨j, hj⟩ : q ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : aux_sym_280 (auxDef_10826 A) k (AuxNs3789 A (e.comp (algebraMap K aux_sym_7787)))
    (ringHomSubgroupDef (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := (s n).aux_sym_6539 (auxDef_9565 (β n) k) K A e _ F d₁ d₂ hK good _
    (auxDef_9565 (auxDef_10826 A) k) X (by unfold auxDef_9565 auxDef_1742; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (aux_le_lem_9293 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, h_step_31642, classes, table⟩ :=
    eq_zero_of_finrank_complex_lem (X := X) aux_lem_23764 aux_lem_28313
    aux_lem_24394 aux_lem_12097 cover d₂ hn hK.1 ((aux_lem_26626 K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans aux_sym_8326))
    ⟨le_rfl, good⟩ c₀ h low rfl rfl
  simp only [auxDef_13999]
  refine ⟨m, C, valid, small, h_step_31642, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he,
    X.aux_sym_5808,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, aux_eq_lem_14980, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end AuxNs4304.AuxNs2639
