import Proofs.Finset.AlgHomNnrealFinsetEq2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_24555 : auxDef_3597 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  have aux_sym_9003 := S.other β (S.aux_iff_lem_1779.mp hβ)
  refine ⟨fun hg => ?_, fun s s' hs hs' => ?_⟩
  · obtain ⟨y, hy⟩ := approx hC S S.aux_decl_114 (fun δ => δ.2.aux_sym_350) fun _ => 2
    have aux_sym_2778 : ∀ δ ∈ S.aux_decl_114, δ.2.aux_sym_61 (y δ.1) = 1 := fun δ hδ => by
      have p := δ.2.aux_eq_lem_12895 hC.fld_1474
      rcases hy δ hδ with h | h
      · rwa [sub_eq_zero.mp h]
      · rw [← add_sub_cancel δ.2.aux_sym_350 (y δ.1), δ.2.aux_lem_25731 hC (δ.2.aux_ne_zero_lem_266 hC.fld_1474) (by omega), p]
    let y' : ∀ i, S.K i := fun i => if i = (S.aux_sym_2786 β).1 then 0 else y i
    have y2 : ∀ δ ∈ S.aux_decl_114, δ.2.aux_decl_218 0 (y' δ.1) ∧ δ.2.val (y' δ.1) = 0 := fun δ hδ => eq_of_alg_hom_lem_257 hC _ (by
      simp only [y', map_zero, sub_zero]
      split_ifs
      exacts [.inl rfl, .inr (aux_sym_2778 δ hδ).ge])
    have aux_sym_2528 : ∀ δ, M.aux_sym_2528 (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
      rw [AuxStruct121.aux_sym_2528, inv_one, one_smul, hV.aux_lem_22769]
    obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) {(S.aux_sym_2786 β).1} ∅ y'
      (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩)
      (fun γ hγ h1 h2 => S.other γ (S.aux_iff_lem_1779.mp hγ) (h2.trans h1.symm))
      (by
        rintro _ rfl
        rw [hg, Finset.sum_eq_zero fun δ _ => by rw [aux_sym_2528, δ.2.aux_lem_603 hC.aux_sym_7194]]
        norm_num)
      (fun δ hδ => by
        rw [aux_sym_2528, aux_sym_2528, mul_one, mul_one, (y2 δ hδ).2, (y2 _ (S.aux_sym_1375.mpr hδ)).2]
        exact ⟨(y2 δ hδ).1, rfl⟩)
      fun δ _ h => .inl (if_pos (h.resolve_right (Finset.notMem_empty δ)))
    simp only [one_smul, mul_one] at a1 a2
    have aux_sym_6438 : β.2.aux_sym_61 (M.red β.1 a) = 1 := by rw [(a1 _).2, show y' β.1 = y β.1 from if_neg aux_sym_9003.symm, aux_sym_2778 β hβ]
    refine ⟨a, fun x ⟨γ, h1, h2⟩ => ?_, (hV.aux_iff_lem_2068 (a1 _).1).mpr fun h => ?_, aux_sym_6438⟩
    · by_cases hγ : γ ∈ S.aux_decl_114
      exacts [a2 γ hγ x h2, a3 γ hγ (.inl h1) x h2]
    · rw [h, aux_sym_9762.aux_sym_210] at aux_sym_6438
      exact zero_ne_one aux_sym_6438
  have small : ∀ r : Ω, r ≠ 0 → b.1 r < 1 → ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.aux_sym_2786 β).1 g = b.1 r := by
    intro r aux_sym_6612 r1
    obtain ⟨-, -, x1, aux_sym_9368⟩ := K.coord L Ω F t hB X b S M hM β
    have aux_sym_9616 := (iff_of_nnreal_lem_11 ((map_ne_zero (M.v (S.aux_sym_2786 β).1)).mpr fun h => by simp [h] at x1)).mp (aux_sym_9368 hβ).1
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((map_ne_zero b.1).mpr aux_sym_6612)) aux_sym_9616
    have aux_sym_5270 : k ≠ 0 := by
      rintro rfl
      exact r1.not_gt (by simpa using hk)
    obtain ⟨ξ, rfl⟩ := hB.aux_lem_159 r (Nat.pos_of_ne_zero aux_sym_5270)
    rw [map_pow] at hk r1
    obtain ⟨d1, -, d3⟩ := (K.clear L Ω F t hB X b S M hM β).1 ξ
      ⟨(pow_lt_one_iff aux_sym_5270).mp r1, fun _ => lt_of_pow_lt_pow_left₀ k zero_le hk⟩
    exact ⟨_ ^ k, by rw [map_pow, d1, one_pow], by rw [map_pow, map_pow, d3 hβ]⟩
  obtain ⟨g, g1, g2⟩ : ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.aux_sym_2786 β).1 g = b.1 (s' / s) := by
    rcases lt_trichotomy (b.1 (s' / s)) 1 with h | h | h
    · exact small _ (div_ne_zero hs' hs) h
    · exact ⟨1, map_one _, (map_one _).trans h.symm⟩
    · obtain ⟨g, g1, g2⟩ := small (s' / s)⁻¹ (inv_ne_zero (div_ne_zero hs' hs))
        (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
      exact ⟨g⁻¹, by rw [map_inv₀, g1, inv_one], by rw [map_inv₀, g2, map_inv₀, inv_inv]⟩
  exact ⟨s • g, by rw [hV.aux_eq_lem_1998, g1, mul_one], by rw [hV.aux_eq_lem_1998, g2, ← map_mul, mul_div_cancel₀ _ hs]⟩

end aux_sym_5167.AuxNs6291.AuxNs2339
