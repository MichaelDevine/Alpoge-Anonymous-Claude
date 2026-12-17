module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule
public import Proofs.Finset.FinsetCardSum30

@[expose] public section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial AuxNs5437

theorem aux_lem_11691 (h_step_37040 : cardDef_41.{u})
    (h_step_206 : mvpolyMatrixIdealDef_2.{u}) (aux_sym_10493 : finsetCardDef_42.{u}) :
    mvpolyMatrixIdealDef_8.{u} := by
  intro ι B _ _ _ _ C 𝔞 d₀ h_step_50472 h_step_5657 hex hloc
  obtain ⟨n₀, hn₀⟩ := h_step_37040 ι B C d₀ hex
  exact ⟨n₀, fun d hd => aux_sym_10493 ι B C d (fun n hn => hn₀ d hd n hn)
    (fun J aux_sym_5952 => h_step_206 ι B C 𝔞 h_step_50472 h_step_5657 hloc J aux_sym_5952 d)⟩

theorem of_card_lem_25 {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B]
    (C : AuxNs5437 ι B) (q : ℕ) (m : ℤ) (hq : Fintype.card ι < q) :
    C.finsetDef_41 0 q m := by
  intro c e hc _ _ _
  have hc0 : c = 0 := by
    funext J
    by_contra aux_sym_5952
    have := hc.card_eq J aux_sym_5952
    have := J.card_le_univ
    omega
  refine ⟨0, 0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hc0, finsetCardSumDef_6, matrixFinsetDef_11]

theorem aux_lem_20525 (huni : ringHomCardDef_2.{0})
    (h_step_31858 : mvpolyMatrixIdealDef_8.{0}) (hpres : mvpolyMatrixIdealDef_11.{0})
    (h_step_49974 : algHomDef_103.{0}) (hbc : mvpolyMatrixIdealDef_12.{0})
    (h_step_17180 : mvpolyMatrixLinearMapDef.{0}) (h_step_31574 : mvpolyLinearMapIdealDef_3.{0})
    (hempty : mvpolyIdealDef_48.{0}) : mvpolyIdealLocalizationDef_6 := by
  intro B ι _ _ _ _ 𝔞 hhom hloc
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, fun B' ν _ _ q m hm => hempty ι B B' ν 𝔞 q m hm⟩
  obtain ⟨C, hrank, h_step_50472, h_step_5657, hex⟩ := hpres ι B 𝔞 hhom
  obtain ⟨n₁, hn₁⟩ := h_step_31858 ι B C 𝔞 0 h_step_50472 h_step_5657 (fun j _ => hex j 0) hloc
  obtain ⟨n₀, hn₀⟩ := huni ι B C
  refine ⟨n₀.toNat, fun B' ν _ _ q m hm => ?_⟩
  apply h_step_31574 ι B B' ν 𝔞 q m
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι → (C.aux_sym_125 (algebraMap B B')).matrixDef_97 j n₁ :=
    fun j hj => h_step_49974 ι B B' C n₁ (Fintype.card ι) (fun j' _ => hex j' n₁) hn₁ j (by omega)
  have h_step_36490 : (C.aux_sym_125 (algebraMap B B')).finsetDef_41 0 q m := by
    rcases le_or_gt q (Fintype.card ι) with hq | hq
    · exact hn₀ B' (algebraMap B B') n₁ hex' m (by omega) q hq
    · exact of_card_lem_25 _ q m hq
  exact h_step_17180 ι B' (C.aux_sym_125 (algebraMap B B')) (𝔞.map (MvPolynomial.map (algebraMap B B')))
    hrank h_step_50472 (hbc ι B B' (algebraMap B B') C 𝔞 h_step_5657) q m h_step_36490

end aux_sym_5167.aux_sym_6953.AuxNs41
