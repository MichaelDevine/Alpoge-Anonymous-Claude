import Proofs.Valuation.ValuationPolyLocalRingIff2

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2048
open IsLocalRing Polynomial aux_sym_6463.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem aux_eq_lem_1169 {S : Set L} {U : ValuationSubring L} (h : (U : Set L) = S) : aux_decl_443 S = U := by
  have e : ∃ U : ValuationSubring L, (U : Set L) = S := ⟨U, h⟩
  rw [aux_decl_443, dif_pos e]; exact SetLike.coe_injective (e.choose_spec.trans h.symm)

theorem aux_iff_lem_1523 (b : AuxNs364 L W) : ∃ U : ValuationSubring L, b.ring = U ∧ ∀ x,
    (x ∈ U ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) ≤ 1) ∧
      (U.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) < 1) := by
  obtain ⟨V, P⟩ := b
  obtain ⟨U, hU⟩ := aux_sym_7432 V.V (residue V.V) (fun a ha => by
      rw [← V.aux_eq_lem_15568, V.aux_lem_5454 a.2, aux_iff_lem_60]; exact ⟨a.2, .inr ha⟩) P.1
  have hm : ∀ x, (x ∈ U ↔ x ∈ V.V ∧ P.1 (V.aux_sym_27 x) ≤ 1) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.aux_eq_lem_3681 h]⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [V.aux_eq_lem_3681 h] at h'⟩⟩
  refine ⟨U, aux_eq_lem_1169 (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.aux_eq_lem_3681 h]⟩,
    fun ⟨h, h'⟩ => ⟨h, by rwa [V.aux_eq_lem_3681 h] at h'⟩⟩

theorem aux_iff_lem_2079 [IsAlgClosed (ResidueField W)] (b : AuxNs364 L W) [aux_sym_6047 (ResidueField W) b.1.auxDef_206] :
    AuxNs4698 W b.ring ∧ ∀ x, ¬ AuxNs3684 K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) < 1) := by
  obtain ⟨U, hb, hU⟩ := aux_iff_lem_1523 b
  rw [hb]
  refine ⟨fun a => ⟨fun h => (b.1.above a).1 ((hU _).1.1 h).1, fun h => ?_⟩,
    fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · lift a to W using h
    refine (hU _).1.2 ⟨(b.1.above a).2 a.2, ?_⟩
    rw [b.1.aux_sym_4371]; exact alg_hom_le_lem_19 b.2 _
  · obtain ⟨hxV, hxP⟩ := (hU x).1.1 hx
    obtain ⟨a, ha⟩ := residue_surjective (b.2.ev (b.1.aux_sym_27 x))
    have h_step_34449 := (b.1.above a).2 a.2
    have hlt : U.valuation (x - algebraMap K L a) < 1 := by
      refine (hU _).2.2 ⟨sub_mem hxV h_step_34449, ?_⟩
      rw [b.1.aux_eq_lem_5028 hxV h_step_34449, b.1.aux_sym_4371, ha]; exact b.2.aux_lem_12156 hxP
    exact absurd (hm a) (not_le.2 hlt)

theorem aux_iff_lem_78 [IsAlgClosed K] [aux_sym_6047 K L] (Q : aux_sym_360 K L) : ∃ U : ValuationSubring L, aux_sym_4787 W Q = U ∧ ∀ x,
    (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
      (U.valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨φ, hφ⟩ := Q.aux_eq_lem_7928
  obtain ⟨U, hU⟩ := aux_sym_7432 Q.1.valuationSubring φ (fun a ha => by
      rw [hφ, Q.aux_iff_lem_914 ((Valuation.mem_valuationSubring_iff _ _).1 a.2)]
      have h1 : 1 < Q.1 (a : L)⁻¹ := not_le.1 fun h => ha ((Valuation.mem_valuationSubring_iff _ _).2 h)
      rw [map_inv₀] at h1
      rcases eq_or_ne (Q.1 a) 0 with h0 | h0
      · rw [h0]; exact zero_lt_one
      · exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h1) W.valuation
  have hm : ∀ x, (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff] at h'⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff]⟩⟩
  refine ⟨U, aux_eq_lem_1169 (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ] at h'⟩, fun ⟨h, h'⟩ => ⟨h, by rwa [hφ]⟩⟩

theorem aux_iff_lem_2021 [IsAlgClosed K] [aux_sym_6047 K L] (Q : aux_sym_360 K L) : AuxNs4698 W (aux_sym_4787 W Q) ∧ ∀ x, ¬ AuxNs3684 K (aux_sym_4787 W Q) x ∧
    (x ∈ aux_sym_4787 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((aux_sym_4787 W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨U, hs, hU⟩ := aux_iff_lem_78 (W := W) Q
  rw [hs]
  refine ⟨fun a => ?_, fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · rw [(hU _).1, Q.aux_sym_4299 (f := algebraMap K L a) (a := a) (by simp)]
    exact ⟨fun h => h.2, fun h => ⟨alg_hom_le_lem_19 Q a, h⟩⟩
  · obtain ⟨hxQ, -⟩ := (hU x).1.1 hx
    have hlt : U.valuation (x - algebraMap K L (Q.ev x)) < 1 := by
      refine (hU _).2.2 ⟨(Q.aux_lem_12156 hxQ).le, ?_⟩
      rw [(Q.aux_iff_lem_914 (Q.aux_lem_12156 hxQ).le).2 (Q.aux_lem_12156 hxQ), map_zero]; exact zero_lt_one
    exact absurd (hm _) (not_le.2 hlt)

end aux_sym_5167.AuxNs99.AuxNs2048
