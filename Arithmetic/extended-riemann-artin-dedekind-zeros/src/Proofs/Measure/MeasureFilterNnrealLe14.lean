module

public import Proofs.Measure.MeasureIntegrableTendstoDefs2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4732
open AuxStruct315 aux_sym_7861

variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_3629 {x y : aux_sym_6440 L} {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, x.step a ≤ y.step a) (a : ℝ) :
    x.step a ≤ y.step a := by
  refine aux_lem_27545 y fun b hb => ?_
  obtain ⟨d, h_step_45764, aux_sym_7917, hda⟩ := hD.exists_between hb
  exact (x.anti hda.le).trans ((h d h_step_45764).trans (y.anti aux_sym_7917.le))

theorem aux_lem_21736 {x : aux_sym_6440 L} (hx : (range x.step).Finite) : ∃ a, x.step a = ⊤ := by
  obtain ⟨_, ⟨c, rfl⟩, hmax⟩ := hx.exists_maximal (range_nonempty x.step)
  have hle : ∀ a, x.step a ≤ x.step c := fun a => by
    rcases le_total a c with h | h
    · exact hmax ⟨a, rfl⟩ (x.anti h)
    · exact x.anti h
  refine ⟨c, top_unique ?_⟩
  rw [← x.top]
  exact iSup_le hle

def auxDef_839 (x : aux_sym_6440 L) (S : L) : ℝ := sSup {b | S ≤ x.step b}

theorem aux_le_lem_1138 (x : aux_sym_6440 L) {a : ℝ} (ha : x.step a ≠ ⊥) :
    IsGreatest {b | x.step a ≤ x.step b} (auxDef_839 x (x.step a)) := by
  have hbdd : BddAbove {b | x.step a ≤ x.step b} := by
    by_contra hb
    refine ha (eq_bot_iff.2 ?_)
    rw [← x.bot]
    refine le_iInf fun c => ?_
    obtain ⟨b, hb', hcb⟩ := not_bddAbove_iff.1 hb c
    exact hb'.trans (x.anti hcb.le)
  refine ⟨aux_lem_27545 x fun b hb => ?_, fun b hb => le_csSup hbdd hb⟩
  obtain ⟨c, hc, hbc⟩ := exists_lt_of_lt_csSup (s := {b | x.step a ≤ x.step b})
    ⟨a, show x.step a ≤ x.step a from le_rfl⟩ hb
  exact hc.trans (x.anti hbc.le)

theorem aux_lem_16527 {x : aux_sym_6440 L} (hx : (range x.step).Finite) :
    ∃ B : Finset ℝ, (∃ b ∈ B, x.step b = ⊤) ∧
    ∀ a, x.step a ≠ ⊥ → ∃ b ∈ B, a ≤ b ∧ x.step a ≤ x.step b := by
  obtain ⟨c, hc⟩ := aux_lem_21736 hx
  refine ⟨insert c (hx.toFinset.image (auxDef_839 x)), ⟨c, Finset.mem_insert_self _ _, hc⟩,
    fun a ha => ?_⟩
  have h := aux_le_lem_1138 x ha
  exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hx.mem_toFinset.2 ⟨a, rfl⟩)),
    h.2 (show x.step a ≤ x.step a from le_rfl), h.1⟩

theorem i_sup_le_lem_24 {x : aux_sym_6440 L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) := by
  obtain ⟨B, ⟨c, h_step_30259, hc⟩, hB⟩ := aux_lem_16527 hx
  have hcard : B.card = B.card - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨c, h_step_30259⟩)).symm
  have hr : ∀ b ∈ B, ∃ i, B.orderEmbOfFin hcard i = b := fun b hb => by
    have : b ∈ Set.range (B.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact hb
    exact this
  refine ⟨B.card - 1, B.orderEmbOfFin hcard, (B.orderEmbOfFin hcard).strictMono, ?_, fun a => ?_⟩
  · obtain ⟨j, hj⟩ := hr c h_step_30259
    refine top_unique ?_
    rw [← hc, ← hj]
    exact x.anti ((B.orderEmbOfFin hcard).monotone (Fin.zero_le j))
  · refine le_antisymm ?_ (iSup₂_le fun i hi => x.anti hi)
    by_cases ha : x.step a = ⊥
    · rw [ha]
      exact bot_le
    obtain ⟨b, hb, hab, hle⟩ := hB a ha
    obtain ⟨i, rfl⟩ := hr b hb
    exact hle.trans (le_iSup₂_of_le i hab le_rfl)

end aux_sym_4249.AuxNs4732
