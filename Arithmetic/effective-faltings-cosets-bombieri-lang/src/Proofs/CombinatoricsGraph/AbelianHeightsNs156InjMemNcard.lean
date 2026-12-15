module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open Arithmetic2.V.EffectiveForm

private theorem inj_mem_of_ncard_lem_2 {α : Type} {T : Set α} (hT : 4 < T.encard) :
    ∃ w : Fin 5 → α, Function.Injective w ∧ ∀ j, w j ∈ T := by
  obtain ⟨t, htT, ht⟩ := Set.exists_subset_encard_eq (s := T) (k := 5) (Order.add_one_le_of_lt hT)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : hfin.toFinset.card = 5 := by
    rw [← ENat.natCast_inj, ← Set.Finite.encard_eq_coe_toFinset_card, ht]; rfl
  let e := hfin.toFinset.equivFin.symm
  refine ⟨fun j => (e (Fin.cast hcard.symm j) : α), fun i j hij => ?_, fun j => htT ?_⟩
  · simpa using e.injective (Subtype.ext hij)
  · exact (Set.Finite.mem_toFinset hfin).1 (e _).2

private theorem CombinatoricsGraphNs176.combinatorics_graph_prop_lem_24 {α : Type} [PseudoMetricSpace α] {m n g b : ℕ} {S Γ : Set α}
    {p : Fin m → α} (hp : CombinatoricsGraphNs176 g S p) (f : Fin n ↪ Fin m) (hf : ∀ k, p (f k) ∈ Γ)
    (hgb : g ≤ b) : CombinatoricsGraphNs176 b (S ∩ Γ) (p ∘ f) :=
  ⟨hp.1.comp f.injective, fun k => ⟨hp.2.1 _, hf k⟩, fun _ _ => (hp.2.2 _ _).mono hgb⟩

private theorem TensorLiouvilleNs52.comp {α : Type} [PseudoMetricSpace α] {m n b : ℕ} {T : Set α}
    {p : Fin m → α} (h : TensorLiouvilleNs52 b T p) (f : Fin n → Fin m) : TensorLiouvilleNs52 b T (p ∘ f) :=
  fun z hz k => h z hz (f k)

theorem combinatorics_graph_eq_lem_790 : IsAbelianHeightsEqPred168 := by
  intro G G' hGG' h_step_hyp_14954 h_step_hyp_45128 h_step_hyp_50098 h_mem_hyp_2010 g S p hS hp hp3
  have hG := hGG'.1
  have hb : G g ≤ G' g := hGG'.le (i := 1) le_rfl (by norm_num)
  have h_step_hyp_42180 : G (G (G g)) ≤ G' g := hGG'.le (i := 3) le_rfl (by norm_num)
  have h_le_hyp_8576 : g ≤ G (G g) := (hG.core_arithmetic_le_lem_36 g).le.trans (hG.core_arithmetic_le_lem_36 _).le
  rcases h_mem_hyp_2010 g S p hS hp hp3 with h_step_hyp_47996 | ⟨Γ, hΓ, ⟨e, he⟩, hoff⟩
  · exact Or.inr fun z hz i => (h_step_hyp_47996 z hz i).mono hb
  by_cases h4 : (S \ Γ).encard ≤ 4
  · exact Or.inl ⟨Γ, hΓ, h4, fun z hz i => (hoff z hz i).mono hb⟩
  obtain ⟨w, hw, h_step_hyp_60128⟩ := inj_mem_of_ncard_lem_2 (not_le.1 h4)
  have h_step_hyp_55238 : TensorLiouvilleNs52 (G g) (Set.range w) p := by
    rintro _ ⟨j, rfl⟩ i
    exact hoff _ (h_step_hyp_60128 j) i
  refine Or.inr fun z hz i => ?_
  by_cases h_mem_hyp_1094 : z ∈ Γ
  swap
  · exact (hoff z ⟨hz, h_mem_hyp_1094⟩ i).mono hb
  have hon : AbelianHeightsFieldNs (G (G g)) z (p (e 0)) ∧ AbelianHeightsFieldNs (G (G g)) z (p (e 1)) := by
    rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
    · let f : Fin 2 ↪ Fin 20 := (Fin.castLEEmb (by norm_num)).trans e
      have h := h_step_hyp_45128 (G g) S hS a b c hab (p ∘ f) w
        (hp.combinatorics_graph_prop_lem_24 f (fun k => he _) (hG.core_arithmetic_le_lem_36 g).le) hw h_step_hyp_60128 (h_step_hyp_55238.comp f) z ⟨hz, h_mem_hyp_1094⟩
      exact ⟨h 0, h 1⟩
    · have h := h_step_hyp_50098 (G g) S hS c r hr (p ∘ e) w (hp.combinatorics_graph_prop_lem_24 e he (hG.core_arithmetic_le_lem_36 g).le) hw h_step_hyp_60128
        (h_step_hyp_55238.comp e) z ⟨hz, h_mem_hyp_1094⟩
      exact ⟨h 0, h 1⟩
  have coeff_ne_zero_of_val_lem : p (e 0) ≠ p (e 1) := fun h => by simpa using e.injective (hp.1 h)
  obtain ⟨t, ht⟩ := hS z hz (p i) (hp.2.1 i)
  exact (h_step_hyp_14954 (G (G g)) _ _ z (p i) coeff_ne_zero_of_val_lem ((hp.2.2 _ _).mono h_le_hyp_8576) hon.1 hon.2
    ((hp.2.2 _ _).mono h_le_hyp_8576) ((hp.2.2 _ _).mono h_le_hyp_8576) ⟨t, by rw [dist_eq_norm, ht]⟩).mono h_step_hyp_42180

theorem combinatorics_graph_eq_lem_3082 : IsAbelianHeightsEqPred506 :=
  fun G G' hL h_step_hyp_14954 h_step_hyp_45128 h_step_hyp_50098 h_mem_hyp_2010 g S p hS hp hp3 =>
    (combinatorics_graph_eq_lem_790 G G' hL h_step_hyp_14954 h_step_hyp_45128 h_step_hyp_50098 h_mem_hyp_2010 g S p hS hp hp3).imp
      (fun ⟨Γ, hΓ, h4, _⟩ => ⟨Γ, hΓ, h4⟩) id

end Corollaries.AbelianHeightsNs156
