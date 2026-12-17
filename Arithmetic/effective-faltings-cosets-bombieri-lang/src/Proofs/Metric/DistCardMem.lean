module
public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

namespace AuxNs3019.AuxNs1893

open aux_sym_5167.V.aux_sym_7037

private theorem aux_mem_lem_1552 {α : Type} {T : Set α} (hT : 4 < T.encard) :
    ∃ w : Fin 5 → α, Function.Injective w ∧ ∀ j, w j ∈ T := by
  obtain ⟨t, htT, ht⟩ := Set.exists_subset_encard_eq (s := T) (k := 5) (Order.add_one_le_of_lt hT)
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : hfin.toFinset.card = 5 := by
    rw [← ENat.natCast_inj, ← Set.Finite.encard_eq_coe_toFinset_card, ht]; rfl
  let e := hfin.toFinset.equivFin.symm
  refine ⟨fun j => (e (Fin.cast hcard.symm j) : α), fun i j hij => ?_, fun j => htT ?_⟩
  · simpa using e.injective (Subtype.ext hij)
  · exact (Set.Finite.mem_toFinset hfin).1 (e _).2

private theorem AuxNs1289.of_dist_lem_2 {α : Type} [PseudoMetricSpace α] {m n g b : ℕ} {S Γ : Set α}
    {p : Fin m → α} (hp : AuxNs1289 g S p) (f : Fin n ↪ Fin m) (hf : ∀ k, p (f k) ∈ Γ)
    (hgb : g ≤ b) : AuxNs1289 b (S ∩ Γ) (p ∘ f) :=
  ⟨hp.1.comp f.injective, fun k => ⟨hp.2.1 _, hf k⟩, fun _ _ => (hp.2.2 _ _).mono hgb⟩

private theorem AuxNs1615.comp {α : Type} [PseudoMetricSpace α] {m n b : ℕ} {T : Set α}
    {p : Fin m → α} (h : AuxNs1615 b T p) (f : Fin n → Fin m) : AuxNs1615 b T (p ∘ f) :=
  fun z hz k => h z hz (f k)

theorem aux_lem_4696 : auxDef_2176 := by
  intro G G' hGG' h_step_13197 h_step_39849 h_step_44338 h_step_25907 g S p hS hp hp3
  have hG := hGG'.1
  have hb : G g ≤ G' g := hGG'.le (i := 1) le_rfl (by norm_num)
  have h_step_37203 : G (G (G g)) ≤ G' g := hGG'.le (i := 3) le_rfl (by norm_num)
  have h_step_30748 : g ≤ G (G g) := (hG.aux_sym_117 g).le.trans (hG.aux_sym_117 _).le
  rcases h_step_25907 g S p hS hp hp3 with h_step_42453 | ⟨Γ, hΓ, ⟨e, he⟩, hoff⟩
  · exact Or.inr fun z hz i => (h_step_42453 z hz i).mono hb
  by_cases h4 : (S \ Γ).encard ≤ 4
  · exact Or.inl ⟨Γ, hΓ, h4, fun z hz i => (hoff z hz i).mono hb⟩
  obtain ⟨w, hw, h_step_53232⟩ := aux_mem_lem_1552 (not_le.1 h4)
  have h_step_48912 : AuxNs1615 (G g) (Set.range w) p := by
    rintro _ ⟨j, rfl⟩ i
    exact hoff _ (h_step_53232 j) i
  refine Or.inr fun z hz i => ?_
  by_cases h_step_13574 : z ∈ Γ
  swap
  · exact (hoff z ⟨hz, h_step_13574⟩ i).mono hb
  have hon : AuxNs654 (G (G g)) z (p (e 0)) ∧ AuxNs654 (G (G g)) z (p (e 1)) := by
    rcases hΓ with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
    · let f : Fin 2 ↪ Fin 20 := (Fin.castLEEmb (by norm_num)).trans e
      have h := h_step_39849 (G g) S hS a b c hab (p ∘ f) w
        (hp.of_dist_lem_2 f (fun k => he _) (hG.aux_sym_117 g).le) hw h_step_53232 (h_step_48912.comp f) z ⟨hz, h_step_13574⟩
      exact ⟨h 0, h 1⟩
    · have h := h_step_44338 (G g) S hS c r hr (p ∘ e) w (hp.of_dist_lem_2 e he (hG.aux_sym_117 g).le) hw h_step_53232
        (h_step_48912.comp e) z ⟨hz, h_step_13574⟩
      exact ⟨h 0, h 1⟩
  have aux_sym_8036 : p (e 0) ≠ p (e 1) := fun h => by simpa using e.injective (hp.1 h)
  obtain ⟨t, ht⟩ := hS z hz (p i) (hp.2.1 i)
  exact (h_step_13197 (G (G g)) _ _ z (p i) aux_sym_8036 ((hp.2.2 _ _).mono h_step_30748) hon.1 hon.2
    ((hp.2.2 _ _).mono h_step_30748) ((hp.2.2 _ _).mono h_step_30748) ⟨t, by rw [dist_eq_norm, ht]⟩).mono h_step_37203

theorem aux_lem_16818 : auxDef_5844 :=
  fun G G' hL h_step_13197 h_step_39849 h_step_44338 h_step_25907 g S p hS hp hp3 =>
    (aux_lem_4696 G G' hL h_step_13197 h_step_39849 h_step_44338 h_step_25907 g S p hS hp hp3).imp
      (fun ⟨Γ, hΓ, h4, _⟩ => ⟨Γ, hΓ, h4⟩) id

end AuxNs3019.AuxNs1893
