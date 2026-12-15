module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open CombinatoricsGraphNs262

variable {P : Type} {Φ : P → P} {β : P}

private theorem combinatorics_graph_prop_lem_564 {i : ℕ} {x : P} (h : CombinatoricsGraphNs644 Φ β i (Φ x)) :
    CombinatoricsGraphNs644 Φ β (i + 1) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rwa [Function.iterate_succ_apply], fun s hs => ?_, fun k hk => h3 (k + 1) ?_⟩
  · cases s with
    | zero =>
      intro hx
      exact h3 1 (by simp [← hx])
    | succ s =>
      rw [Function.iterate_succ_apply]
      exact h2 s (by omega)
  · rw [Function.iterate_succ_apply', hk]

private theorem zmod_eq_lem_874 {i j : ℕ} {p : P} (hi : CombinatoricsGraphNs644 Φ β i p)
    (hj : CombinatoricsGraphNs644 Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem combinatorics_graph_exists_lem_232 {x : P} {n : ℕ} (hn : Φ^[n] x = β)
    (hx : ∀ k, Φ^[k] β ≠ x) : ∃ i ≤ n, CombinatoricsGraphNs644 Φ β i x := by
  classical
  have hex : ∃ n, Φ^[n] x = β := ⟨n, hn⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hn, Nat.find_spec hex, fun s hs => Nat.find_min hex hs,
    hx⟩

private theorem combinatorics_graph_exists_lem_504 {k a : ℕ} (hper : Φ^[k + 1] β = β)
    (h : ¬ IsCombinatoricsGraphEqPred2 Φ (Φ^[a] β)) : ∃ x, Φ x = Φ^[a] β ∧ ∀ c, Φ^[c] β ≠ x := by
  have back : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
    intro c
    rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
      Function.iterate_add_apply, hper]
  simp only [IsCombinatoricsGraphEqPred2, not_forall] at h
  obtain ⟨x, x', hx, hx', coeff_ne_zero_of_val_lem⟩ := h
  by_contra H
  push Not at H
  obtain ⟨b, rfl⟩ := H x hx
  obtain ⟨c, rfl⟩ := H x' hx'
  rw [← Function.iterate_succ_apply' Φ b] at hx
  rw [← Function.iterate_succ_apply' Φ c] at hx'
  exact coeff_ne_zero_of_val_lem (by rw [← back b, ← back c, hx, hx'])

private theorem combinatorics_graph_exists_lem_352 {k a j : ℕ} (hper : Φ^[k + 1] β = β)
    (hj : Φ^[j] (Φ^[a] β) = β) (h : ¬ IsCombinatoricsGraphEqPred2 Φ (Φ^[a] β)) :
    ∃ i ≤ j + 1, ∃ p, CombinatoricsGraphNs644 Φ β i p := by
  obtain ⟨x, hx, hoff⟩ := combinatorics_graph_exists_lem_504 hper h
  obtain ⟨i, hi, hp⟩ := combinatorics_graph_exists_lem_232
    (by rw [Function.iterate_succ_apply, hx, hj] : Φ^[j + 1] x = β) hoff
  exact ⟨i, hi, x, hp⟩

private theorem combinatorics_graph_exists_of_surj_lem (hsurj : Function.Surjective Φ)
    (h_le_hyp_5046 : ∀ y₁ y₂ y₃, IsCombinatoricsGraphEqPred2 Φ y₁ → IsCombinatoricsGraphEqPred2 Φ y₂ → IsCombinatoricsGraphEqPred2 Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_norm_le_hyp_172 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i ≤ 3, ∃ p, CombinatoricsGraphNs644 Φ β i p := by
  by_cases hp : ∃ k, Φ^[k + 1] β = β
  swap
  · push Not at hp
    obtain ⟨x, hx⟩ := hsurj β
    obtain ⟨i, hi, hxi⟩ := combinatorics_graph_exists_lem_232 (n := 1) hx
      fun c hc => hp c (by rw [Function.iterate_succ_apply', hc, hx])
    exact ⟨i, by omega, x, hxi⟩
  obtain ⟨k, hper⟩ := hp
  by_contra H
  have one : ∀ a j, j ≤ 2 → Φ^[j] (Φ^[a] β) = β → IsCombinatoricsGraphEqPred2 Φ (Φ^[a] β) := by
    intro a j hj hβ
    by_contra h
    obtain ⟨i, hi, p, hp⟩ := combinatorics_graph_exists_lem_352 hper hβ h
    exact H ⟨i, by omega, p, hp⟩
  by_cases h2 : Φ^[2] β = β
  · obtain ⟨γ, hγ, coeff_ne_zero_of_val_lem⟩ := h_norm_le_hyp_172
    have hγ' : Φ γ = Φ β := one 0 0 (by norm_num) rfl (Φ γ) (Φ β) hγ h2
    exact coeff_ne_zero_of_val_lem (one 1 1 (by norm_num) h2 γ β hγ' rfl)
  have matrix_linear_eq_lem_13028 : Φ^[1] (Φ^[k] β) = β := by
    rwa [← Function.iterate_add_apply, add_comm]
  have hz2 : Φ^[2] (Φ^[k + k] β) = β := by
    rw [← Function.iterate_add_apply, show 2 + (k + k) = (k + 1) + (k + 1) by omega,
      Function.iterate_add_apply, hper, hper]
  have matrix_linear_le_lem_662 : Φ^[0] β ≠ Φ^[k] β := fun h =>
    h2 (Function.iterate_fixed (by rw [← h] at matrix_linear_eq_lem_13028; exact matrix_linear_eq_lem_13028) 2)
  have h_ne_hyp_266 : Φ^[0] β ≠ Φ^[k + k] β := fun h => h2 (by rw [← h] at hz2; exact hz2)
  have h12 : Φ^[k] β ≠ Φ^[k + k] β := by
    intro h
    have e : Φ^[1] (Φ^[k + k] β) = Φ^[k] β := by
      rw [← Function.iterate_add_apply, show 1 + (k + k) = k + (k + 1) by omega,
        Function.iterate_add_apply, hper]
    rw [← h, matrix_linear_eq_lem_13028] at e
    exact matrix_linear_le_lem_662 e
  exact h_le_hyp_5046 _ _ _ (one 0 0 (by norm_num) rfl) (one k 1 (by norm_num) matrix_linear_eq_lem_13028)
    (one (k + k) 2 le_rfl hz2) matrix_linear_le_lem_662 h_ne_hyp_266 h12

private theorem card_le_of_surj_lem_2 (hsurj : Function.Surjective Φ) {i : ℕ} (S : Finset P)
    (hS : ∀ p ∈ S, CombinatoricsGraphNs644 Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', CombinatoricsGraphNs644 Φ β (i + 1) p) ∧ S.card ≤ S'.card ∧
      ((∀ p ∈ S, ¬ IsCombinatoricsGraphEqPred2 Φ p) → 2 * S.card ≤ S'.card) := by
  classical
  have : ∀ y, ∃ a b, Φ a = y ∧ Φ b = y ∧ (¬ IsCombinatoricsGraphEqPred2 Φ y → a ≠ b) := by
    intro y
    by_cases h : IsCombinatoricsGraphEqPred2 Φ y
    · obtain ⟨a, ha⟩ := hsurj y
      exact ⟨a, a, ha, ha, fun h' => (h' h).elim⟩
    · simp only [IsCombinatoricsGraphEqPred2, not_forall] at h
      obtain ⟨a, b, ha, hb, hab⟩ := h
      exact ⟨a, b, ha, hb, fun _ => hab⟩
  choose a b hab using this
  have mvpoly_poly_coeff_eq_lem_106 : ∀ y, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y).1, (hab y).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_, fun h => ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact combinatorics_graph_prop_lem_564 (by rw [mvpoly_poly_coeff_eq_lem_106 y p hp]; exact hS y hy)
  · have hsub : S ⊆ (S.biUnion fun y => {a y, b y}).image Φ := fun y hy =>
      Finset.mem_image.2 ⟨a y, Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, (hab y).1⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · rw [Finset.card_biUnion,
      Finset.sum_congr rfl fun y hy => Finset.card_pair ((hab y).2.2 (h y hy)),
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y _ y' _ coeff_ne_zero_of_val_lem
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact coeff_ne_zero_of_val_lem ((mvpoly_poly_coeff_eq_lem_106 y x hx).symm.trans (mvpoly_poly_coeff_eq_lem_106 y' x hx'))

theorem combinatorics_graph_eq_lem_1284 : SurjCardStruct2 := by
  intro P Φ β hsurj h_le_hyp_5046 h_norm_le_hyp_172 D
  classical
  obtain ⟨i₀, hi₀, p, hp⟩ := combinatorics_graph_exists_of_surj_lem hsurj h_le_hyp_5046 h_norm_le_hyp_172
  let schemes_curves_prop_lem_1272 : ℕ → Prop := fun j => ∃ q, CombinatoricsGraphNs644 Φ β (i₀ + j) q ∧ IsCombinatoricsGraphEqPred2 Φ q
  have h_finrank_le_hyp_142 : ∀ k, ∃ S : Finset P, (∀ q ∈ S, CombinatoricsGraphNs644 Φ β (i₀ + k) q) ∧ 1 ≤ S.card ∧
      k + 1 ≤ S.card + ((Finset.range k).filter schemes_curves_prop_lem_1272).card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, h1, hc⟩ := ih
      obtain ⟨S', hS', hle, h2⟩ := card_le_of_surj_lem_2 hsurj S hS
      refine ⟨S', hS', h1.trans hle, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hb : schemes_curves_prop_lem_1272 k
      · simp only [hb, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · simp only [hb, ↓reduceIte]
        have := h2 fun q hq h => hb ⟨q, hS q hq, h⟩
        omega
  have h_step_hyp_23802 : ((Finset.range (D + 1)).filter schemes_curves_prop_lem_1272).card ≤ 2 := by
    by_contra H
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1
      (by omega : 2 < ((Finset.range (D + 1)).filter schemes_curves_prop_lem_1272).card)
    obtain ⟨matrix_linear_prop_lem_860, hqa, matrixLinearDef_96⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨artin_galois_exists_lem_488, hqb, ub⟩ := (Finset.mem_filter.1 hb).2
    obtain ⟨qc, hqc, IsSubmoduleAbsExistsPred82⟩ := (Finset.mem_filter.1 hc).2
    refine h_le_hyp_5046 matrix_linear_prop_lem_860 artin_galois_exists_lem_488 qc matrixLinearDef_96 ub IsSubmoduleAbsExistsPred82 ?_ ?_ ?_ <;> rintro rfl
    · have := zmod_eq_lem_874 hqa hqb
      omega
    · have := zmod_eq_lem_874 hqa hqc
      omega
    · have := zmod_eq_lem_874 hqb hqc
      omega
  obtain ⟨S, hS, -, hc⟩ := h_finrank_le_hyp_142 (D + 1)
  exact ⟨i₀ + (D + 1), by omega, S, hS, by omega⟩

end Corollaries.AbelianHeightsNs156
