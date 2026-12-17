module
public import Proofs.NumberField.NumberFieldMvpolyPoly91

@[expose] public section

namespace AuxNs3019.AuxNs1893

open FinsetCardNs4

variable {P : Type} {Φ : P → P} {β : P}

private theorem aux_lem_12408 {i : ℕ} {x : P} (h : AuxNs4054 Φ β i (Φ x)) :
    AuxNs4054 Φ β (i + 1) x := by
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

private theorem aux_lem_25330 {i j : ℕ} {p : P} (hi : AuxNs4054 Φ β i p)
    (hj : AuxNs4054 Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem aux_le_lem_5308 {x : P} {n : ℕ} (hn : Φ^[n] x = β)
    (hx : ∀ k, Φ^[k] β ≠ x) : ∃ i ≤ n, AuxNs4054 Φ β i x := by
  classical
  have hex : ∃ n, Φ^[n] x = β := ⟨n, hn⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hn, Nat.find_spec hex, fun s hs => Nat.find_min hex hs,
    hx⟩

private theorem aux_ne_lem_257 {k a : ℕ} (hper : Φ^[k + 1] β = β)
    (h : ¬ auxDef_2647 Φ (Φ^[a] β)) : ∃ x, Φ x = Φ^[a] β ∧ ∀ c, Φ^[c] β ≠ x := by
  have back : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
    intro c
    rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
      Function.iterate_add_apply, hper]
  simp only [auxDef_2647, not_forall] at h
  obtain ⟨x, x', hx, hx', aux_sym_8036⟩ := h
  by_contra H
  push Not at H
  obtain ⟨b, rfl⟩ := H x hx
  obtain ⟨c, rfl⟩ := H x' hx'
  rw [← Function.iterate_succ_apply' Φ b] at hx
  rw [← Function.iterate_succ_apply' Φ c] at hx'
  exact aux_sym_8036 (by rw [← back b, ← back c, hx, hx'])

private theorem aux_le_lem_7500 {k a j : ℕ} (hper : Φ^[k + 1] β = β)
    (hj : Φ^[j] (Φ^[a] β) = β) (h : ¬ auxDef_2647 Φ (Φ^[a] β)) :
    ∃ i ≤ j + 1, ∃ p, AuxNs4054 Φ β i p := by
  obtain ⟨x, hx, hoff⟩ := aux_ne_lem_257 hper h
  obtain ⟨i, hi, hp⟩ := aux_le_lem_5308
    (by rw [Function.iterate_succ_apply, hx, hj] : Φ^[j + 1] x = β) hoff
  exact ⟨i, hi, x, hp⟩

private theorem aux_le_lem_2149 (hsurj : Function.Surjective Φ)
    (h_step_18168 : ∀ y₁ y₂ y₃, auxDef_2647 Φ y₁ → auxDef_2647 Φ y₂ → auxDef_2647 Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_step_54295 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i ≤ 3, ∃ p, AuxNs4054 Φ β i p := by
  by_cases hp : ∃ k, Φ^[k + 1] β = β
  swap
  · push Not at hp
    obtain ⟨x, hx⟩ := hsurj β
    obtain ⟨i, hi, hxi⟩ := aux_le_lem_5308 (n := 1) hx
      fun c hc => hp c (by rw [Function.iterate_succ_apply', hc, hx])
    exact ⟨i, by omega, x, hxi⟩
  obtain ⟨k, hper⟩ := hp
  by_contra H
  have one : ∀ a j, j ≤ 2 → Φ^[j] (Φ^[a] β) = β → auxDef_2647 Φ (Φ^[a] β) := by
    intro a j hj hβ
    by_contra h
    obtain ⟨i, hi, p, hp⟩ := aux_le_lem_7500 hper hβ h
    exact H ⟨i, by omega, p, hp⟩
  by_cases h2 : Φ^[2] β = β
  · obtain ⟨γ, hγ, aux_sym_8036⟩ := h_step_54295
    have hγ' : Φ γ = Φ β := one 0 0 (by norm_num) rfl (Φ γ) (Φ β) hγ h2
    exact aux_sym_8036 (one 1 1 (by norm_num) h2 γ β hγ' rfl)
  have aux_sym_10234 : Φ^[1] (Φ^[k] β) = β := by
    rwa [← Function.iterate_add_apply, add_comm]
  have hz2 : Φ^[2] (Φ^[k + k] β) = β := by
    rw [← Function.iterate_add_apply, show 2 + (k + k) = (k + 1) + (k + 1) by omega,
      Function.iterate_add_apply, hper, hper]
  have aux_sym_3145 : Φ^[0] β ≠ Φ^[k] β := fun h =>
    h2 (Function.iterate_fixed (by rw [← h] at aux_sym_10234; exact aux_sym_10234) 2)
  have h_step_32407 : Φ^[0] β ≠ Φ^[k + k] β := fun h => h2 (by rw [← h] at hz2; exact hz2)
  have h12 : Φ^[k] β ≠ Φ^[k + k] β := by
    intro h
    have e : Φ^[1] (Φ^[k + k] β) = Φ^[k] β := by
      rw [← Function.iterate_add_apply, show 1 + (k + k) = k + (k + 1) by omega,
        Function.iterate_add_apply, hper]
    rw [← h, aux_sym_10234] at e
    exact aux_sym_3145 e
  exact h_step_18168 _ _ _ (one 0 0 (by norm_num) rfl) (one k 1 (by norm_num) aux_sym_10234)
    (one (k + k) 2 le_rfl hz2) aux_sym_3145 h_step_32407 h12

private theorem finset_card_le_lem_34 (hsurj : Function.Surjective Φ) {i : ℕ} (S : Finset P)
    (hS : ∀ p ∈ S, AuxNs4054 Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', AuxNs4054 Φ β (i + 1) p) ∧ S.card ≤ S'.card ∧
      ((∀ p ∈ S, ¬ auxDef_2647 Φ p) → 2 * S.card ≤ S'.card) := by
  classical
  have : ∀ y, ∃ a b, Φ a = y ∧ Φ b = y ∧ (¬ auxDef_2647 Φ y → a ≠ b) := by
    intro y
    by_cases h : auxDef_2647 Φ y
    · obtain ⟨a, ha⟩ := hsurj y
      exact ⟨a, a, ha, ha, fun h' => (h' h).elim⟩
    · simp only [auxDef_2647, not_forall] at h
      obtain ⟨a, b, ha, hb, hab⟩ := h
      exact ⟨a, b, ha, hb, fun _ => hab⟩
  choose a b hab using this
  have aux_sym_5060 : ∀ y, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y).1, (hab y).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_, fun h => ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact aux_lem_12408 (by rw [aux_sym_5060 y p hp]; exact hS y hy)
  · have hsub : S ⊆ (S.biUnion fun y => {a y, b y}).image Φ := fun y hy =>
      Finset.mem_image.2 ⟨a y, Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, (hab y).1⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · rw [Finset.card_biUnion,
      Finset.sum_congr rfl fun y hy => Finset.card_pair ((hab y).2.2 (h y hy)),
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y _ y' _ aux_sym_8036
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact aux_sym_8036 ((aux_sym_5060 y x hx).symm.trans (aux_sym_5060 y' x hx'))

theorem aux_lem_7487 : finsetCardDef_86 := by
  intro P Φ β hsurj h_step_18168 h_step_54295 D
  classical
  obtain ⟨i₀, hi₀, p, hp⟩ := aux_le_lem_2149 hsurj h_step_18168 h_step_54295
  let aux_sym_8494 : ℕ → Prop := fun j => ∃ q, AuxNs4054 Φ β (i₀ + j) q ∧ auxDef_2647 Φ q
  have h_step_47766 : ∀ k, ∃ S : Finset P, (∀ q ∈ S, AuxNs4054 Φ β (i₀ + k) q) ∧ 1 ≤ S.card ∧
      k + 1 ≤ S.card + ((Finset.range k).filter aux_sym_8494).card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, h1, hc⟩ := ih
      obtain ⟨S', hS', hle, h2⟩ := finset_card_le_lem_34 hsurj S hS
      refine ⟨S', hS', h1.trans hle, ?_⟩
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hb : aux_sym_8494 k
      · simp only [hb, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · simp only [hb, ↓reduceIte]
        have := h2 fun q hq h => hb ⟨q, hS q hq, h⟩
        omega
  have h_step_21078 : ((Finset.range (D + 1)).filter aux_sym_8494).card ≤ 2 := by
    by_contra H
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1
      (by omega : 2 < ((Finset.range (D + 1)).filter aux_sym_8494).card)
    obtain ⟨aux_sym_4055, hqa, aux_sym_692⟩ := (Finset.mem_filter.1 ha).2
    obtain ⟨aux_sym_5581, hqb, ub⟩ := (Finset.mem_filter.1 hb).2
    obtain ⟨qc, hqc, aux_sym_10152⟩ := (Finset.mem_filter.1 hc).2
    refine h_step_18168 aux_sym_4055 aux_sym_5581 qc aux_sym_692 ub aux_sym_10152 ?_ ?_ ?_ <;> rintro rfl
    · have := aux_lem_25330 hqa hqb
      omega
    · have := aux_lem_25330 hqa hqc
      omega
    · have := aux_lem_25330 hqb hqc
      omega
  obtain ⟨S, hS, -, hc⟩ := h_step_47766 (D + 1)
  exact ⟨i₀ + (D + 1), by omega, S, hS, by omega⟩

end AuxNs3019.AuxNs1893
