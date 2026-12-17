module
public import Proofs.NumberField.NumberFieldMvpolyPoly96

@[expose] public section

namespace AuxNs3019.FinsetCardNs4

variable {P : Type} (Φ : P → P) (β : P)

def auxDef_2647 (y : P) : Prop := ∀ x x', Φ x = y → Φ x' = y → x = x'

def AuxNs4054 (i : ℕ) (p : P) : Prop :=
  Φ^[i] p = β ∧ (∀ s < i, Φ^[s] p ≠ β) ∧ ∀ k, Φ^[k] β ≠ p

variable {Φ β}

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

private theorem AuxNs4054.aux_lem_25330 {i j : ℕ} {p : P} (hi : AuxNs4054 Φ β i p)
    (hj : AuxNs4054 Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem aux_exists_lem_574 (hsurj : Function.Surjective Φ)
    (h_step_18168 : ∀ y₁ y₂ y₃, auxDef_2647 Φ y₁ → auxDef_2647 Φ y₂ → auxDef_2647 Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_step_54295 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i p, AuxNs4054 Φ β i p := by
  classical
  by_contra H
  push Not at H
  have h_step_14939 : ∀ n z, Φ^[n] z = β → ∃ k, Φ^[k] β = z := by
    intro n z hz
    by_contra hk
    push Not at hk
    have hex : ∃ n, Φ^[n] z = β := ⟨n, hz⟩
    exact H (Nat.find hex) z ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs, hk⟩
  obtain ⟨w, hw⟩ := hsurj β
  obtain ⟨k, hk⟩ := h_step_14939 1 w (by simpa using hw)
  have hper : Function.IsPeriodicPt Φ (k + 1) β := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply', hk, hw]
  have hinj : ∀ a b, Φ^[a + 1] β = Φ^[b + 1] β → Φ^[a] β = Φ^[b] β := by
    intro a b h
    have e : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
      intro c
      rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
        Function.iterate_add_apply, hper.eq]
    rw [← e a, ← e b, h]
  have aux_sym_3753 : ∀ a, auxDef_2647 Φ (Φ^[a] β) := by
    intro a
    have aux_sym_427 : ∀ y, Φ y = Φ^[a] β → ∃ c, Φ^[c] β = y := by
      intro y hy
      refine h_step_14939 ((k + 1) * (a + 1) - a + 1) y ?_
      rw [Function.iterate_succ_apply, hy, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (show a ≤ (k + 1) * (a + 1) by nlinarith)]
      exact (hper.mul_const (a + 1)).eq
    intro x x' hx hx'
    obtain ⟨c, rfl⟩ := aux_sym_427 x hx
    obtain ⟨c', rfl⟩ := aux_sym_427 x' hx'
    apply hinj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx, hx']
  have h2 : Φ^[2] β = β := by
    by_contra h2
    have aux_sym_3145 : Φ^[0] β ≠ Φ^[1] β := fun h => h2 (by
      rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', ← h]; simpa using h.symm)
    refine h_step_18168 _ _ _ (aux_sym_3753 0) (aux_sym_3753 1) (aux_sym_3753 2) aux_sym_3145 (fun h => h2 h.symm) fun h => aux_sym_3145 ?_
    exact hinj 0 1 h
  obtain ⟨γ, hγ, aux_sym_8036⟩ := h_step_54295
  have h1 : Φ γ = Φ β := aux_sym_3753 0 _ _ (by simpa using hγ) (by simpa using h2)
  exact aux_sym_8036 (aux_sym_3753 1 _ _ h1 rfl)

private theorem aux_exists_lem_519
    (h_step_18168 : ∀ y₁ y₂ y₃, auxDef_2647 Φ y₁ → auxDef_2647 Φ y₂ → auxDef_2647 Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False) :
    ∃ N, ∀ i ≥ N, ∀ p, AuxNs4054 Φ β i p → ¬ auxDef_2647 Φ p := by
  by_contra H
  push Not at H
  obtain ⟨i₁, -, p₁, hp₁, hu₁⟩ := H 0
  obtain ⟨i₂, hi₂, p₂, hp₂, hu₂⟩ := H (i₁ + 1)
  obtain ⟨i₃, hi₃, p₃, hp₃, hu₃⟩ := H (i₂ + 1)
  refine h_step_18168 p₁ p₂ p₃ hu₁ hu₂ hu₃ ?_ ?_ ?_ <;> rintro rfl
  · have := hp₁.aux_lem_25330 hp₂; omega
  · have := hp₁.aux_lem_25330 hp₃; omega
  · have := hp₂.aux_lem_25330 hp₃; omega

private theorem finset_card_le_lem_10 {i : ℕ} (hi : ∀ p, AuxNs4054 Φ β i p → ¬ auxDef_2647 Φ p)
    (S : Finset P) (hS : ∀ p ∈ S, AuxNs4054 Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', AuxNs4054 Φ β (i + 1) p) ∧ 2 * S.card ≤ S'.card := by
  classical
  have : ∀ y ∈ S, ∃ a b, Φ a = y ∧ Φ b = y ∧ a ≠ b := by
    intro y hy
    have := hi y (hS y hy)
    simp only [auxDef_2647, not_forall] at this
    obtain ⟨a, b, ha, hb, hab⟩ := this
    exact ⟨a, b, ha, hb, hab⟩
  choose! a b hab using this
  have aux_sym_5060 : ∀ y ∈ S, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y hy x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y hy).1, (hab y hy).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact aux_lem_12408 (by rw [aux_sym_5060 y hy p hp]; exact hS y hy)
  · rw [Finset.card_biUnion, Finset.sum_congr rfl fun y hy => Finset.card_pair (hab y hy).2.2,
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y hy y' hy' aux_sym_8036
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact aux_sym_8036 ((aux_sym_5060 y hy x hx).symm.trans (aux_sym_5060 y' hy' x hx'))

theorem finset_card_le_lem_9 (hsurj : Function.Surjective Φ)
    (h_step_18168 : ∀ y₁ y₂ y₃, auxDef_2647 Φ y₁ → auxDef_2647 Φ y₂ → auxDef_2647 Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_step_54295 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) (D : ℕ) :
    ∃ i, ∃ S : Finset P, (∀ p ∈ S, AuxNs4054 Φ β i p) ∧ D ≤ S.card := by
  obtain ⟨i₀, z, hz⟩ := aux_exists_lem_574 hsurj h_step_18168 h_step_54295
  obtain ⟨N, hN⟩ := aux_exists_lem_519 (β := β) h_step_18168
  have aux_sym_8036 : ∀ j, ∃ p, AuxNs4054 Φ β (i₀ + j) p := by
    intro j
    induction j with
    | zero => exact ⟨z, hz⟩
    | succ j ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨x, rfl⟩ := hsurj p
      exact ⟨x, aux_lem_12408 hp⟩
  obtain ⟨p, hp⟩ := aux_sym_8036 N
  have h_step_47766 : ∀ k, ∃ S : Finset P, (∀ q ∈ S, AuxNs4054 Φ β (i₀ + N + k) q) ∧
      2 ^ k ≤ S.card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, hc⟩ := ih
      obtain ⟨S', hS', hc'⟩ := finset_card_le_lem_10 (hN _ (by omega)) S hS
      exact ⟨S', hS', by rw [pow_succ]; omega⟩
  obtain ⟨S, hS, hc⟩ := h_step_47766 D
  exact ⟨_, S, hS, Nat.lt_two_pow_self.le.trans hc⟩

end AuxNs3019.FinsetCardNs4
