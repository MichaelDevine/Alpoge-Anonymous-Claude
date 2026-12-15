module
public import Proofs.AbelianHeights.CorollariesAbelianHeights592

@[expose] public section

namespace Corollaries.CombinatoricsGraphNs262

variable {P : Type} (Φ : P → P) (β : P)

def IsCombinatoricsGraphEqPred2 (y : P) : Prop := ∀ x x', Φ x = y → Φ x' = y → x = x'

def CombinatoricsGraphNs644 (i : ℕ) (p : P) : Prop :=
  Φ^[i] p = β ∧ (∀ s < i, Φ^[s] p ≠ β) ∧ ∀ k, Φ^[k] β ≠ p

variable {Φ β}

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

private theorem CombinatoricsGraphNs644.zmod_eq_lem_874 {i j : ℕ} {p : P} (hi : CombinatoricsGraphNs644 Φ β i p)
    (hj : CombinatoricsGraphNs644 Φ β j p) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2.1 i h hi.1
  · exact hi.2.1 j h hj.1

private theorem combinatorics_graph_exists_of_surj_lem_2 (hsurj : Function.Surjective Φ)
    (h_le_hyp_5046 : ∀ y₁ y₂ y₃, IsCombinatoricsGraphEqPred2 Φ y₁ → IsCombinatoricsGraphEqPred2 Φ y₂ → IsCombinatoricsGraphEqPred2 Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_norm_le_hyp_172 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) : ∃ i p, CombinatoricsGraphNs644 Φ β i p := by
  classical
  by_contra H
  push Not at H
  have h_step_hyp_16948 : ∀ n z, Φ^[n] z = β → ∃ k, Φ^[k] β = z := by
    intro n z hz
    by_contra hk
    push Not at hk
    have hex : ∃ n, Φ^[n] z = β := ⟨n, hz⟩
    exact H (Nat.find hex) z ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs, hk⟩
  obtain ⟨w, hw⟩ := hsurj β
  obtain ⟨k, hk⟩ := h_step_hyp_16948 1 w (by simpa using hw)
  have hper : Function.IsPeriodicPt Φ (k + 1) β := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply', hk, hw]
  have hinj : ∀ a b, Φ^[a + 1] β = Φ^[b + 1] β → Φ^[a] β = Φ^[b] β := by
    intro a b h
    have e : ∀ c, Φ^[k] (Φ^[c + 1] β) = Φ^[c] β := by
      intro c
      rw [← Function.iterate_add_apply, show k + (c + 1) = c + (k + 1) by omega,
        Function.iterate_add_apply, hper.eq]
    rw [← e a, ← e b, h]
  have matrix_linear_le_lem_796 : ∀ a, IsCombinatoricsGraphEqPred2 Φ (Φ^[a] β) := by
    intro a
    have coreArithmeticDef_120 : ∀ y, Φ y = Φ^[a] β → ∃ c, Φ^[c] β = y := by
      intro y hy
      refine h_step_hyp_16948 ((k + 1) * (a + 1) - a + 1) y ?_
      rw [Function.iterate_succ_apply, hy, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (show a ≤ (k + 1) * (a + 1) by nlinarith)]
      exact (hper.mul_const (a + 1)).eq
    intro x x' hx hx'
    obtain ⟨c, rfl⟩ := coreArithmeticDef_120 x hx
    obtain ⟨c', rfl⟩ := coreArithmeticDef_120 x' hx'
    apply hinj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx, hx']
  have h2 : Φ^[2] β = β := by
    by_contra h2
    have matrix_linear_le_lem_662 : Φ^[0] β ≠ Φ^[1] β := fun h => h2 (by
      rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', ← h]; simpa using h.symm)
    refine h_le_hyp_5046 _ _ _ (matrix_linear_le_lem_796 0) (matrix_linear_le_lem_796 1) (matrix_linear_le_lem_796 2) matrix_linear_le_lem_662 (fun h => h2 h.symm) fun h => matrix_linear_le_lem_662 ?_
    exact hinj 0 1 h
  obtain ⟨γ, hγ, coeff_ne_zero_of_val_lem⟩ := h_norm_le_hyp_172
  have h1 : Φ γ = Φ β := matrix_linear_le_lem_796 0 _ _ (by simpa using hγ) (by simpa using h2)
  exact coeff_ne_zero_of_val_lem (matrix_linear_le_lem_796 1 _ _ h1 rfl)

private theorem combinatorics_graph_exists_lem_452
    (h_le_hyp_5046 : ∀ y₁ y₂ y₃, IsCombinatoricsGraphEqPred2 Φ y₁ → IsCombinatoricsGraphEqPred2 Φ y₂ → IsCombinatoricsGraphEqPred2 Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False) :
    ∃ N, ∀ i ≥ N, ∀ p, CombinatoricsGraphNs644 Φ β i p → ¬ IsCombinatoricsGraphEqPred2 Φ p := by
  by_contra H
  push Not at H
  obtain ⟨i₁, -, p₁, hp₁, hu₁⟩ := H 0
  obtain ⟨i₂, hi₂, p₂, hp₂, hu₂⟩ := H (i₁ + 1)
  obtain ⟨i₃, hi₃, p₃, hp₃, hu₃⟩ := H (i₂ + 1)
  refine h_le_hyp_5046 p₁ p₂ p₃ hu₁ hu₂ hu₃ ?_ ?_ ?_ <;> rintro rfl
  · have := hp₁.zmod_eq_lem_874 hp₂; omega
  · have := hp₁.zmod_eq_lem_874 hp₃; omega
  · have := hp₂.zmod_eq_lem_874 hp₃; omega

private theorem card_le_lem_88 {i : ℕ} (hi : ∀ p, CombinatoricsGraphNs644 Φ β i p → ¬ IsCombinatoricsGraphEqPred2 Φ p)
    (S : Finset P) (hS : ∀ p ∈ S, CombinatoricsGraphNs644 Φ β i p) :
    ∃ S' : Finset P, (∀ p ∈ S', CombinatoricsGraphNs644 Φ β (i + 1) p) ∧ 2 * S.card ≤ S'.card := by
  classical
  have : ∀ y ∈ S, ∃ a b, Φ a = y ∧ Φ b = y ∧ a ≠ b := by
    intro y hy
    have := hi y (hS y hy)
    simp only [IsCombinatoricsGraphEqPred2, not_forall] at this
    obtain ⟨a, b, ha, hb, hab⟩ := this
    exact ⟨a, b, ha, hb, hab⟩
  choose! a b hab using this
  have mvpoly_poly_coeff_eq_lem_106 : ∀ y ∈ S, ∀ x ∈ ({a y, b y} : Finset P), Φ x = y := by
    intro y hy x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [(hab y hy).1, (hab y hy).2.1]
  refine ⟨S.biUnion fun y => {a y, b y}, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
    exact combinatorics_graph_prop_lem_564 (by rw [mvpoly_poly_coeff_eq_lem_106 y hy p hp]; exact hS y hy)
  · rw [Finset.card_biUnion, Finset.sum_congr rfl fun y hy => Finset.card_pair (hab y hy).2.2,
      Finset.sum_const, smul_eq_mul, mul_comm]
    intro y hy y' hy' coeff_ne_zero_of_val_lem
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact coeff_ne_zero_of_val_lem ((mvpoly_poly_coeff_eq_lem_106 y hy x hx).symm.trans (mvpoly_poly_coeff_eq_lem_106 y' hy' x hx'))

theorem card_le_of_surj_lem (hsurj : Function.Surjective Φ)
    (h_le_hyp_5046 : ∀ y₁ y₂ y₃, IsCombinatoricsGraphEqPred2 Φ y₁ → IsCombinatoricsGraphEqPred2 Φ y₂ → IsCombinatoricsGraphEqPred2 Φ y₃ → y₁ ≠ y₂ →
      y₁ ≠ y₃ → y₂ ≠ y₃ → False)
    (h_norm_le_hyp_172 : ∃ γ, Φ^[2] γ = β ∧ γ ≠ β) (D : ℕ) :
    ∃ i, ∃ S : Finset P, (∀ p ∈ S, CombinatoricsGraphNs644 Φ β i p) ∧ D ≤ S.card := by
  obtain ⟨i₀, z, hz⟩ := combinatorics_graph_exists_of_surj_lem_2 hsurj h_le_hyp_5046 h_norm_le_hyp_172
  obtain ⟨N, hN⟩ := combinatorics_graph_exists_lem_452 (β := β) h_le_hyp_5046
  have coeff_ne_zero_of_val_lem : ∀ j, ∃ p, CombinatoricsGraphNs644 Φ β (i₀ + j) p := by
    intro j
    induction j with
    | zero => exact ⟨z, hz⟩
    | succ j ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨x, rfl⟩ := hsurj p
      exact ⟨x, combinatorics_graph_prop_lem_564 hp⟩
  obtain ⟨p, hp⟩ := coeff_ne_zero_of_val_lem N
  have h_finrank_le_hyp_142 : ∀ k, ∃ S : Finset P, (∀ q ∈ S, CombinatoricsGraphNs644 Φ β (i₀ + N + k) q) ∧
      2 ^ k ≤ S.card := by
    intro k
    induction k with
    | zero => exact ⟨{p}, by simpa using hp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, hc⟩ := ih
      obtain ⟨S', hS', hc'⟩ := card_le_lem_88 (hN _ (by omega)) S hS
      exact ⟨S', hS', by rw [pow_succ]; omega⟩
  obtain ⟨S, hS, hc⟩ := h_finrank_le_hyp_142 D
  exact ⟨_, S, hS, Nat.lt_two_pow_self.le.trans hc⟩

end Corollaries.CombinatoricsGraphNs262
