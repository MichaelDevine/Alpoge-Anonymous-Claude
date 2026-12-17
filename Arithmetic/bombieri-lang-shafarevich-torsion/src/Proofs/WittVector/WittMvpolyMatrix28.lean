import Proofs.WittVector.WittMvpolyMatrix4

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs6526

private theorem of_witt_lem_48 {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {w : η → WittVector p S} (hm : Monotone (submoduleDef_114 p K n w)) {c c' : ℝ} {a : WittVector p S}
    (h : AuxNs1362 p K n w c a) (hc : c ≤ c') : AuxNs1362 p K n w c' a := by
  intro j hj
  refine hm ?_ (h j hj)
  have : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  calc c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by ring
    _ ≤ c' * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right hc this
    _ = c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by ring

private theorem sum_le_lem_111 {n j : ℕ} (hj : j < n) (f : Fin n → ℕ) :
    ∑ k : Fin n with j ≤ k.val, f k = f ⟨j, hj⟩ + ∑ k : Fin n with j + 1 ≤ k.val, f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h : f ⟨j, hj⟩ = ∑ k : Fin n, if k = ⟨j, hj⟩ then f k else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  by_cases h1 : k = j
  · subst h1; simp
  · have h2 : (⟨k, hk⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => h1 (Fin.mk.inj h)
    by_cases h3 : j ≤ k
    · have h4 : j + 1 ≤ k := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ j + 1 ≤ k := by omega
      simp [h2, h3, h4]

end AuxNs6526

open AuxNs6526 in
theorem aux_lem_14013 : AuxNs6526 := by
  intro aux_sym_9614 h_step_15425 h_step_45528 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j hC hΓ hk hj₁ hjs h_step_12634
  have h_step_55047 : j < s + r := by omega
  obtain ⟨hmono, -, -, -, hint, aux_sym_1264, hmul, -⟩ := aux_sym_9614 p K (m + 1) η S w
  obtain ⟨M, hM1, hM2, hMs⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨j + 1, by omega⟩ hC
  set ν := P.aux_sym_900 z (j + 1) with hν
  change M * ν = 1 at hM1
  change ν * M = 1 at hM2
  set a := M * P.aux_sym_900 z j with h_step_6211
  have hcol : ν * a = P.aux_sym_900 z j := by rw [h_step_6211, ← Matrix.mul_assoc, hM2, Matrix.one_mul]
  have aux_sym_6647 : ∀ c : ℕ, AuxNs1362 p K (m + 1) w c (0 : WittVector p S) := fun c => by
    have h0 := hint 0
    rw [Int.cast_zero] at h0
    exact of_witt_lem_48 hmono h0 (Nat.cast_nonneg _)
  have hsum : ∀ (c : ℕ) (f : Fin s ⊕ Fin r → WittVector p S), (∀ l, AuxNs1362 p K (m + 1) w c (f l)) →
      AuxNs1362 p K (m + 1) w c (∑ l, f l) := fun c f hf =>
    Finset.sum_induction f (AuxNs1362 p K (m + 1) w c) (fun x y hx hy => (aux_sym_1264 c x y hx hy).1) (aux_sym_6647 c)
      fun l _ => hf l
  have hx := hC.elements.1
  have h_step_1308 : ∀ l i, AuxNs1362 p K (m + 1) w (g + g : ℕ) (P.aux_sym_900 z j l i) := by
    intro l i
    have hfr : AuxNs1362 p K (m + 1) w g (P.aux_sym_288 z j l i) := by
      unfold aux_sym_3711.aux_sym_288
      split_ifs
      · exact (hx l).2 _
      · have h1 := hint 1
        rw [Int.cast_one] at h1
        exact of_witt_lem_48 hmono h1 (Nat.cast_nonneg _)
      · exact aux_sym_6647 g
    exact hmul g g _ _ (hx l).1 hfr
  have ha : ∀ i k, AuxNs1362 p K (m + 1) w ((g + 2) ^ 3 + (g + g) : ℕ) (a i k) := by
    intro i l
    rw [h_step_6211, Matrix.mul_apply]
    exact hsum _ _ fun l' => hmul _ _ _ _ (hMs i l') (h_step_1308 l' l)
  set A : Finset (Fin (s + r)) := (Finset.univ.filter fun i : Fin (s + r) => j ≤ i.val)ᶜ with hA
  have hpat : ∀ i k, i ∉ A → k ∈ A → a i k = 0 := by
    intro i k hi hk
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
    have h_step_51745 : ∀ l, P.aux_sym_900 z j l k = ν l k := by
      intro l
      have c1 : (k : ℕ) < j ∧ (k : ℕ) < s := ⟨hk, by omega⟩
      have c2 : (k : ℕ) < j + 1 ∧ (k : ℕ) < s := ⟨by omega, by omega⟩
      simp only [hν, aux_sym_3711.aux_sym_900, aux_sym_3711.aux_sym_288, c1, c2, and_self, dite_true]
    have h : a i k = (M * ν) i k := by simp only [h_step_6211, Matrix.mul_apply, h_step_51745]
    rw [h, hM1, Matrix.one_apply_ne]
    intro hik
    subst hik
    omega
  have h_step_40646 : ∀ I : aux_sym_87 fun _ : Fin (s + r) => m + 1,
      ∑ i : Fin (s + r) with j ≤ i.val, aux_sym_8248 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      P.AuxNs3129 p m T (j + 1) I := by
    intro I hd
    by_cases h_step_25186 : ∃ k, T * p ^ m ≤ aux_sym_8248 p I k
    · exact Or.inl h_step_25186
    push Not at h_step_25186
    by_cases hb : ∑ k : Fin (s + r) with j + 1 ≤ k.val, aux_sym_8248 p I k + P.y (j + 1) * p ^ m <
        (s + r - (j + 1)) * T * p ^ m
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at hb
    rw [sum_le_lem_111 h_step_55047] at hd
    have hN : (s + r - j) * T * p ^ m = (s + r - (j + 1)) * T * p ^ m + T * p ^ m := by
      rw [show s + r - j = (s + r - (j + 1)) + 1 by omega]
      ring
    rw [hN] at hd
    have hd' : aux_sym_8248 p I ⟨j, h_step_55047⟩ + P.y j * p ^ m ≤ T * p ^ m + P.y (j + 1) * p ^ m := by omega
    have hnum := hC.aux_sym_9480.2.2.2.2.2.1 ⟨j, h_step_55047⟩ hj₁ hjs
    simp only at hnum
    set σ := P.σ (j + 1)
    have hmem : (⟨j, h_step_55047⟩ : Fin (s + r)) ∈ Finset.univ := Finset.mem_univ _
    have hE : ∑ k ∈ Finset.univ.erase ⟨j, h_step_55047⟩, σ k * aux_sym_8248 p I k ≤
        ∑ k ∈ Finset.univ.erase ⟨j, h_step_55047⟩, σ k * (T * p ^ m) :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (h_step_25186 k).le
    have hS1 := (Finset.add_sum_erase Finset.univ (fun k => σ k * aux_sym_8248 p I k) hmem).symm
    have hS2 : (∑ k, σ k) * (T * p ^ m) = σ ⟨j, h_step_55047⟩ * (T * p ^ m) +
        ∑ k ∈ Finset.univ.erase ⟨j, h_step_55047⟩, σ k * (T * p ^ m) := by
      rw [Finset.sum_mul]
      exact (Finset.add_sum_erase _ (fun k => σ k * (T * p ^ m)) hmem).symm
    have h_step_13601 := Nat.mul_le_mul_left (σ ⟨j, h_step_55047⟩) hd'
    have h_step_38524 := Nat.mul_le_mul_right (p ^ m) hnum
    rw [hS1]
    nlinarith
  have h_step_35776 : ∀ I : aux_sym_87 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
      ∑ i ∈ Aᶜ, aux_sym_8248 p I i < (s + r - j) * T * p ^ m - P.y j * p ^ m → (aux_sym_6637 p m z.x ν Q).coeff I ∈ 𝔅 := by
    intro I hI hd
    rw [hA, compl_compl] at hd
    exact h_step_12634 ⟨I, hI, h_step_40646 I (by omega), rfl⟩
  intro I hI aux_sym_4595
  have h := h_step_45528 aux_sym_9614 h_step_15425 p m Γ (θ' + 1) ((g + 2) ^ 3 + (g + g)) ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S
    (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x ν a A w 𝔅 hΓ ha hpat h_step_35776 I hI (by rw [hA, compl_compl]; omega)
  rw [hcol] at h
  refine mul_le_mul' le_rfl (hmono ?_) h
  have hθ : θ' + 1 ≤ g + k + 2 := by omega
  have hn : 2 ≤ g + k + 2 := by omega
  have h3 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : g + g ≤ (g + k + 2) ^ 3 := by
    have e : (g + k + 2) ^ 3 = (g + k + 2) * (g + k + 2) * (g + k + 2) := by ring
    have h5 : 2 * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul_right _ hn
    have aux_sym_10106 : (g + k + 2) * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) * (g + k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc : (g + 2) ^ 3 + (g + g) ≤ (g + k + 2) ^ 4 := by
    have : (g + k + 2) ^ 4 = (g + k + 2) * (g + k + 2) ^ 3 := by ring
    nlinarith
  have hb : ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
    calc ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 4 * (g + k + 2) := Nat.mul_le_mul hc hθ
      _ = (g + k + 2) ^ 5 := by ring
  exact_mod_cast hb

end aux_sym_5167.AuxNs1036
