module
public import Proofs.NumberField.NumberFieldPlaceMvpoly100
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3816
open NumberField Height Module aux_sym_5167.V.aux_sym_7037

variable {G : ℕ → ℕ}

theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (aux_lem_6251 G hG).2.2.2.1 i j b b' hij hb

theorem aux_le_lem_10398 {G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h1 := (aux_lem_6251 G aux_sym_5952.1).2.2.2.2.2.2.2.2.1 1 (by norm_num) b
  rw [pow_one] at h1
  have h2 : aux_sym_1727 G b ≤ G' b := by simpa using aux_sym_5952.2 b
  exact ((aux_le_lem_5421 aux_sym_5952.1 hi le_rfl).trans h1).trans h2

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {m m' : ℕ} (h : aux_sym_9536 m y x)
    (hm : m ≤ m') : aux_sym_9536 m' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hm, hb.2.trans (Nat.pow_le_pow_right two_pos hm)⟩, he⟩

private theorem aux_lem_358 (hG : aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ 2 ^ x ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (aux_lem_6251 G hG).2.2.2.2.1 i b x y hx hy
  exact ⟨h1, h2, h3, h4⟩

private theorem lift (hG : aux_sym_8606 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (aux_le_lem_5421 hG hij le_rfl)

private theorem small (hG : aux_sym_8606 G) {b x : ℕ} (hx : x ≤ b ∨ x ≤ 10 ^ 9) : x ≤ G^[3] b := by
  rcases hx with hx | hx
  · exact hx.trans (aux_le_lem_5421 hG (i := 0) (by norm_num) le_rfl)
  · have := (aux_lem_6251 G hG).2.2.2.2.2.1 b
    omega

theorem aux_le_lem_7775 (hG : aux_sym_8606 G) {g r n P : ℕ} (hr : r + 1 ≤ g) (hn : n ≤ g) (hP : P ≤ G^[3] g) :
    (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[20] g := by
  have a1 : r + 1 ≤ G^[3] g := small hG (Or.inl hr)
  have one : 1 ≤ G^[3] g := small hG (Or.inr (by norm_num))
  have a2 : r + 2 ≤ G^[4] g := (aux_lem_358 hG a1 one).1
  have a3 : 2 ^ (r + 1) ≤ G^[4] g := (aux_lem_358 hG a1 one).2.2.2
  have aux_sym_6438 : n ≤ G^[4] g := lift hG (small hG (Or.inl hn)) (by norm_num)
  have aux_sym_6135 : P + 1 ≤ G^[4] g := (aux_lem_358 hG hP one).1
  have aux_sym_8407 : (r + 2) ^ n ≤ G^[5] g := (aux_lem_358 hG a2 aux_sym_6438).2.2.1
  have aux_sym_6691 : (r + 1) * 2 ^ (r + 1) ≤ G^[5] g := (aux_lem_358 hG (lift hG a1 (by norm_num)) a3).2.1
  have aux_sym_5404 : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n ≤ G^[6] g := (aux_lem_358 hG aux_sym_6691 aux_sym_8407).2.1
  have aux_sym_9087 : (r + 1) * 2 ^ (r + 1) * (r + 2) ^ n * (P + 1) ≤ G^[7] g :=
    (aux_lem_358 hG aux_sym_5404 (lift hG aux_sym_6135 (by norm_num))).2.1
  exact lift hG aux_sym_9087 (by norm_num)

theorem aux_le_lem_1416 (hG : aux_sym_8606 G) {g n : ℕ} (hn : n ≤ g) : 4 * (n * g) ≤ G^[5] g := by
  have a : n * g ≤ G^[4] g := (aux_lem_358 hG (small hG (Or.inl hn)) (small hG (Or.inl le_rfl))).2.1
  exact (aux_lem_358 hG (lift hG (small hG (Or.inr (by norm_num))) (by norm_num)) a).2.1

theorem aux_le_lem_5491 (hG : aux_sym_8606 G) {g n d : ℕ} (hn : n ≤ g) :
    2 * (d * (n * (g + 1 + g))) ≤ G^[8] (g + d) := by
  have hg : g ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hd : d ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have hn' : n ≤ G^[3] (g + d) := small hG (Or.inl (by omega))
  have one : 1 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have two : 2 ≤ G^[3] (g + d) := small hG (Or.inr (by norm_num))
  have c1 : g + 1 ≤ G^[4] (g + d) := (aux_lem_358 hG hg one).1
  have c2 : g + 1 + g ≤ G^[5] (g + d) := (aux_lem_358 hG c1 (lift hG hg (by norm_num))).1
  have aux_sym_10146 : n * (g + 1 + g) ≤ G^[6] (g + d) := (aux_lem_358 hG (lift hG hn' (by norm_num)) c2).2.1
  have aux_sym_10046 : d * (n * (g + 1 + g)) ≤ G^[7] (g + d) := (aux_lem_358 hG (lift hG hd (by norm_num)) aux_sym_10146).2.1
  exact (aux_lem_358 hG (lift hG two (by norm_num)) aux_sym_10046).2.1

theorem log_sum_eq_lem_24 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    Real.log (prodDef_59 w c) = ∑ j, Real.posLog (w (c j)) := by
  unfold prodDef_59
  rw [Real.log_prod fun j _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  exact Finset.sum_congr rfl fun j _ => (Real.posLog_eq_log_max_one (apply_nonneg w _)).symm

theorem place_log_eq_of_number_field_lem_3 {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (prodDef_59 v.1 c) +
      ∑ᶠ w : FinitePlace F, Real.log (prodDef_59 w.1 c) = ∑ j, logHeight₁ (c j) := by
  simp_rw [log_sum_eq_lem_24, Finset.mul_sum]
  have hfin : ∀ j ∈ (Finset.univ : Finset γ),
      (Function.support fun w : FinitePlace F => Real.posLog (w.1 (c j))).Finite := by
    intro j _
    by_cases hc : c j = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      simp [hc]
    · refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw h1 => hw ?_
      have h_step_48525 : w (c j) = 1 := h1
      simp [FinitePlace.coe_apply] at h_step_48525 ⊢
      simp [h_step_48525]
  rw [finsum_sum_comm _ _ hfin, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [NumberField.logHeight₁_eq]
  rfl

end AuxNs3019.AuxNs3294.AuxNs3816
