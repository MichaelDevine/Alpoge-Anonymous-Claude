module

public import Proofs.Integration.IntegralComplexContinuousEq

@[expose] public section

open Finset Real
noncomputable section
namespace aux_sym_4249.AuxNs389.aux_sym_239
open AuxNs65 AuxNs65.AuxNs5795
variable {V : Type} [Fintype V] [Nonempty V]

private theorem sum_le_lem_96 (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem sum_le_lem_188 (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := sum_le_lem_96 g (Nat.zero_le i)
  have h2 := sum_le_lem_96 g hij
  have h3 := sum_le_lem_96 g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith

def AuxNs3832 (y : V → AuxNs119) (θ : ℝ) (p : AuxNs119) : Prop := p ∈ Set.range y ∧ ∀ v, aux_sym_3581 θ (y v) ≤ aux_sym_3581 θ p

omit [Fintype V] [Nonempty V] in
theorem AuxNs3832.le {y : V → AuxNs119} {θ θ' : ℝ} {p q : AuxNs119} (hp : AuxNs3832 y θ p) (hq : AuxNs3832 y θ' q) :
    aux_sym_3581 θ q ≤ aux_sym_3581 θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v

theorem AuxNs3832.aux_eq_lem_159 {y : V → AuxNs119} {θ : ℝ} {p : AuxNs119} (hp : AuxNs3832 y θ p) : aux_decl_429 (Set.range y) θ = aux_sym_3581 θ p :=
  le_antisymm (aux_le_lem_3019 hp.2) (aux_le_lem_192 (aux_lem_113 y) hp.1 θ)

theorem aux_lem_3416 (y : V → AuxNs119) : ∃ P : ℝ → AuxNs119, (∀ θ, AuxNs3832 y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose pick h_step_46044 using fun g : AuxNs119 → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (aux_sym_3581 θ)), fun θ => ⟨⟨_, rfl⟩, h_step_46044 _⟩, ?_⟩
  have : aux_sym_3581 (2 * π) = aux_sym_3581 0 := by
    funext p
    simp [aux_sym_3581]
  simp only [this]

private theorem aux_eq_lem_3803 (φ a b : ℝ) (e : AuxNs119) :
    sin (b - a) * aux_sym_3581 φ e = sin (b - φ) * aux_sym_3581 a e - sin (a - φ) * aux_sym_3581 b e := by
  simp only [aux_sym_3581, sin_sub]
  ring

omit [Fintype V] [Nonempty V] in
theorem AuxNs3832.aux_sym_19 {y : V → AuxNs119} {φ a b : ℝ} {p q : AuxNs119} (hp : AuxNs3832 y a p) (hq : AuxNs3832 y b q) (ha : φ ≤ a) (hab : a < b)
    (hb : b ≤ φ + π) : aux_sym_3581 φ q ≤ aux_sym_3581 φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : aux_sym_3581 a (q - p) ≤ 0 := by rw [aux_eq_lem_8386]; linarith [hp.le hq]
  have h4 : 0 ≤ aux_sym_3581 b (q - p) := by rw [aux_eq_lem_8386]; linarith [hq.le hp]
  have h5 : sin (b - a) * aux_sym_3581 φ (q - p) ≤ 0 := by
    rw [aux_eq_lem_3803]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have aux_sym_10106 := nonpos_of_mul_nonpos_right h5 hpos
  rw [aux_eq_lem_8386] at aux_sym_10106
  linarith

private def aux_sym_9406 (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem aux_le_lem_8346 {y : V → AuxNs119} {P : ℝ → AuxNs119} (hP : ∀ θ, AuxNs3832 y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |aux_sym_3581 φ (P b) - aux_sym_3581 φ (P a)| ≤
      aux_sym_9406 (fun θ => aux_sym_3581 φ (P θ)) φ (aux_decl_429 (Set.range y) φ) (aux_decl_429 (Set.range y) (φ + π)) b -
      aux_sym_9406 (fun θ => aux_sym_3581 φ (P θ)) φ (aux_decl_429 (Set.range y) φ) (aux_decl_429 (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, aux_sym_3581 φ (P θ) ≤ aux_decl_429 (Set.range y) φ := fun θ => aux_le_lem_192 (aux_lem_113 y) (hP θ).1 φ
  have hm : ∀ θ, -aux_sym_3581 φ (P θ) ≤ aux_decl_429 (Set.range y) (φ + π) := fun θ =>
    aux_eq_lem_9875 φ (P θ) ▸ aux_le_lem_192 (aux_lem_113 y) (hP θ).1 (φ + π)
  have aux_sym_7533 : b ≤ φ → aux_sym_3581 φ (P a) ≤ aux_sym_3581 φ (P b) := fun h => by
    have := (hP a).aux_sym_19 (φ := φ - π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => aux_eq_lem_9875 (φ - π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down : φ < a → b ≤ φ + π → aux_sym_3581 φ (P b) ≤ aux_sym_3581 φ (P a) := fun h h' => (hP a).aux_sym_19 (hP b) h.le hab h'
  have aux_sym_3485 : φ + π < a → aux_sym_3581 φ (P a) ≤ aux_sym_3581 φ (P b) := fun h => by
    have := (hP a).aux_sym_19 (φ := φ + π) (hP b) h.le hab (by linarith [hφ.1])
    rw [aux_eq_lem_9875, aux_eq_lem_9875] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [aux_sym_9406]
  by_cases h1 : b ≤ φ
  · have := aux_sym_7533 h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2 : b ≤ φ + π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := aux_sym_3485 (not_le.1 h4)
    constructor <;> linarith

omit [Nonempty V] in
theorem sum_le_lem_326 {y : V → AuxNs119} {P : ℝ → AuxNs119} (hP : ∀ θ, AuxNs3832 y θ (P θ)) (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |aux_sym_3581 φ (P (t (i + 1)) - P (t i))| ≤
      2 * (aux_decl_429 (Set.range y) φ + aux_decl_429 (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => 2 * (aux_decl_429 (Set.range y) φ + aux_decl_429 (Set.range y) (φ + π)) -
      ∑ i ∈ range n, |aux_sym_3581 φ (P (t (i + 1)) - P (t i))|) π := fun φ => by
    simp only [aux_eq_lem_9875, abs_neg]
    rw [add_assoc φ, ← two_mul π, aux_lem_3022, add_comm (aux_decl_429 _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := aux_sym_9406 (fun θ => aux_sym_3581 ψ (P θ)) ψ (aux_decl_429 (Set.range y) ψ) (aux_decl_429 (Set.range y) (ψ + π)) with hG
  calc ∑ i ∈ range n, |aux_sym_3581 ψ (P (t (i + 1)) - P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i + 1)) - G (t i)) := sum_le_sum fun i hi => by
        rw [aux_eq_lem_8386]
        exact aux_le_lem_8346 hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2 * π) - G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, aux_sym_9406]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring

private theorem aux_lem_14106 {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hq : 0 ≤ θ / (2 * π / n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ / (2 * π / n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem sum_le_lem_163 (y : V → AuxNs119) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → AuxNs119), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |aux_sym_3581 φ (p (i + 1) - p i)| ≤ 2 * (aux_decl_429 (Set.range y) φ + aux_decl_429 (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, aux_decl_429 (Set.range y) θ ≤ aux_sym_3581 θ (p i) + η := by
  obtain ⟨P, hP, hP0⟩ := aux_lem_3416 y
  obtain ⟨R, h_step_12408, hR⟩ := (aux_lem_113 y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have aux_sym_9899 : (n : ℝ) * (2 * π / n) = 2 * π := mul_div_cancel₀ _ hn'.ne'
  have h_step_41736 : 4 * R * (2 * π / n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i * (2 * π / n)), by simp [aux_sym_9899, hP0], ?_, fun θ => ?_⟩
  · exact sum_le_lem_326 hP hP0 (t := fun i => i * (2 * π / n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) aux_sym_9899
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have aux_sym_4336 : ∀ q, aux_sym_3581 θ q = aux_sym_3581 (θ - k • (2 * π)) q := fun q => by
    simp only [aux_sym_3581, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := aux_lem_14106 (Nat.cast_pos.1 hn') hk
  have aux_sym_4717 : ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ - k • (2 * π)) (i * (2 * π / n)) ≤ 2 * R * (2 * π / n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, aux_le_lem_3019 fun v => ?_⟩
  have h1 := dist_norm_le_lem_2 (θ - k • (2 * π)) (i * (2 * π / n)) (y v)
  have h2 := dist_norm_le_lem_2 (i * (2 * π / n)) (θ - k • (2 * π)) (P (i * (2 * π / n)))
  rw [dist_comm] at h2
  rw [aux_sym_4336, aux_sym_4336]
  linarith [(hP (i * (2 * π / n))).2 v, aux_sym_4717 _ ⟨v, rfl⟩, aux_sym_4717 _ (hP (i * (2 * π / n))).1]

end aux_sym_4249.AuxNs389.aux_sym_239
