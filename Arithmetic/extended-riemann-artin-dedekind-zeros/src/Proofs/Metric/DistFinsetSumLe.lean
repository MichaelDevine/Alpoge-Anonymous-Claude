module

public import Proofs.Measure.MeasureIntegralComplex24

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

theorem sum_le_lem_188 (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this hj hi (by omega)
  have h1 := sum_le_lem_96 g (Nat.zero_le i)
  have h2 := sum_le_lem_96 g hij
  have h3 := sum_le_lem_96 g hj
  rw [range_zero, sum_empty, sub_zero] at h1
  rw [hn] at h3
  linarith [abs_sub_le (g i) (g 0) (g j), abs_sub_comm (g i) (g j)]

def AuxNs3832 (y : V → AuxNs119) (θ : ℝ) (p : AuxNs119) : Prop := p ∈ Set.range y ∧ ∀ v, aux_sym_3581 θ (y v) ≤ aux_sym_3581 θ p

omit [Fintype V] [Nonempty V] in
theorem AuxNs3832.le {y : V → AuxNs119} {θ θ' : ℝ} {p q : AuxNs119} (hp : AuxNs3832 y θ p) (hq : AuxNs3832 y θ' q) :
    aux_sym_3581 θ q ≤ aux_sym_3581 θ p := by
  obtain ⟨v, rfl⟩ := hq.1
  exact hp.2 v

theorem AuxNs3832.aux_eq_lem_159 {y : V → AuxNs119} {θ : ℝ} {p : AuxNs119} (hp : AuxNs3832 y θ p) :
    aux_decl_429 (Set.range y) θ = aux_sym_3581 θ p := by
  obtain ⟨v, rfl⟩ := hp.1
  exact le_antisymm (aux_le_lem_3019 hp.2) (aux_le_lem_9286 y v θ)

theorem aux_lem_3416 (y : V → AuxNs119) : ∃ P : ℝ → AuxNs119, (∀ θ, AuxNs3832 y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose v aux_sym_6589 using fun f : AuxNs119 → ℝ => Finite.exists_max (f ∘ y)
  have h : aux_sym_3581 (2 * π) = aux_sym_3581 0 := by funext p; simp [aux_sym_3581]
  exact ⟨fun θ => y (v (aux_sym_3581 θ)), fun θ => ⟨⟨_, rfl⟩, aux_sym_6589 (aux_sym_3581 θ)⟩, congrArg (y ∘ v) h⟩

omit [Fintype V] [Nonempty V] in
theorem AuxNs3832.aux_sym_19 {y : V → AuxNs119} {φ a b : ℝ} {p q : AuxNs119} (hp : AuxNs3832 y a p) (hq : AuxNs3832 y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : aux_sym_3581 φ q ≤ aux_sym_3581 φ p := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hp.le hq
  have h1 := hp.le hq
  have h2 := hq.le hp
  have s1 := sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  have s2 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have aux_sym_7098 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : sin (b - a) * (aux_sym_3581 φ q - aux_sym_3581 φ p) =
      sin (b - φ) * (aux_sym_3581 a q - aux_sym_3581 a p) - sin (a - φ) * (aux_sym_3581 b q - aux_sym_3581 b p) := by
    simp only [aux_sym_3581, sin_sub]; ring
  nlinarith [mul_nonneg s2 (sub_nonneg.2 h1), mul_nonneg aux_sym_7098 (sub_nonneg.2 h2)]

private def aux_sym_9406 (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem aux_le_lem_8346 {y : V → AuxNs119} {P : ℝ → AuxNs119} (hP : ∀ θ, AuxNs3832 y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |aux_sym_3581 φ (P b) - aux_sym_3581 φ (P a)| ≤
      aux_sym_9406 (fun θ => aux_sym_3581 φ (P θ)) φ (aux_decl_429 (Set.range y) φ) (aux_decl_429 (Set.range y) (φ + π)) b -
      aux_sym_9406 (fun θ => aux_sym_3581 φ (P θ)) φ (aux_decl_429 (Set.range y) φ) (aux_decl_429 (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, aux_sym_3581 φ (P θ) ≤ aux_decl_429 (Set.range y) φ ∧
      -aux_sym_3581 φ (P θ) ≤ aux_decl_429 (Set.range y) (φ + π) := fun θ => by
    obtain ⟨v, aux_sym_6589⟩ := (hP θ).1
    rw [← aux_sym_6589, ← aux_eq_lem_9875]; exact ⟨aux_le_lem_9286 y v φ, aux_le_lem_9286 y v _⟩
  have hsub : ∀ p, aux_sym_3581 (φ - π) p = -aux_sym_3581 φ p := fun p => by
    have := aux_eq_lem_9875 (φ - π) p; rw [sub_add_cancel] at this; linarith
  have aux_sym_7533 : b ≤ φ → aux_sym_3581 φ (P a) ≤ aux_sym_3581 φ (P b) := fun h => by
    have := AuxNs3832.aux_sym_19 (φ := φ - π) (hP a) (hP b) (by linarith [hφ.2]) hab (by linarith)
    rw [hsub, hsub] at this; linarith
  have down : φ < a → b ≤ φ + π → aux_sym_3581 φ (P b) ≤ aux_sym_3581 φ (P a) := fun h h' =>
    AuxNs3832.aux_sym_19 (hP a) (hP b) h.le hab h'
  have aux_sym_3485 : φ + π < a → aux_sym_3581 φ (P a) ≤ aux_sym_3581 φ (P b) := fun h => by
    have := AuxNs3832.aux_sym_19 (φ := φ + π) (hP a) (hP b) h.le hab (by linarith [hφ.1])
    rw [aux_eq_lem_9875, aux_eq_lem_9875] at this; linarith
  obtain ⟨aux_sym_4153, aux_sym_2090⟩ := hM a
  obtain ⟨hb1, hb2⟩ := hM b
  simp only [aux_sym_9406]
  rw [abs_le]
  rcases le_or_gt b φ with h1 | h1
  · rw [if_pos h1, if_pos (hab.le.trans h1)]; constructor <;> linarith [aux_sym_7533 h1]
  rcases le_or_gt a φ with h2 | h2
  · rw [if_neg (not_le.2 h1), if_pos h2]; split_ifs <;> constructor <;> linarith
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
  rcases le_or_gt b (φ + π) with h3 | h3
  · rw [if_pos h3, if_pos (hab.le.trans h3)]; constructor <;> linarith [down h2 h3]
  rw [if_neg (not_le.2 h3)]
  rcases le_or_gt a (φ + π) with h4 | h4
  · rw [if_pos h4]; constructor <;> linarith
  · rw [if_neg (not_le.2 h4)]; constructor <;> linarith [aux_sym_3485 h4]

omit [Nonempty V] in
theorem sum_le_lem_326 {y : V → AuxNs119} {P : ℝ → AuxNs119} (hP : ∀ θ, AuxNs3832 y θ (P θ))
    (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |aux_sym_3581 φ (P (t (i + 1)) - P (t i))| ≤
      2 * (aux_decl_429 (Set.range y) φ + aux_decl_429 (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => ∑ i ∈ range n, |aux_sym_3581 φ (P (t (i + 1)) - P (t i))| -
      2 * (aux_decl_429 (Set.range y) φ + aux_decl_429 (Set.range y) (φ + π))) π := fun φ => by
    simp only [aux_eq_lem_9875, abs_neg, add_assoc, ← two_mul, aux_lem_3022 (Set.range y) φ]; ring
  rw [← sub_nonpos]
  obtain ⟨φ, hφ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  refine e.trans_le (sub_nonpos.2 ?_)
  set C := aux_sym_9406 (fun θ => aux_sym_3581 φ (P θ)) φ (aux_decl_429 (Set.range y) φ) (aux_decl_429 (Set.range y) (φ + π))
    with hC
  calc _ ≤ ∑ i ∈ range n, (C (t (i + 1)) - C (t i)) := sum_le_sum fun i hi => by
        rw [aux_eq_lem_8386]
        exact aux_le_lem_8346 hP hφ (h0 ▸ ht.monotone i.zero_le) (ht i.lt_succ_self)
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = C (t n) - C (t 0) := sum_range_sub (fun i => C (t i)) n
    _ = _ := by
        rw [hn, h0, hC]
        simp only [aux_sym_9406]
        rw [if_neg (show ¬ 2 * π ≤ φ by linarith [hφ.2, pi_pos]),
          if_neg (show ¬ 2 * π ≤ φ + π by linarith [hφ.2]), if_pos hφ.1, hP0]
        ring

private theorem aux_lem_14106 {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hα : 0 < 2 * π / n := div_pos two_pi_pos (Nat.cast_pos.2 hn)
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα]
    have : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    linarith [hθ.2]
  have h1 := Nat.floor_le (div_nonneg hθ.1 hα.le)
  have h2 := Nat.lt_floor_add_one (θ / (2 * π / n))
  rw [le_div_iff₀ hα] at h1
  rw [div_lt_iff₀ hα] at h2
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

theorem sum_le_lem_163 (y : V → AuxNs119) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → AuxNs119), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |aux_sym_3581 φ (p (i + 1) - p i)| ≤
      2 * (aux_decl_429 (Set.range y) φ + aux_decl_429 (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, aux_decl_429 (Set.range y) θ ≤ aux_sym_3581 θ (p i) + η := by
  obtain ⟨R, hR, hy⟩ := (aux_lem_113 y).exists_pos_norm_le
  obtain ⟨P, hP, hP0⟩ := aux_lem_3416 y
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have aux_sym_1930 : (0 : ℝ) < n := (div_pos (by positivity) hη).trans hn
  set α := 2 * π / n with h_step_13009
  have hα : 0 < α := div_pos two_pi_pos aux_sym_1930
  have hnα : (n : ℝ) * α = 2 * π := by rw [h_step_13009]; field_simp
  have hR' : 4 * R * α < η := by
    rw [div_lt_iff₀ hη] at hn
    have := congrArg (4 * R * ·) hnα
    nlinarith
  refine ⟨n, fun i => P (i * α), by simp [hnα, hP0], fun φ => ?_, fun θ => ?_⟩
  · exact sum_le_lem_326 hP hP0 (t := fun i => i * α)
      (fun a b h => mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hα) (by simp) hnα φ
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  obtain ⟨i, hi, hd⟩ := aux_lem_14106 (Nat.cast_pos.1 aux_sym_1930) hk
  rw [← h_step_13009] at hd
  have e : ∀ q, aux_sym_3581 θ q = aux_sym_3581 (θ - k • (2 * π)) q := fun q => by
    simp [aux_sym_3581, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  refine ⟨i, hi, aux_le_lem_3019 fun v => ?_⟩
  simp only [e]
  have h1 := dist_norm_le_lem_2 (θ - k • (2 * π)) (i * α) (y v)
  have h2 := dist_norm_le_lem_2 (i * α) (θ - k • (2 * π)) (P (i * α))
  rw [dist_comm] at h2
  have h3 := (hP (i * α)).2 v
  have aux_sym_6653 := dist_nonneg (x := θ - k • (2 * π)) (y := (i : ℝ) * α)
  linarith [mul_le_mul (hy _ ⟨v, rfl⟩) hd aux_sym_6653 hR.le, mul_le_mul (hy _ (hP (i * α)).1) hd aux_sym_6653 hR.le]

end aux_sym_4249.AuxNs389.aux_sym_239
