module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Monoid.Prod

@[expose] public section

namespace CoreArithmeticNs226.M
open Filter Topology Set

def ArtinGaloisNs28 {Y : Type} (d : Y → Y → ℝ) (x y : Y) (r : ℝ) (c : Y) : Prop :=
  d x c = r * d x y ∧ d c y = (1 - r) * d x y

structure ConvexMeasureNs1970 (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) : Prop where
  self : ∀ {Y d}, S Y d → ∀ x, d x x = 0
  comm : ∀ {Y d}, S Y d → ∀ x y, d x y = d y x
  det_eq_lem_342 : ∀ {Y d}, S Y d → ∀ x y z, d x z ≤ d x y + d y z
  pull : ∀ {X Y d}, S Y d → ∀ f : X → Y, S X fun a b => d (f a) (f b)
  scale : ∀ {Y d}, S Y d → ∀ s : ℝ, 0 < s → S Y fun a b => s * d a b
  lim : ∀ {Y ι : Type} {d} (F : Filter ι) [F.NeBot] (e : ι → Y → Y → ℝ), (∀ i, S Y (e i)) →
    (∀ a b, Tendsto (fun i => e i a b) F (𝓝 (d a b))) → S Y d
  convexMeasureDef_324 : ∀ {Y d}, S Y d → ∀ a c b b' e e', ∃ K : ℝ, ∀ m v : ℕ, v ≤ m → ∃ l : ℝ,
    l * d a c + m * d b e ≤ K + max (l * (d a b + d b b' + d b' c) + m * d b' e + (v + 1) * d b b')
      (l * (d a e + d e e' + d e' c) + m * d b e' - v * d e e')
  sat : ∀ {Y d}, S Y d → ∃ (Z : Type) (d' : Z → Z → ℝ) (i : Y → Z) (m : Y → Y → ℝ → Z), S Z d' ∧
    (∀ u v, d' (i u) (i v) = d u v) ∧ (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, ArtinGaloisNs28 d' (i x) (i y) r (m x y r)) ∧
    (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, d' (m x y r) (m x y r') ≤ |r - r'| * d x y) ∧
    ∀ x y x' y', ∀ r ∈ Icc (0:ℝ) 1, d' (m x y r) (m x' y' r) ≤ (1 - r) * d x x' + r * d y y'

variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : ConvexMeasureNs1970 S) {Y : Type} {d : Y → Y → ℝ}
include I

lemma ConvexMeasureNs1970.polynomial_rings_eq_lem_2 (h : S Y d) (x y) : 0 ≤ d x y := by
  have := I.det_eq_lem_342 h x y x
  rw [I.self h, I.comm h y x] at this
  linarith

lemma ConvexMeasureNs1970.complexAnalyticDef_38 (h : S Y d) {a c b b' e e'} (h1 : d a b + d b b' + d b' c = d a c)
    (h2 : d a e + d e e' + d e' c = d a c) (h3 : d b b' = d e e') :
    2 * d b e ≤ d b' e + d b e' := by
  wlog hl : d b' e ≤ d b e' generalizing b b' e e'
  · have := this h2 h1 h3.symm (by rw [I.comm h e' b, I.comm h e b']; linarith)
    rw [I.comm h e b, I.comm h e' b, I.comm h e b'] at this
    linarith
  have t1 := I.det_eq_lem_342 h b b' e
  have t2 := I.det_eq_lem_342 h b e' e
  have matrix_linear_le_lem_2088 := I.det_eq_lem_342 h b b' e'
  have matrix_linear_lt_lem_352 := I.det_eq_lem_342 h b' e e'
  rw [I.comm h e' e, ← h3] at t2
  rw [← h3] at matrix_linear_lt_lem_352
  rcases (I.polynomial_rings_eq_lem_2 h b b').eq_or_lt with h0 | hδ
  · rw [← h0] at t1 t2
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ * (2 * d b b') = d b e' - d b' e := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have h_ne_zero_hyp_2022 : 0 ≤ θ := by nlinarith
  have h_le_hyp_10488 : θ ≤ 1 := by nlinarith
  obtain ⟨K, hK⟩ := I.convexMeasureDef_324 h a c b b' e e'
  have key : ∀ m : ℕ, (m : ℝ) * d b e ≤ K + d b b' + m * ((d b' e + d b e') / 2) := by
    intro m
    have hv1 : (⌊θ * m⌋₊ : ℝ) ≤ θ * m := Nat.floor_le (by positivity)
    have matrix_linear_eq_lem_4296 := Nat.lt_floor_add_one (θ * m)
    obtain ⟨l, hl'⟩ :=
      hK m ⌊θ * m⌋₊ (Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) h_le_hyp_10488))
    rw [h1, h2, ← h3] at hl'
    have p1 := mul_le_mul_of_nonneg_right hv1 hδ.le
    have p2 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_4296.le hδ.le
    have core_arithmetic_ne_zero_lem_70 : θ * m * d b b' = m * (d b e' - d b' e) / 2 := by linear_combination (m : ℝ) / 2 * hθ
    rcases le_max_iff.1 (sub_le_iff_le_add'.2 hl') with H | H <;> linarith
  by_contra hc
  obtain ⟨m, hm⟩ := exists_nat_gt ((K + d b b') / (d b e - (d b' e + d b e') / 2))
  rw [div_lt_iff₀ (by linarith)] at hm
  linarith [key m]

lemma ConvexMeasureNs1970.matrix_linear_eq_of_mvpoly_poly_lem_8 (h : S Y d) {x y r c c'} (h1 : ArtinGaloisNs28 d x y r c)
    (h2 : ArtinGaloisNs28 d x y r c') : d c c' = 0 := by
  obtain ⟨Z, D, i, m, IsConvexMeasureExistsPred82, hi, hm, hl, -⟩ := I.sat h
  have hD := I.polynomial_rings_eq_lem_2 IsConvexMeasureExistsPred82
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - r) * d x y := ⟨_, rfl⟩
  have bound : ∀ M : ℕ, 0 < M → d c c' ^ 2 * M ≤ 2 * ρ ^ 2 := by
    intro M hM
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
    obtain ⟨q, hq⟩ : ∃ q, q = ρ / M := ⟨_, rfl⟩
    have hMq : M * q = ρ := by rw [hq]; field_simp
    have key : ∀ c, ArtinGaloisNs28 d x y r c → ∀ j : ℕ, j ≤ M → D (i y) (m y c (j / M)) = j * q ∧
        D (i x) (m y c (j / M)) = d x y - j * q ∧ D (m y c (j / M)) (i c) = ρ - j * q := by
      intro c hc j hj
      obtain ⟨e1, e2⟩ :=
        hm y c (j / M) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hM'.le⟩
      rw [hi, I.comm h y c, hc.2, ← hρ] at e1 e2
      have t := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i x) (i c) (m y c (j / M))
      have t' := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i x) (m y c (j / M)) (i y)
      rw [hi, hc.1, I.comm IsConvexMeasureExistsPred82 (i c)] at t
      rw [hi, I.comm IsConvexMeasureExistsPred82 _ (i y)] at t'
      have : (j : ℝ) / M * ρ = j * q := by rw [hq]; ring
      refine ⟨by rw [e1, this], le_antisymm (by linarith) (by linarith), by rw [e2]; linarith⟩
    have step : ∀ c, ArtinGaloisNs28 d x y r c → ∀ j : ℕ, j + 1 ≤ M →
        D (m y c ((j + 1 : ℕ) / M)) (m y c (j / M)) = q := by
      intro c hc j hj
      have a1 := (key c hc (j + 1) hj).1
      have a0 := (key c hc j (by omega)).1
      have t := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i y) (m y c (j / M)) (m y c ((j + 1 : ℕ) / M))
      have u := hl y c (((j + 1 : ℕ) : ℝ) / M)
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hM'.le⟩ (j / M)
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : j ≤ M)) hM'.le⟩
      rw [I.comm h y c, hc.2, ← hρ, show ((j + 1 : ℕ) : ℝ) / M - j / M = 1 / M by push_cast; ring,
        abs_of_pos (by positivity)] at u
      rw [I.comm IsConvexMeasureExistsPred82 (m y c (j / M))] at t
      have : 1 / (M : ℝ) * ρ = q := by rw [hq]; ring
      push_cast at a1 t u ⊢
      exact le_antisymm (by linarith) (by linarith)
    have edge : ∀ a b : ℕ, a ≤ M → b ≤ M → a = 0 ∨ b = 0 →
        D (m y c (a / M)) (m y c' (b / M)) ^ 2 ≤ q ^ 2 * (((a : ℝ) - b) ^ 2 + a + b) := by
      intro a b ha hb h0
      have matrixLinearDef_800 := (key c h1 a ha).1
      have t := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (m y c (a / M)) (i y) (m y c' (b / M))
      rw [I.comm IsConvexMeasureExistsPred82 _ (i y), matrixLinearDef_800, (key c' h2 b hb).1] at t
      have h0 : (a : ℝ) * b * q ^ 2 = 0 := by rcases h0 with rfl | rfl <;> simp
      nlinarith [pow_le_pow_left₀ (hD _ _) t 2, hD (i y) (m y c (a / M)),
        mul_nonneg (sq_nonneg q) (add_nonneg a.cast_nonneg b.cast_nonneg)]
    have chain : ∀ n a b : ℕ, a + b ≤ n → a ≤ M → b ≤ M →
        D (m y c (a / M)) (m y c' (b / M)) ^ 2 ≤ q ^ 2 * (((a : ℝ) - b) ^ 2 + a + b) := by
      intro n
      induction n with
      | zero => exact fun a b hab ha hb => edge a b ha hb (by omega)
      | succ n ih =>
        intro a b hab ha hb
        by_cases h0 : a = 0 ∨ b = 0
        · exact edge a b ha hb h0
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have f1 := ih a (b + 1) (by omega) (by omega) hb
        have f2 := ih (a + 1) b (by omega) ha (by omega)
        obtain ⟨h_step_hyp_50898, h_le_hyp_3914, -⟩ := key c h1 (a + 1) ha
        obtain ⟨h_step_hyp_25530, h_step_hyp_20736, -⟩ := key c h1 a (by omega)
        obtain ⟨h_step_hyp_48924, h_step_hyp_55352, -⟩ := key c' h2 (b + 1) hb
        obtain ⟨h_step_hyp_11306, h_step_hyp_34832, -⟩ := key c' h2 b (by omega)
        have polynomialRingsDef_692 := step c h1 a ha
        have artin_galois_le_lem_2234 := step c' h2 b hb
        have w := I.complexAnalyticDef_38 IsConvexMeasureExistsPred82 (a := i x) (c := i y) (h1 := by
          rw [h_le_hyp_3914, polynomialRingsDef_692, I.comm IsConvexMeasureExistsPred82 (m y c (a / M)) (i y), h_step_hyp_25530, hi]; push_cast; ring) (h2 := by
          rw [h_step_hyp_55352, artin_galois_le_lem_2234, I.comm IsConvexMeasureExistsPred82 (m y c' (b / M)) (i y), h_step_hyp_11306, hi]; push_cast; ring)
          (polynomialRingsDef_692.trans artin_galois_le_lem_2234.symm)
        have hle : D (m y c ((a + 1 : ℕ) / M)) (m y c' ((b + 1 : ℕ) / M)) ≤
            (D (m y c (a / M)) (m y c' ((b + 1 : ℕ) / M)) +
              D (m y c ((a + 1 : ℕ) / M)) (m y c' (b / M))) / 2 := by linarith
        have := pow_le_pow_left₀ (hD _ _) hle 2
        push_cast at f1 f2 this ⊢
        nlinarith [sq_nonneg (D (m y c (a / M)) (m y c' (((b : ℝ) + 1) / M)) -
          D (m y c (((a : ℝ) + 1) / M)) (m y c' (b / M)))]
    have e := chain (M + M) M M le_rfl le_rfl le_rfl
    have IsNormNormLePred := (key c h1 M le_rfl).2.2
    have h_eq_hyp_3124 := (key c' h2 M le_rfl).2.2
    rw [hMq, sub_self] at IsNormNormLePred h_eq_hyp_3124
    have t := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i c) (m y c (M / M)) (i c')
    have t' := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (m y c (M / M)) (m y c' (M / M)) (i c')
    rw [hi, I.comm IsConvexMeasureExistsPred82 (i c), IsNormNormLePred, zero_add] at t
    rw [h_eq_hyp_3124, add_zero] at t'
    have := pow_le_pow_left₀ (I.polynomial_rings_eq_lem_2 h c c') (t.trans t') 2
    rw [← hMq]
    nlinarith [mul_le_mul_of_nonneg_right (this.trans e) hM'.le]
  by_contra coeff_ne_zero_of_val_lem
  have hpos : 0 < d c c' ^ 2 := pow_pos (lt_of_le_of_ne (I.polynomial_rings_eq_lem_2 h c c') (Ne.symm coeff_ne_zero_of_val_lem)) 2
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ρ ^ 2 / d c c' ^ 2)
  have prop_fld_1538 : 0 < M := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hM)
  rw [div_lt_iff₀ hpos] at hM
  linarith [bound M prop_fld_1538]

lemma ConvexMeasureNs1970.conv (h : S Y d) {x y x' y' r c c'} (hr : r ∈ Icc (0:ℝ) 1) (h1 : ArtinGaloisNs28 d x y r c)
    (h2 : ArtinGaloisNs28 d x' y' r c') : d c c' ≤ (1 - r) * d x x' + r * d y y' := by
  obtain ⟨Z, D, i, m, IsConvexMeasureExistsPred82, hi, hm, -, hc⟩ := I.sat h
  have tr : ∀ {a b c}, ArtinGaloisNs28 d a b r c → D (i c) (m a b r) = 0 := fun hd =>
    I.matrix_linear_eq_of_mvpoly_poly_lem_8 IsConvexMeasureExistsPred82 (by unfold ArtinGaloisNs28; rw [hi, hi, hi]; exact hd) (hm _ _ r hr)
  have t1 := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i c) (m x y r) (i c')
  have t2 := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (m x y r) (m x' y' r) (i c')
  rw [hi, tr h1] at t1
  rw [I.comm IsConvexMeasureExistsPred82 (m x' y' r) (i c'), tr h2] at t2
  linarith [hc x y x' y' r hr]

lemma ConvexMeasureNs1970.tendsto_abs_eventually_lem_6 (h : S Y d) (x r) : ArtinGaloisNs28 d x x r x := by
  simp [ArtinGaloisNs28, I.self h]

omit I in
lemma tendstoDef_26 {ι T : Type} (U : Ultrafilter ι) (f : ι → T → ℝ) (h : ∀ t, ∃ C, ∀ᶠ i in U, |f i t| ≤ C) :
    ∃ g : T → ℝ, ∀ t, Tendsto (fun i => f i t) U (𝓝 (g t)) := by
  choose C hC using h
  have : ∀ t, ∃ x, Tendsto (fun i => f i t) U (𝓝 x) := fun t => by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C t) (b := C t)).ultrafilter_le_nhds
      (U.map fun i => f i t) (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact (hC t).mono fun i hi => abs_le.1 hi)
    exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩
  choose g hg using this
  exact ⟨g, hg⟩

end CoreArithmeticNs226.M

namespace CoreArithmeticNs226.M
open Filter Topology Set
variable {S : ∀ Y : Type, (Y → Y → ℝ) → Prop} (I : ConvexMeasureNs1970 S) {Y : Type} {d : Y → Y → ℝ}

def CoreArithmeticNs1034 (d : Y → Y → ℝ) (γ : ℝ → Y) : Prop :=
  ∀ s ∈ Icc (-1:ℝ) 2, ∀ t ∈ Icc (-1:ℝ) 2, d (γ s) (γ t) = |s - t|
def ConvexMeasureNs2086 (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (L : ℝ → ℝ) : Prop :=
  ∃ (Y : Type) (d : Y → Y → ℝ) (A : Y) (γ : ℝ → Y), S Y d ∧ CoreArithmeticNs1034 d γ ∧ ∀ s, L s = d (γ s) A
def MatrixLinearNs1586 (S : ∀ Y : Type, (Y → Y → ℝ) → Prop) (N : ℝ × ℝ → ℝ) : Prop :=
  S (ℝ × ℝ) (fun u v => N (u - v)) ∧ (∀ r : ℝ, 0 ≤ r → ∀ v, N (r • v) = r * N v) ∧ N (1, 0) = 1

lemma CoreArithmeticNs1034.core_arithmetic_eq_lem_300 {γ} (h : CoreArithmeticNs1034 d γ) {s t r u} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2)
    (hr : r ∈ Icc (0:ℝ) 1)
    (hu : u = (1 - r) * s + r * t) : ArtinGaloisNs28 d (γ s) (γ t) r (γ u) := by
  subst hu
  have hu : (1 - r) * s + r * t ∈ Icc (-1 : ℝ) 2 := by
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hr.1, hr.2]
  unfold ArtinGaloisNs28
  constructor
  · rw [h _ hs _ hu, h _ hs _ ht, show s - ((1 - r) * s + r * t) = r * (s - t) by ring, abs_mul,
      abs_of_nonneg hr.1]
  · rw [h _ hu _ ht, h _ hs _ ht, show (1 - r) * s + r * t - t = (1 - r) * (s - t) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hr.2)]
include I

lemma ConvexMeasureNs2086.IsSumZmodLePred8 {L} (h : ConvexMeasureNs2086 S L) {s t} (hs : s ∈ Icc (-1:ℝ) 2) (ht : t ∈ Icc (-1:ℝ) 2) :
    L s ≤ L t + |s - t| := by
  obtain ⟨Y, d, A, γ, hY, hγ, hL⟩ := h
  rw [hL, hL, ← hγ s hs t ht, add_comm]
  exact I.det_eq_lem_342 hY _ _ _
lemma ConvexMeasureNs2086.convex_eq_lem_2 {L} (h : ConvexMeasureNs2086 S L) : ConvexOn ℝ (Icc (-1) 2) L := by
  refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  obtain ⟨Y, d, A, γ, hY, hγ, hL⟩ := h
  simp only [smul_eq_mul, hL]
  exact I.conv hY ⟨hb, by linarith⟩ (hγ.core_arithmetic_eq_lem_300 hs ht ⟨hb, by linarith⟩ rfl) (I.tendsto_abs_eventually_lem_6 hY A b)

lemma ConvexMeasureNs2086.tendsto_exists_lem {L} (h : ConvexMeasureNs2086 S L) : ∃ β, ∀ s, 0 ≤ s →
    Tendsto (fun e => (L (e * s) - L 0) / e) (𝓝[>] 0) (𝓝 (β * s)) := by
  have hd := (ConvexMeasureNs2086.convex_eq_lem_2 I h).hasDerivWithinAt_rightDeriv_of_mem_interior (x := 0)
    (by rw [interior_Icc]; norm_num)
  replace hd := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))).1 hd
  refine ⟨derivWithin L (Ioi 0) 0, fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simpa using tendsto_const_nhds
  have h0 := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
    Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0)).mul_const s
  rw [zero_mul] at h0
  have hm : Tendsto (fun e : ℝ => e * s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      (by filter_upwards [self_mem_nhdsWithin] with e he using mul_pos he hs)
  refine ((hd.comp hm).mul_const s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have : e ≠ 0 := ne_of_gt he
  have : s ≠ 0 := ne_of_gt hs
  simp only [Function.comp_apply, slope_def_field, sub_zero]
  field_simp

lemma ConvexMeasureNs1970.ConvexMeasureStruct44 (h : S Y d) (n : ℕ) : ∃ (Z : Type) (e : Z → Z → ℝ) (i : Y → Z) (P : ℕ → Z → Prop),
    S Z e ∧
    (∀ u v, e (i u) (i v) = d u v) ∧ (∀ k x, P k (i x)) ∧ (∀ k x, P k x → P (k + 1) x) ∧
    ∀ k < n, ∀ x y r, P k x → P k y → r ∈ Icc (0:ℝ) 1 → ∃ c, P (k + 1) c ∧ ArtinGaloisNs28 e x y r c := by
  induction n with
  | zero => exact ⟨Y, d, id, fun _ _ => True, h, fun _ _ => rfl, fun _ _ => trivial,
      fun _ _ _ => trivial, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨Z, e, i, P, IsConvexMeasureExistsPred82, hi, h0, hP, hk⟩ := ih
    obtain ⟨W, e', j, m, hW, hj, hm, -⟩ := I.sat IsConvexMeasureExistsPred82
    refine ⟨W, e', j ∘ i, fun k z => k ≤ n → ∃ x, P k x ∧ j x = z, hW,
      fun u v => by simp only [Function.comp_apply, hj, hi], fun k x _ => ⟨_, h0 k x, rfl⟩,
      fun k z hz hk' => ?_, fun k hk' x y r hx hy hr => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hz (by omega)
      exact ⟨x, hP k x hx, rfl⟩
    · obtain ⟨x0, hx0, rfl⟩ := hx (by omega)
      obtain ⟨sumDef_200, hy0, rfl⟩ := hy (by omega)
      rcases Nat.lt_or_ge k n with hlt | IsSumExistsPred28
      · obtain ⟨c, hc, hd⟩ := hk k hlt x0 sumDef_200 r hx0 hy0 hr
        refine ⟨j c, fun _ => ⟨c, hc, rfl⟩, ?_⟩
        unfold ArtinGaloisNs28 at hd ⊢
        rw [hj, hj, hj]
        exact hd
      · exact ⟨m x0 sumDef_200 r, fun h' => absurd h' (by omega), hm x0 sumDef_200 r hr⟩

def AbelianHeightsNs314 (d : Y → Y → ℝ) (o : Y) (z : ℝ → Y) : Prop := ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), d o (z e) ≤ e * C

lemma AbelianHeightsNs314.convexMeasureDef_16 (h : S Y d) {o z z'} (hz : AbelianHeightsNs314 d o z) {g : ℝ → ℝ} {c} (hg : Tendsto g (𝓝[>] 0) (𝓝 c))
    (H : ∀ᶠ e in 𝓝[>] (0:ℝ), d (z e) (z' e) ≤ e * g e) : AbelianHeightsNs314 d o z' := by
  obtain ⟨C, hC⟩ := hz
  refine ⟨C + (c + 1), ?_⟩
  filter_upwards [hC, H, hg.eventually (gt_mem_nhds (lt_add_one c)), self_mem_nhdsWithin]
    with e h1 h2 h3 h4
  have h4 : 0 < e := h4
  linarith [I.det_eq_lem_342 h o (z e) (z' e), mul_le_mul_of_nonneg_left h3.le h4.le]

lemma ConvexMeasureNs1970.cone_2 (h : S Y d) (o : Y) : ∃ w : {z // AbelianHeightsNs314 d o z} → {z // AbelianHeightsNs314 d o z} → ℝ, S _ w ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ e * g e) → w z z' ≤ c) ∧
    (∀ z z' (g : ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), e * g e ≤ d (z.1 e) (z'.1 e)) → c ≤ w z z') ∧
    ∀ z z' y y', (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ d (y.1 e) (y'.1 e)) → w z z' ≤ w y y' ∧
      ∀ r, (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) = r * d (y.1 e) (y'.1 e)) →
        w z z' = r * w y y' := by
  let U := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hpos : ∀ᶠ e in (U : Filter ℝ), 0 < e := hU self_mem_nhdsWithin
  obtain ⟨g, hg⟩ := tendstoDef_26 U (fun e (p : {z // AbelianHeightsNs314 d o z} × {z // AbelianHeightsNs314 d o z}) =>
    e⁻¹ * d (p.1.1 e) (p.2.1 e)) (by
      rintro ⟨⟨z, C, hC⟩, ⟨z', C', hC'⟩⟩
      refine ⟨C + C', hU ?_⟩
      filter_upwards [hC, hC', self_mem_nhdsWithin] with e h1 h2 h3
      have h3 : 0 < e := h3
      have := I.det_eq_lem_342 h (z e) o (z' e)
      rw [I.comm h (z e) o] at this
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 h3.le) (I.polynomial_rings_eq_lem_2 h _ _)), inv_mul_le_iff₀ h3]
      linarith)
  refine ⟨fun z z' => g (z, z'), ?_, fun z z' g' c hg' H => ?_, fun z z' g' c hg' H => ?_,
    fun z z' y y' H => ⟨?_, fun r H' => ?_⟩⟩
  · refine I.lim (U : Filter ℝ) (fun e => if 0 < e then fun a b => e⁻¹ * d (a.1 e) (b.1 e)
      else fun a b => d (a.1 e) (b.1 e)) (fun e => ?_) (fun a b => (hg (a, b)).congr' ?_)
    · split_ifs with he
      · exact I.scale (I.pull h fun a : {z // AbelianHeightsNs314 d o z} => a.1 e) _ (inv_pos.2 he)
      · exact I.pull h fun a : {z // AbelianHeightsNs314 d o z} => a.1 e
    · filter_upwards [hpos] with e he
      simp [he]
  · refine le_of_tendsto_of_tendsto (hg (z, z')) (hg'.mono_left hU) ?_
    filter_upwards [hU H, hpos] with e h1 h2
    rw [inv_mul_le_iff₀ h2]
    exact h1
  · refine le_of_tendsto_of_tendsto (hg'.mono_left hU) (hg (z, z')) ?_
    filter_upwards [hU H, hpos] with e h1 h2
    rw [le_inv_mul_iff₀ h2]
    exact h1
  · refine le_of_tendsto_of_tendsto (hg (z, z')) (hg (y, y')) ?_
    filter_upwards [hU H, hpos] with e h1 h2
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h2.le)
  · refine tendsto_nhds_unique_of_eventuallyEq (hg (z, z')) ((hg (y, y')).const_mul r) ?_
    filter_upwards [hU H'] with e h1
    simp only [h1]
    ring

lemma ConvexMeasureNs2086.convexMeasureDef_116 {L} (hL : ConvexMeasureNs2086 S L) : ∃ w : ℝ × ℝ → ℝ × ℝ → ℝ, S _ w ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, ArtinGaloisNs28 w x y r ((1 - r) • x + r • y)) ∧
    (∀ s t t', 0 ≤ s → 0 ≤ t → t ≤ t' → w (s, t) (s, t') = (t' - t) * L 0) ∧
    (∀ s s' t, 0 ≤ s → 0 ≤ s' → 0 ≤ t → w (s, t) (s', t) ≤ |s - s'|) ∧
    (∀ s s', 0 ≤ s → 0 ≤ s' → |s - s'| ≤ w (s, 0) (s', 0)) ∧
    ∀ a ∈ Ico (-1:ℝ) 2, w (1 + a, 0) (1, 1) ≤ L a := by
  obtain ⟨β, hβ⟩ := ConvexMeasureNs2086.tendsto_exists_lem I hL
  have IsSumZmodLePred8 : ∀ {s t : ℝ}, s ∈ Icc (-1 : ℝ) 2 → t ∈ Icc (-1 : ℝ) 2 → L s ≤ L t + |s - t| :=
    ConvexMeasureNs2086.IsSumZmodLePred8 I hL
  obtain ⟨Y, d, A, γ, hY, hγ, h_eq_hyp_5348⟩ := hL
  obtain ⟨Z, D, i, P, IsConvexMeasureExistsPred82, hi, hP0, hPs, hk⟩ := I.ConvexMeasureStruct44 hY 3
  haveI : Nonempty Z := ⟨i A⟩
  choose! m h_eq_hyp_7688 h_le_hyp_6494 using hk
  have hD := I.polynomial_rings_eq_lem_2 IsConvexMeasureExistsPred82
  have hDA : ∀ s, D (i (γ s)) (i A) = L s := fun s => by rw [hi, h_eq_hyp_5348]
  have h_step_hyp_13162 : ∀ s t, s ∈ Icc (-1 : ℝ) 2 → t ∈ Icc (-1 : ℝ) 2 → D (i (γ s)) (i (γ t)) = |s - t| :=
    fun s t hs ht => by rw [hi, hγ s hs t ht]
  have h_deg_le_hyp_6 : ∀ {s t r u}, s ∈ Icc (-1 : ℝ) 2 → t ∈ Icc (-1 : ℝ) 2 → r ∈ Icc (0 : ℝ) 1 →
      u = (1 - r) * s + r * t → ArtinGaloisNs28 D (i (γ s)) (i (γ t)) r (i (γ u)) := fun hs ht hr hu => by
    have := hγ.core_arithmetic_eq_lem_300 hs ht hr hu
    unfold ArtinGaloisNs28 at this ⊢
    rwa [hi, hi, hi]
  have he0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have pos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have matrix_linear_le_lem_2338 : ∀ c : ℝ, ∀ᶠ e in 𝓝[>] (0 : ℝ), e * c ≤ 1 := fun c =>
    (he0.mul_const c).eventually (ge_mem_nhds (by simp))
  have hLc : ∀ s, 0 ≤ s → Tendsto (fun e => L (e * s)) (𝓝[>] 0) (𝓝 (L 0)) := fun s hs => by
    have := ((hβ s hs).mul he0).const_add (L 0)
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [pos] with e he
    rw [div_mul_cancel₀ _ he.ne']
    ring
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ → Z, ∀ s t e, G s t e = m 0 (i (γ (e * s))) (i A) (e * t) :=
    ⟨_, fun _ _ _ => rfl⟩
  have convexMeasureDef_320 : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ᶠ e in 𝓝[>] (0 : ℝ), P 1 (G s t e) ∧
      ArtinGaloisNs28 D (i (γ (e * s))) (i A) (e * t) (G s t e) ∧
      D (i (γ (e * s))) (G s t e) = e * t * L (e * s) ∧
      D (G s t e) (i A) = (1 - e * t) * L (e * s) := fun s t hs ht => by
    filter_upwards [pos, matrix_linear_le_lem_2338 t] with e he measurableDef_2
    have hr : e * t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, measurableDef_2⟩
    have hd := h_le_hyp_6494 0 (by norm_num) _ _ _ (hP0 0 (γ (e * s))) (hP0 0 A) hr
    rw [← hG] at hd
    exact ⟨by rw [hG]; exact h_eq_hyp_7688 0 (by norm_num) _ _ _ (hP0 0 _) (hP0 0 A) hr, hd,
      by rw [hd.1, hDA], by rw [hd.2, hDA]⟩
  have h_le_hyp_720 : ∀ s, 0 ≤ s → AbelianHeightsNs314 D (i (γ 0)) fun e => i (γ (e * s)) := fun s hs => ⟨s, by
    filter_upwards [pos, matrix_linear_le_lem_2338 s] with e he sum_eq_lem_1098
    rw [h_step_hyp_13162 _ _ (by norm_num) ⟨by nlinarith, by linarith⟩, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]⟩
  have h_eq_hyp_696 : ∀ s t, 0 ≤ s → 0 ≤ t → AbelianHeightsNs314 D (i (γ 0)) (G s t) := fun s t hs ht =>
    AbelianHeightsNs314.convexMeasureDef_16 I IsConvexMeasureExistsPred82 (h_le_hyp_720 s hs) ((hLc s hs).const_mul t) (by
      filter_upwards [convexMeasureDef_320 s t hs ht] with e h
      rw [h.2.2.1, mul_assoc])
  obtain ⟨w, hw, mvpoly_poly_ideal_exists_lem_42, hlo, hmono⟩ := I.cone_2 IsConvexMeasureExistsPred82 (i (γ 0))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → {z // AbelianHeightsNs314 D (i (γ 0)) z}, ∀ s t, 0 ≤ s → 0 ≤ t →
      (Φ (s, t)).1 = G s t :=
    ⟨fun p => ⟨_, h_eq_hyp_696 (max p.1 0) (max p.2 0) (le_max_right _ _) (le_max_right _ _)⟩,
      fun s t hs ht => by simp only [max_eq_left hs, max_eq_left ht]⟩
  have mid : ∀ s t : ℝ, ∀ hs : 0 ≤ s, 0 ≤ t → ∀ (z : {z // AbelianHeightsNs314 D (i (γ 0)) z}) (g1 g2 : ℝ → ℝ),
      Tendsto g1 (𝓝[>] 0) (𝓝 (t * L 0)) → Tendsto g2 (𝓝[>] 0) (𝓝 (t * L 0)) →
      (∀ᶠ e in 𝓝[>] (0 : ℝ), P 2 (z.1 e) ∧ D (i (γ (e * s))) (z.1 e) ≤ e * g1 e ∧
        D (z.1 e) (i A) ≤ L (e * s) - e * g2 e) →
      ∃ y : {z // AbelianHeightsNs314 D (i (γ 0)) z}, (∀ᶠ e in 𝓝[>] (0 : ℝ), y.1 e = m 2 (z.1 e) (i A) (e * t)) ∧
        ArtinGaloisNs28 w ⟨_, h_le_hyp_720 s hs⟩ y (1 / 2) z := by
    intro s t hs ht z g1 g2 hg1 hg2 H
    have l1 : Tendsto (fun e => L (e * s) - e * g1 e) (𝓝[>] 0) (𝓝 (L 0)) := by
      simpa using (hLc s hs).sub (he0.mul hg1)
    have sqrtNormIntegralDef : Tendsto (fun e => L (e * s) - e * g2 e) (𝓝[>] 0) (𝓝 (L 0)) := by
      simpa using (hLc s hs).sub (he0.mul hg2)
    have E : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e * t ≤ 1 ∧ D (i (γ (e * s))) (z.1 e) ≤ e * g1 e ∧
        D (z.1 e) (i A) ≤ L (e * s) - e * g2 e ∧
        D (z.1 e) (m 2 (z.1 e) (i A) (e * t)) = e * t * D (z.1 e) (i A) ∧
        D (m 2 (z.1 e) (i A) (e * t)) (i A) = (1 - e * t) * D (z.1 e) (i A) := by
      filter_upwards [H, pos, matrix_linear_le_lem_2338 t] with e h he measurableDef_2
      obtain ⟨d1, d2⟩ := h_le_hyp_6494 2 (by norm_num) (z.1 e) (i A) (e * t) h.1 (hP0 2 A) ⟨by positivity, measurableDef_2⟩
      exact ⟨he, measurableDef_2, h.2.1, h.2.2, d1, d2⟩
    have hy : AbelianHeightsNs314 D (i (γ 0)) fun e => m 2 (z.1 e) (i A) (e * t) :=
      AbelianHeightsNs314.convexMeasureDef_16 I IsConvexMeasureExistsPred82 z.2 (sqrtNormIntegralDef.const_mul t) (E.mono fun e h => by
        rw [h.2.2.2.2.1]
        linarith [mul_le_mul_of_nonneg_left h.2.2.2.1 (mul_nonneg h.1.le ht)])
    refine ⟨⟨_, hy⟩, Eventually.of_forall fun e => rfl, ?_⟩
    have abelianHeightsDef_260 := mvpoly_poly_ideal_exists_lem_42 ⟨_, h_le_hyp_720 s hs⟩ z g1 _ hg1 (E.mono fun e h => h.2.2.1)
    have h_step_hyp_36454 := hlo ⟨_, h_le_hyp_720 s hs⟩ z g2 _ hg2 (E.mono fun e h => by
      dsimp only
      have := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i (γ (e * s))) (z.1 e) (i A)
      rw [hDA] at this
      linarith [h.2.2.2.1])
    have complexAnalyticDef_38 := mvpoly_poly_ideal_exists_lem_42 z ⟨_, hy⟩ _ _ (sqrtNormIntegralDef.const_mul t) (E.mono fun e h => by
      dsimp only
      rw [h.2.2.2.2.1]
      linarith [mul_le_mul_of_nonneg_left h.2.2.2.1 (mul_nonneg h.1.le ht)])
    have h_le_hyp_10930 := hlo z ⟨_, hy⟩ _ _ (l1.const_mul t) (E.mono fun e h => by
      dsimp only
      have := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i (γ (e * s))) (z.1 e) (i A)
      rw [hDA] at this
      rw [h.2.2.2.2.1]
      linarith [mul_le_mul_of_nonneg_left (show L (e * s) - e * g1 e ≤ D (z.1 e) (i A) by
        linarith [h.2.2.1]) (mul_nonneg h.1.le ht)])
    have complexAnalyticDef_128 := hlo ⟨_, h_le_hyp_720 s hs⟩ ⟨_, hy⟩ _ _
      (((hLc s hs).const_mul t).add (((he0.mul_const t).const_sub 1).mul hg2)) (E.mono fun e h => by
        dsimp only
        have := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i (γ (e * s))) (m 2 (z.1 e) (i A) (e * t)) (i A)
        rw [hDA, h.2.2.2.2.2] at this
        linarith [mul_le_mul_of_nonneg_left h.2.2.2.1 (show 0 ≤ 1 - e * t by linarith [h.2.1])])
    have tr := I.det_eq_lem_342 hw ⟨_, h_le_hyp_720 s hs⟩ z ⟨_, hy⟩
    unfold ArtinGaloisNs28
    constructor <;> linarith
  have mvpolyPolyIdealDef_66 : ∀ x y : ℝ × ℝ, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0 : ℝ) 1,
      ArtinGaloisNs28 (fun x y => w (Φ x) (Φ y)) x y r ((1 - r) • x + r • y) := by
    rintro ⟨x1, core_arithmetic_le_lem_5742⟩ ⟨core_arithmetic_le_lem_1694, y2⟩ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ r hr
    replace hx1 : 0 ≤ x1 := hx1
    replace hx2 : 0 ≤ core_arithmetic_le_lem_5742 := hx2
    replace hy1 : 0 ≤ core_arithmetic_le_lem_1694 := hy1
    replace hy2 : 0 ≤ y2 := hy2
    obtain ⟨v1, hv1⟩ : ∃ v, v = (1 - r) * x1 + r * core_arithmetic_le_lem_1694 := ⟨_, rfl⟩
    obtain ⟨v2, matrix_linear_eq_lem_4296⟩ : ∃ v, v = (1 - r) * core_arithmetic_le_lem_5742 + r * y2 := ⟨_, rfl⟩
    rw [show (1 - r) • ((x1, core_arithmetic_le_lem_5742) : ℝ × ℝ) + r • (core_arithmetic_le_lem_1694, y2) = (v1, v2) from
      Prod.ext (by simp [hv1]) (by simp [matrix_linear_eq_lem_4296])]
    have h_eq_hyp_7802 : 0 ≤ v1 := by rw [hv1]; nlinarith [hr.1, hr.2]
    have h_submodule_mem_hyp_16 : 0 ≤ v2 := by rw [matrix_linear_eq_lem_4296]; nlinarith [hr.1, hr.2]
    have hg1 : Tendsto (fun e => (1 - r) * (core_arithmetic_le_lem_5742 * L (e * x1)) + r * (y2 * L (e * core_arithmetic_le_lem_1694))) (𝓝[>] 0)
        (𝓝 (v2 * L 0)) := by
      convert (((hLc x1 hx1).const_mul core_arithmetic_le_lem_5742).const_mul (1 - r)).add
        (((hLc core_arithmetic_le_lem_1694 hy1).const_mul y2).const_mul r) using 2
      rw [matrix_linear_eq_lem_4296]; ring
    have hg2 : Tendsto (fun e => (L (e * v1) - L 0) / e - (1 - r) * ((L (e * x1) - L 0) / e) -
        r * ((L (e * core_arithmetic_le_lem_1694) - L 0) / e) + ((1 - r) * (core_arithmetic_le_lem_5742 * L (e * x1)) + r * (y2 * L (e * core_arithmetic_le_lem_1694))))
        (𝓝[>] 0) (𝓝 (v2 * L 0)) := by
      convert (((hβ v1 h_eq_hyp_7802).sub ((hβ x1 hx1).const_mul (1 - r))).sub
        ((hβ core_arithmetic_le_lem_1694 hy1).const_mul r)).add hg1 using 2
      rw [hv1]; ring
    obtain ⟨u, hu⟩ : ∃ u : ℝ → Z, ∀ e, u e = m 1 (G x1 core_arithmetic_le_lem_5742 e) (G core_arithmetic_le_lem_1694 y2 e) r := ⟨_, fun _ => rfl⟩
    have PolynomialRingsNs1186 : ∀ᶠ e in 𝓝[>] (0 : ℝ), P 2 (u e) ∧ ArtinGaloisNs28 D (G x1 core_arithmetic_le_lem_5742 e) (G core_arithmetic_le_lem_1694 y2 e) r (u e) ∧
        D (i (γ (e * v1))) (u e) ≤ e * ((1 - r) * (core_arithmetic_le_lem_5742 * L (e * x1)) + r * (y2 * L (e * core_arithmetic_le_lem_1694))) ∧
        D (u e) (i A) ≤ L (e * v1) - e * ((L (e * v1) - L 0) / e -
          (1 - r) * ((L (e * x1) - L 0) / e) - r * ((L (e * core_arithmetic_le_lem_1694) - L 0) / e) +
            ((1 - r) * (core_arithmetic_le_lem_5742 * L (e * x1)) + r * (y2 * L (e * core_arithmetic_le_lem_1694)))) := by
      filter_upwards [convexMeasureDef_320 x1 core_arithmetic_le_lem_5742 hx1 hx2, convexMeasureDef_320 core_arithmetic_le_lem_1694 y2 hy1 hy2, pos, matrix_linear_le_lem_2338 x1, matrix_linear_le_lem_2338 core_arithmetic_le_lem_1694] with e convexMeasureDef_464 gy he ex mvpolyPolyMvpolyDef_202
      have du := h_le_hyp_6494 1 (by norm_num) _ _ r convexMeasureDef_464.1 gy.1 hr
      rw [← hu] at du
      have c1 := I.conv IsConvexMeasureExistsPred82 hr (h_deg_le_hyp_6 (s := e * x1) (t := e * core_arithmetic_le_lem_1694) (u := e * v1)
        ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩ hr (by rw [hv1]; ring)) du
      have c2 := I.conv IsConvexMeasureExistsPred82 hr du (I.tendsto_abs_eventually_lem_6 IsConvexMeasureExistsPred82 (i A) r)
      rw [convexMeasureDef_464.2.2.1, gy.2.2.1] at c1
      rw [convexMeasureDef_464.2.2.2, gy.2.2.2] at c2
      refine ⟨by rw [hu]; exact h_eq_hyp_7688 1 (by norm_num) _ _ r convexMeasureDef_464.1 gy.1 hr, du, c1.trans_eq (by ring),
        c2.trans_eq ?_⟩
      linear_combination div_mul_cancel₀ (L (e * v1) - L 0) he.ne' -
        (1 - r) * div_mul_cancel₀ (L (e * x1) - L 0) he.ne' -
          r * div_mul_cancel₀ (L (e * core_arithmetic_le_lem_1694) - L 0) he.ne'
    have combinatoricsGraphDef_132 : AbelianHeightsNs314 D (i (γ 0)) u := AbelianHeightsNs314.convexMeasureDef_16 I IsConvexMeasureExistsPred82 (h_le_hyp_720 v1 h_eq_hyp_7802) hg1 (PolynomialRingsNs1186.mono fun e h => h.2.2.1)
    obtain ⟨MatrixLinearNs1718, h_le_hyp_11368, core_arithmetic_eq_lem_3242⟩ := mid v1 v2 h_eq_hyp_7802 h_submodule_mem_hyp_16 ⟨u, combinatoricsGraphDef_132⟩ _ _ hg1 hg2
      (PolynomialRingsNs1186.mono fun e h => ⟨h.1, h.2.2.1, h.2.2.2⟩)
    obtain ⟨WittSubspaceNs1126, h_mem_hyp_2592, has_deriv_eq_lem_62⟩ := mid v1 v2 h_eq_hyp_7802 h_submodule_mem_hyp_16 (Φ (v1, v2)) _ _ ((hLc v1 h_eq_hyp_7802).const_mul v2)
      ((hLc v1 h_eq_hyp_7802).const_mul v2) (by
        filter_upwards [convexMeasureDef_320 v1 v2 h_eq_hyp_7802 h_submodule_mem_hyp_16] with e h
        rw [hΦ v1 v2 h_eq_hyp_7802 h_submodule_mem_hyp_16]
        exact ⟨hPs 1 _ h.1, h.2.2.1.trans_le (le_of_eq (by ring)),
          h.2.2.2.trans_le (le_of_eq (by ring))⟩)
    have hm1 := (hmono MatrixLinearNs1718 WittSubspaceNs1126 ⟨u, combinatoricsGraphDef_132⟩ (Φ (v1, v2)) (by
      filter_upwards [h_le_hyp_11368, h_mem_hyp_2592, PolynomialRingsNs1186, convexMeasureDef_320 v1 v2 h_eq_hyp_7802 h_submodule_mem_hyp_16, pos, matrix_linear_le_lem_2338 v2] with e h1 h2 h3 h4 he ev
      rw [h1, h2, hΦ v1 v2 h_eq_hyp_7802 h_submodule_mem_hyp_16]
      have hr : e * v2 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, ev⟩
      have c := I.conv IsConvexMeasureExistsPred82 hr (h_le_hyp_6494 2 (by norm_num) _ (i A) _ h3.1 (hP0 2 A) hr)
        (h_le_hyp_6494 2 (by norm_num) _ (i A) _ (hPs 1 _ h4.1) (hP0 2 A) hr)
      rw [I.self IsConvexMeasureExistsPred82, mul_zero, add_zero] at c
      nlinarith [mul_nonneg hr.1 (hD (u e) (G v1 v2 e))])).1
    have z0 : w ⟨u, combinatoricsGraphDef_132⟩ (Φ (v1, v2)) = 0 := by
      have hc := I.conv hw ⟨by norm_num, by norm_num⟩ core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62
      rw [I.self hw] at hc
      linarith [I.polynomial_rings_eq_lem_2 hw ⟨u, combinatoricsGraphDef_132⟩ (Φ (v1, v2))]
    have a1 := (hmono (Φ (x1, core_arithmetic_le_lem_5742)) ⟨u, combinatoricsGraphDef_132⟩ (Φ (x1, core_arithmetic_le_lem_5742)) (Φ (core_arithmetic_le_lem_1694, y2)) (by
      filter_upwards [PolynomialRingsNs1186] with e h
      rw [hΦ x1 core_arithmetic_le_lem_5742 hx1 hx2, hΦ core_arithmetic_le_lem_1694 y2 hy1 hy2]
      exact h.2.1.1.trans_le (mul_le_of_le_one_left (hD _ _) hr.2))).2 r (by
        filter_upwards [PolynomialRingsNs1186] with e h
        rw [hΦ x1 core_arithmetic_le_lem_5742 hx1 hx2, hΦ core_arithmetic_le_lem_1694 y2 hy1 hy2]
        exact h.2.1.1)
    have a2 := (hmono ⟨u, combinatoricsGraphDef_132⟩ (Φ (core_arithmetic_le_lem_1694, y2)) (Φ (x1, core_arithmetic_le_lem_5742)) (Φ (core_arithmetic_le_lem_1694, y2)) (by
      filter_upwards [PolynomialRingsNs1186] with e h
      rw [hΦ x1 core_arithmetic_le_lem_5742 hx1 hx2, hΦ core_arithmetic_le_lem_1694 y2 hy1 hy2]
      exact h.2.1.2.trans_le (mul_le_of_le_one_left (hD _ _) (by linarith [hr.1])))).2 (1 - r) (by
        filter_upwards [PolynomialRingsNs1186] with e h
        rw [hΦ x1 core_arithmetic_le_lem_5742 hx1 hx2, hΦ core_arithmetic_le_lem_1694 y2 hy1 hy2]
        exact h.2.1.2)
    have t1 := I.det_eq_lem_342 hw (Φ (x1, core_arithmetic_le_lem_5742)) ⟨u, combinatoricsGraphDef_132⟩ (Φ (v1, v2))
    have t2 := I.det_eq_lem_342 hw (Φ (x1, core_arithmetic_le_lem_5742)) (Φ (v1, v2)) ⟨u, combinatoricsGraphDef_132⟩
    have matrix_linear_le_lem_2088 := I.det_eq_lem_342 hw (Φ (v1, v2)) ⟨u, combinatoricsGraphDef_132⟩ (Φ (core_arithmetic_le_lem_1694, y2))
    have matrix_linear_lt_lem_352 := I.det_eq_lem_342 hw ⟨u, combinatoricsGraphDef_132⟩ (Φ (v1, v2)) (Φ (core_arithmetic_le_lem_1694, y2))
    have cm := I.comm hw ⟨u, combinatoricsGraphDef_132⟩ (Φ (v1, v2))
    dsimp only [ArtinGaloisNs28]
    constructor <;> linarith
  have h_le_hyp_6744 : ∀ s t, 0 ≤ s → 0 ≤ t → w (Φ (s, 0)) (Φ (s, t)) = t * L 0 := by
    intro s t hs ht
    have H : ∀ᶠ e in 𝓝[>] (0 : ℝ), D ((Φ (s, 0)).1 e) ((Φ (s, t)).1 e) = e * (t * L (e * s)) := by
      filter_upwards [convexMeasureDef_320 s 0 hs le_rfl, convexMeasureDef_320 s t hs ht] with e h0 h1
      rw [hΦ s 0 hs le_rfl, hΦ s t hs ht]
      linarith [h0.2.2.1, h1.2.2.1, I.det_eq_lem_342 IsConvexMeasureExistsPred82 (G s 0 e) (i (γ (e * s))) (G s t e),
        I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i (γ (e * s))) (G s 0 e) (G s t e), I.comm IsConvexMeasureExistsPred82 (G s 0 e) (i (γ (e * s)))]
    exact le_antisymm (mvpoly_poly_ideal_exists_lem_42 _ _ _ _ ((hLc s hs).const_mul t) (H.mono fun e h => h.le))
      (hlo _ _ _ _ ((hLc s hs).const_mul t) (H.mono fun e h => h.ge))
  refine ⟨fun x y => w (Φ x) (Φ y), I.pull hw Φ, mvpolyPolyIdealDef_66, fun s t t' hs ht h_ne_hyp_304 => ?_,
    fun s s' t hs hs' ht => ?_, fun s s' hs hs' => ?_, fun a ha => ?_⟩ <;> beta_reduce
  · rcases h_ne_hyp_304.eq_or_lt with rfl | hlt
    · rw [sub_self, zero_mul]
      exact I.self hw _
    have ht' : 0 < t' := ht.trans_lt hlt
    have hd := mvpolyPolyIdealDef_66 (s, 0) (s, t') (Prod.le_def.2 ⟨hs, le_rfl⟩) (Prod.le_def.2 ⟨hs, ht'.le⟩) (t / t')
      ⟨by positivity, (div_le_one ht').2 h_ne_hyp_304⟩
    rw [show (1 - t / t') • ((s, 0) : ℝ × ℝ) + (t / t') • (s, t') = (s, t) from
      Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
        (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
            exact div_mul_cancel₀ _ ht'.ne')] at hd
    have h2 : w (Φ (s, t)) (Φ (s, t')) = (1 - t / t') * w (Φ (s, 0)) (Φ (s, t')) := hd.2
    rw [h2, h_le_hyp_6744 s t' hs ht'.le]
    linear_combination (-L 0) * div_mul_cancel₀ t ht'.ne'
  · refine mvpoly_poly_ideal_exists_lem_42 _ _ (fun _ => |s - s'|) _ tendsto_const_nhds ?_
    filter_upwards [convexMeasureDef_320 s t hs ht, convexMeasureDef_320 s' t hs' ht, pos, matrix_linear_le_lem_2338 s, matrix_linear_le_lem_2338 s', matrix_linear_le_lem_2338 t] with e h1 h2 he sum_eq_lem_1098 es' measurableDef_2
    simp only [hΦ s t hs ht, hΦ s' t hs' ht]
    have c := I.conv IsConvexMeasureExistsPred82 ⟨by positivity, measurableDef_2⟩ h1.2.1 h2.2.1
    rw [I.self IsConvexMeasureExistsPred82, h_step_hyp_13162 _ _ ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩, ← mul_sub,
      abs_mul, abs_of_pos he] at c
    nlinarith [mul_nonneg (mul_nonneg he.le ht) (mul_nonneg he.le (abs_nonneg (s - s')))]
  · refine hlo _ _ (fun _ => |s - s'|) _ tendsto_const_nhds ?_
    filter_upwards [convexMeasureDef_320 s 0 hs le_rfl, convexMeasureDef_320 s' 0 hs' le_rfl, pos, matrix_linear_le_lem_2338 s, matrix_linear_le_lem_2338 s'] with e h1 h2 he sum_eq_lem_1098 es'
    simp only [hΦ s 0 hs le_rfl, hΦ s' 0 hs' le_rfl]
    have t1 := I.det_eq_lem_342 IsConvexMeasureExistsPred82 (i (γ (e * s))) (G s 0 e) (i (γ (e * s')))
    rw [h_step_hyp_13162 _ _ ⟨by nlinarith, by linarith⟩ ⟨by nlinarith, by linarith⟩, ← mul_sub, abs_mul,
      abs_of_pos he] at t1
    linarith [h1.2.2.1, h2.2.2.1, I.det_eq_lem_342 IsConvexMeasureExistsPred82 (G s 0 e) (G s' 0 e) (i (γ (e * s'))),
      I.comm IsConvexMeasureExistsPred82 (G s' 0 e) (i (γ (e * s')))]
  · obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := ha
    have h_step_hyp_62540 : 0 ≤ 1 + a := by linarith
    refine mvpoly_poly_ideal_exists_lem_42 _ _ (fun e => L a + e) _ (by simpa using he0.const_add (L a)) ?_
    filter_upwards [convexMeasureDef_320 (1 + a) 0 h_step_hyp_62540 le_rfl, convexMeasureDef_320 1 1 zero_le_one zero_le_one, pos, matrix_linear_le_lem_2338 1,
      he0.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < 2 - a))] with e h1 h2 he e1 e2
    simp only [hΦ (1 + a) 0 h_step_hyp_62540 le_rfl, hΦ 1 1 zero_le_one zero_le_one]
    have hr : e * 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, e1⟩
    have c := I.conv IsConvexMeasureExistsPred82 hr (h_deg_le_hyp_6 (s := e * 1) (t := e + a) (u := e * (1 + a))
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hr (by ring)) h2.2.1
    rw [I.self IsConvexMeasureExistsPred82, hDA] at c
    have lp := IsSumZmodLePred8 (show e + a ∈ Icc (-1 : ℝ) 2 from ⟨by linarith, by linarith⟩)
      (show a ∈ Icc (-1 : ℝ) 2 from ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406.le⟩)
    rw [add_sub_cancel_right, abs_of_pos he] at lp
    linarith [h1.2.2.1, mul_le_mul_of_nonneg_left lp he.le,
      I.det_eq_lem_342 IsConvexMeasureExistsPred82 (G (1 + a) 0 e) (i (γ (e * (1 + a)))) (G 1 1 e),
      I.comm IsConvexMeasureExistsPred82 (G (1 + a) 0 e) (i (γ (e * (1 + a))))]

lemma ConvexMeasureNs2086.flat {L} (hL : ConvexMeasureNs2086 S L) : ∃ N, MatrixLinearNs1586 S N ∧ N (0, -1) = L 0 ∧
    ∀ a ∈ Ico (-1:ℝ) 2, N (a, -1) ≤ L a := by
  obtain ⟨w, hw, mvpolyPolyIdealDef_66, prodDef_104, matrix_eq_of_mvpoly_poly_lem_14, mvpoly_poly_matrix_exists_lem_18, last⟩ := ConvexMeasureNs2086.convexMeasureDef_116 I hL
  have mk : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 ≤ q.2 → 0 ≤ q := fun q h1 h2 => Prod.le_def.2 ⟨h1, h2⟩
  have IsMvpolyPolyCardExistsPred10 : ∀ p q : ℝ × ℝ, 0 ≤ p → 0 ≤ q → w p q ≤ |p.1 - q.1| + |p.2 - q.2| * L 0 := by
    rintro ⟨p1, p2⟩ ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ ⟨hp1, hp2⟩ ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩
    have h2 : w (witt_subspace_eq_lem_336, p2) (witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182) = |p2 - core_arithmetic_exists_lem_182| * L 0 := by
      rcases le_total p2 core_arithmetic_exists_lem_182 with h | h
      · rw [prodDef_104 witt_subspace_eq_lem_336 p2 core_arithmetic_exists_lem_182 polynomial_rings_eq_lem_774 hp2 h, abs_of_nonpos (sub_nonpos.2 h)]
        ring
      · rw [I.comm hw, prodDef_104 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 p2 polynomial_rings_eq_lem_774 norm_le_lem_540 h, abs_of_nonneg (sub_nonneg.2 h)]
    show w (p1, p2) (witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182) ≤ |p1 - witt_subspace_eq_lem_336| + |p2 - core_arithmetic_exists_lem_182| * L 0
    linarith [I.det_eq_lem_342 hw (p1, p2) (witt_subspace_eq_lem_336, p2) (witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182), matrix_eq_of_mvpoly_poly_lem_14 p1 witt_subspace_eq_lem_336 p2 hp1 polynomial_rings_eq_lem_774 hp2]
  have he0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have mono : ∀ x y z : ℝ × ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → w (x + z) (y + z) ≤ w x y := by
    intro x y z hx hy hz
    have hT : Tendsto (fun r : ℝ => (1 - r) * w x y + r * (|x.1 - y.1| + |x.2 - y.2| * L 0))
        (𝓝[>] 0) (𝓝 (w x y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun r : ℝ =>
        (1 - r) * w x y + r * (|x.1 - y.1| + |x.2 - y.2| * L 0)).tendsto' 0 _ (by simp))
    refine ge_of_tendsto hT ?_
    filter_upwards [self_mem_nhdsWithin, he0.eventually (ge_mem_nhds one_pos)] with r hr hr1
    have hr : 0 < r := hr
    have pt : ∀ u : ℝ × ℝ, (1 - r) • u + r • (u + r⁻¹ • z) = u + z := fun u => by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]
      abel
    have hz' : 0 ≤ r⁻¹ • z := smul_nonneg (inv_nonneg.2 hr.le) hz
    have d1 := mvpolyPolyIdealDef_66 x (x + r⁻¹ • z) hx (add_nonneg hx hz') r ⟨hr.le, hr1⟩
    have d2 := mvpolyPolyIdealDef_66 y (y + r⁻¹ • z) hy (add_nonneg hy hz') r ⟨hr.le, hr1⟩
    rw [pt x] at d1
    rw [pt y] at d2
    have c := I.conv hw ⟨hr.le, hr1⟩ d1 d2
    have b := IsMvpolyPolyCardExistsPred10 (x + r⁻¹ • z) (y + r⁻¹ • z) (add_nonneg hx hz') (add_nonneg hy hz')
    simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] at b
    nlinarith [mul_le_mul_of_nonneg_left b hr.le]
  have hom : ∀ (p x : ℝ × ℝ) (l : ℝ), 1 ≤ l → 0 ≤ x → 0 ≤ p + x →
      w (p + x) x ≤ w (p + l • x) (l • x) := by
    intro p x l hl hx hpx
    have convexMeasureDef_642 : 0 < l := by linarith
    have hm : l⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 convexMeasureDef_642.le, inv_le_one_of_one_le₀ hl⟩
    have pt : ∀ u : ℝ × ℝ, (1 - l⁻¹) • (0 : ℝ × ℝ) + l⁻¹ • (l • u) = u := fun u => by
      rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ convexMeasureDef_642.ne', one_smul]
    have d1 := mvpolyPolyIdealDef_66 0 (l • (p + x)) le_rfl (smul_nonneg convexMeasureDef_642.le hpx) _ hm
    have d2 := mvpolyPolyIdealDef_66 0 (l • x) le_rfl (smul_nonneg convexMeasureDef_642.le hx) _ hm
    rw [pt] at d1
    rw [pt] at d2
    have c := I.conv hw hm d1 d2
    rw [I.self hw, mul_zero, zero_add] at c
    have d3 := mvpolyPolyIdealDef_66 (l • x) (l • (p + x)) (smul_nonneg convexMeasureDef_642.le hx) (smul_nonneg convexMeasureDef_642.le hpx) _ hm
    rw [show (1 - l⁻¹) • (l • x) + l⁻¹ • (l • (p + x)) = p + l • x by
      rw [smul_smul, smul_smul, sub_mul, one_mul, inv_mul_cancel₀ convexMeasureDef_642.ne', one_smul, sub_smul,
        one_smul]
      abel] at d3
    have matrix_linear_eq_lem_9940 := d3.1
    rw [I.comm hw (l • x) (l • (p + x))] at matrix_linear_eq_lem_9940
    rw [I.comm hw (p + l • x) (l • x), matrix_linear_eq_lem_9940]
    exact c
  have T : ∀ p x z : ℝ × ℝ, 0 < x.1 → 0 < x.2 → 0 ≤ p + x → 0 ≤ z →
      w (p + (x + z)) (x + z) = w (p + x) x := by
    intro p x z h1 h2 hpx hz
    have hx : 0 ≤ x := mk x h1.le h2.le
    have matrix_linear_eq_lem_13028 : 0 ≤ z.1 := hz.1
    have hz2 : 0 ≤ z.2 := hz.2
    refine le_antisymm ?_ ?_
    · rw [← add_assoc]
      exact mono _ _ _ hpx hx hz
    have witt_subspace_eq_lem_336 : z.1 / x.1 * x.1 = z.1 := div_mul_cancel₀ _ h1.ne'
    have core_arithmetic_exists_lem_182 : z.2 / x.2 * x.2 = z.2 := div_mul_cancel₀ _ h2.ne'
    have r1 := mul_nonneg (div_nonneg matrix_linear_eq_lem_13028 h1.le) h2.le
    have r2 := mul_nonneg (div_nonneg hz2 h2.le) h1.le
    have h_log_norm_hyp_2 : 0 ≤ (1 + (z.1 / x.1 + z.2 / x.2)) • x - (x + z) := mk _
      (by simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith)
      (by simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith)
    have m := mono (p + (x + z)) (x + z) _ (by rw [← add_assoc]; exact add_nonneg hpx hz)
      (add_nonneg hx hz) h_log_norm_hyp_2
    rw [show p + (x + z) + ((1 + (z.1 / x.1 + z.2 / x.2)) • x - (x + z)) =
        p + (1 + (z.1 / x.1 + z.2 / x.2)) • x by abel,
      show x + z + ((1 + (z.1 / x.1 + z.2 / x.2)) • x - (x + z)) =
        (1 + (z.1 / x.1 + z.2 / x.2)) • x by abel] at m
    exact (hom p x _ (by linarith [div_nonneg matrix_linear_eq_lem_13028 h1.le, div_nonneg hz2 h2.le]) hx hpx).trans m
  have ho : ∀ p : ℝ × ℝ, (0 : ℝ) < |p.1| + 1 ∧ (0 : ℝ) < |p.2| + 1 ∧
      0 ≤ p + (|p.1| + 1, |p.2| + 1) := fun p => ⟨by positivity, by positivity,
    mk _ (by show 0 ≤ p.1 + (|p.1| + 1); linarith [neg_abs_le p.1])
      (by show 0 ≤ p.2 + (|p.2| + 1); linarith [neg_abs_le p.2])⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ × ℝ → ℝ, ∀ p x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → 0 ≤ p + x →
      N p = w (p + x) x := by
    refine ⟨fun p => w (p + (|p.1| + 1, |p.2| + 1)) (|p.1| + 1, |p.2| + 1), fun p x h1 h2 hpx => ?_⟩
    obtain ⟨c1, c2, hpc⟩ := ho p
    show w (p + (|p.1| + 1, |p.2| + 1)) (|p.1| + 1, |p.2| + 1) = w (p + x) x
    rw [← T p (|p.1| + 1, |p.2| + 1) x c1 c2 hpc (mk x h1.le h2.le),
      ← T p x (|p.1| + 1, |p.2| + 1) h1 h2 hpx (mk _ c1.le c2.le), add_comm x]
  have key : ∀ r, 0 < r → r ≤ 1 → ∀ p, N (r • p) = r * N p := by
    intro r h0 h1 p
    obtain ⟨c1, c2, hpx⟩ := ho p
    set o : ℝ × ℝ := (|p.1| + 1, |p.2| + 1)
    have hx : 0 ≤ o := mk o c1.le c2.le
    have eq : (1 - r) • o + r • (p + o) = r • p + o := by
      rw [smul_add, sub_smul, one_smul]
      abel
    have d := mvpolyPolyIdealDef_66 _ _ hx hpx r ⟨h0.le, h1⟩
    rw [eq] at d
    have hrx : 0 ≤ (1 - r) • o + r • (p + o) :=
      add_nonneg (smul_nonneg (by linarith) hx) (smul_nonneg h0.le hpx)
    rw [eq] at hrx
    rw [hN (r • p) o c1 c2 hrx, hN p o c1 c2 hpx, I.comm hw (r • p + o), d.1, I.comm hw o]
  refine ⟨N, ⟨?_, fun r hr p => ?_, ?_⟩, ?_, ?_⟩
  · refine I.lim (Filter.atTop : Filter ℕ)
      (fun n u v => w (u + ((n : ℝ), (n : ℝ))) (v + ((n : ℝ), (n : ℝ))))
      (fun n => I.pull hw fun u => u + ((n : ℝ), (n : ℝ))) (fun u v => tendsto_const_nhds.congr' ?_)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (|u.1| + |u.2| + |v.1| + |v.2|)] with n hn
    have a1 := neg_abs_le u.1
    have a2 := neg_abs_le u.2
    have a3 := neg_abs_le v.1
    have polynomial_rings_le_lem_1128 := neg_abs_le v.2
    have mvpoly_poly_eq_lem_1986 := abs_nonneg u.1
    have polynomial_rings_eq_lem_4406 := abs_nonneg u.2
    have polynomial_rings_eq_lem_3516 := abs_nonneg v.1
    have polynomial_rings_exists_lem_690 := abs_nonneg v.2
    have e : u - v + (v + ((n : ℝ), (n : ℝ))) = u + ((n : ℝ), (n : ℝ)) := by abel
    rw [hN (u - v) (v + ((n : ℝ), (n : ℝ))) (by show 0 < v.1 + n; linarith)
      (by show 0 < v.2 + n; linarith)
      (by rw [e]; exact mk _ (by show 0 ≤ u.1 + n; linarith) (by show 0 ≤ u.2 + n; linarith)), e]
  · rcases hr.eq_or_lt with rfl | hr
    · rw [zero_smul, zero_mul, hN 0 (1, 1) one_pos one_pos
        (by rw [zero_add]; exact mk _ zero_le_one zero_le_one), zero_add, I.self hw]
    rcases le_total r 1 with h1 | h1
    · exact key r hr h1 p
    have := key r⁻¹ (inv_pos.2 hr) (inv_le_one_of_one_le₀ h1) (r • p)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
    rw [this, mul_inv_cancel_left₀ hr.ne']
  · apply le_antisymm
    · rw [hN (1, 0) (1, 1) one_pos one_pos (mk _ (by norm_num) (by norm_num))]
      have := IsMvpolyPolyCardExistsPred10 ((1, 0) + (1, 1)) (1, 1) (mk _ (by norm_num) (by norm_num))
        (mk _ zero_le_one zero_le_one)
      norm_num at this ⊢
      linarith
    have lt : Tendsto (fun t : ℝ => 1 - 2 * t * L 0) (𝓝[>] 0) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ => 1 - 2 * t * L 0).tendsto' 0 1 (by simp))
    refine le_of_tendsto lt ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    rw [hN (1, 0) (1, t) one_pos ht (mk _ (by norm_num) (by show (0 : ℝ) ≤ 0 + t; linarith)),
      show ((1 : ℝ), (0 : ℝ)) + (1, t) = (2, t) by rw [Prod.mk_add_mk]; norm_num]
    have h0 : (1 : ℝ) ≤ w (2, 0) (1, 0) := by
      have := mvpoly_poly_matrix_exists_lem_18 2 1 (by norm_num) (by norm_num)
      norm_num at this
      exact this
    linarith [I.det_eq_lem_342 hw (2, 0) (2, t) (1, 0), I.det_eq_lem_342 hw (2, t) (1, t) (1, 0),
      prodDef_104 2 0 t (by norm_num) le_rfl ht.le, prodDef_104 1 0 t (by norm_num) le_rfl ht.le,
      I.comm hw (1, t) (1, 0)]
  · rw [hN (0, -1) (1, 1) one_pos one_pos (mk _ (by norm_num) (by norm_num)),
      show ((0 : ℝ), (-1 : ℝ)) + (1, 1) = (1, 0) by rw [Prod.mk_add_mk]; norm_num,
      prodDef_104 1 0 1 zero_le_one le_rfl zero_le_one]
    ring
  · rintro a ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩
    rw [hN (a, -1) (1, 1) one_pos one_pos (mk _ (by show 0 ≤ a + 1; linarith) (by norm_num)),
      show ((a, -1) + (1, 1) : ℝ × ℝ) = (1 + a, 0) from Prod.ext (add_comm a 1) (by norm_num)]
    exact last a ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩
end CoreArithmeticNs226.M
