module

public import Proofs.General.AuxModule5
public import Proofs.Integration.Integral
import Proofs.Norm.NormOption

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
open AuxNs5795 hiding continuous_lem_33
variable {V V' : Type} [Fintype V] [Fintype V']

theorem aux_eq_lem_11216 (y : V → AuxNs119) : aux_sym_9435 y = aux_sym_8658 (Set.range y) := by
  simp only [Flat.aux_sym_9435, aux_sym_8658, i_sup_eq_lem_72]

section sets
variable {K K' : Set AuxNs119}

theorem continuous_lem_33 (hK : Bornology.IsBounded K) : Continuous (aux_decl_429 K) :=
  AuxNs5795.continuous_lem_33 hK

theorem aux_eq_zero_lem_1794 (p : AuxNs119) : aux_sym_8658 {p} = 0 := by
  simp only [aux_sym_8658, aux_eq_lem_13936, integral_eq_zero_lem_9, zero_div]

private theorem aux_eq_zero_lem_1427 : aux_sym_8658 ∅ = 0 := by simp [aux_sym_8658, aux_eq_lem_9297]

private theorem aux_le_lem_6097 (h : K ⊆ K') (aux_sym_8036 : K.Nonempty)
    (hK' : Bornology.IsBounded K') : aux_sym_8658 K ≤ aux_sym_8658 K' := by
  simpa using aux_le_lem_3811 (hK'.subset h) hK' 0 0 fun θ => by
    simpa [aux_eq_zero_lem_1202] using aux_le_lem_7122 h aux_sym_8036 hK' θ

theorem aux_le_lem_9185 (hK : Bornology.IsBounded K) : 0 ≤ aux_sym_8658 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact aux_eq_zero_lem_1427.ge
  · exact (aux_eq_zero_lem_1794 p).ge.trans (aux_le_lem_6097 (by simpa using hp) ⟨p, rfl⟩ hK)

theorem aux_le_lem_2406 (h : K ⊆ K') (hK' : Bornology.IsBounded K') : aux_sym_8658 K ≤ aux_sym_8658 K' := by
  rcases K.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact aux_eq_zero_lem_1427.le.trans (aux_le_lem_9185 hK')
  · exact aux_le_lem_6097 h aux_sym_8036 hK'

theorem convex_eq_lem_2 (hK : Bornology.IsBounded K) : aux_sym_8658 (convexHull ℝ K) = aux_sym_8658 K := by
  rw [aux_sym_8658, aux_sym_8658, convex_eq_lem hK]

private theorem dist_eq_lem_92 (p q : AuxNs119) : aux_sym_8658 (Set.range ![p, q]) = dist p q := by
  simp only [aux_sym_8658, aux_eq_lem_10107, integral_dist_eq_lem_9]; ring

theorem dist_le_lem_373 (hK : Bornology.IsBounded K) {p q : AuxNs119} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ aux_sym_8658 K := by
  rw [← dist_eq_lem_92]
  exact aux_le_lem_2406 (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa) hK

open Pointwise in
theorem aux_eq_lem_8675 (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : aux_sym_8658 (K + K') = aux_sym_8658 K + aux_sym_8658 K' := by
  simp only [aux_sym_8658, aux_lem_3124 hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous_lem_33 hK).intervalIntegrable _ _)
    ((continuous_lem_33 hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem aux_eq_lem_11049 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : aux_sym_8658 (t • K) = t * aux_sym_8658 K := by
  simp only [aux_sym_8658, aux_eq_lem_6527 K ht, intervalIntegral.integral_const_mul]; ring

theorem le_of_dist_lem_14 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) : aux_sym_8658 K ≤ aux_sym_8658 K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | aux_sym_8036
  · rw [aux_eq_zero_lem_1427]; exact add_nonneg (aux_le_lem_9185 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := hK'.cthickening.subset fun p hp =>
    let ⟨q, hq, hd⟩ := h p hp; Metric.mem_cthickening_of_dist_le p q δ K' hq hd
  refine aux_le_lem_3811 hK hK' 0 δ fun θ => aux_le_lem_2254 aux_sym_8036 fun p hp => ?_
  obtain ⟨q, hq, hd⟩ := h p hp
  linarith [dist_le_lem_298 θ p q, aux_le_lem_192 hK' hq θ, aux_eq_zero_lem_1202 θ]

theorem finset_le_lem_37 (hK : Bornology.IsBounded K) (aux_sym_8036 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset AuxNs119, S.Nonempty ∧ (S : Set AuxNs119) ⊆ K ∧ aux_sym_8658 K - ε ≤ aux_sym_8658 S := by
  obtain ⟨t, aux_sym_9582, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (ε / Real.pi) (by positivity)
  have aux_sym_3679 : ∀ p ∈ K, ∃ q ∈ (htf.toFinset : Set AuxNs119), dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
    exact ⟨q, by simpa using hq, (Metric.mem_ball.1 hpq).le⟩
  obtain ⟨p, hp⟩ := aux_sym_8036
  refine ⟨htf.toFinset, ?_, by simpa using aux_sym_9582, ?_⟩
  · obtain ⟨q, hq, -⟩ := aux_sym_3679 p hp
    exact ⟨q, by simpa using hq⟩
  · have := le_of_dist_lem_14 (Finset.finite_toSet _).isBounded (by positivity) aux_sym_3679
    have e : Real.pi * (ε / Real.pi) = ε := by field_simp
    linarith

end sets

theorem aux_eq_lem_12809 (y : V → AuxNs119) : integralDef_5 y + integralDef_3 y = aux_sym_9435 y := by
  rw [aux_eq_lem_11216, aux_sym_8658, integralDef_5, integralDef_3, ← add_div, intervalIntegral.integral_add_adjacent_intervals] <;>
    exact (continuous_lem_185 y).intervalIntegrable _ _

theorem aux_sym_7701 (y : V → AuxNs119) : 0 ≤ aux_sym_9435 y := by
  rw [aux_eq_lem_11216]; exact aux_le_lem_9185 (aux_lem_113 y)

theorem le_of_convex_lem_2 (y : V → AuxNs119) (y' : V' → AuxNs119)
    (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) : aux_sym_9435 y ≤ aux_sym_9435 y' := by
  rw [aux_eq_lem_11216, aux_eq_lem_11216, ← convex_eq_lem_2 (aux_lem_113 y')]
  exact aux_le_lem_2406 (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (aux_lem_113 y'))

theorem aux_eq_lem_2359 (y : V → AuxNs119) (y' : V' → AuxNs119) (h : Set.range y = Set.range y') :
    aux_sym_9435 y = aux_sym_9435 y' := by
  rw [aux_eq_lem_11216, aux_eq_lem_11216, h]

theorem aux_eq_lem_3665 (y : V → AuxNs119) {t : ℝ} (ht : 0 ≤ t) : aux_sym_9435 (fun v => t • y v) = t * aux_sym_9435 y := by
  rw [aux_eq_lem_11216, aux_eq_lem_11216, ← aux_eq_lem_11049 (aux_lem_113 y) ht, Set.smul_set_range]

theorem aux_eq_lem_15364 (y : V → AuxNs119) (c : AuxNs119) : aux_sym_9435 (fun v => y v + c) = aux_sym_9435 y := by
  cases isEmpty_or_nonempty V
  · exact congrArg aux_sym_9435 (funext fun v => isEmptyElim v)
  rw [aux_eq_lem_11216, aux_eq_lem_11216, aux_sym_8658, aux_sym_8658]
  simp only [aux_eq_lem_12915]
  rw [intervalIntegral.integral_add ((continuous_lem_185 y).intervalIntegrable _ _)
    ((continuous_lem_50 c).intervalIntegrable _ _), integral_eq_zero_lem_9, add_zero]

theorem aux_eq_zero_lem_1873 (p : AuxNs119) : aux_sym_9435 (fun _ : V => p) = 0 := by
  cases isEmpty_or_nonempty V
  · rw [aux_eq_lem_11216, Set.range_eq_empty, aux_eq_zero_lem_1427]
  · rw [aux_eq_lem_11216, Set.range_const, aux_eq_zero_lem_1794]

theorem le_of_dist_lem (y y' : V → AuxNs119) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    aux_sym_9435 y ≤ aux_sym_9435 y' + Real.pi * δ := by
  rw [aux_eq_lem_11216, aux_eq_lem_11216]
  exact le_of_dist_lem_14 (aux_lem_113 y') hδ (by rintro _ ⟨v, rfl⟩; exact ⟨y' v, ⟨v, rfl⟩, h v⟩)

theorem dist_eq_lem_102 (p q : AuxNs119) : aux_sym_9435 ![p, q] = dist p q := by rw [aux_eq_lem_11216, dist_eq_lem_92]

theorem dist_eq_lem_13 (p q r : AuxNs119) : aux_sym_9435 ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hc : ∀ d, Continuous fun θ => |aux_sym_3581 θ d| := fun d => (continuous_lem_50 d).abs
  have h2 := integral_eq_lem_96 (aux_lem_113 ![p, q, r])
  simp only [aux_lem_14154] at h2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_add,
    integral_norm_eq_lem_3, integral_norm_eq_lem_3, integral_norm_eq_lem_3] at h2
  · rw [aux_eq_lem_11216, dist_eq_norm, dist_eq_norm, dist_eq_norm]; linarith
  all_goals first
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (hc _).intervalIntegrable _ _

private theorem dist_eq_lem_2 (a b c d : ℝ) :
    dist (!₂[a, b] : AuxNs119) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, norm_eq_lem_122]; congr 1; simp; ring

theorem aux_lem_21165 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    aux_sym_9435 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := integral_eq_lem_100 (aux_lem_113 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(Real.pi / 2))
  rw [integral_eq_lem_44 (b := -(Real.pi / 2) + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => aux_lem_33127 ha hc
        (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    integral_eq_lem_44 (b := -(Real.pi / 2) + Real.pi + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => aux_lem_4623 ha hc
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    integral_dist_lem_3, integral_dist_lem_3, dist_eq_lem_2, dist_eq_lem_2,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h2
  rw [aux_eq_lem_11216]; simp at h2 ⊢; linarith

theorem aux_le_lem_1960 {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧
      √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  set r := √(L ^ 2 + x ^ 2)
  have hsq : r ^ 2 = L ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ r - L := by nlinarith [Real.sqrt_nonneg (L ^ 2 + x ^ 2), sq_nonneg x]
  have hx : x ^ 2 = 2 * L * (r - L) + (r - L) ^ 2 := by linear_combination -hsq
  constructor
  · have e : x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) =
        (r - L) - (r - L) ^ 3 / (2 * L ^ 2) - (r - L) ^ 4 / (8 * L ^ 3) := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; field_simp; ring
    have : 0 ≤ (r - L) ^ 3 / (2 * L ^ 2) := by positivity
    have : 0 ≤ (r - L) ^ 4 / (8 * L ^ 3) := by positivity
    linarith
  · have : r - L ≤ x ^ 2 / (2 * L) := by
      rw [le_div_iff₀ (by positivity), hx]; nlinarith [sq_nonneg (r - L)]
    linarith

theorem aux_le_lem_4855 (k : V → AuxNs119) (i : V) : k i 1 ≤ integralDef_5 k := by
  have := integral_le_of_continuous_lem_5 Real.pi_pos.le (continuous_lem_50 (k i)) (continuous_lem_185 k)
    fun θ _ => aux_le_lem_9286 k i θ
  rw [integral_eq_lem_58] at this
  rw [integralDef_5]; linarith

theorem aux_le_lem_10223 (k : V → AuxNs119) (i : V) : -k i 1 ≤ integralDef_3 k := by
  have := integral_le_of_continuous_lem_5 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (continuous_lem_50 (k i))
    (continuous_lem_185 k) fun θ _ => aux_le_lem_9286 k i θ
  rw [integral_eq_lem_97] at this
  rw [integralDef_3]; linarith

theorem aux_eq_lem_13226 [Nonempty V] (k : V → AuxNs119) (c : AuxNs119) :
    integralDef_5 (fun v => k v + c) = integralDef_5 k + c 1 := by
  simp only [integralDef_5, aux_eq_lem_12915]
  rw [intervalIntegral.integral_add ((continuous_lem_185 k).intervalIntegrable _ _)
    ((continuous_lem_50 c).intervalIntegrable _ _), integral_eq_lem_58]; ring

theorem aux_eq_lem_10265 (k : V → AuxNs119) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    aux_sym_9435 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralDef_5 k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have aux_sym_9233 : a ≤ a' := hi ▸ (h i).2.1
  have aux_sym_10764 : integralDef_5 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralDef_5 k := by
    rw [integralDef_5, integralDef_5, integral_eq_lem_44 Real.pi_pos.le fun θ hθ => aux_eq_lem_15219 k
      (fun i => (h i).2.2) ⟨i, hi⟩ ha' (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have aux_sym_8976 : integralDef_3 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [integralDef_3, integral_eq_lem_44 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => aux_lem_5250 k h (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at this; linarith),
      two_mul, integral_dist_lem_3, dist_eq_lem_2]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 aux_sym_9233)]; ring
  rw [← aux_eq_lem_12809, aux_sym_10764, aux_sym_8976]; ring

theorem option_le_of_norm_lem (base : V → AuxNs119) (k : V' → AuxNs119) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    aux_sym_9435 (fun o : Option V => o.elim !₂[0, H] base) + integralDef_5 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      aux_sym_9435 (Sum.elim base fun i => !₂[0, H] + k i) := by
  obtain ⟨i0, aux_sym_8999⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (aux_sym_8999 ▸ (hk i0).2)
  set A := fun o : Option V => o.elim !₂[0, H] base
  set B := Sum.elim base fun i => !₂[0, H] + k i
  set φ := min (Y / H) (Real.pi / 2)
  set ψ := min (ϖ / H) (Real.pi / 2)
  have hφ : 0 ≤ φ := le_min (by positivity) (by positivity)
  have hψ : 0 ≤ ψ := le_min (by positivity) (by positivity)
  have hφψ : φ ≤ Real.pi - ψ := by
    linarith [min_le_right (Y / H) (Real.pi / 2), min_le_right (ϖ / H) (Real.pi / 2)]
  have mono := option_le_lem_2 base k !₂[0, H] ⟨i0, aux_sym_8999⟩
  let f θ := aux_decl_429 (Set.range B) θ - aux_decl_429 (Set.range A) θ - aux_decl_429 (Set.range k) θ
  have hf : Continuous f := ((continuous_lem_185 B).sub (continuous_lem_185 A)).sub
    (continuous_lem_185 k)
  have aux_sym_7635 := integral_le_of_continuous_lem_2 hφ hf fun θ hθ => show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, le_of_norm_lem_25 hk hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have aux_sym_4725 := integral_le_of_continuous_lem_2 hφψ hf fun θ hθ => show 0 ≤ f θ by
    linarith [option_le_lem_3 base k !₂[0, H] (θ := θ) fun v =>
      aux_le_lem_8640 hH hϖ hY (hb v) hθ.1 hθ.2]
  have aux_sym_5959 := integral_le_of_continuous_lem_2 (by linarith : Real.pi - ψ ≤ Real.pi) hf fun θ _ =>
    show -δ ≤ f θ by linarith [mono θ, le_of_norm_lem_3 (fun i => (hk i).2) θ]
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have total : ∫ θ in (0)..Real.pi, f θ = 2 * (integralDef_5 B - integralDef_5 A - integralDef_5 k) := by
    simp only [f, integralDef_5]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] <;> first
      | exact (continuous_lem_185 _).intervalIntegrable _ _
      | exact ((continuous_lem_185 _).sub (continuous_lem_185 _)).intervalIntegrable _ _
      | ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi φ (Real.pi - ψ)) (hi _ Real.pi)] at total
  have low : integralDef_3 A ≤ integralDef_3 B := by
    rw [integralDef_3, integralDef_3]; gcongr
    exact integral_le_of_continuous_lem_5 (by linarith [Real.pi_pos]) (continuous_lem_185 A)
      (continuous_lem_185 B) fun θ _ => mono θ
  have e1 : φ * (δ * (Y / H)) ≤ δ * (Y / H) ^ 2 := by
    nlinarith [min_le_left (Y / H) (Real.pi / 2), mul_nonneg hδ (div_nonneg hY hH.le)]
  have e2 : ψ * δ ≤ δ * (ϖ / H) := by nlinarith [min_le_left (ϖ / H) (Real.pi / 2)]
  rw [← aux_eq_lem_12809 A, ← aux_eq_lem_12809 B]
  nlinarith

theorem option_eq_lem_12 (y : V → AuxNs119) {u v : V} {H : ℝ} (hu : y u = 0) (aux_sym_6589 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : AuxNs119) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    aux_sym_9435 (fun o : Option V => o.elim b y) - aux_sym_9435 y = aux_sym_9435 ![0, !₂[0, H], b] - H := by
  have e := option_lem_8 y hu aux_sym_6589 hy b hb
  have key := le_antisymm
    (aux_le_lem_970 (aux_lem_113 _) (aux_lem_113 _) (aux_lem_113 _)
      (aux_lem_113 _) fun θ => (e θ).le)
    (aux_le_lem_970 (aux_lem_113 _) (aux_lem_113 _) (aux_lem_113 _)
      (aux_lem_113 _) fun θ => (e θ).ge)
  have hH : 0 ≤ H := by simpa [aux_sym_6589] using (hy v).2.1
  have hE : aux_sym_9435 ![(0 : AuxNs119), !₂[0, H]] = H := by
    rw [dist_eq_lem_102, dist_comm, dist_zero_right, norm_eq_lem_122]; simp [Real.sqrt_sq hH]
  rw [aux_eq_lem_11216, aux_eq_lem_11216, aux_eq_lem_11216, key, ← aux_eq_lem_11216 ![(0 : AuxNs119), !₂[0, H]], hE]

theorem aux_eq_lem_12346 (F : Flat) (h : F.AuxNs5223) : ∃ G : Flat, G.AuxNs5223 ∧
    ∀ x : AuxNs835 AuxNs119, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let r : AuxNs119 → AuxNs119 := fun p => !₂[p 0, -p 1]
  have hr : ∀ p q, dist (r p) (r q) = dist p q := fun p q => by
    rw [dist_eq_lem_2, dist_eq_norm, norm_eq_lem_122]; congr 1; simp; ring
  have hs : ∀ (t : ℝ) (p : AuxNs119), r (t • p) = t • r p := fun t p => by
    ext i; fin_cases i <;> simp [r]
  refine ⟨⟨F.toAuxStruct18.aux_sym_254 r, fun p q => by rw [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423, hr]⟩, fun x t ht => ?_,
    fun x => rfl⟩
  change F.val _ = t * F.val _
  simp only [Function.comp_def, hs]
  exact h { x with y := fun v => r (x.y v) } t ht

end aux_sym_4249.AuxNs65
