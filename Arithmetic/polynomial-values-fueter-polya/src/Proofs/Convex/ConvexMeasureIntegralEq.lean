module

public import Proofs.General.AuxModule5
public import Proofs.Integration.Integral
import Proofs.Norm.NormOptionEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem aux_eq_lem_11216 (y : V → AuxNs119) : aux_sym_9435 y = aux_sym_8658 (Set.range y) := by
  simp only [aux_sym_9435, aux_sym_8658, AuxNs5795.i_sup_eq_lem_72]

theorem aux_eq_lem_12809 (y : V → AuxNs119) : integralDef_5 y + integralDef_3 y = aux_sym_9435 y := by
  have hc := AuxNs5795.continuous_lem_185 y
  rw [aux_eq_lem_11216, integralDef_5, integralDef_3, aux_sym_8658, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set AuxNs119}

theorem continuous_lem_33 (hK : Bornology.IsBounded K) : Continuous (aux_decl_429 K) := AuxNs5795.continuous_lem_33 hK

theorem aux_eq_zero_lem_1794 (p : AuxNs119) : aux_sym_8658 {p} = 0 := by
  simp only [aux_sym_8658, AuxNs5795.aux_eq_lem_13936, AuxNs5795.integral_eq_zero_lem_9, zero_div]

private theorem aux_eq_zero_lem_1427 : aux_sym_8658 ∅ = 0 := by simp [aux_sym_8658, AuxNs5795.aux_eq_lem_9297]

private theorem aux_le_lem_6097 (h : K ⊆ K') (aux_sym_8036 : K.Nonempty) (hK' : Bornology.IsBounded K') :
    aux_sym_8658 K ≤ aux_sym_8658 K' := by
  simpa using AuxNs5795.aux_le_lem_3811 (hK'.subset h) hK' 0 0 fun θ => by
    simpa [AuxNs5795.aux_eq_zero_lem_1202] using AuxNs5795.aux_le_lem_7122 h aux_sym_8036 hK' θ

theorem aux_le_lem_9185 (hK : Bornology.IsBounded K) : 0 ≤ aux_sym_8658 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact aux_eq_zero_lem_1427.ge
  · exact aux_eq_zero_lem_1794 p ▸ aux_le_lem_6097 (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem aux_le_lem_2406 (h : K ⊆ K') (hK' : Bornology.IsBounded K') : aux_sym_8658 K ≤ aux_sym_8658 K' := by
  rcases K.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact aux_eq_zero_lem_1427 ▸ aux_le_lem_9185 hK'
  · exact aux_le_lem_6097 h aux_sym_8036 hK'

theorem convex_eq_lem_2 (hK : Bornology.IsBounded K) : aux_sym_8658 (convexHull ℝ K) = aux_sym_8658 K := by
  rw [aux_sym_8658, aux_sym_8658, AuxNs5795.convex_eq_lem hK]

private theorem dist_eq_lem_92 (p q : AuxNs119) : aux_sym_8658 (Set.range ![p, q]) = dist p q := by
  simp only [aux_sym_8658, AuxNs5795.aux_eq_lem_10107, AuxNs5795.integral_dist_eq_lem_9]
  ring

theorem dist_le_lem_373 (hK : Bornology.IsBounded K) {p q : AuxNs119} (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ aux_sym_8658 K := by
  rw [← dist_eq_lem_92]
  refine aux_le_lem_2406 ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem aux_eq_lem_8675 (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    aux_sym_8658 (K + K') = aux_sym_8658 K + aux_sym_8658 K' := by
  simp only [aux_sym_8658, AuxNs5795.aux_lem_3124 hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous_lem_33 hK).intervalIntegrable _ _)
    ((continuous_lem_33 hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem aux_eq_lem_11049 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : aux_sym_8658 (t • K) = t * aux_sym_8658 K := by
  have _ := hK
  simp only [aux_sym_8658, AuxNs5795.aux_eq_lem_6527 K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem le_of_dist_lem_14 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    aux_sym_8658 K ≤ aux_sym_8658 K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact aux_eq_zero_lem_1427 ▸ add_nonneg (aux_le_lem_9185 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine AuxNs5795.aux_le_lem_3811 hK hK' 0 δ fun θ => AuxNs5795.aux_le_lem_2254 aux_sym_8036 fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [AuxNs5795.aux_eq_zero_lem_1202]
  linarith [AuxNs5795.dist_le_lem_298 θ p q, AuxNs5795.aux_le_lem_192 hK' hq θ]

theorem finset_le_lem_37 (hK : Bornology.IsBounded K) (aux_sym_8036 : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset AuxNs119, S.Nonempty ∧ (S : Set AuxNs119) ⊆ K ∧ aux_sym_8658 K - ε ≤ aux_sym_8658 S := by
  have aux_sym_8993 : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded aux_sym_8993 _ hδ
  have h_step_42453 : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset AuxNs119 using hfin
  obtain ⟨p, hp⟩ := aux_sym_8036
  obtain ⟨q, hq, -⟩ := h_step_42453 p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := le_of_dist_lem_14 S.finite_toSet.isBounded hδ.le h_step_42453
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem aux_sym_7701 (y : V → AuxNs119) : 0 ≤ aux_sym_9435 y := aux_eq_lem_11216 y ▸ aux_le_lem_9185 (AuxNs5795.aux_lem_113 y)

theorem le_of_convex_lem_2 (y : V → AuxNs119) (y' : V' → AuxNs119) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    aux_sym_9435 y ≤ aux_sym_9435 y' := by
  rw [aux_eq_lem_11216, aux_eq_lem_11216, ← convex_eq_lem_2 (AuxNs5795.aux_lem_113 y')]
  exact aux_le_lem_2406 (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (AuxNs5795.aux_lem_113 y'))

theorem aux_eq_lem_2359 (y : V → AuxNs119) (y' : V' → AuxNs119) (h : Set.range y = Set.range y') : aux_sym_9435 y = aux_sym_9435 y' := by
  rw [aux_eq_lem_11216, aux_eq_lem_11216, h]

theorem aux_eq_lem_3665 (y : V → AuxNs119) {t : ℝ} (ht : 0 ≤ t) : aux_sym_9435 (fun v => t • y v) = t * aux_sym_9435 y := by
  rw [aux_eq_lem_11216, aux_eq_lem_11216, ← aux_eq_lem_11049 (AuxNs5795.aux_lem_113 y) ht, Set.smul_set_range]

theorem aux_eq_lem_15364 (y : V → AuxNs119) (c : AuxNs119) : aux_sym_9435 (fun v => y v + c) = aux_sym_9435 y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact aux_eq_lem_2359 _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [aux_eq_lem_11216, aux_sym_8658, AuxNs5795.aux_eq_lem_12915]
  rw [intervalIntegral.integral_add ((AuxNs5795.continuous_lem_185 y).intervalIntegrable _ _)
    ((AuxNs5795.continuous_lem_50 c).intervalIntegrable _ _), AuxNs5795.integral_eq_zero_lem_9, add_zero]

theorem aux_eq_zero_lem_1873 (p : AuxNs119) : aux_sym_9435 (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (aux_sym_7701 _)
  rw [aux_eq_lem_11216, ← aux_eq_zero_lem_1794 p]
  exact aux_le_lem_2406 Set.range_const_subset Bornology.isBounded_singleton

theorem le_of_dist_lem (y y' : V → AuxNs119) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    aux_sym_9435 y ≤ aux_sym_9435 y' + Real.pi * δ := by
  rw [aux_eq_lem_11216, aux_eq_lem_11216]
  refine le_of_dist_lem_14 (AuxNs5795.aux_lem_113 y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem dist_eq_lem_102 (p q : AuxNs119) : aux_sym_9435 ![p, q] = dist p q := by rw [aux_eq_lem_11216, dist_eq_lem_92]

theorem dist_eq_lem_13 (p q r : AuxNs119) : aux_sym_9435 ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : AuxNs119, IntervalIntegrable (fun θ => |aux_sym_3581 θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (AuxNs5795.continuous_lem_50 d).abs.intervalIntegrable _ _
  have h := AuxNs5795.integral_eq_lem_96 (AuxNs5795.aux_lem_113 ![p, q, r])
  simp only [AuxNs5795.aux_lem_14154] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), AuxNs5795.integral_norm_eq_lem_3, AuxNs5795.integral_norm_eq_lem_3,
    AuxNs5795.integral_norm_eq_lem_3] at h
  rw [aux_eq_lem_11216, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem dist_eq_lem_2 (a b c d : ℝ) : dist (!₂[a, b] : AuxNs119) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, AuxNs5795.norm_eq_lem_122]
  congr 1
  simp; ring

theorem aux_lem_21165 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    aux_sym_9435 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := AuxNs5795.integral_eq_lem_100 (AuxNs5795.aux_lem_113 ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [AuxNs5795.integral_eq_lem_44 (by linarith) fun θ hθ => AuxNs5795.aux_lem_33127 (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    AuxNs5795.integral_eq_lem_44 (by linarith) fun θ hθ => AuxNs5795.aux_lem_4623 (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    AuxNs5795.integral_dist_lem_3, AuxNs5795.integral_dist_lem_3, dist_eq_lem_2, dist_eq_lem_2, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [aux_eq_lem_11216]
  linarith

theorem aux_le_lem_1960 {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have aux_sym_2075 : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have h_step_12352 : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have h_step_5414 : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, h_step_5414]
  constructor <;> linarith

theorem aux_le_lem_4855 (k : V → AuxNs119) (i : V) : k i 1 ≤ integralDef_5 k := by
  have h := AuxNs5795.integral_le_of_continuous_lem_5 Real.pi_pos.le (AuxNs5795.continuous_lem_50 (k i)) (AuxNs5795.continuous_lem_185 k)
    fun θ _ => AuxNs5795.aux_le_lem_9286 k i θ
  rw [AuxNs5795.integral_eq_lem_58] at h
  unfold integralDef_5
  linarith

theorem aux_le_lem_10223 (k : V → AuxNs119) (i : V) : -k i 1 ≤ integralDef_3 k := by
  have h := AuxNs5795.integral_le_of_continuous_lem_5 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (AuxNs5795.continuous_lem_50 (k i)) (AuxNs5795.continuous_lem_185 k) fun θ _ => AuxNs5795.aux_le_lem_9286 k i θ
  rw [AuxNs5795.integral_eq_lem_97] at h
  unfold integralDef_3
  linarith

theorem aux_eq_lem_13226 [Nonempty V] (k : V → AuxNs119) (c : AuxNs119) : integralDef_5 (fun v => k v + c) = integralDef_5 k + c 1 := by
  simp only [integralDef_5, AuxNs5795.aux_eq_lem_12915]
  rw [intervalIntegral.integral_add ((AuxNs5795.continuous_lem_185 k).intervalIntegrable _ _)
    ((AuxNs5795.continuous_lem_50 c).intervalIntegrable _ _), AuxNs5795.integral_eq_lem_58]
  ring

theorem aux_eq_lem_10265 (k : V → AuxNs119) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    aux_sym_9435 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralDef_5 k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have aux_sym_9233 : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have aux_sym_10764 : integralDef_5 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = integralDef_5 k := by
    rw [integralDef_5, integralDef_5, AuxNs5795.integral_eq_lem_44 hπ.le fun θ hθ => AuxNs5795.aux_eq_lem_15219 k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have aux_sym_8976 : integralDef_3 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have h_step_47494 : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [integralDef_3, two_mul Real.pi, AuxNs5795.integral_eq_lem_44 (by linarith) fun θ hθ => AuxNs5795.aux_lem_5250 k h (h_step_47494 θ hθ),
      AuxNs5795.integral_dist_lem_3, dist_eq_lem_2, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 aux_sym_9233)]
    simp; ring
  rw [← aux_eq_lem_12809, aux_sym_10764, aux_sym_8976, add_assoc]

theorem option_le_of_norm_lem (base : V → AuxNs119) (k : V' → AuxNs119) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    aux_sym_9435 (fun o : Option V => o.elim !₂[0, H] base) + integralDef_5 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      aux_sym_9435 (Sum.elim base fun i => !₂[0, H] + k i) := by
  have aux_sym_8036 : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := AuxNs5795.option_le_lem_2 base k !₂[0, H] h0
  set A : Option V → AuxNs119 := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → AuxNs119 := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => aux_decl_429 (Set.range B) θ - aux_decl_429 (Set.range A) θ - aux_decl_429 (Set.range k) θ with hf
  have h_step_54585 := AuxNs5795.continuous_lem_185 A
  have h_step_30259 := AuxNs5795.continuous_lem_185 B
  have h_step_54076 := AuxNs5795.continuous_lem_185 k
  have hcf : Continuous f := (h_step_30259.fun_sub h_step_54585).fun_sub h_step_54076
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have h_step_1004 : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have h_step_43690 : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have h_step_20810 : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have h_step_5535 : ψ ≤ Real.pi / 2 := min_le_right _ _
  have h_step_30481 := AuxNs5795.integral_le_of_continuous_lem_2 (c := -(δ * (Y / H))) h_step_1004 hcf fun θ hθ => by
    linarith [hmono θ, AuxNs5795.le_of_norm_lem_25 hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have aux_sym_7632 := AuxNs5795.integral_le_of_continuous_lem_2 (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [AuxNs5795.option_le_lem_3 base k !₂[0, H] fun v => AuxNs5795.aux_le_lem_8640 hH hϖ hY (hb v) hθ.1 hθ.2]
  have h_step_47202 := AuxNs5795.integral_le_of_continuous_lem_2 (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, AuxNs5795.le_of_norm_lem_3 (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (integralDef_5 B - integralDef_5 A - integralDef_5 k) := by
    rw [intervalIntegral.integral_sub ((h_step_30259.fun_sub h_step_54585).intervalIntegrable _ _) (h_step_54076.intervalIntegrable _ _),
      intervalIntegral.integral_sub (h_step_30259.intervalIntegrable _ _) (h_step_54585.intervalIntegrable _ _), integralDef_5, integralDef_5, integralDef_5]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have aux_sym_8976 : integralDef_3 A ≤ integralDef_3 B :=
    div_le_div_of_nonneg_right (AuxNs5795.integral_le_of_continuous_lem_5 (by linarith) h_step_54585 h_step_30259 fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (h_step_1004.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right h_step_20810 hδ
  have aux_sym_7858 : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg h_step_1004 (mul_nonneg hδ (h_step_1004.trans hφ1))
  have aux_sym_755 : 0 ≤ ψ * δ := mul_nonneg h_step_43690 hδ
  rw [← aux_eq_lem_12809, ← aux_eq_lem_12809]
  linarith

theorem option_eq_lem_12 (y : V → AuxNs119) {u v : V} {H : ℝ} (hu : y u = 0) (aux_sym_6589 : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : AuxNs119) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    aux_sym_9435 (fun o : Option V => o.elim b y) - aux_sym_9435 y = aux_sym_9435 ![0, !₂[0, H], b] - H := by
  have h_step_5968 : aux_sym_9435 ![0, !₂[0, H]] = H := by
    rw [dist_eq_lem_102, dist_zero_left, AuxNs5795.norm_eq_lem_122]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := AuxNs5795.option_lem_8 y hu aux_sym_6589 hy b hb
  conv_rhs => enter [2]; rw [← h_step_5968]
  simp only [aux_eq_lem_11216]
  exact le_antisymm
    (AuxNs5795.aux_le_lem_970 (AuxNs5795.aux_lem_113 _) (AuxNs5795.aux_lem_113 _) (AuxNs5795.aux_lem_113 _)
      (AuxNs5795.aux_lem_113 _) fun θ => (h θ).le)
    (AuxNs5795.aux_le_lem_970 (AuxNs5795.aux_lem_113 _) (AuxNs5795.aux_lem_113 _) (AuxNs5795.aux_lem_113 _)
      (AuxNs5795.aux_lem_113 _) fun θ => (h θ).ge)

theorem aux_eq_lem_12346 (F : Flat) (h : F.AuxNs5223) : ∃ G : Flat, G.AuxNs5223 ∧
    ∀ x : AuxNs835 AuxNs119, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : AuxNs119 → AuxNs119 := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [dist_eq_lem_2, dist_eq_norm, AuxNs5795.norm_eq_lem_122, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have aux_sym_2955 : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.toAuxStruct18.aux_sym_254 σ, fun p q => by rw [AuxStruct18.aux_eq_lem_2930, F.aux_sym_8423, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← aux_sym_2955] at hx
  exact hx

end aux_sym_4249.AuxNs65
