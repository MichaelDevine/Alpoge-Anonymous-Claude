module
public import Proofs.Measure.MeasureSubmoduleZmod9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs2241
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256 aux_sym_10033

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

omit [AuxNs355 X] in
theorem aux_eq_lem_10796 {u w : X} (h : aux_sym_2804 u ^ 2 ≤ aux_sym_2804 w ^ 2) (h' : aux_sym_2804 w ^ 2 ≤ aux_sym_6129 u w) :
    u = w := by
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := u) (y := w), dist_lem u w])

theorem aux_eq_lem_9490 {x y : X} {r : ℝ} (hx : aux_sym_2804 x ^ 2 ≤ r) (hy : aux_sym_2804 y ^ 2 ≤ r)
    (h : r ≤ aux_sym_2804 (AuxNs355.mid x y) ^ 2) : x = y := by
  have cn := AuxNs355.dist_le_lem_113 x y 0
  simp only [dist_comm (0 : X), aux_sym_2804] at *
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem aux_le_lem_4706 {x y : X} {r : ℝ} (hx : aux_sym_2804 x ^ 2 ≤ r) (hy : aux_sym_2804 y ^ 2 ≤ r) :
    aux_sym_2804 (AuxNs355.mid x y) ^ 2 ≤ r := by
  have cn := AuxNs355.dist_le_lem_113 x y 0
  simp only [dist_comm (0 : X)] at cn
  simp only [aux_sym_2804] at hx hy ⊢
  nlinarith [sq_nonneg (dist x y)]

theorem aux_le_lem_9071 {z x y : X} {r : ℝ} (hx : r ≤ aux_sym_6129 z x) (hy : r ≤ aux_sym_6129 z y) :
    r ≤ aux_sym_6129 z (AuxNs355.mid x y) := by
  have := aux_lem_5031 z x y (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [AuxNs355.mid]
  linarith

theorem le_of_dist_lem_2 {t u y : X} {δ : ℝ} (h : aux_sym_2804 t ^ 2 ≤ aux_sym_6129 t u) (aux_sym_3679 : dist t y ≤ δ) :
    aux_sym_2804 y ^ 2 - 3 * aux_sym_2804 u * δ - δ ^ 2 ≤ aux_sym_6129 u y := by
  have hδ : 0 ≤ δ := dist_nonneg.trans aux_sym_3679
  have aux_sym_8463 : aux_sym_2804 t ≤ aux_sym_2804 u := by
    nlinarith [abs_le.1 (aux_le_lem_2748 t u), aux_sym_6881 t, aux_sym_6881 u]
  have hy : aux_sym_2804 y ≤ aux_sym_2804 t + δ := by unfold aux_sym_2804; linarith [dist_triangle y t 0, dist_comm y t]
  rw [aux_sym_876] at h
  nlinarith [dist_le_lem_5 u t y, mul_le_mul_of_nonneg_left aux_sym_3679 (aux_sym_6881 u), aux_sym_6881 y]

omit [AuxNs355 X] in
theorem le_of_dist_lem_24 {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * aux_sym_2804 w' ^ 2 ≤ aux_sym_6129 u w') :
    aux_sym_2804 w ^ 2 ≤ aux_sym_6129 u w := by
  choose! w' aux_sym_3679 bound using h
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  have lin : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  have conv : Tendsto w' (𝓝[>] 0) (𝓝 w) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (small.mono fun t ht => aux_sym_3679 t ht.1 ht.2) lin
  have ci : Continuous fun x : X => aux_sym_6129 u x :=
    continuous_lem_125.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous fun x : X => aux_sym_2804 x := continuous_id.dist continuous_const
  refine le_of_tendsto_of_tendsto ?_ ((ci.tendsto w).comp conv)
    (small.mono fun t ht => bound t ht.1 ht.2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lin).mul
    ((cn.tendsto w).comp conv |>.pow 2)

end Cone

section AuxStruct209
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c)
include hab hac hbc

theorem aux_le_lem_2171 {z : OnePoint K → M.F} (aux_sym_2786 : aux_sym_6440.aux_sym_9799 (z a) (z c)) (s : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p {a, b, c} z s) ≤ aux_sym_2804 (z b) := by
  set z₀ := Function.update z b 0
  have zero : aux_sym_10283 p {a, b, c} z₀ s = 0 := by
    rw [eq_of_finset_lem_73 p z₀ s (N := {a, c}) (by intro v; simp; tauto) fun v aux_sym_6589 hn => by
      obtain rfl : v = b := by simp at aux_sym_6589 hn; tauto
      simp [z₀], aux_eq_lem_6162 p z₀ s hac, show z₀ a = z a from Function.update_of_ne hab _ _,
      show z₀ c = z c from Function.update_of_ne hbc.symm _ _]
    exact aux_sym_2786
  simpa [hab, hac, hbc, z₀, aux_sym_2804, hbc.symm, zero] using dist_sum_le_lem_6 p {a, b, c} z z₀ s

theorem aux_le_lem_8581 {z z' : OnePoint K → M.F} {V V' : M.F} (hV : aux_sym_6440.aux_sym_9799 V V')
    (aux_sym_2786 : aux_sym_6440.aux_sym_9799 (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), aux_sym_6440.AuxNs5301 V V' (z v)) (ha : z' a = z a)
    (hb : z' b = z b) (hc : z' c = z c ⊞₂ V) : aux_sym_2804 (aux_sym_48 p {a, b, c} z') ≤ aux_sym_2804 (V ⊞₂ z b) := by
  set N : Finset (OnePoint K) := {a, b, c}
  set h := aux_sym_10283 p N z a
  have shift : aux_sym_10283 p N z' a = h ⊞₂ V := by
    have e := sum_eq_of_nnreal_lem_13 p N z a hV hk (Pi.single c 1)
    simp [N] at e
    rw [← e]
    refine aux_eq_lem_12947 p N z' _ a fun v aux_sym_6589 => ?_
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
    rcases aux_sym_6589 with rfl | rfl | rfl <;> simp [*]
  have sum := sum_le_lem_121 p N z a V'
  have aux_sym_1207 := aux_lem_27896 V (z a) (z c)
  rw [show z a ⊞₂ z c = 0 from aux_sym_2786, show aux_sym_6129 V (0 : M.F) = 0 by simp [aux_sym_6129, aux_sym_2804]] at aux_sym_1207
  simp [N, hab, hac, hbc] at sum
  have prod : aux_sym_6129 h V ≤ aux_sym_6129 (z b) V := by
    linarith [(hV.aux_sym_6701 _).1 (hk a (by simp [N])), (hV.aux_sym_6701 _).1 (hk b (by simp [N])),
      (hV.aux_sym_6701 _).1 (hk c (by simp [N])), aux_sym_876 V (z a),
      aux_sym_876 V (z c), aux_le_lem_7342 hV h]
  rw [aux_eq_lem_12179 p N z' a, shift]
  refine (pow_le_pow_iff_left₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 ?_
  rw [aux_eq_lem_15214, aux_eq_lem_15214, aux_sym_876 V (z b)]
  nlinarith [aux_sym_6881 h, aux_le_lem_2171 p hab hac hbc aux_sym_2786 a]

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem le_of_finset_lem_60 {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F}
    (e : ∀ v ∈ N, z' v = z v ⊞₂ r v) (pos : ∀ v ∈ N, ∀ s, 0 ≤ aux_sym_6129 (r v) (aux_sym_10283 p N z s)) :
    aux_sym_2804 (aux_sym_48 p N z) ^ 2 ≤ aux_sym_6129 (aux_sym_48 p N z) (aux_sym_48 p N z') := by
  have H := aux_lem_17755 p N z
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  have h_step_17767 : ∀ v ∈ N, 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (r v)) (aux_sym_48 p N z) := fun v aux_sym_6589 =>
    ge_of_tendsto' (AuxNs4528.tendsto_nhds_lem_252 _ _) fun s => by
      rw [AuxNs4528.aux_eq_lem_12057, aux_eq_lem_14502]; exact pos v aux_sym_6589 s
  have step : ∀ v ∈ N, AuxNs4528.aux_sym_281 v (z v) (aux_sym_48 p N z) ≤ AuxNs4528.aux_sym_281 v (z' v) (aux_sym_48 p N z) := fun v aux_sym_6589 => by
    rw [e v aux_sym_6589]; linarith [AuxNs4528.aux_le_lem_10053 (aux_sym_48 p N z) v (z v) (r v), h_step_17767 v aux_sym_6589]
  have deg : AuxNs4528.AuxNs6552 N z (aux_sym_48 p N z) ≤ AuxNs4528.AuxNs6552 N z' (aux_sym_48 p N z) := by
    unfold AuxNs4528.AuxNs6552; linarith [Finset.sum_le_sum step]
  linarith [H.eq, (aux_lem_17755 p N z').le _ H.fin]

end AuxStruct209

section AuxNs5259
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (a b c : M.F)

theorem aux_ne_lem_4 : ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ≠ ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) :=
  fun h => _root_.zero_ne_one (OnePoint.coe_injective h)

theorem aux_eq_lem_5371 : aux_sym_8347 a b c ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = a := by
  simp [aux_sym_8347]

theorem aux_eq_lem_7447 : aux_sym_8347 a b c ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = b := by
  simp [aux_sym_8347]

theorem aux_eq_lem_1041 : aux_sym_8347 a b c OnePoint.infty = c := by
  simp [aux_sym_8347]

variable {a b c}
theorem aux_lem_14422 {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (aux_sym_7932 p)) :
    P (aux_sym_8347 a b c v) := by
  unfold aux_sym_8347; split_ifs <;> assumption

theorem aux_eq_lem_15731 (a' b' c' : M.F) (v : OnePoint (aux_sym_7932 p)) :
    aux_sym_8347 (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = aux_sym_8347 a b c v ⊞₂ aux_sym_8347 a' b' c' v := by
  unfold aux_sym_8347; split_ifs <;> rfl

variable {V V' : M.F} (hV : aux_sym_6440.aux_sym_9799 V V') (aux_sym_5702 : aux_sym_6440.AuxNs5301 V V' a) (aux_sym_1352 : aux_sym_6440.AuxNs5301 V V' b)
  (aux_sym_5653 : aux_sym_6440.AuxNs5301 V V' c)
include hV aux_sym_5702 aux_sym_1352 aux_sym_5653

theorem aux_le_lem_4687 (aux_sym_2786 : aux_sym_6440.aux_sym_9799 a c) :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 a b (c ⊞₂ V))) ≤ aux_sym_2804 (V ⊞₂ b) := by
  classical
  have := aux_le_lem_8581 p aux_ne_lem_4 (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := aux_sym_8347 a b c) (z' := aux_sym_8347 a b (c ⊞₂ V)) hV (by rwa [aux_eq_lem_5371, aux_eq_lem_1041])
    (fun v _ => aux_lem_14422 aux_sym_5702 aux_sym_1352 aux_sym_5653 v) (by simp [aux_sym_8347]) (by simp [aux_sym_8347]) (by simp [aux_sym_8347])
  rw [aux_eq_lem_7447] at this
  convert this using 4
  unfold auxDef_8627; rfl

theorem aux_le_lem_6730 (aux_sym_2786 : aux_sym_6440.aux_sym_9799 b c) :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 a b (c ⊞₂ V))) ≤ aux_sym_2804 (V ⊞₂ a) := by
  classical
  have := aux_le_lem_8581 p aux_ne_lem_4.symm (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := aux_sym_8347 a b c) (z' := aux_sym_8347 a b (c ⊞₂ V)) hV (by rwa [aux_eq_lem_7447, aux_eq_lem_1041])
    (fun v _ => aux_lem_14422 aux_sym_5702 aux_sym_1352 aux_sym_5653 v) (by simp [aux_sym_8347]) (by simp [aux_sym_8347]) (by simp [aux_sym_8347])
  rw [aux_eq_lem_5371, Finset.insert_comm] at this
  convert this using 4
  unfold auxDef_8627; rfl

end AuxNs5259

theorem of_prime_finset_lem_2 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} {Z : aux_sym_1797 → Γ}
    {N : Finset (OnePoint (aux_sym_7932 p))} {z : OnePoint (aux_sym_7932 p) → W.M.F} (hz : ∀ v ∈ N, aux_sym_34 Z (z v))
    (s) : aux_sym_34 Z (aux_sym_10283 p N z s) := fun g hg =>
  (aux_eq_lem_12801 p N z s (W.act.hom g) (W.fld_1840 g Unit)).symm.trans
    (aux_eq_lem_12947 p N _ _ s fun v aux_sym_6589 => hz v aux_sym_6589 g hg)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs2241
