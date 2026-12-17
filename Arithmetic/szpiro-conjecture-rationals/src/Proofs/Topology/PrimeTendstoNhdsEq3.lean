module
public import Proofs.Measure.MeasureSubmoduleZmod

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2241
open aux_sym_10020 aux_sym_1256 aux_sym_10033

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

omit [AuxNs355 X] in
theorem aux_eq_lem_10796 {u w : X} (h : aux_sym_2804 u ^ 2 ≤ aux_sym_2804 w ^ 2) (h' : aux_sym_2804 w ^ 2 ≤ aux_sym_6129 u w) : u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_lem u w]) (sq_nonneg _)))

theorem aux_eq_lem_9490 {x y : X} {r : ℝ} (hx : aux_sym_2804 x ^ 2 ≤ r) (hy : aux_sym_2804 y ^ 2 ≤ r) (h : r ≤ aux_sym_2804 (AuxNs355.mid x y) ^ 2) :
    x = y := by
  have cn := AuxNs355.dist_le_lem_113 x y 0
  simp only [dist_comm (0 : X)] at cn
  change aux_sym_2804 _ ^ 2 ≤ (aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2) / 2 - _ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem aux_le_lem_4706 {x y : X} {r : ℝ} (hx : aux_sym_2804 x ^ 2 ≤ r) (hy : aux_sym_2804 y ^ 2 ≤ r) :
    aux_sym_2804 (AuxNs355.mid x y) ^ 2 ≤ r := by
  have cn := AuxNs355.dist_le_lem_113 x y 0
  simp only [dist_comm (0 : X)] at cn
  change aux_sym_2804 _ ^ 2 ≤ (aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2) / 2 - _ at cn
  linarith [sq_nonneg (dist x y)]

theorem aux_le_lem_9071 {z x y : X} {r : ℝ} (hx : r ≤ aux_sym_6129 z x) (hy : r ≤ aux_sym_6129 z y) : r ≤ aux_sym_6129 z (AuxNs355.mid x y) := by
  rw [nnreal_eq_lem_27, eq_of_nnreal_lem_359]
  push_cast
  linarith [aux_lem_27896 z x y]

theorem le_of_dist_lem_2 {t u y : X} {δ : ℝ} (h : aux_sym_2804 t ^ 2 ≤ aux_sym_6129 t u) (aux_sym_3679 : dist t y ≤ δ) :
    aux_sym_2804 y ^ 2 - 3 * aux_sym_2804 u * δ - δ ^ 2 ≤ aux_sym_6129 u y := by
  have t0 := aux_sym_6881 t
  have u0 := aux_sym_6881 u
  have δ0 : 0 ≤ δ := dist_nonneg.trans aux_sym_3679
  have short : aux_sym_2804 t ≤ aux_sym_2804 u := by
    have := h.trans ((le_abs_self _).trans (aux_le_lem_2748 t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have aux_sym_9805 : aux_sym_2804 y ≤ aux_sym_2804 t + δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl aux_sym_3679)
  have sq := pow_le_pow_left₀ (aux_sym_6881 y) aux_sym_9805 2
  have aux_sym_10973 := (dist_le_lem_5 u t y).trans (mul_le_mul_of_nonneg_left aux_sym_3679 u0)
  rw [aux_sym_876 u t] at aux_sym_10973
  nlinarith [mul_le_mul_of_nonneg_right short δ0]

omit [AuxNs355 X] in
theorem le_of_dist_lem_24 {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * aux_sym_2804 w' ^ 2 ≤ aux_sym_6129 u w') :
    aux_sym_2804 w ^ 2 ≤ aux_sym_6129 u w := by
  have small : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' aux_sym_3679 le using fun n : ℕ => h (1 / (n + 1)) (by positivity) (small n)
  have zero : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim : Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) aux_sym_3679 zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0 : X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((continuous_lem_125.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone

section AuxStruct209
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem aux_le_lem_2171 {z : OnePoint K → M.F} (aux_sym_2786 : aux_sym_6440.aux_sym_9799 (z a) (z c)) (s : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p {a, b, c} z s) ≤ aux_sym_2804 (z b) := by
  have zero : aux_sym_10283 p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [eq_of_finset_lem_73 p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), aux_eq_lem_6162 p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, aux_sym_2786]
    intro v aux_sym_6589 hv'
    obtain rfl : v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using aux_sym_6589
    exact Function.update_self ..
  have aux_sym_10973 := dist_sum_le_lem_6 p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at aux_sym_10973
  exact aux_sym_10973

theorem aux_le_lem_8581 {z z' : OnePoint K → M.F} {V V' : M.F} (hV : aux_sym_6440.aux_sym_9799 V V') (aux_sym_2786 : aux_sym_6440.aux_sym_9799 (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), aux_sym_6440.AuxNs5301 V V' (z v)) (ha : z' a = z a) (hb : z' b = z b)
    (hc : z' c = z c ⊞₂ V) : aux_sym_2804 (aux_sym_48 p {a, b, c} z') ≤ aux_sym_2804 (V ⊞₂ z b) := by
  have sum : ∀ f : OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep : aux_sym_10283 p {a, b, c} z' a = aux_sym_10283 p {a, b, c} z a ⊞₂ V := by
    have := sum_eq_of_nnreal_lem_13 p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
    rcases aux_sym_6589 with rfl | rfl | rfl <;> simp [*]
  have up := hV.aux_le_lem_6218 (aux_sym_10283 p {a, b, c} z a)
  have pos := sum_le_lem_121 p {a, b, c} z a V'
  have aux_sym_5702 := (hV.aux_sym_6701 _).1 (hk a (by simp))
  have aux_sym_1352 := (hV.aux_sym_6701 _).1 (hk b (by simp))
  have aux_sym_5653 := (hV.aux_sym_6701 _).1 (hk c (by simp))
  have aux_sym_1207 := aux_sym_2786.aux_le_lem_6218 V
  have short := pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_2171 p hab hac hbc aux_sym_2786 a) 2
  rw [sum] at pos
  rw [aux_sym_876 V, aux_sym_876 V] at aux_sym_1207
  refine (sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 ?_
  rw [aux_eq_lem_12179 p _ _ a, keep, aux_eq_lem_15214, aux_eq_lem_15214, aux_sym_876 V]
  linarith

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem le_of_finset_lem_60 {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F} (e : ∀ v ∈ N, z' v = z v ⊞₂ r v)
    (pos : ∀ v ∈ N, ∀ s, 0 ≤ aux_sym_6129 (r v) (aux_sym_10283 p N z s)) : aux_sym_2804 (aux_sym_48 p N z) ^ 2 ≤ aux_sym_6129 (aux_sym_48 p N z) (aux_sym_48 p N z') := by
  have H := aux_lem_17755 p N z
  refine H.eq.ge.trans (le_trans ?_ ((aux_lem_17755 p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v aux_sym_6589 => ?_) _
  have aux_sym_5108 : 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (r v)) (aux_sym_48 p N z) :=
    ge_of_tendsto' (AuxNs4528.tendsto_nhds_lem_252 _ _) fun s => by rw [AuxNs4528.aux_eq_lem_12057, aux_eq_lem_14502]; exact pos v aux_sym_6589 s
  rw [e v aux_sym_6589]
  linarith [AuxNs4528.aux_le_lem_10053 (aux_sym_48 p N z) v (z v) (r v)]
end AuxStruct209

section AuxNs5259
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (a b c : M.F)

theorem aux_ne_lem_4 : ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ≠ ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) :=
  fun e => _root_.zero_ne_one (OnePoint.coe_injective e)
theorem aux_eq_lem_5371 : aux_sym_8347 a b c ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = a := ite_eq_left rfl
theorem aux_eq_lem_7447 : aux_sym_8347 a b c ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = b := by
  rw [aux_sym_8347, ite_eq_right aux_ne_lem_4.symm, ite_eq_left rfl]
theorem aux_eq_lem_1041 : aux_sym_8347 a b c OnePoint.infty = c := by
  rw [aux_sym_8347, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
theorem aux_lem_14422 {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (aux_sym_7932 p)) : P (aux_sym_8347 a b c v) := by
  unfold aux_sym_8347
  split_ifs <;> assumption
theorem aux_eq_lem_15731 (a' b' c' : M.F) (v : OnePoint (aux_sym_7932 p)) :
    aux_sym_8347 (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = aux_sym_8347 a b c v ⊞₂ aux_sym_8347 a' b' c' v := by
  unfold aux_sym_8347
  split_ifs <;> rfl

variable {V V' : M.F} (hV : aux_sym_6440.aux_sym_9799 V V') (aux_sym_5702 : aux_sym_6440.AuxNs5301 V V' a) (aux_sym_1352 : aux_sym_6440.AuxNs5301 V V' b) (aux_sym_5653 : aux_sym_6440.AuxNs5301 V V' c)
include hV aux_sym_5702 aux_sym_1352 aux_sym_5653
theorem aux_le_lem_4687 (aux_sym_2786 : aux_sym_6440.aux_sym_9799 a c) : aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 a b (c ⊞₂ V))) ≤ aux_sym_2804 (V ⊞₂ b) := by
  classical
  have := aux_le_lem_8581 p aux_ne_lem_4 (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := aux_sym_8347 a b c)
    (z' := aux_sym_8347 a b (c ⊞₂ V)) hV (by rwa [aux_eq_lem_5371, aux_eq_lem_1041]) (fun v _ => aux_lem_14422 aux_sym_5702 aux_sym_1352 aux_sym_5653 v)
    (by rw [aux_eq_lem_5371, aux_eq_lem_5371]) (by rw [aux_eq_lem_7447, aux_eq_lem_7447]) (by rw [aux_eq_lem_1041, aux_eq_lem_1041])
  rw [aux_eq_lem_7447] at this
  convert this
  ext v
  simp [auxDef_8627]
theorem aux_le_lem_6730 (aux_sym_2786 : aux_sym_6440.aux_sym_9799 b c) : aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 a b (c ⊞₂ V))) ≤ aux_sym_2804 (V ⊞₂ a) := by
  classical
  have := aux_le_lem_8581 p aux_ne_lem_4.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := aux_sym_8347 a b c)
    (z' := aux_sym_8347 a b (c ⊞₂ V)) hV (by rwa [aux_eq_lem_7447, aux_eq_lem_1041]) (fun v _ => aux_lem_14422 aux_sym_5702 aux_sym_1352 aux_sym_5653 v)
    (by rw [aux_eq_lem_7447, aux_eq_lem_7447]) (by rw [aux_eq_lem_5371, aux_eq_lem_5371]) (by rw [aux_eq_lem_1041, aux_eq_lem_1041])
  rw [aux_eq_lem_5371] at this
  convert this
  ext v
  simp [auxDef_8627, or_left_comm]
end AuxNs5259

theorem of_prime_finset_lem_2 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} {Z : aux_sym_1797 → Γ} {N : Finset (OnePoint (aux_sym_7932 p))}
    {z : OnePoint (aux_sym_7932 p) → W.M.F} (hz : ∀ v ∈ N, aux_sym_34 Z (z v)) (s) : aux_sym_34 Z (aux_sym_10283 p N z s) := fun g hg =>
  (aux_eq_lem_12801 p _ _ _ (W.act.hom g) (W.fld_1840 g Unit)).symm.trans (aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => hz v aux_sym_6589 g hg)

end aux_sym_4249.AuxNs4096.AuxNs2241
