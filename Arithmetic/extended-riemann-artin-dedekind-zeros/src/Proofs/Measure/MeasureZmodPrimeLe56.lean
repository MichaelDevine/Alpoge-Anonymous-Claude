module
public import Proofs.Measure.MeasureAlgHomZmod5
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5822
open aux_sym_10020 AuxNs355 aux_sym_10033

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {x y z : X} {n : ℝ}
theorem aux_le_lem_851 (hx : aux_sym_2804 x ^ 2 = n) (hxy : aux_sym_6129 x y = 0) : n ≤ aux_sym_6129 x (x ⊞₂ y) := by
  have h := aux_lem_27896 x x y; rw [aux_sym_2604, hx, hxy] at h; linarith
theorem aux_eq_lem_8445 (hx : aux_sym_2804 x ^ 2 = n) (hy : aux_sym_2804 y ^ 2 = n) (hxy : aux_sym_6129 x y = 0) :
    aux_sym_2804 (x ⊞₂ y) ^ 2 = 2 * n := by rw [aux_eq_lem_15214, hx, hy, hxy]; ring
theorem aux_eq_lem_4488 (hx : aux_sym_2804 x ^ 2 = n) (hy : aux_sym_2804 y ^ 2 = n) (hz : aux_sym_2804 z ^ 2 = n) (hxy : aux_sym_6129 x y = 0)
    (hxz : aux_sym_6129 x z = 0) : aux_sym_2804 (x ⊞₂ y) = aux_sym_2804 (x ⊞₂ z) :=
  (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 <|
    (aux_eq_lem_8445 hx hy hxy).trans (aux_eq_lem_8445 hx hz hxz).symm
theorem aux_le_lem_6260 (hx : aux_sym_2804 x ^ 2 = n) (hy : aux_sym_2804 y ^ 2 = n) (hz : aux_sym_2804 z ^ 2 = n)
    (hxy : aux_sym_6129 x y = 0) (hxz : aux_sym_6129 x z = 0) : aux_sym_6129 (x ⊞₂ y) z ≤ n := by
  have h := dist_le_lem_5 z (x ⊞₂ y) x
  rw [dist_comm, dist_eq_lem_127, aux_sym_876 z x, hxz, sub_zero] at h
  rw [aux_sym_876]
  nlinarith [sq_nonneg (aux_sym_2804 z - aux_sym_2804 y)]
theorem aux_eq_lem_10764 (hx : aux_sym_2804 x ^ 2 = n) (hy : aux_sym_2804 y ^ 2 = n) (hz : aux_sym_2804 z ^ 2 = n)
    (hxy : aux_sym_6129 x y = 0) (hxz : aux_sym_6129 x z = 0) (h : n ≤ aux_sym_6129 (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z :=
  aux_eq_lem_16131 (aux_eq_lem_4488 hx hy hz hxy hxz).le <| by
    linarith [aux_eq_lem_8445 hx hz hxz, aux_sym_876 x (x ⊞₂ y), aux_le_lem_851 hx hxy]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K}
theorem card_eq_lem_126 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem aux_lem_32638 (z : OnePoint (ZMod p) → M.F) : ∃ h : aux_sym_3096 p M, h.AuxNs1207 ∧ aux_sym_2804 h = aux_sym_10836 z ∧
    aux_sym_10836 z ^ 2 = ∑ s, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (z s) h - h.aux_sym_92 := by
  have H := aux_lem_17755 p (Finset.univ.map (aux_sym_138 (K := K) p)) fun v => z (Function.invFun (aux_sym_138 p) v)
  refine ⟨_, H.fin, (finset_eq_of_zmod_lem_10 z).symm, ?_⟩
  rw [finset_eq_of_zmod_lem_10, ← H.eq, AuxNs4528.AuxNs6552, Finset.sum_map]
  simp only [eq_of_zmod_lem_284]
theorem finset_sum_le_of_zmod_lem_9 [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F)
    {a b : OnePoint (ZMod p)} (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) :
    ∑ s ∈ (Finset.univ.erase a).erase b, (aux_sym_10836 z ^ 2 - aux_sym_10836 z * aux_sym_2804 ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hS⟩ := aux_lem_32638 (K := K) z
  set V := z a ⊞₂ z b
  have h_step_12338 : ∀ s, aux_sym_6129 (AuxNs4528.aux_sym_2745 _ V) h + c * AuxNs4528.aux_sym_281 (aux_sym_138 p s) (z s) h ≤
      aux_sym_10836 z * aux_sym_2804 (V ⊞₂ c • z s) := fun s => by
    have h2 := AuxNs4528.aux_le_lem_10053 h (aux_sym_138 p s) 0 V
    rw [AuxNs4528.aux_eq_zero_lem_1836, zero_add, aux_sym_3680] at h2
    have h4 := aux_lem_27896 (h.aux_sym_347 (aux_sym_138 p s)) V (c • z s)
    rw [aux_sym_876 _ V, aux_sym_876 _ (c • z s), aux_sym_1725] at h4
    have h5 := aux_le_lem_2748 (V ⊞₂ c • z s) (h.aux_sym_347 (aux_sym_138 p s))
    rw [AuxNs4528.aux_eq_lem_8989, hn, aux_sym_876 (V ⊞₂ c • z s)] at h5
    have h3 : AuxNs4528.aux_sym_281 (aux_sym_138 p s) V h ≤ aux_sym_6129 V (h.aux_sym_347 (aux_sym_138 p s)) := AuxNs4528.aux_le_lem_9326 h (aux_sym_138 p s) V
    linarith [le_abs_self (aux_sym_6129 (h.aux_sym_347 (aux_sym_138 p s)) (V ⊞₂ c • z s)),
      mul_le_mul_of_nonneg_left (AuxNs4528.aux_le_lem_9326 h (aux_sym_138 p s) (z s)) c.coe_nonneg]
  have htwo := aux_sym_1955 p ((aux_sym_138 (K := K) p).injective.ne hab) (z a) (z b) hfin
  have h_step_5851 : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ h_step_5851] at hS
  have hcard : (((Finset.univ.erase a).erase b).card : ℝ) = c := by
    rw [Finset.card_erase_of_mem h_step_5851, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, card_eq_lem_126, hc, Nat.add_sub_cancel, Nat.cast_pred (Fact.out : p.Prime).pos]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ.erase a).erase b) => h_step_12338 s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  rw [aux_sym_876] at htwo
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : aux_sym_10836 z ^ 2 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ V) h +
    ∑ s ∈ (Finset.univ.erase a).erase b, AuxNs4528.aux_sym_281 (aux_sym_138 p s) (z s) h) c.coe_nonneg]
theorem eq_of_zmod_lem_263 (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, aux_sym_2804 (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → aux_sym_6129 (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ aux_sym_10836 z ^ 2)
    {a b s : OnePoint (ZMod p)} (hab : a ≠ b) (aux_sym_10975 : a ≠ s) (hbs : b ≠ s) :
    z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hc : (((p : ℝ) - 1).toNNReal : ℝ) = p - 1 := Real.coe_toNNReal _ (by linarith)
  set c : ℝ≥0 := ((p : ℝ) - 1).toNNReal
  have hsum := finset_sum_le_of_zmod_lem_9 (K := K) z hab hc
  have hS0 : 0 ≤ aux_sym_10836 z := aux_sym_6881 _
  have hV := aux_eq_lem_8445 (hn a) (hn b) (h0 a b hab)
  set V := z a ⊞₂ z b
  have hsq : ∀ t, aux_sym_2804 (V ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * aux_sym_6129 V (z t) :=
    fun t => by
    rw [aux_eq_lem_15214, hV, aux_eq_lem_14871, mul_pow, hn t, eq_of_nnreal_lem_359, hc]
    ring
  have hle : ∀ t, t ≠ a → aux_sym_2804 (V ⊞₂ c • z t) ≤ aux_sym_10836 z := fun t aux_sym_7163 => by
    by_contra hlt
    nlinarith [not_le.mp hlt, hsq t, aux_sym_6881 (V ⊞₂ c • z t), mul_le_mul_of_nonneg_left
      (aux_le_lem_6260 (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t aux_sym_7163.symm))
      (by linarith : (0 : ℝ) ≤ 2 * (p - 1))]
  have aux_sym_2555 : ∀ t ∈ (Finset.univ.erase a).erase b,
      0 ≤ aux_sym_10836 z ^ 2 - aux_sym_10836 z * aux_sym_2804 (V ⊞₂ c • z t) := fun t ht => by
    nlinarith [mul_le_mul_of_nonneg_left
      (hle t (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))) hS0]
  have aux_sym_6647 := (Finset.sum_eq_zero_iff_of_nonneg aux_sym_2555).1
    (le_antisymm hsum (Finset.sum_nonneg aux_sym_2555)) s (by simp [aux_sym_10975.symm, hbs.symm])
  rcases hS0.eq_or_lt with h_step_18775 | h_step_49122
  · have hz : ∀ t, z t = 0 := fun t => aux_iff_lem_479.1 <| by
      rw [← h_step_18775] at hS
      nlinarith [hn t, aux_sym_6881 (z t), sq_nonneg (p : ℝ)]
    simp only [V, hz]
  · have heq := mul_left_cancel₀ h_step_49122.ne'
      (show aux_sym_10836 z * aux_sym_2804 (V ⊞₂ c • z s) = aux_sym_10836 z * aux_sym_10836 z by linarith [sq (aux_sym_10836 z)])
    have hb := hsq s
    rw [heq] at hb
    refine aux_eq_lem_10764 (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s aux_sym_10975) (not_lt.1 fun hlt => ?_)
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * (p - 1))]

end aux_sym_4249.aux_sym_1256.AuxNs5822
