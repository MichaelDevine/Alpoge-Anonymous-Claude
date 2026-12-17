module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Galois.GaloisNumberFieldDistEqZero5
public import Proofs.Measure.MeasureIntegrableIntegralLe51
public import Proofs.Matrix.MatrixIdealRingHomEq
public import Proofs.Measure.MeasureFilterDistNe2
public import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs44
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

theorem aux_le_lem_6459 {x : ℝ} (hx : 1 ≤ x) :
    ∃ K : ℕ, 1 ≤ K ∧ 4 * x < 2 ^ (K + 1) ∧ (2 : ℝ) ^ (K + 1) ≤ 8 * x := by
  obtain ⟨m, hm1, aux_sym_3668⟩ := exists_nat_pow_near (show 1 ≤ 4 * x by linarith) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, ?_, aux_sym_3668, ?_⟩
  · by_contra h
    push_neg at h
    rcases Nat.lt_one_iff.mp h with rfl
    norm_num at aux_sym_3668
    linarith
  · rw [pow_succ]
    linarith

theorem log_le_lem_719 {x : ℝ} {K : ℕ} (h : (2 : ℝ) ^ (K + 1) ≤ 8 * x) :
    4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * x) := by
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h2
  push_cast at h2
  have hl := Real.log_two_gt_d9
  have aux_sym_6142 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  nlinarith

theorem aux_le_lem_10417 {x β C : ℝ} {s r t : ℕ} (hx : 0 < x) (hβ : 0 ≤ β) (hC : 6 * C ≤ x ^ r)
    (ht : t = s + 50 + r) : C * β * x ^ s / x ^ t ≤ β * (x ^ 50)⁻¹ / 6 := by
  subst ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_add, pow_add]
  have h_step_28278 : (x ^ 50)⁻¹ * x ^ 50 = 1 := inv_mul_cancel₀ (by positivity)
  have hbs : 0 ≤ β * x ^ s := by positivity
  calc C * β * x ^ s * 6 = β * x ^ s * (6 * C) := by ring
    _ ≤ β * x ^ s * x ^ r := mul_le_mul_of_nonneg_left hC hbs
    _ = β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) := by
        rw [show β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) = β * x ^ s * x ^ r * ((x ^ 50)⁻¹ * x ^ 50) by ring,
          h_step_28278, mul_one]

theorem aux_sym_3816 {x β : ℝ} (hx : 100 ≤ x) (hβ : 0 ≤ β) :
    16 * β * x ^ 9 / x ^ 60 + 8 * β * x ^ 6 / x ^ 270 + 24 * β * x ^ 0 / x ^ 870 ≤ β * x ^ (-50 : ℤ) / 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have e1 := aux_le_lem_10417 (C := 16) (s := 9) (r := 1) (t := 60) hx0 hβ (by rw [pow_one]; linarith) rfl
  have e2 := aux_le_lem_10417 (C := 8) (s := 6) (r := 214) (t := 270) hx0 hβ
    (by have := le_self_pow₀ hx1 (show (214 : ℕ) ≠ 0 by norm_num); linarith) rfl
  have aux_sym_7858 := aux_le_lem_10417 (C := 24) (s := 0) (r := 820) (t := 870) hx0 hβ
    (by
      have h2 := pow_le_pow_right₀ hx1 (show 2 ≤ 820 by norm_num)
      nlinarith) rfl
  have hz : x ^ (-50 : ℤ) = (x ^ 50)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hz]
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem log_eq_zero_of_dist_nnreal_lem {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
    {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)
    (aux_sym_3096 : NumberFieldDistExpStruct aux_sym_7877 ∅) (h_step_4520 : w.AuxNs3444 c sc g) (hc : 1000 ≤ c) (aux_sym_5427 : ℝ) (hT : sc.T = aux_sym_5427 ^ 30)
    (h_step_30095 : 100 ≤ aux_sym_5427) (hβ : aux_sym_5427 ^ 39 ≤ g.β) (h_step_18580 : Real.log g.β ≤ sc.T) (p : aux_sym_360 L) (hP : (aux_sym_1974 p : ℝ) ≤ aux_sym_5427) (h_step_5902 : aux_sym_7877.aux_sym_998 = g.β)
    (z : w.W.M.F) (hz : AuxNs6591 w.toAuxStruct6 z) (h_step_45960 : aux_sym_2804 z ≤ g.β * aux_sym_5427 ^ 3) (xs : ℕ → w.W.M.F)
    (hxs : ∀ u : ℕ, (u : ℝ) ≤ 8 * aux_sym_1974 p * g.β * sc.T ^ 2 →
      dist (((aux_sym_3096.k : ℝ≥0))⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((u : 𝓞 L) : L), 1)).aux_sym_2728) (aux_sym_7877.aux_sym_998.toNNReal • xs u) ≤ g.β / sc.T ^ 9)
    (hxn : ∀ u, aux_sym_2804 (xs u) ≤ aux_sym_5427 ^ 3) :
    ∃ u₀ u₁ : ℕ, u₀ % aux_sym_1974 p = 0 ∧ u₁ % aux_sym_1974 p = 1 ∧ (u₀ : ℝ) ≤ 8 * aux_sym_1974 p * g.β * sc.T ^ 2 ∧
      (u₁ : ℝ) ≤ 8 * aux_sym_1974 p * g.β * sc.T ^ 2 ∧
      (w.aux_sym_195 p).b (xs u₀) ((w.aux_sym_195 p).aux_sym_344 z) ≤ (w.aux_sym_195 p).b (xs u₁) ((w.aux_sym_195 p).aux_sym_344 z) +
        6 * Real.log (8 * g.β * sc.T ^ 2) * max aux_sym_7877.D₁ 0 / g.β + g.β * aux_sym_5427 ^ (-50 : ℤ) / 2 := by
  classical
  have hm : aux_sym_127 (w.W.M.Sub Unit) = 1 := (w.aux_sym_195 p).aux_sym_1852
  have aux_sym_4786 : 0 < aux_sym_5427 := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ aux_sym_5427 := by linarith
  have h_step_17854 : aux_sym_5427 ≤ sc.T := by rw [hT]; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_23329 : (1 : ℝ) ≤ sc.T := aux_sym_9572.trans h_step_17854
  have h_step_45916 : 0 < g.β := g.fld_2271
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hβ
  have aux_sym_4153 : 1 ≤ g.β * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le h_step_10953 (one_le_pow₀ h_step_23329)
  have ha0 : 0 < g.β * sc.T ^ 2 := by linarith
  obtain ⟨n, aux_sym_1930, hnb, hnd⟩ := GaloisNumberFieldNs74.dist_eq_zero_of_nnreal_lem_3 w.toAuxStruct6 p hz
    (a := (g.β * sc.T ^ 2).toNNReal) (by simpa using ha0)
  rw [Real.coe_toNNReal _ ha0.le] at hnb hnd
  set D := 4 * aux_sym_2804 z ^ 2 / (g.β * sc.T ^ 2) with h_step_7547
  have h_step_38286 : 0 ≤ aux_sym_2804 z := dist_nonneg
  have hD0 : 0 ≤ D := by positivity
  have h_step_54726 : sc.T ^ 2 = aux_sym_5427 ^ 60 := by rw [hT]; ring
  have hD : D ≤ 4 * g.β * aux_sym_5427 ^ 6 / aux_sym_5427 ^ 60 := by
    have hz2 : aux_sym_2804 z ^ 2 ≤ (g.β * aux_sym_5427 ^ 3) ^ 2 := pow_le_pow_left₀ h_step_38286 h_step_45960 2
    rw [h_step_7547, ← h_step_54726, div_le_div_iff₀ ha0 (by positivity)]
    have h4 : 4 * aux_sym_2804 z ^ 2 * sc.T ^ 2 ≤ 4 * (g.β * aux_sym_5427 ^ 3) ^ 2 * sc.T ^ 2 := by gcongr
    linarith [h4, show 4 * (g.β * aux_sym_5427 ^ 3) ^ 2 * sc.T ^ 2 = 4 * g.β * aux_sym_5427 ^ 6 * (g.β * sc.T ^ 2) by ring]
  have h_step_14152 : D ≤ g.β * aux_sym_5427 ^ 6 := by
    have h_step_14821 : (4 : ℝ) ≤ aux_sym_5427 ^ 60 := by
      have := le_self_pow₀ aux_sym_9572 (show (60 : ℕ) ≠ 0 by norm_num); linarith
    have : 4 * g.β * aux_sym_5427 ^ 6 / aux_sym_5427 ^ 60 ≤ g.β * aux_sym_5427 ^ 6 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ g.β * aux_sym_5427 ^ 6 := by positivity
      nlinarith
    linarith
  have hno : dist n AuxNs423.o ≤ D + g.β * aux_sym_5427 ^ 3 := by
    have h1 := dist_triangle n ((w.aux_sym_195 p).aux_sym_344 z) AuxNs423.o
    rw [(w.aux_sym_195 p).dist_eq_lem_21 z] at h1
    have h2 := aux_sym_6440.aux_le_lem_2853 hm z
    linarith
  obtain ⟨K, hK1, hK2, h_step_2971⟩ := aux_le_lem_6459 aux_sym_4153
  obtain ⟨ib, hib⟩ := aux_sym_9833.Field.AuxNs4887.eq_of_ideal_lem_107 (w.aux_sym_7739 p)
  have hPp : (aux_sym_1974 p).Prime := p.1.P.2
  have h_step_31185 : (w.aux_sym_195 p).T.AuxNs4 (aux_sym_1974 p) := (w.aux_sym_7739 p).aux_lem_13515
  obtain ⟨j₀, aux_sym_1391, j₁, hj₁, h_step_35699⟩ := aux_sym_9833.Field.AuxNs4887.le_of_prime_lem_87 (w.aux_sym_195 p) ib (fun S => hib Unit S) hPp h_step_31185
    hK1 n aux_sym_1930 hnb (by linarith) aux_sym_3096.D.aux_sym_228 0 1
  have h_step_23817 : ∀ u : ℕ, aux_sym_3096.D.aux_sym_228.aux_sym_347 ((((u : ℤ)) : L), 1) = aux_sym_3096.D.aux_sym_228.aux_sym_347 ((((u : 𝓞 L)) : L), 1) := by
    intro u
    rw [show (((u : ℤ)) : L) = (((u : 𝓞 L)) : L) by simp]
  have c0 : ((0 : ℤ) + (aux_sym_1974 p : ℤ) * (j₀ : ℤ)) = ((aux_sym_1974 p * j₀ : ℕ) : ℤ) := by push_cast; ring
  have c1 : ((1 : ℤ) + (aux_sym_1974 p : ℤ) * (j₁ : ℤ)) = ((1 + aux_sym_1974 p * j₁ : ℕ) : ℤ) := by push_cast; ring
  rw [c0, c1, h_step_23817, h_step_23817] at h_step_35699
  have h_step_50477 : (2 : ℝ) ≤ aux_sym_1974 p := by exact_mod_cast hPp.two_le
  have aux_sym_5406 : (2 : ℝ) ^ (K + 1) = 4 * 2 ^ (K - 1) := by
    rw [show K + 1 = (K - 1) + 2 by omega, pow_add]; ring
  have h2K : (2 : ℝ) ^ (K - 1) ≤ 2 * (g.β * sc.T ^ 2) := by linarith
  have hPa : 0 ≤ (aux_sym_1974 p : ℝ) * (g.β * sc.T ^ 2) := by positivity
  have h_step_21310 : 2 ≤ (aux_sym_1974 p : ℝ) * (g.β * sc.T ^ 2) := by nlinarith
  have hu0 : ((aux_sym_1974 p * j₀ : ℕ) : ℝ) ≤ 8 * aux_sym_1974 p * g.β * sc.T ^ 2 := by
    have hj : (j₀ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp aux_sym_1391
    have := mul_le_mul_of_nonneg_left (show (j₀ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ aux_sym_1974 p by linarith)
    push_cast
    nlinarith
  have hu1 : ((1 + aux_sym_1974 p * j₁ : ℕ) : ℝ) ≤ 8 * aux_sym_1974 p * g.β * sc.T ^ 2 := by
    have hj : (j₁ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hj₁
    have := mul_le_mul_of_nonneg_left (show (j₁ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ aux_sym_1974 p by linarith)
    push_cast
    nlinarith
  have hk : (sc.T ^ 60 : ℝ) ≤ aux_sym_3096.k := by rw [aux_sym_3096.hk]; exact Nat.le_ceil _
  have aux_sym_6142 : (0 : ℝ) < aux_sym_3096.k := lt_of_lt_of_le (by positivity) hk
  have hbs : ∀ (ξ : ℝ≥0) (y : w.W.M.F) (m : (w.aux_sym_195 p).T.toAuxStruct262.X),
      (w.aux_sym_195 p).b (ξ • y) m = ξ * (w.aux_sym_195 p).b y m := by
    intro ξ y m
    simpa using (w.aux_sym_195 p).aux_sym_1544 ξ 0 y m
  have h_step_46732 : ∀ (y : w.W.M.F) (m : (w.aux_sym_195 p).T.toAuxStruct262.X), (w.aux_sym_195 p).b y.aux_sym_2728 m = (w.aux_sym_195 p).b y m := by
    intro y m
    have h' := (w.aux_sym_195 p).aux_sym_1544 1 (-y.aux_sym_181) y m
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'
  have hY : ∀ u : ℕ, (u : ℝ) ≤ 8 * aux_sym_1974 p * g.β * sc.T ^ 2 →
      dist (xs u) ((g.β.toNNReal)⁻¹ • (((aux_sym_3096.k : ℝ≥0))⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((u : 𝓞 L) : L), 1)).aux_sym_2728)) ≤
        (sc.T ^ 9)⁻¹ := by
    intro u hu
    have h1 := hxs u hu
    rw [h_step_5902] at h1
    have hb' : g.β.toNNReal ≠ 0 := by simpa using h_step_45916
    have aux_sym_8036 := h_step_45916.ne'
    rw [← inv_smul_smul₀ hb' (xs u), aux_sym_4249.aux_sym_10020.aux_sym_9889, dist_comm, NNReal.coe_inv,
      Real.coe_toNNReal _ h_step_45916.le]
    calc g.β⁻¹ * dist _ _ ≤ g.β⁻¹ * (g.β / sc.T ^ 9) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp
  have h_step_5450 : ∀ u : ℕ,
      (w.aux_sym_195 p).b ((g.β.toNNReal)⁻¹ • (((aux_sym_3096.k : ℝ≥0))⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((u : 𝓞 L) : L), 1)).aux_sym_2728)) n =
        g.β⁻¹ * ((aux_sym_3096.k : ℝ)⁻¹ * (w.aux_sym_195 p).b (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((u : 𝓞 L) : L), 1)) n) := by
    intro u
    rw [hbs, hbs, h_step_46732, NNReal.coe_inv, Real.coe_toNNReal _ h_step_45916.le, NNReal.coe_inv, NNReal.coe_natCast]
  have hR : ∀ u : ℕ, |(w.aux_sym_195 p).b (xs u) n - (w.aux_sym_195 p).b (xs u) ((w.aux_sym_195 p).aux_sym_344 z)| ≤
      2 * aux_sym_5427 ^ 3 * D := by
    intro u
    refine ((w.aux_sym_195 p).dist_le_lem_147 (xs u) aux_sym_1930 (GaloisNumberFieldNs74.aux_eq_zero_lem_582 _ z)).trans ?_
    have h3 := hxn u
    have hd := hnd
    gcongr
  have hL : ∀ u : ℕ, (u : ℝ) ≤ 8 * aux_sym_1974 p * g.β * sc.T ^ 2 →
      |(w.aux_sym_195 p).b (xs u) n -
        (w.aux_sym_195 p).b ((g.β.toNNReal)⁻¹ • (((aux_sym_3096.k : ℝ≥0))⁻¹ • (aux_sym_3096.D.aux_sym_228.aux_sym_347 (((u : 𝓞 L) : L), 1)).aux_sym_2728)) n| ≤
        2 * (sc.T ^ 9)⁻¹ * (D + g.β * aux_sym_5427 ^ 3) := by
    intro u hu
    refine ((w.aux_sym_195 p).dist_le_lem_354 _ _ aux_sym_1930).trans ?_
    have h3 := hY u hu
    gcongr
  have h_step_13757 : aux_sym_3096.D.aux_sym_228.aux_sym_92 ≤ (aux_sym_3096.k : ℝ) * max aux_sym_7877.D₁ 0 + aux_sym_3096.err := by
    have := mul_le_mul_of_nonneg_left (le_max_left aux_sym_7877.D₁ 0) aux_sym_6142.le
    linarith [aux_sym_3096.aux_sym_4155]
  have h_step_10053 : 4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) := by
    have := log_le_lem_719 h_step_2971
    rwa [← mul_assoc] at this
  have h_step_8625 : Real.log (8 * g.β * sc.T ^ 2) ≤ 4 * sc.T := by
    have h_step_21241 : (0 : ℝ) < 8 * g.β := by positivity
    rw [Real.log_mul h_step_21241.ne' (by positivity), Real.log_mul (by norm_num) h_step_45916.ne', Real.log_pow]
    have h_step_23250 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    have h_step_48776 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < sc.T by linarith)
    push_cast
    linarith
  have h_step_8924 : g.β⁻¹ * ((aux_sym_3096.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * aux_sym_3096.D.aux_sym_228.aux_sym_92)) ≤
      6 * Real.log (8 * g.β * sc.T ^ 2) * max aux_sym_7877.D₁ 0 / g.β + 24 * g.β * aux_sym_5427 ^ 0 / aux_sym_5427 ^ 870 := by
    have h_step_37854 : (0 : ℝ) ≤ 4 * ((K : ℝ) + 1) := by positivity
    have aux_sym_8036 := h_step_45916.ne'
    have h_step_50454 := aux_sym_6142.ne'
    have aux_sym_6716 : g.β⁻¹ * ((aux_sym_3096.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * aux_sym_3096.D.aux_sym_228.aux_sym_92)) ≤
        g.β⁻¹ * ((aux_sym_3096.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((aux_sym_3096.k : ℝ) * max aux_sym_7877.D₁ 0 + aux_sym_3096.err))) := by
      gcongr
    have aux_sym_7381 : g.β⁻¹ * ((aux_sym_3096.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((aux_sym_3096.k : ℝ) * max aux_sym_7877.D₁ 0 + aux_sym_3096.err))) =
        4 * ((K : ℝ) + 1) * max aux_sym_7877.D₁ 0 / g.β + 4 * ((K : ℝ) + 1) * aux_sym_3096.err / (g.β * aux_sym_3096.k) := by
      field_simp
    have step3 : 4 * ((K : ℝ) + 1) * max aux_sym_7877.D₁ 0 / g.β ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * max aux_sym_7877.D₁ 0 / g.β := by
      have := le_max_right aux_sym_7877.D₁ 0
      gcongr
    have step4 : 4 * ((K : ℝ) + 1) * aux_sym_3096.err / (g.β * aux_sym_3096.k) ≤ 24 * g.β * aux_sym_5427 ^ 0 / aux_sym_5427 ^ 870 := by
      have h_step_11171 : 4 * ((K : ℝ) + 1) ≤ 24 * sc.T := by linarith
      have hnum : 4 * ((K : ℝ) + 1) * aux_sym_3096.err ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) :=
        mul_le_mul h_step_11171 aux_sym_3096.aux_sym_6813 aux_sym_3096.aux_sym_4207 (by positivity)
      have hden : g.β * sc.T ^ 60 ≤ g.β * aux_sym_3096.k := mul_le_mul_of_nonneg_left hk h_step_45916.le
      calc 4 * ((K : ℝ) + 1) * aux_sym_3096.err / (g.β * aux_sym_3096.k) ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) / (g.β * sc.T ^ 60) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 24 * g.β * aux_sym_5427 ^ 0 / aux_sym_5427 ^ 870 := by
            have h_step_19614 := aux_sym_4786.ne'
            have h_step_13922 : sc.T ^ 30 = aux_sym_5427 ^ 900 := by rw [hT]; ring
            have h_step_26710 : sc.T ^ 60 = aux_sym_5427 ^ 1800 := by rw [hT]; ring
            rw [h_step_13922, h_step_26710, hT]
            field_simp
    linarith
  have aux_sym_4735 : 4 * aux_sym_5427 ^ 3 * D ≤ 16 * g.β * aux_sym_5427 ^ 9 / aux_sym_5427 ^ 60 := by
    calc 4 * aux_sym_5427 ^ 3 * D ≤ 4 * aux_sym_5427 ^ 3 * (4 * g.β * aux_sym_5427 ^ 6 / aux_sym_5427 ^ 60) := by gcongr
      _ = 16 * g.β * aux_sym_5427 ^ 9 / aux_sym_5427 ^ 60 := by ring
  have aux_sym_2947 : 4 * (sc.T ^ 9)⁻¹ * (D + g.β * aux_sym_5427 ^ 3) ≤ 8 * g.β * aux_sym_5427 ^ 6 / aux_sym_5427 ^ 270 := by
    have h_step_48463 : g.β * aux_sym_5427 ^ 3 ≤ g.β * aux_sym_5427 ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) h_step_45916.le
    calc 4 * (sc.T ^ 9)⁻¹ * (D + g.β * aux_sym_5427 ^ 3) ≤ 4 * (sc.T ^ 9)⁻¹ * (2 * (g.β * aux_sym_5427 ^ 6)) := by
          gcongr
          linarith
      _ = 8 * g.β * aux_sym_5427 ^ 6 / aux_sym_5427 ^ 270 := by
          have h_step_256 : sc.T ^ 9 = aux_sym_5427 ^ 270 := by rw [hT]; ring
          rw [h_step_256]; ring
  have h_step_27145 := aux_sym_3816 h_step_30095 h_step_45916.le
  refine ⟨aux_sym_1974 p * j₀, 1 + aux_sym_1974 p * j₁, Nat.mul_mod_right _ _, ?_, hu0, hu1, ?_⟩
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hPp.one_lt
  · have aux_sym_6612 := abs_le.mp (hR (aux_sym_1974 p * j₀))
    have r1 := abs_le.mp (hR (1 + aux_sym_1974 p * j₁))
    have aux_sym_7933 := abs_le.mp (hL _ hu0)
    have l1 := abs_le.mp (hL _ hu1)
    have aux_sym_3129 := h_step_5450 (aux_sym_1974 p * j₀)
    have aux_sym_2778 := h_step_5450 (1 + aux_sym_1974 p * j₁)
    have h_step_11827 : (0 : ℝ) ≤ g.β⁻¹ := by positivity
    have hki : (0 : ℝ) ≤ (aux_sym_3096.k : ℝ)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_35699 hki) h_step_11827
    linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs44
