import Proofs.MvPolynomial.MvpolyAlgHomComplex8
import Proofs.Measure.MeasureIntegralMvpolyLe2

noncomputable section

open MeasureTheory MvPolynomial Metric Filter Topology aux_sym_5167 aux_sym_5167.AuxNs5459

namespace aux_sym_7646
namespace AuxNs537
variable {n : ℕ}

theorem aux_sym_95 (ξ : AuxStruct22 n) : 1 ≤ 1 + aux_sym_1914 ξ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem aux_lt_lem_519 (Z : aux_sym_280 n) (a : ℕ) {q : AuxStruct22 n × ℂ} (h : q ∈ Z.aux_sym_8060) : 0 < Z.aux_sym_10411 a q.1 :=
  pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (by linarith [aux_sym_95 q.1]) _)) _
theorem aux_sym_60 {Z : aux_sym_280 n} {U U' : Set (AuxStruct22 n)} {t : AuxStruct22 n → ℂ} (h : Z.auxDef_2664 U t) (o : IsOpen U') (s : U' ⊆ U) : Z.auxDef_2664 U' t :=
  ⟨o, h.2.1.mono s, fun ξ m => h.2.2 ξ (s m)⟩
theorem aux_sym_3635 (P : MvPolynomial (Fin n) ℂ) : Differentiable ℂ fun ξ : AuxStruct22 n => eval ξ P :=
  fun ξ => (AnalyticOnNhd.eval_mvPolynomial P ξ (Set.mem_univ _)).differentiableAt
theorem aux_sym_5811 {Z : aux_sym_280 n} {h : AuxStruct22 n × ℂ → ℂ} (a : Z.complexDerivDef_10 h) (k : ℕ) : Z.complexDerivDef_10 fun p => eval p.1 Z.aux_sym_8326 ^ k * h p :=
  fun U t s => ((aux_sym_3635 Z.aux_sym_8326).differentiableOn.fun_pow k).fun_mul (a U t s)

theorem aux_decl_80 (z : aux_decl_844) (Z : aux_sym_280 n) (a : ℕ) : ∃ e : ℕ, ∀ (h : AuxStruct22 n × ℂ → ℂ) (A : ℝ) (j : ℕ), Z.complexDerivDef_10 h →
    Z.complexNormNnrealDef a (fun p => A + j * Real.log (1 + aux_sym_1914 p.1)) h → ∃ S, ∀ p ∈ Z.aux_sym_8060, aux_sym_636 S p = eval p.1 Z.aux_sym_8326 ^ e * h p := by
  obtain ⟨E, E', p⟩ := z.pointwise n 0 0 a Z (fun _ => Polynomial.C (Z.aux_sym_8326 ^ 0)) rfl
  obtain ⟨e, g⟩ := z.aux_sym_4562 n Z
  refine ⟨e + E, fun h A j b c => ?_⟩
  obtain ⟨B, hB⟩ := p h _ 0 j A b c fun p _ => by simp
  obtain ⟨S, -, hS⟩ := g _ (aux_sym_5811 b E) ⟨1 + B, j + E', fun p m => by
    have x := hB p m
    have y := one_le_pow₀ (n := j + E') (aux_sym_95 p.1)
    rw [pow_zero, mul_one] at x
    nlinarith [sq_nonneg (‖eval p.1 Z.aux_sym_8326 ^ E * h p‖ - 1), norm_nonneg (eval p.1 Z.aux_sym_8326 ^ E * h p)]⟩
  exact ⟨S, fun p m => (hS p m).trans (by ring)⟩
end AuxNs537
open AuxNs537

theorem aux_lem_14986 : aux_decl_844 → complexNormLogDef_6 → complexEventuallyNhdsDef_18 := fun z sg n c Z W π B ad lp aux_sym_8744 => by
  obtain ⟨a, l, h, B₁, hh, ⟨q₀, m₀, ne⟩, ms⟩ := sg n (2 * n + 1) Z W ad
  obtain ⟨e, aux_sym_6979⟩ := aux_decl_80 z Z a
  obtain ⟨B', d, aux_sym_10729, hd⟩ := aux_sym_1741 Z.aux_sym_8326
  have aux_sym_2926 := fun q (m : q ∈ Z.aux_sym_8060) => bound' (Nat.succ_ne_zero (2 * n)) (ad.1 q m)
    (bound (2 * n + 1) (aux_sym_95 q.1) aux_sym_10729 (hd q.1) (aux_sym_8744 q m))
  have K0 : 0 < ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) := by positivity
  generalize ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) = K at aux_sym_2926 K0
  generalize (c + d * c + d * c) * (2 * n + 1) = k at aux_sym_2926
  generalize c * (2 * n + 1) = b at aux_sym_2926
  obtain ⟨S, hS⟩ := aux_sym_6979 _ (Real.log K) (k + l) (aux_sym_5811 hh b) ⟨B₁, fun U t s => le_trans (setLIntegral_mono' s.1.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal
    (aux_sym_257 (aux_lt_lem_519 Z a (s.2.2 ξ m)).le (lt_max_of_lt_right one_pos) (one_pos.trans_le (aux_sym_95 ξ)) K0 (aux_sym_2926 _ (s.2.2 ξ m)).1)) (ms 1 one_pos U t s)⟩
  refine ⟨S, ⟨q₀, m₀, (hS _ m₀).trans_ne (mul_ne_zero (pow_ne_zero _ m₀.2) (mul_ne_zero (pow_ne_zero _ m₀.2) ne))⟩, fun q m w => ?_, fun hπ pos => ?_⟩
  · obtain ⟨a', ha⟩ := (z.aux_sym_4316 n 0 0 Z Fin.elim0).2.2.exists
    obtain ⟨-, -, t, s, e', -⟩ := ha q m
    obtain ⟨y, _⟩ := q
    obtain rfl : t y = _ := e'
    have aux_sym_9724 := aux_lt_lem_519 Z a' m
    obtain ⟨C, hC⟩ := lp _ t s y (mem_ball_self aux_sym_9724) w
    have cn : Continuous fun ξ : AuxStruct22 n => aux_sym_1914 ξ := by unfold aux_sym_1914; fun_prop
    have c1 : ContinuousAt (fun ξ => Z.aux_sym_10411 a ξ) y :=
      ((aux_sym_3635 Z.aux_sym_8326).continuous.norm.continuousAt.div₀ ((cn.const_add 2).pow a).continuousAt (pow_pos (by linarith [aux_sym_95 y]) _).ne').pow a
    have c2 : ContinuousAt (fun ξ => h (ξ, t ξ)) y := (hh _ t s).continuousOn.continuousAt (ball_mem_nhds y aux_sym_9724)
    have aux_sym_10146 : ContinuousAt (fun ξ : AuxStruct22 n => (l : ℝ) * Real.log (1 + aux_sym_1914 ξ)) y :=
      ((cn.const_add 1).continuousAt.log (one_pos.trans_le (aux_sym_95 y)).ne').const_mul _
    have aux_sym_10046 : ContinuousAt (fun ξ => Z.aux_sym_10411 a ξ * ‖h (ξ, t ξ)‖ ^ 2) y := c1.mul (c2.norm.pow 2)
    have aux_sym_6713 : 0 < Z.aux_sym_10411 a y := aux_lt_lem_519 (q := (y, t y)) Z a m
    have : h (y, t y) = 0 := by
      by_contra ne
      have aux_sym_1305 : 0 < Z.aux_sym_10411 a y * ‖h (y, t y)‖ ^ 2 := mul_pos aux_sym_6713 (pow_pos (norm_pos_iff.2 ne) 2)
      refine aux_sym_10222 (B := B₁) (W := fun ξ => W (ξ, t ξ)) aux_sym_9724 aux_sym_10046 aux_sym_10146 aux_sym_1305 hC fun r hr ε ε0 => ?_
      exact ms ε ε0 (ball y r) t (aux_sym_60 s isOpen_ball (ball_subset_ball hr))
    rw [hS _ m, this, mul_zero, mul_zero]
  · obtain ⟨S', hS'⟩ := aux_sym_6979 (fun p => eval p.1 Z.aux_sym_8326 ^ b * π p * h p) (Real.log K) (k + l) (fun U t s => (aux_sym_5811 hπ b U t s).fun_mul (hh U t s))
      ⟨B₁, fun U t s => aux_sym_2434 (W := fun ξ => W (ξ, t ξ)) (fun ξ m => pos _ (s.2.2 ξ m)) _ fun ε ε0 => by
        have o := (ad.2.2.1 U t s).isOpen_inter_preimage s.1 (isOpen_Ioi (a := ε))
        refine le_trans (setLIntegral_mono' o.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal ?_) (ms ε ε0 _ t (aux_sym_60 s o Set.inter_subset_left))
        refine aux_sym_257 (aux_lt_lem_519 Z a (s.2.2 ξ m.1)).le (lt_max_of_lt_right ε0) (one_pos.trans_le (aux_sym_95 ξ)) K0 ?_
        rw [max_eq_left (le_of_lt m.2)]
        exact (aux_sym_2926 _ (s.2.2 ξ m.1)).2⟩
    exact ⟨S', fun q m => by rw [hS' q m, hS q m]; ring⟩

end aux_sym_7646
