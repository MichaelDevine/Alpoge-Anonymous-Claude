import Proofs.General.AuxLemmas1550
import Proofs.Measure.MeasurableMeasureIntegral125
import Proofs.Calculus.ComplexDerivFrequentlySubset
import Proofs.MvPolynomial.MvpolyPolyMatrix224
import Proofs.MvPolynomial.MvpolyPolyMatrix229
import Proofs.Measure.MeasureMvpolyPoly21
import Proofs.Measure.MeasureDerivationMvpolyEqZero

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.W
theorem aux_lem_1493 (e : ℕ) : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : measureMvpolyComplexDef_4 => h e) (e * logDef_122) := fun p S C => measure_mvpoly_le_lem e p S C p.totalDegree le_rfl
theorem aux_le_lem_10377 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e : ℕ} (_ : e ≤ aux_sym_6930) : ∃ c : ℝ, |c| ≤ aux_sym_4729.A 1 aux_sym_6930 ∧ aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : measureMvpolyComplexDef_4 => h e) c := ⟨_, by
  have : 0 ≤ logDef_122 ∧ logDef_122 ≤ (12 : ℕ) := by
    rw [logDef_122]; exact ⟨by positivity, by push_cast; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)]⟩
  rw [abs_of_nonneg (mul_nonneg e.cast_nonneg this.1)]
  exact (mul_le_mul_of_nonneg_left this.2 e.cast_nonneg).trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.2 (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)), aux_lem_1493 e⟩
end aux_sym_6671.W
namespace aux_sym_6671.W
open Metric Complex
theorem aux_lem_28678 : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : complexDerivDistDef => h) 1280 := by
  intro g r n hr hg aux_sym_8036 h_step_23817
  obtain ⟨h, hh, hgh⟩ := complex_deriv_eq_lem_46 g r hg aux_sym_8036
  have h_step_8017 : ∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv h z) z :=
    fun z hz => (hh z hz).differentiableAt.hasDerivAt
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  rw [← (hh 0 h0).deriv]
  by_cases hz : deriv h 0 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨z₁, t, ht, hsub, hA, aux_sym_7917⟩ := complex_deriv_le_lem_7 h r hr hd hz
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr hz)
  have h_step_51935 : 0 < ‖deriv h z₁‖ := by
    by_contra hc; push_neg at hc
    have : 2 * t * ‖deriv h z₁‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have aux_sym_10234 : z₁ ∈ ball z₁ t := mem_ball_self ht
  have aux_sym_7472 : ∀ u ∈ ball (0:ℂ) t, z₁ + u ∈ ball z₁ t := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
  have h_step_46829 : ∀ u ∈ ball (0:ℂ) t, HasDerivAt (fun u => h (z₁ + u) - h z₁) (deriv h (z₁ + u)) u :=
    fun u hu => ((h_step_8017 _ (hsub (aux_sym_7472 u hu))).comp_const_add z₁ u).sub_const _
  have hdisc := complex_dist_subset_of_deriv_lem (fun u => h (z₁ + u) - h z₁) t ‖deriv h z₁‖ ht h_step_51935
    (fun u hu => (h_step_46829 u hu).differentiableAt.differentiableWithinAt) (by simp)
    (by rw [(h_step_46829 0 (mem_ball_self ht)).deriv, add_zero])
    (fun u hu => by
      have h_step_27897 := (convex_ball z₁ t).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) aux_sym_7917 aux_sym_10234 (aux_sym_7472 u hu)
      rw [add_sub_cancel_left] at h_step_27897
      calc ‖h (z₁ + u) - h z₁‖ ≤ 2 * ‖deriv h z₁‖ * ‖u‖ := h_step_27897
        _ ≤ 2 * ‖deriv h z₁‖ * t :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by linarith))
  have h_step_5657 : ball (h z₁) (‖deriv h z₁‖ * t / 40) ⊆ h '' ball 0 r := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := hdisc (show w - h z₁ ∈ ball (0:ℂ) (‖deriv h z₁‖ * t / 40) by
      rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hw)
    have h_step_1125 : h (z₁ + u) - h z₁ = w - h z₁ := hwu
    exact ⟨z₁ + u, hsub (aux_sym_7472 u hu), by linear_combination h_step_1125⟩
  have hc := le_of_complex_dist_lem_8 g h r _ n (h z₁) hgh h_step_23817 h_step_5657
  have hpi := Real.pi_le_four
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
end aux_sym_6671.W
namespace aux_sym_6671.W.AuxNs3346
open MvPolynomial Matrix
theorem aux_lem_27626 (e : ℕ) : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_3761 => h e) (((e + 1) ^ (e + 1) + 3) * (2 * e + 10)) := by
  rintro A κ _ Y a b k Δ B hB h ⟨I, hI⟩ hi
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := aux_sym_7269 h I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, aux_sym_5663, aux_sym_6133, aux_sym_7310, -⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have aux_sym_5270 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have aux_sym_1531 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have aux_sym_3055 : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have aux_sym_2416 : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at aux_sym_3055 aux_sym_2416 ⊢
  obtain ⟨r1, r2⟩ := aux_sym_373 W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) aux_sym_5270
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (aux_sym_2416 _ d3) _) (aux_sym_2416 _ (by omega)) (aux_sym_2416 _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast aux_sym_2416 (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  exact ⟨d, aux_sym_5663, aux_sym_3091.mono aux_sym_6133 r1, aux_lem_33095 aux_sym_7310 r2⟩
theorem aux_lem_18923 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e : ℕ} (_ : e ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 5 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_3761 => h e) c := ⟨_, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, aux_lem_27626 e⟩
end aux_sym_6671.W.AuxNs3346
namespace aux_sym_6671.W.aux_sym_7376
open MvPolynomial Matrix Pointwise
open aux_sym_9078.F (aux_sym_4014)
theorem aux_lem_27743 (e : ℕ) : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : complexDef_306 => h e) (3 * e + 4) := by
  classical
  intro κ t x Q f hx hf
  obtain ⟨l, s, a0, a1, a2, a3, aux_sym_6438⟩ := aux_decl_413 x (fun i => (aux_iff_lem_145 t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_302 ((aux_iff_lem_145 x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 aux_sym_6438
  have h1 : aux_sym_251 l * V x * Submodule.span aux_sym_4014 (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span aux_sym_4014 (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, aux_sym_251, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine aux_sym_2810.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (aux_sym_2810.2 (by simpa using a1)) le_rfl
    · exact aux_sym_6438 i (Finset.mem_univ _)
  have h2 : ∀ z, aux_sym_251 z * Submodule.span aux_sym_4014 (s' : Set ℂ) ≤ V x ^ Q * Submodule.span aux_sym_4014 (s' : Set ℂ) →
      aux_sym_251 (l ^ Q * z) * Submodule.span aux_sym_4014 ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span aux_sym_4014 ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, aux_lem_33047, aux_lem_6570, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (aux_sym_251 l ^ Q), ← mul_pow]
    exact mul_le_mul' (aux_decl_214 h1 Q) le_rfl
  have aux_sym_9003 : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (aux_lem_523 t) (Q * (e * Q))
  obtain ⟨G, aux_sym_6713, g1, g2, aux_sym_8244⟩ := fin aux_sym_9003 (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) aux_sym_3389)
    (by simpa using Finset.mul_mem_mul a3 aux_sym_5404) (h2 _ (mul_le_mul' (aux_sym_2810.2 aux_sym_8407) le_rfl)) (by rw [mul_assoc]; exact h2 _ aux_sym_9087)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have aux_sym_6544 : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (aux_iff_lem_145 t _ f).2 ⟨G, aux_sym_6713, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, aux_sym_8244⟩
  have aux_sym_10718 := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at aux_sym_10718
  refine aux_sym_9569 (aux_lem_523 t) ?_ aux_sym_10718
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring
theorem aux_le_lem_9978 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e : ℕ} (_ : e ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 3 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : complexDef_306 => h e) c := ⟨_, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, aux_lem_27743 e⟩
end aux_sym_6671.W.aux_sym_7376
namespace aux_sym_6671.W.AuxNs6833
open MvPolynomial MeasureTheory AuxNs6496
open aux_sym_9078.F (aux_sym_4014)
theorem aux_lem_11072 (aut : aux_sym_9078.F.auxDef_11238) (tb : measureMvpolyComplexDef) (e : ℕ) {c : ℝ} (hc : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : measureMvpolyComplexDef_4 => h e) c) : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : aux_sym_10278.complexExpDef_21 => h e) |c| := by
  intro t k B a ht hi hO hM
  have ht' : AlgebraicIndependent aux_sym_4014 t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := mvpoly_poly_eq_zero_lem_13 aut t ht' k a hi
  have := aux_sym_5078
  have := aux_sym_3979 (Fin e) aux_sym_4014
  obtain ⟨m1, -, aux_sym_1112, -, aux_sym_9946, aux_sym_3185⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map aux_sym_4014.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp aux_sym_4014.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map aux_sym_4014.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using aux_sym_9946),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (aux_sym_1112 m).map aux_sym_4014.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine aux_sym_5818 t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom aux_sym_4014.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, aux_sym_838⟩ := aux_sym_3185 z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (comap_of_ring_hom_complex_lem hG ψ p1 p2)⟩, (pow_one _).symm.trans aux_sym_838⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← eval_eq_of_mvpoly_ring_hom_lem_35] at hy
    have h2 := (hG (map aux_sym_4014.subtype (aux_sym_3706 ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : aux_sym_4014).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, coeff_eq_of_mvpoly_lem_56 (aux_sym_1112 m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp aux_sym_4014.subtype with hσ
  have aux_sym_7098 : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine aux_decl_25 (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, -, aux_sym_9878⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ aux_sym_9071 hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have aux_sym_6223 : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast aux_sym_6544
  rw [← norm_pow, mul_assoc]
  refine (AuxNs6544.aux_sym_196 _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (aux_sym_3706 ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) aux_sym_7098
    fun y aux_sym_2778 y2 => by
      obtain ⟨φ, hφ⟩ := aux_decl_782 aut (eval₂Hom aux_sym_4014.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨aux_sym_2778, h⟩))
      rw [eval_map, ← coe_eval₂Hom, eval_eq_of_mvpoly_ring_hom_lem_35, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, aux_sym_838⟩ := aux_sym_9878 z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← eval_eq_of_mvpoly_ring_hom_lem_35, ← eval_eq_of_mvpoly_ring_hom_lem_35]
        exact hφ _))
      have aux_sym_2364 : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← aux_sym_838, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (aux_sym_2364 ▸ aux_sym_2778) (aux_sym_2364 ▸ fun h => y2 (Or.inl h))) N
  have h3 := aux_sym_7991 ((aux_sym_1186 m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, eval_eq_of_mvpoly_ring_hom_lem_35, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (aux_sym_3706 ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (mvpoly_le_lem_42 (aux_sym_1186 m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left aux_sym_6544 _)
  have aux_sym_10106 := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 aux_sym_10106 ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at aux_sym_10106
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring
theorem aux_le_lem_9508 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aut : aux_sym_9078.F.auxDef_11238) (tb : measureMvpolyComplexDef) {e : ℕ} (l : e ≤ aux_sym_6930) : ∃ c : ℝ, |c| ≤ aux_sym_4729.A 1 aux_sym_6930 ∧ aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : aux_sym_10278.complexExpDef_21 => h e) c :=
  let ⟨c, a, b⟩ := aux_le_lem_10377 aux_sym_8675 l; ⟨_, (abs_abs c).trans_le a, aux_lem_11072 aut tb e b⟩
end aux_sym_6671.W.AuxNs6833
namespace aux_sym_6671.W.AuxNs517
open MvPolynomial MeasureTheory
open aux_sym_9078.F (aux_sym_4014)
theorem aux_lem_12460 (tb : measureMvpolyComplexDef) {c : ℝ} (hc : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : complexDerivDistDef => h) c) (e : ℕ) : aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_6554 => h e) (⌈|c|⌉₊ + 2 + (2 * e + 8)) := by
  classical
  intro t δ Q L f j hd hf σ
  by_cases aux_sym_1305 : f = 0
  · exact ⟨∅, by simp, fun φ _ _ _ => by rw [aux_sym_1305, div_zero, map_zero, norm_zero]; positivity⟩
  obtain ⟨F, D, f1, e0, e1, f2, aux_sym_2616⟩ := aux_sym_299 (aux_sym_294 hd) hf aux_sym_1305
  have tr := fun φ h => aux_sym_79 φ σ h f t
  generalize σ.toRingHom.comp aux_sym_4014.subtype = σ' at tr
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have aux_sym_7933 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  generalize aux_sym_5944 : (Q + L + 2 : ℝ) = Z
  have aux_sym_619 : 2 ≤ Z := by linarith
  have aux_sym_3395 : Q ≤ Z := by linarith
  have e2 : (map σ' D).totalDegree ≤ 12 * Q * Q := (Finset.sup_mono (support_map_subset _ _)).trans e1
  have aux_sym_7858 : (map σ' F).totalDegree ≤ 2 * Q := (Finset.sup_mono (support_map_subset _ _)).trans f1
  refine ⟨_, le_trans (mul_le_mul' le_rfl (tb e (map σ' D) j (Z ^ (2 * e + 8))⁻¹
    ((map_ne_zero_iff _ (map_injective _ σ'.injective)).2 e0))) ?_, fun φ p1 p2 aux_sym_838 => ?_⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul aux_sym_7933, ENNReal.ofReal_le_one]
    exact aux_le_lem_2576 _ _ _ _ e aux_sym_619 q0 (Nat.cast_nonneg _) aux_sym_3395 (by linarith) (by exact_mod_cast e2)
  have h1 := congrArg φ (aux_decl_247 (δ j) (fun o : Option (Fin e) => o.elim f t) (some j) none (δ j f) (fun o => by
    cases o with
    | none => simp
    | some i =>
      rw [Option.elim_some, hd j i]
      by_cases e : i = j
      · simp [e]
      · rw [if_neg (Ne.symm e), pderiv_X_of_ne (by simpa using e)]; simp) F)
  rw [f2, map_zero, map_zero, map_add, map_mul, tr φ p1, tr φ p1, ← pderiv_map, ← pderiv_map] at h1
  have h0 := (tr φ p1 F).symm
  rw [f2, map_zero] at h0
  generalize φ ∘ t = x at p2 aux_sym_838 h0 h1
  have hG := fun (s v : ℂ) => opt σ' (x + Pi.single j s) v F
  generalize optionEquivLeft aux_sym_4014 (Fin e) F = q at hG aux_sym_2616
  have hc' : ∀ m, Differentiable ℂ fun s : ℂ => (q.map (eval₂Hom σ' (x + Pi.single j s))).coeff m := fun m => by
    simp only [Polynomial.coeff_map]
    exact complex_deriv_of_mvpoly_lem_13 σ' x j (q.coeff m)
  have h3 : ∀ s ∈ Metric.ball (0 : ℂ) (Z ^ (2 * e + 8))⁻¹, eval₂Hom σ' (x + Pi.single j s) D ≠ 0 := fun s hs h =>
    aux_sym_838 ⟨p2, s, (mem_ball_zero_iff.1 hs).le, (eval_map σ' _ D).trans h⟩
  have h4 : ∀ χ : MvPolynomial (Fin e) aux_sym_4014 →+* ℂ, χ D ≠ 0 → ((q.map χ).natDegree ≤ q.natDegree ∧ (q.map χ).coeff q.natDegree ≠ 0) ∧
      ∀ v, (q.map χ).eval v = 0 → v ≠ 0 ∧ (q.map χ).derivative.eval v ≠ 0 := fun χ h =>
    ⟨⟨Polynomial.natDegree_map_le, by rw [Polynomial.coeff_map]; exact (aux_sym_2616 χ h).1⟩, (aux_sym_2616 χ h).2⟩
  have h2 := aux_sym_5950 hc (map σ' F) j x (Z ^ (2 * e + 8))⁻¹ (inv_pos.2 (pow_pos (two_pos.trans_le aux_sym_619) _)) (φ f) (φ (δ j f))
    _ q.natDegree hG hc' (fun s hs => h4 _ (h3 s hs)) h0 h1.symm
  rw [map_div₀]
  exact aux_lem_805 _ _ _ _ _ _ aux_sym_619 (Nat.cast_nonneg _) aux_sym_3395 (by exact_mod_cast aux_sym_7858) h2
theorem aux_le_lem_1531 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (tb : measureMvpolyComplexDef) {e : ℕ} (_ : e ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 3 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_6554 => h e) c :=
  ⟨_, by rw [show ⌈|(1280 : ℝ)|⌉₊ = 1280 by norm_num]; exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, aux_lem_12460 tb aux_lem_28678 e⟩
end aux_sym_6671.W.AuxNs517
