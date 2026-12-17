import Proofs.Convex.ConvexIntermediateFieldMvpoly
import Proofs.Matrix.MatrixFinrankSubmodule35
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.MvPolynomial.MvpolyPolyMatrixEq67

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs2662
open Matrix Filter Topology Metric AuxNs383.aux_sym_4958
open aux_sym_10665 (aux_sym_364 auxDef_10560)
open aux_sym_10665.P (aux_sym_9938 aux_sym_324 aux_sym_10662 aux_sym_1428 aux_sym_8275 aux_sym_95)

theorem _root_.aux_sym_4729.AuxNs6211.AuxNs4515.mem_of_subgroup_complex_lem_3 (cn : auxDef_10560) {D : AuxStruct54} (c : aux_sym_298.AuxStruct68 D) {M a k : ℕ} {Γ : Subgroup (aux_sym_5527 D.n)} (le : Γ ≤ D.aux_sym_5807 M)
    {h : aux_sym_3583 D.n ℝ → ℂ} {C : ℝ} (hh : D.aux_sym_8435 h) (b : ∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) (aux_sym_5653 : 2 * (a + 2 * (D.n * D.n + 2)) ≤ k) :
    AuxStruct23.aux_sym_5695 D Γ k h ∈ D.aux_sym_4913 ∧ AuxStruct23.aux_sym_4778 D Γ k (AuxStruct23.aux_sym_5695 D Γ k h) := by
  have aux_sym_10448 : Summable fun A : aux_sym_5046 D.n ℤ => (1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)|)⁻¹ ^ (D.n * D.n + 2) := by
    haveI : aux_sym_4729.aux_sym_10314.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
    have o : ∀ A : aux_sym_5046 D.n ℤ, 1 ≤ 1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)| := fun A => le_add_of_nonneg_right (by positivity)
    have h := card_lem_155 (fun (A : aux_sym_5046 D.n ℤ) (p : Fin D.n × Fin D.n) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
      congrFun e (i, j)) _ 1 1 o fun A p => by
        linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
    rwa [one_mul, Fintype.card_prod, Fintype.card_fin] at h
  generalize D.n * D.n + 2 = m at aux_sym_10448 aux_sym_5653
  have la : ∀ γ : Γ, auxDef_4889 D.L D.y₀ γ.1 := fun γ => aux_sym_298.aux_sym_9507.aux_lem_7335 (le γ.2)
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := aux_sym_10665.P.norm_le_lem_318 (D := D) L.aux_lem_25823
  obtain ⟨u, hu, h1⟩ : ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖aux_sym_47 γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, (aux_sym_10448.comp_injective (i := fun γ : Γ => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (aux_sym_95 _) (aux_sym_95 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (la γ) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(aux_sym_10665.aux_decl_156 D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : aux_sym_25 D.X (fun γ : Γ => aux_sym_47 γ.1) (fun γ => D.aux_sym_9256 (aux_sym_364 D γ.1)) (fun y => √(aux_sym_10665.aux_decl_156 D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => aux_sym_9938 (la γ) u, fun y _ => aux_sym_324 y, fun γ δ y u => ⟨aux_sym_10662 _ _ y,
      (congrArg (D.aux_sym_9256 · y) (aux_sym_1428 γ.1 δ.1)).trans ((aux_sym_8275 cn (la δ) u).2.1 _)⟩, fun γ y u => by
        rw [← (aux_sym_8275 cn (la γ) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, aux_sym_95 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, aux_sym_5432, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(aux_sym_10665.aux_decl_156 D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) aux_sym_5653)
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(aux_sym_10665.aux_decl_156 D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : Γ, D.aux_sym_8435 (aux_sym_10665.aux_sym_120 D γ.1 k h) := fun γ => aux_sym_10665.P.aux_lem_2751 (aux_sym_10665.P.aux_mem_lem_2071 c (la γ) ⟨hh, C, a, b⟩).1
    (aux_sym_10665.P.mem_of_complex_lem_2 cn _).1 (fun y hy => (aux_sym_8275 cn (la γ) hy).1) k
  have aux_sym_2926 : ∀ γ : Γ, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖aux_sym_10665.aux_sym_120 D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ aux_sym_10665.P.aux_sym_4150)), fun y hy => by
      obtain ⟨aux_sym_6713, g1, -, g2, -⟩ := g y hy
      have aux_sym_5336 := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (aux_sym_95 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (aux_sym_95 y)) m)))) aux_sym_5432))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one aux_sym_6713.le g1 two_ne_zero)) aux_sym_6713.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left aux_sym_5336 (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  exact ⟨(aux_sym_10665.P.sum_mem_of_complex_norm_lem_2 c ho (hu.mul_left _) aux_sym_2926).1, fun γ i y hy => K.aux_decl_3 k ⟨γ, i⟩ hy⟩
end aux_sym_6671.aux_sym_10278.AuxNs2662

namespace aux_sym_6671.aux_sym_10278.J
open aux_sym_10665 (aux_sym_364 auxDef_10560 aux_sym_4547)
open aux_sym_10665.P (aux_sym_10006 aux_sym_9938 aux_sym_324 aux_sym_10662 aux_sym_95 aux_eq_lem_13875)

theorem _root_.aux_sym_4729.AuxNs6211.AuxNs4515.aux_lem_26805 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (fr : Lie.auxDef_12162) (lv : F.aux_sym_3085) (cn : auxDef_10560)
    (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1403 : aux_sym_298.auxDef_229) (aux_sym_6249 : aux_sym_4547) (aux_sym_3836 : aux_sym_10665.AuxNs317.auxDef_7998) (aux_sym_4960 : auxDef_11178) (wz : aux_sym_2902.auxDef_628) (he : convexComplexSumDef) (aux_sym_10261 : auxDef_369) (dg : convexComplexAnalyticDef) :
    aux_sym_4729.AuxNs6211.auxDef_6410 := by
  intro D M k r s 𝒯 p d _ wt Γ le b w hb hn hr hk hw y hy
  have fs := aux_sym_7103.P.of_complex_lem_817 wt
  have h : ∀ j f, D.AuxStruct153 M (k * j) f → W.Int D.X Set.univ j f s := fun j f q => by
    obtain ⟨P, p1, p2⟩ := (wt.2 j f).1 q
    refine ⟨Polynomial.X - Polynomial.C P, Polynomial.monic_X_sub_C P, fun m => ⟨?_, fun _ => trivial⟩, fun x hx => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, p2 x hx, sub_self]⟩
    rw [Polynomial.natDegree_X_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simpa using p1.neg
    · simpa using MvPolynomial.isHomogeneous_one (Fin r) ℂ
    · simpa using MvPolynomial.isHomogeneous_zero (Fin r) ℂ 0
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (aux_sym_3038 aux_sym_10261 p d h hy)
  obtain ⟨μ, hμ⟩ := aux_lem_30349 c hc ce aux_sym_1403 aux_sym_10261 wz he p d wt.1 (fun i => (fs i).1.1) h hy n0
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := convex_mem_lem_3 c hy
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := dg _ _ ((4 * D.n + 1) * k) _ μ _ aux_sym_9003 aux_sym_6212 aux_sym_2337 aux_sym_4882 (Nat.mul_pos (Nat.succ_pos _) wt.1) (fun i => by
    have f : D.AuxStruct153 M k fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(aux_sym_10006 D).sub_mem ((aux_sym_10006 D).smul_mem (fs i).1 _)
      ((aux_sym_10006 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := aux_sym_6938 ch aux_sym_1524 cn aux_sym_6249 aux_sym_3836 aux_sym_4960 p d f
    exact of_norm_lem_43 c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (aux_sym_95 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := aux_lem_20123 c hy (aux_sym_298.aux_sym_3719.aux_sym_6549 c hc ce fr) g1
  obtain ⟨f1, f2⟩ := aux_sym_4729.AuxNs6211.AuxNs4515.mem_of_subgroup_complex_lem_3 cn c le (of_complex_deriv_lem_2 c g1.1) hC (k := w)
    (le_trans (by gcongr) ((aux_sym_4729.K.aux_le_lem_3231 hb (2 * (b * ((4 * b + 1) * b) + 2 * (b * b + 2)))).trans hw))
  have aux_sym_7014 : ∀ γ ∈ D.aux_sym_5807 M, γ ≠ 1 → aux_sym_8265 y c G (aux_sym_47 γ y) = 0 := fun γ i q => by
    have m' := aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 i) hy
    refine aux_sym_8244 _ (aux_eq_lem_10926 c (f := 0) m').1 (fun z => q (congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 lv d hy ⟨γ, i⟩ ?_))) fun j => ?_
    · show aux_sym_47 γ y = y
      rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(aux_eq_lem_10926 c m').2, show s (aux_sym_47 γ y) j = _ from (fs j).2 γ i y hy, show s (aux_sym_47 γ y) i₀ = _ from (fs i₀).2 γ i y hy]
      ring
  refine ⟨_, f1, f2, ?_, fun β i q => (tsum_congr fun γ => ?_).trans tsum_zero⟩
  · have e : AuxStruct23.aux_sym_5695 D Γ w (aux_sym_8265 y c G) y = aux_sym_10665.aux_sym_120 D 1 w (aux_sym_8265 y c G) y := tsum_eq_single (1 : Γ) fun γ q => by
      exact div_eq_zero_iff.2 (.inl (aux_sym_7014 γ (le γ.2) fun e => q (Subtype.ext e)))
    rw [e, aux_sym_10665.aux_sym_120, aux_sym_324, show aux_sym_364 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, aux_eq_lem_13875 cn hy, one_pow, div_one, aux_sym_8265, sub_self]
    exact g2
  · rw [← aux_sym_10662, aux_sym_7014 _ (mul_mem (le γ.2) i) fun e => q (by rw [eq_inv_of_mul_eq_one_right e]; exact inv_mem γ.2), zero_div]
end aux_sym_6671.aux_sym_10278.J
