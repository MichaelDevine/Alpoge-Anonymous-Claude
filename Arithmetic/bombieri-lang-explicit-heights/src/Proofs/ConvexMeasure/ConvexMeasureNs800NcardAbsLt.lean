import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2760MatrixSumMatrix

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.CoreArithmeticNs2760

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.ConvexMeasureNs800

open Arithmetic2.Hyperbolic

variable {N R : ℕ}

private def ncard_abs_lt_of_card_lem (y : Space2 N) : Fin N × Fin N → ℂ := fun p => y p.1 * star (y p.2)

private lemma cont_norm_exists_lem : Continuous (ncard_abs_lt_of_card_lem (N := N)) := by
  unfold ncard_abs_lt_of_card_lem
  fun_prop

private lemma norm_eq_lem_60 {y y' : Space2 N} (hy : matrixNormSumDef y = 1) (hy' : matrixNormSumDef y' = 1)
    (h : ncard_abs_lt_of_card_lem y = ncard_abs_lt_of_card_lem y') : ∃ a : ℂ, ‖a‖ = 1 ∧ y' = a • y := by
  set a : ℂ := ∑ l, y' l * star (y l) with ha
  have hsq : ∀ v : Space2 N, (∑ l, v l * star (v l)) = ((matrixNormSumDef v : ℝ) : ℂ) := by
    intro v
    simp only [matrixNormSumDef, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Complex.mul_conj' _
  have h_step_hyp_61172 : y' = a • y := by
    funext p
    have hp : ∀ l, y' l * star (y l) * y p = y' l * (y' p * star (y' l)) := by
      intro l
      have := congrFun h (p, l)
      simp only [ncard_abs_lt_of_card_lem] at this
      rw [← this]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, ha, Finset.sum_mul, hp]
    have := hsq y'
    rw [hy', Complex.ofReal_one] at this
    calc y' p = y' p * ∑ l, y' l * star (y' l) := by rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨a, ?_, h_step_hyp_61172⟩
  have hn : matrixNormSumDef y' = ‖a‖ ^ 2 * matrixNormSumDef y := by
    rw [h_step_hyp_61172]
    simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [hy, hy', mul_one] at hn
  have h0 : 0 ≤ ‖a‖ := norm_nonneg a
  nlinarith [sq_nonneg (‖a‖ - 1), sq_nonneg (‖a‖ + 1)]

private lemma mvpoly_poly_eq_lem_1318 (y : Space2 N) (Q : MvPolynomial (Fin N × Fin N) ℂ) :
    MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q)) =
      star (MvPolynomial.eval (ncard_abs_lt_of_card_lem y) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
    simp [ncard_abs_lt_of_card_lem, mul_comm]

private lemma mvpoly_poly_lt_of_cont_compact_lem {K : Set (Fin N × Fin N → ℂ)} (hK : IsCompact K)
    (hKs : ∀ M ∈ K, ∀ p, star (M p) = M p.swap) (g : (Fin N × Fin N → ℂ) → ℂ) (hg : ContinuousOn g K)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ K, ‖MvPolynomial.eval M P - g M‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coords : Fin N × Fin N → C(K, ℂ) := fun p => ⟨fun M => M.1 p, (continuous_apply p).comp continuous_subtype_val⟩
  have heval : ∀ (Q : MvPolynomial (Fin N × Fin N) ℂ) (M : K),
      MvPolynomial.aeval coords Q M = MvPolynomial.eval M.1 Q := by
    intro Q M
    induction Q using MvPolynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, coords]
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { (MvPolynomial.aeval coords).range with
      star_mem' := by
        rintro f ⟨Q, rfl⟩
        refine ⟨MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q), ?_⟩
        ext M
        change MvPolynomial.aeval coords _ M = star (MvPolynomial.aeval coords Q M)
        rw [heval, heval]
        obtain ⟨M, hM⟩ := M
        have h_step_hyp_568 : ∀ Q' : MvPolynomial (Fin N × Fin N) ℂ,
            MvPolynomial.eval M (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q')) =
              star (MvPolynomial.eval M Q') := by
          intro Q'
          induction Q' using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp_all
          | mul_X p i hp =>
            simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
            rw [hKs M hM i, mul_comm]
        exact h_step_hyp_568 Q }
  have hsep : A.SeparatesPoints := by
    intro M M' coeff_ne_zero_of_val_lem
    have : M.1 ≠ M'.1 := fun h => coeff_ne_zero_of_val_lem (Subtype.ext h)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp this
    refine ⟨coords p, ⟨coords p, ⟨MvPolynomial.X p, by simp⟩, rfl⟩, hp⟩
  have h_cont_eq_hyp := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let convexMeasureDef_680 : C(K, ℂ) := ⟨K.domRestrict g, hg.domRestrict⟩
  have hmem : convexMeasureDef_680 ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, h_cont_eq_hyp]
    trivial
  obtain ⟨b, h_mvpoly_poly_mem_hyp_4, hb⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨Q, rfl⟩ := h_mvpoly_poly_mem_hyp_4
  refine ⟨Q, fun M hM => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := convexMeasureDef_680) (g := MvPolynomial.aeval coords Q) ⟨M, hM⟩
  rw [heval, dist_comm, dist_eq_norm] at h1
  exact lt_of_le_of_lt h1 hb

private lemma cont_matrix_prop_of_compact_convex_lem {S : Set (Space2 N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, matrixNormSumDef y = 1) (G : Space2 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c)
    (coeff_ne_zero_of_val_lem : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (h_mem_hyp_634 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ F : (Fin N × Fin N → ℂ) → Matrix (Fin R) (Fin R) ℂ, Continuous F ∧
      ∀ y ∈ S, (F (ncard_abs_lt_of_card_lem y)).IsHermitian ∧ G y (F (ncard_abs_lt_of_card_lem y)) := by
  classical
  choose! c0 h_step_hyp_33318 h_step_hyp_20178 using coeff_ne_zero_of_val_lem
  let V : Space2 N → Set (Space2 N) := fun y => {z | ∀ᶠ z' in 𝓝 z, z' ∈ S → G z' (c0 y)}
  have hVo : ∀ y, IsOpen (V y) := fun y => isOpen_setOfPred_eventually_nhds
  let O : S → Set (Fin N × Fin N → ℂ) := fun y => (ncard_abs_lt_of_card_lem '' (S \ V y))ᶜ
  have hOo : ∀ y, IsOpen (O y) := fun y =>
    ((hS.diff (hVo y)).image cont_norm_exists_lem).isClosed.isOpen_compl
  have h_step_hyp_58940 : ∀ (y : S), ∀ z ∈ S, ncard_abs_lt_of_card_lem z ∈ O y → G z (c0 y) := by
    intro y z hz h_mem_hyp_2126
    have hzV : z ∈ V y := by
      by_contra hn
      exact h_mem_hyp_2126 ⟨z, ⟨hz, hn⟩, rfl⟩
    exact hzV.self_of_nhds hz
  have hcover : ncard_abs_lt_of_card_lem '' S ⊆ ⋃ y : S, O y := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    rintro ⟨w, ⟨hw, hwV⟩, hwz⟩
    obtain ⟨a, ha, rfl⟩ := norm_eq_lem_60 (hS1 z hz) (hS1 w hw) hwz.symm
    exact hwV (hloc _ hw _ (h_mem_hyp_634 z hz _ (h_step_hyp_20178 z hz) a ha hw))
  obtain ⟨t, ht⟩ := (hS.image cont_norm_exists_lem).elim_finite_subcover O hOo hcover
  let ι : Fin t.card → S := fun k => (t.equivFin.symm k : S)
  have h_subset_hyp_58 : ncard_abs_lt_of_card_lem '' S ⊆ ⋃ k, O (ι k) := by
    intro M hM
    obtain ⟨y, polynomial_rings_le_lem_1006, h_mem_hyp_2612⟩ := mem_iUnion₂.mp (ht hM)
    exact mem_iUnion.mpr ⟨t.equivFin ⟨y, polynomial_rings_le_lem_1006⟩, by simpa [ι] using h_mem_hyp_2612⟩
  obtain ⟨f, h_ne_zero_hyp_822, h_step_hyp_41832, hf01, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => hOo (ι k)) (hS.image cont_norm_exists_lem) h_subset_hyp_58
  refine ⟨fun M => ∑ k, f k M • c0 (ι k), ?_, fun y hy => ?_⟩
  · exact continuous_finsetSum _ fun k _ => (f k).continuous.smul continuous_const
  · have hsum : ∑ k, f k (ncard_abs_lt_of_card_lem y) = 1 := by
      have := h_step_hyp_41832 ⟨y, hy, rfl⟩
      simpa using this
    set T := Finset.univ.filter fun k => f k (ncard_abs_lt_of_card_lem y) ≠ 0
    have h1 : ∑ k ∈ T, f k (ncard_abs_lt_of_card_lem y) • c0 (ι k) = ∑ k, f k (ncard_abs_lt_of_card_lem y) • c0 (ι k) :=
      Finset.sum_filter_of_ne fun k _ hk h0 => hk (by rw [h0, zero_smul])
    have h2 : ∑ k ∈ T, f k (ncard_abs_lt_of_card_lem y) = 1 := by
      rw [Finset.sum_filter_ne_zero, hsum]
    have hmem := (hconv y hy).sum_mem (t := T) (fun k _ => (hf01 k _).1) h2 (fun k hk => by
      have hk' : f k (ncard_abs_lt_of_card_lem y) ≠ 0 := (Finset.mem_filter.mp hk).2
      have : ncard_abs_lt_of_card_lem y ∈ O (ι k) := h_ne_zero_hyp_822 k (subset_tsupport _ hk')
      exact ⟨h_step_hyp_33318 _ (ι k).2, h_step_hyp_58940 (ι k) y hy this⟩)
    rw [h1] at hmem
    exact hmem

private lemma matrix_norm_lt_of_cont_compact_lem {S : Set (Space2 N)} (hS : IsCompact S) (G : Space2 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (F : Space2 N → Matrix (Fin R) (Fin R) ℂ) (hF : Continuous F) (hFG : ∀ y ∈ S, G y (F y)) :
    ∃ ε > 0, ∀ y ∈ S, ∀ c : Matrix (Fin R) (Fin R) ℂ, (∀ i j, ‖c i j - F y i j‖ < ε) → G y c := by
  let W : Set (Space2 N × (Fin R → Fin R → ℂ)) :=
    {q | ∀ᶠ q' in 𝓝 q, q'.1 ∈ S → G q'.1 (Matrix.of q'.2)}
  have h_eq_hyp_8942 : IsOpen W := isOpen_setOfPred_eventually_nhds
  let T : Set (Space2 N × (Fin R → Fin R → ℂ)) := (fun y => (y, Matrix.of.symm (F y))) '' S
  have hT : IsCompact T := hS.image (continuous_id.prodMk hF)
  have h_eq_hyp_5894 : T ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hopen y hy (F y) (hFG y hy)
  obtain ⟨ε, hε, h_sqrt_le_hyp_52⟩ := hT.exists_thickening_subset_open h_eq_hyp_8942 h_eq_hyp_5894
  refine ⟨ε, hε, fun y hy c hc => ?_⟩
  have hmem : ((y, Matrix.of.symm c) : Space2 N × (Fin R → Fin R → ℂ)) ∈ thickening ε T := by
    refine mem_thickening_iff.mpr ⟨(y, Matrix.of.symm (F y)), ⟨y, hy, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_
    rw [dist_eq_norm]
    exact hc i j
  exact (h_sqrt_le_hyp_52 hmem).self_of_nhds hy

theorem mvpoly_poly_mem_of_compact_convex_lem {N R : ℕ} {S : Set (Space2 N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, matrixNormSumDef y = 1) (G : Space2 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (coeff_ne_zero_of_val_lem : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (h_mem_hyp_634 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ, ∀ y ∈ S,
      (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).IsHermitian ∧
      G y (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)) := by
  classical
  have hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c := fun y hy c h =>
    ((continuous_id.prodMk continuous_const).tendsto y).eventually (hopen y hy c h)
  obtain ⟨F, hFc, hF⟩ := cont_matrix_prop_of_compact_convex_lem hS hS1 G hconv hloc coeff_ne_zero_of_val_lem h_mem_hyp_634
  obtain ⟨ε, hε, h_step_hyp_50740⟩ := matrix_norm_lt_of_cont_compact_lem hS G hopen (fun y => F (ncard_abs_lt_of_card_lem y)) (hFc.comp cont_norm_exists_lem)
    fun y hy => (hF y hy).2
  have hKs : ∀ M ∈ ncard_abs_lt_of_card_lem '' S, ∀ p, star (M p) = M p.swap := by
    rintro _ ⟨y, -, rfl⟩ p
    simp [ncard_abs_lt_of_card_lem, mul_comm]
  have h_step_hyp_1224 : ∀ i j, ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ ncard_abs_lt_of_card_lem '' S,
      ‖MvPolynomial.eval M P - F M i j‖ < ε := fun i j =>
    mvpoly_poly_lt_of_cont_compact_lem (hS.image cont_norm_exists_lem) hKs (fun M => F M i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hFc)).continuousOn hε
  choose P hP using h_step_hyp_1224
  refine ⟨fun i j => (1 / 2 : ℂ) • (P i j + MvPolynomial.rename Prod.swap
    (MvPolynomial.map (starRingEnd ℂ) (P j i))), fun y hy => ?_⟩
  have hE : ∀ i j, MvPolynomial.eval (fun p => y p.1 * star (y p.2)) ((1 / 2 : ℂ) • (P i j +
      MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) (P j i)))) =
      (1 / 2 : ℂ) * (MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P i j) + star (MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P j i))) := by
    intro i j
    change MvPolynomial.eval (ncard_abs_lt_of_card_lem y) _ = _
    simp only [MvPolynomial.smul_eval, map_add, mvpoly_poly_eq_lem_1318]
  have h_eq_hyp_198 := (hF y hy).1
  refine ⟨?_, h_step_hyp_50740 y hy _ fun i j => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hE, star_mul', star_add, star_star]
    simp only [one_div, star_inv₀, RCLike.star_def, map_ofNat]
    ring
  · simp only [Matrix.of_apply, hE]
    have h1 := hP i j (ncard_abs_lt_of_card_lem y) ⟨y, hy, rfl⟩
    have h2 := hP j i (ncard_abs_lt_of_card_lem y) ⟨y, hy, rfl⟩
    have h_step_hyp_27332 : F (ncard_abs_lt_of_card_lem y) i j = (1 / 2 : ℂ) * (F (ncard_abs_lt_of_card_lem y) i j + star (F (ncard_abs_lt_of_card_lem y) j i)) := by
      rw [h_eq_hyp_198.apply i j]
      ring
    rw [h_step_hyp_27332]
    have : (1 / 2 : ℂ) * (MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P i j) + star (MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P j i))) -
        (1 / 2 : ℂ) * (F (ncard_abs_lt_of_card_lem y) i j + star (F (ncard_abs_lt_of_card_lem y) j i)) =
        (1 / 2 : ℂ) * ((MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P i j) - F (ncard_abs_lt_of_card_lem y) i j) +
          star (MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P j i) - F (ncard_abs_lt_of_card_lem y) j i)) := by
      rw [star_sub]
      ring
    rw [this, norm_mul]
    calc ‖(1 / 2 : ℂ)‖ * ‖(MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P i j) - F (ncard_abs_lt_of_card_lem y) i j) +
          star (MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P j i) - F (ncard_abs_lt_of_card_lem y) j i)‖
        ≤ (1 / 2) * (‖MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P i j) - F (ncard_abs_lt_of_card_lem y) i j‖ +
          ‖MvPolynomial.eval (ncard_abs_lt_of_card_lem y) (P j i) - F (ncard_abs_lt_of_card_lem y) j i‖) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_star])
      _ < (1 / 2) * (ε + ε) := by gcongr
      _ = ε := by ring

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.MatrixLinearNs882.ConvexMeasureNs800
