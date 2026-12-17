import Proofs.General.AuxLemmas407
import Proofs.Matrix.MatrixDetComplex4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.MatrixDetNs36

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.ConvexMeasureNs

open aux_sym_5167.AuxNs5459

variable {N R : ℕ}

private def aux_sym_6262 (y : AuxStruct22 N) : Fin N × Fin N → ℂ := fun p => y p.1 * star (y p.2)

private lemma continuous_lem_38 : Continuous (aux_sym_6262 (N := N)) := by
  unfold aux_sym_6262
  fun_prop

private lemma complex_norm_eq_lem_11 {y y' : AuxStruct22 N} (hy : aux_sym_1914 y = 1) (hy' : aux_sym_1914 y' = 1)
    (h : aux_sym_6262 y = aux_sym_6262 y') : ∃ a : ℂ, ‖a‖ = 1 ∧ y' = a • y := by
  set a : ℂ := ∑ l, y' l * star (y l) with ha
  have hsq : ∀ v : AuxStruct22 N, (∑ l, v l * star (v l)) = ((aux_sym_1914 v : ℝ) : ℂ) := by
    intro v
    simp only [aux_sym_1914, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Complex.mul_conj' _
  have h_step_54127 : y' = a • y := by
    funext p
    have hp : ∀ l, y' l * star (y l) * y p = y' l * (y' p * star (y' l)) := by
      intro l
      have := congrFun h (p, l)
      simp only [aux_sym_6262] at this
      rw [← this]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, ha, Finset.sum_mul, hp]
    have := hsq y'
    rw [hy', Complex.ofReal_one] at this
    calc y' p = y' p * ∑ l, y' l * star (y' l) := by rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨a, ?_, h_step_54127⟩
  have hn : aux_sym_1914 y' = ‖a‖ ^ 2 * aux_sym_1914 y := by
    rw [h_step_54127]
    simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [hy, hy', mul_one] at hn
  have h0 : 0 ≤ ‖a‖ := norm_nonneg a
  nlinarith [sq_nonneg (‖a‖ - 1), sq_nonneg (‖a‖ + 1)]

private lemma mvpoly_complex_lem_15 (y : AuxStruct22 N) (Q : MvPolynomial (Fin N × Fin N) ℂ) :
    MvPolynomial.eval (aux_sym_6262 y) (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q)) =
      star (MvPolynomial.eval (aux_sym_6262 y) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
    simp [aux_sym_6262, mul_comm]

private lemma mvpoly_complex_lt_of_continuous_lem {K : Set (Fin N × Fin N → ℂ)} (hK : IsCompact K)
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
        have h_step_455 : ∀ Q' : MvPolynomial (Fin N × Fin N) ℂ,
            MvPolynomial.eval M (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q')) =
              star (MvPolynomial.eval M Q') := by
          intro Q'
          induction Q' using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp_all
          | mul_X p i hp =>
            simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
            rw [hKs M hM i, mul_comm]
        exact h_step_455 Q }
  have hsep : A.SeparatesPoints := by
    intro M M' aux_sym_8036
    have : M.1 ≠ M'.1 := fun h => aux_sym_8036 (Subtype.ext h)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp this
    refine ⟨coords p, ⟨coords p, ⟨MvPolynomial.X p, by simp⟩, rfl⟩, hp⟩
  have h_step_39047 := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let aux_sym_8570 : C(K, ℂ) := ⟨K.domRestrict g, hg.domRestrict⟩
  have hmem : aux_sym_8570 ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, h_step_39047]
    trivial
  obtain ⟨b, h_step_11398, hb⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨Q, rfl⟩ := h_step_11398
  refine ⟨Q, fun M hM => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := aux_sym_8570) (g := MvPolynomial.aeval coords Q) ⟨M, hM⟩
  rw [heval, dist_comm, dist_eq_norm] at h1
  exact lt_of_le_of_lt h1 hb

private lemma matrix_complex_mem_of_convex_lem {S : Set (AuxStruct22 N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, aux_sym_1914 y = 1) (G : AuxStruct22 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c)
    (aux_sym_8036 : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (h_step_7752 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ F : (Fin N × Fin N → ℂ) → Matrix (Fin R) (Fin R) ℂ, Continuous F ∧
      ∀ y ∈ S, (F (aux_sym_6262 y)).IsHermitian ∧ G y (F (aux_sym_6262 y)) := by
  classical
  choose! c0 h_step_29351 h_step_17850 using aux_sym_8036
  let V : AuxStruct22 N → Set (AuxStruct22 N) := fun y => {z | ∀ᶠ z' in 𝓝 z, z' ∈ S → G z' (c0 y)}
  have hVo : ∀ y, IsOpen (V y) := fun y => isOpen_setOfPred_eventually_nhds
  let O : S → Set (Fin N × Fin N → ℂ) := fun y => (aux_sym_6262 '' (S \ V y))ᶜ
  have hOo : ∀ y, IsOpen (O y) := fun y =>
    ((hS.diff (hVo y)).image continuous_lem_38).isClosed.isOpen_compl
  have h_step_52168 : ∀ (y : S), ∀ z ∈ S, aux_sym_6262 z ∈ O y → G z (c0 y) := by
    intro y z hz h_step_27609
    have hzV : z ∈ V y := by
      by_contra hn
      exact h_step_27609 ⟨z, ⟨hz, hn⟩, rfl⟩
    exact hzV.self_of_nhds hz
  have hcover : aux_sym_6262 '' S ⊆ ⋃ y : S, O y := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    rintro ⟨w, ⟨hw, hwV⟩, hwz⟩
    obtain ⟨a, ha, rfl⟩ := complex_norm_eq_lem_11 (hS1 z hz) (hS1 w hw) hwz.symm
    exact hwV (hloc _ hw _ (h_step_7752 z hz _ (h_step_17850 z hz) a ha hw))
  obtain ⟨t, ht⟩ := (hS.image continuous_lem_38).elim_finite_subcover O hOo hcover
  let ι : Fin t.card → S := fun k => (t.equivFin.symm k : S)
  have h_step_9481 : aux_sym_6262 '' S ⊆ ⋃ k, O (ι k) := by
    intro M hM
    obtain ⟨y, aux_sym_5826, h_step_33697⟩ := mem_iUnion₂.mp (ht hM)
    exact mem_iUnion.mpr ⟨t.equivFin ⟨y, aux_sym_5826⟩, by simpa [ι] using h_step_33697⟩
  obtain ⟨f, h_step_23251, h_step_36914, hf01, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => hOo (ι k)) (hS.image continuous_lem_38) h_step_9481
  refine ⟨fun M => ∑ k, f k M • c0 (ι k), ?_, fun y hy => ?_⟩
  · exact continuous_finsetSum _ fun k _ => (f k).continuous.smul continuous_const
  · have hsum : ∑ k, f k (aux_sym_6262 y) = 1 := by
      have := h_step_36914 ⟨y, hy, rfl⟩
      simpa using this
    set T := Finset.univ.filter fun k => f k (aux_sym_6262 y) ≠ 0
    have h1 : ∑ k ∈ T, f k (aux_sym_6262 y) • c0 (ι k) = ∑ k, f k (aux_sym_6262 y) • c0 (ι k) :=
      Finset.sum_filter_of_ne fun k _ hk h0 => hk (by rw [h0, zero_smul])
    have h2 : ∑ k ∈ T, f k (aux_sym_6262 y) = 1 := by
      rw [Finset.sum_filter_ne_zero, hsum]
    have hmem := (hconv y hy).sum_mem (t := T) (fun k _ => (hf01 k _).1) h2 (fun k hk => by
      have hk' : f k (aux_sym_6262 y) ≠ 0 := (Finset.mem_filter.mp hk).2
      have : aux_sym_6262 y ∈ O (ι k) := h_step_23251 k (subset_tsupport _ hk')
      exact ⟨h_step_29351 _ (ι k).2, h_step_52168 (ι k) y hy this⟩)
    rw [h1] at hmem
    exact hmem

private lemma lt_of_complex_lem_6 {S : Set (AuxStruct22 N)} (hS : IsCompact S) (G : AuxStruct22 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (F : AuxStruct22 N → Matrix (Fin R) (Fin R) ℂ) (hF : Continuous F) (hFG : ∀ y ∈ S, G y (F y)) :
    ∃ ε > 0, ∀ y ∈ S, ∀ c : Matrix (Fin R) (Fin R) ℂ, (∀ i j, ‖c i j - F y i j‖ < ε) → G y c := by
  let W : Set (AuxStruct22 N × (Fin R → Fin R → ℂ)) :=
    {q | ∀ᶠ q' in 𝓝 q, q'.1 ∈ S → G q'.1 (Matrix.of q'.2)}
  have h_step_51250 : IsOpen W := isOpen_setOfPred_eventually_nhds
  let T : Set (AuxStruct22 N × (Fin R → Fin R → ℂ)) := (fun y => (y, Matrix.of.symm (F y))) '' S
  have hT : IsCompact T := hS.image (continuous_id.prodMk hF)
  have h_step_33947 : T ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hopen y hy (F y) (hFG y hy)
  obtain ⟨ε, hε, h_step_25060⟩ := hT.exists_thickening_subset_open h_step_51250 h_step_33947
  refine ⟨ε, hε, fun y hy c hc => ?_⟩
  have hmem : ((y, Matrix.of.symm c) : AuxStruct22 N × (Fin R → Fin R → ℂ)) ∈ thickening ε T := by
    refine mem_thickening_iff.mpr ⟨(y, Matrix.of.symm (F y)), ⟨y, hy, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_
    rw [dist_eq_norm]
    exact hc i j
  exact (h_step_25060 hmem).self_of_nhds hy

theorem mvpoly_matrix_mem_of_convex_lem {N R : ℕ} {S : Set (AuxStruct22 N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, aux_sym_1914 y = 1) (G : AuxStruct22 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (aux_sym_8036 : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (h_step_7752 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ, ∀ y ∈ S,
      (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).IsHermitian ∧
      G y (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)) := by
  classical
  have hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c := fun y hy c h =>
    ((continuous_id.prodMk continuous_const).tendsto y).eventually (hopen y hy c h)
  obtain ⟨F, hFc, hF⟩ := matrix_complex_mem_of_convex_lem hS hS1 G hconv hloc aux_sym_8036 h_step_7752
  obtain ⟨ε, hε, h_step_44922⟩ := lt_of_complex_lem_6 hS G hopen (fun y => F (aux_sym_6262 y)) (hFc.comp continuous_lem_38)
    fun y hy => (hF y hy).2
  have hKs : ∀ M ∈ aux_sym_6262 '' S, ∀ p, star (M p) = M p.swap := by
    rintro _ ⟨y, -, rfl⟩ p
    simp [aux_sym_6262, mul_comm]
  have h_step_1048 : ∀ i j, ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ aux_sym_6262 '' S,
      ‖MvPolynomial.eval M P - F M i j‖ < ε := fun i j =>
    mvpoly_complex_lt_of_continuous_lem (hS.image continuous_lem_38) hKs (fun M => F M i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hFc)).continuousOn hε
  choose P hP using h_step_1048
  refine ⟨fun i j => (1 / 2 : ℂ) • (P i j + MvPolynomial.rename Prod.swap
    (MvPolynomial.map (starRingEnd ℂ) (P j i))), fun y hy => ?_⟩
  have hE : ∀ i j, MvPolynomial.eval (fun p => y p.1 * star (y p.2)) ((1 / 2 : ℂ) • (P i j +
      MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) (P j i)))) =
      (1 / 2 : ℂ) * (MvPolynomial.eval (aux_sym_6262 y) (P i j) + star (MvPolynomial.eval (aux_sym_6262 y) (P j i))) := by
    intro i j
    change MvPolynomial.eval (aux_sym_6262 y) _ = _
    simp only [MvPolynomial.smul_eval, map_add, mvpoly_complex_lem_15]
  have h_step_1316 := (hF y hy).1
  refine ⟨?_, h_step_44922 y hy _ fun i j => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hE, star_mul', star_add, star_star]
    simp only [one_div, star_inv₀, RCLike.star_def, map_ofNat]
    ring
  · simp only [Matrix.of_apply, hE]
    have h1 := hP i j (aux_sym_6262 y) ⟨y, hy, rfl⟩
    have h2 := hP j i (aux_sym_6262 y) ⟨y, hy, rfl⟩
    have h_step_24170 : F (aux_sym_6262 y) i j = (1 / 2 : ℂ) * (F (aux_sym_6262 y) i j + star (F (aux_sym_6262 y) j i)) := by
      rw [h_step_1316.apply i j]
      ring
    rw [h_step_24170]
    have : (1 / 2 : ℂ) * (MvPolynomial.eval (aux_sym_6262 y) (P i j) + star (MvPolynomial.eval (aux_sym_6262 y) (P j i))) -
        (1 / 2 : ℂ) * (F (aux_sym_6262 y) i j + star (F (aux_sym_6262 y) j i)) =
        (1 / 2 : ℂ) * ((MvPolynomial.eval (aux_sym_6262 y) (P i j) - F (aux_sym_6262 y) i j) +
          star (MvPolynomial.eval (aux_sym_6262 y) (P j i) - F (aux_sym_6262 y) j i)) := by
      rw [star_sub]
      ring
    rw [this, norm_mul]
    calc ‖(1 / 2 : ℂ)‖ * ‖(MvPolynomial.eval (aux_sym_6262 y) (P i j) - F (aux_sym_6262 y) i j) +
          star (MvPolynomial.eval (aux_sym_6262 y) (P j i) - F (aux_sym_6262 y) j i)‖
        ≤ (1 / 2) * (‖MvPolynomial.eval (aux_sym_6262 y) (P i j) - F (aux_sym_6262 y) i j‖ +
          ‖MvPolynomial.eval (aux_sym_6262 y) (P j i) - F (aux_sym_6262 y) j i‖) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_star])
      _ < (1 / 2) * (ε + ε) := by gcongr
      _ = ε := by ring

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs2236.ConvexMeasureNs
