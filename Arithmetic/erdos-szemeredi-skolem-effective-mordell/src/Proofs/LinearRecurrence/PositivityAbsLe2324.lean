import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphEqPart2
import Proofs.CoreArithmetic.PositivityCoreArithmeticEventually
import Proofs.CoreArithmetic.Subspace2CompactAbsEq
import Proofs.CoreArithmetic.Subspace2CoeffNatDeg

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

private lemma abs_le_lem_2324 {s : ℕ} (D : ℕ) {x : Fin s → ℂ} (hx : IsNormEqPred x) :
    |sumDef_182 D x| ≤ 2 * s := by
  unfold sumDef_182
  calc |∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
      ≤ ∑ j, |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin s, (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
            ≤ ‖x j ^ (D : ℤ) + x j ^ (-(D : ℤ))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖x j ^ (D : ℤ)‖ + ‖x j ^ (-(D : ℤ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_zpow, norm_zpow, hx j]; norm_num
    _ = 2 * s := by simp [mul_comm]

private lemma compact_abs_eq_lem_4 (s : ℕ) : IsCompact {x : Fin s → ℂ | IsNormEqPred x} := by
  have h : {x : Fin s → ℂ | IsNormEqPred x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [IsNormEqPred]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

private lemma matrix_det_eq_lem_384 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ[X])
    (y u : ℂ) : ((polyPolyMatrixDef A).map (evalRingHom y)).eval u =
      (Matrix.of fun a b => (if a = b then y else 0) - (A a b).eval u).det := by
  have hC : (evalRingHom y).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := RingHom.ext fun z => by simp
  have h := RingHom.map_det ((evalRingHom u).comp (mapRingHom (evalRingHom y)))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : ℂ →+* ℂ[X]))
  unfold polyPolyMatrixDef
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
    Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma poly_eq_of_matrix_lem_8 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X]) :
    polyPolyMatrixDef (A.map (Polynomial.map f)) = (polyPolyMatrixDef A).map (mapRingHom f) := by
  have hC : (mapRingHom f).comp (C : R →+* R[X]) = (C : S →+* S[X]).comp f :=
    RingHom.ext fun z => by simp
  have h := RingHom.map_det (mapRingHom (mapRingHom f))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : R →+* R[X]))
  rw [coe_mapRingHom] at h
  unfold polyPolyMatrixDef
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma linear_recurrence_ne_zero_of_matrix_lem {R : Type} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R[X]) : polyPolyMatrixDef A ≠ 0 := by
  have h1 : (polyPolyMatrixDef A).coeff 0 = (Matrix.of fun a b => (A a b).coeff 0).charpoly := by
    unfold polyPolyMatrixDef
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    unfold Matrix.charpoly
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [eval_map, eval₂_at_zero]
  intro h0
  have h2 := (Matrix.charpoly_monic (Matrix.of fun a b => (A a b).coeff 0)).ne_zero
  rw [← h1, h0, coeff_zero] at h2
  exact h2 rfl

private lemma linear_recurrence_eq_zero_of_matrix_sum_lem {s D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin s → Fin (2 * D)) (Fin s → Fin (2 * D)) ℂ[X]) (u y : ℂ) (x : Fin s → ℂ)
    (hrel : ∀ a, ∑ b, (A a b).eval u * prodDef_58 x (IsMatrixLinearLePred90 D b) =
      y * prodDef_58 x (IsMatrixLinearLePred90 D a)) :
    ((polyPolyMatrixDef A).map (evalRingHom y)).eval u = 0 := by
  rw [matrix_det_eq_lem_384]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun b => prodDef_58 x (IsMatrixLinearLePred90 D b), fun core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · have h := congrFun core_arithmetic_eq_lem_15176 (fun _ => ⟨D, by omega⟩)
    simp [IsMatrixLinearLePred90, prodDef_58] at h
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, hrel a,
      sub_self]


theorem poly_eq_of_abs_lem {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ)
    (h_eq_hyp_6764 : ∀ x, IsNormEqPred x → (sumDef_626 (fun i => σ (c i)) e x).im = 0)
    {xs : Fin s → ℂ} (hxs : IsNormEqPred xs)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ x, IsNormEqPred x → (sumDef_626 (fun i => σ (c i)) e xs).re ≤
      (sumDef_626 (fun i => σ (c i)) e x).re) :
    (polyPolyMatrixDef ((matrixCoeffDef_22 D₀ c e).map (Polynomial.map σ))).leadingCoeff.eval
      ((sumDef_626 (fun i => σ (c i)) e xs).re : ℂ) = 0 := by
  set A := matrixCoeffDef_22 D₀ c e with hA
  have h_lt_hyp_780 : 0 < linearRecurrenceDef_132 s D₀ := by simp [linearRecurrenceDef_132]
  have key : ∀ t : ℝ, 0 < t → ∃ x : Fin s → ℂ,
      (sumDef_626 (fun i => σ (c i)) e xs).re ≤ (sumDef_626 (fun i => σ (c i)) e x).re ∧
      (sumDef_626 (fun i => σ (c i)) e x).re ≤
        (sumDef_626 (fun i => σ (c i)) e xs).re + 4 * s * t ∧
      (sumDef_626 (fun i => σ (c i)) e x).im = 0 ∧
      ((polyPolyMatrixDef (A.map (Polynomial.map σ))).map
        (evalRingHom (sumDef_626 (fun i => σ (c i)) e x))).eval
          (1 / ((t : ℂ) * (linearRecurrenceDef_132 s D₀ : ℂ))) = 0 := by
    intro t ht
    obtain ⟨x, hx, h_step_hyp_46082, h_mem_hyp_1888⟩ :=
      abs_eq_lem_910 s m (fun i => σ (c i)) e h_eq_hyp_6764 (linearRecurrenceDef_132 s D₀) t ht
    refine ⟨x, artin_galois_exists_of_submodule_matrix_lem x hx, ?_, h_eq_hyp_6764 x hx, ?_⟩
    · have h1 := h_step_hyp_46082 xs hxs
      have h2 := abs_le.mp (abs_le_lem_2324 (linearRecurrenceDef_132 s D₀) hx)
      have h3 := abs_le.mp (abs_le_lem_2324 (linearRecurrenceDef_132 s D₀) hxs)
      have h4 : sumDef_182 (linearRecurrenceDef_132 s D₀) xs - sumDef_182 (linearRecurrenceDef_132 s D₀) x ≤ 4 * s := by
        linarith [h2.1, h3.2]
      nlinarith [mul_le_mul_of_nonneg_left h4 ht.le]
    · refine linear_recurrence_eq_zero_of_matrix_sum_lem h_lt_hyp_780 _ _ _ x fun a => ?_
      have hx0 : ∀ j, x j ≠ 0 := fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      simpa only [Matrix.map_apply, eval_map] using
        sum_eq_of_abs_lem_8 D₀ c e he σ _ x hx0 (fun j => h_mem_hyp_1888 j) a
  exact core_arithmetic_eq_lem_3382 (Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) (A.map (Polynomial.map σ))
    ((sumDef_626 (fun i => σ (c i)) e xs).re : ℂ) fun ε hε U => by
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = |U| + 4 * s / ε + 1 := ⟨_, rfl⟩
      have h_lt_hyp_1538 : 0 < V := by rw [hV]; positivity
      have h_le_hyp_5952 : (1 : ℝ) ≤ (linearRecurrenceDef_132 s D₀ : ℝ) := by exact_mod_cast h_lt_hyp_780
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((linearRecurrenceDef_132 s D₀ : ℝ) * V) := ⟨_, rfl⟩
      have h_lt_hyp_462 : 0 < t := by rw [ht]; positivity
      have h_step_hyp_5354 : t * ((linearRecurrenceDef_132 s D₀ : ℝ) * V) = 1 := by
        rw [ht]
        field_simp
      obtain ⟨x, h1, h2, h3, h4⟩ := key t h_lt_hyp_462
      refine ⟨1 / ((t : ℂ) * (linearRecurrenceDef_132 s D₀ : ℂ)), sumDef_626 (fun i => σ (c i)) e x, ?_, ?_,
        h4⟩
      · have hu : 1 / ((t : ℂ) * (linearRecurrenceDef_132 s D₀ : ℂ)) = ((V : ℝ) : ℂ) := by
          have hV' : V = 1 / (t * (linearRecurrenceDef_132 s D₀ : ℝ)) := by
            field_simp
            linarith
          rw [hV']
          push_cast
          rfl
        rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_lt_hyp_1538, hV]
        have : 0 ≤ 4 * (s : ℝ) / ε := by positivity
        linarith [le_abs_self U]
      · have hfx : sumDef_626 (fun i => σ (c i)) e x =
            ((sumDef_626 (fun i => σ (c i)) e x).re : ℂ) := by
          apply Complex.ext <;> simp [h3]
        rw [hfx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        have h_lt_hyp_750 : ε * (4 * s / ε) = 4 * s := by field_simp
        have h_mem_hyp_426 : 4 * (s : ℝ) < ε * V := by
          rw [hV]
          nlinarith [abs_nonneg U, mul_nonneg hε.le (abs_nonneg U)]
        have htV : t * V ≤ 1 := by
          nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_5952 (mul_pos h_lt_hyp_462 h_lt_hyp_1538).le]
        nlinarith [mul_lt_mul_of_pos_right h_mem_hyp_426 h_lt_hyp_462, mul_le_mul_of_nonneg_left htV hε.le]

def linearRecurrenceDef_60 {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) : S[X] :=
  (polyPolyMatrixDef (matrixCoeffDef_22 D₀ c e)).leadingCoeff.trailingCoeff

theorem linear_recurrence_ne_zero_lem_32 {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) : linearRecurrenceDef_60 D₀ c e ≠ 0 :=
  trailingCoeff_nonzero_iff_nonzero.2 (leadingCoeff_ne_zero.2 (linear_recurrence_ne_zero_of_matrix_lem _))

private lemma linear_recurrence_eq_of_cont_lem_2 {S : Type} [CommRing S] {s m : ℕ} (σ : S →+* ℂ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) :
    Continuous fun q : ℝ × {z : Fin s → ℂ // IsNormEqPred z} =>
      (sumDef_626 (fun i => (c i).eval₂ σ (q.1 : ℂ)) e q.2.1).re := by
  have coeff_ne_zero_of_val_lem : ∀ (z : {z : Fin s → ℂ // IsNormEqPred z}) (j : Fin s), z.1 j ≠ 0 := fun z j h0 => by
    have h1 := z.2 j
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  unfold sumDef_626 prodDef_58
  refine Complex.continuous_re.comp (continuous_finset_sum _ fun i _ => ?_)
  refine Continuous.mul ?_ (continuous_finset_prod _ fun j _ => ?_)
  · have h : (fun q : ℝ × {z : Fin s → ℂ // IsNormEqPred z} => (c i).eval₂ σ (q.1 : ℂ)) =
        fun q => ((c i).map σ).eval (q.1 : ℂ) := by
      funext q
      rw [eval_map]
    rw [h]
    exact ((c i).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)
  · exact Continuous.zpow₀ ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
      _ fun q => Or.inl (coeff_ne_zero_of_val_lem q.2 j)

theorem linear_recurrence_prop_of_abs_lem {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ}
    (D₀ : ℕ) (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (σ : S →+* ℂ) {X₀ : ℝ}
    (h_eq_hyp_6764 : ∀ (x : ℝ) (z : Fin s → ℂ), IsNormEqPred z →
      (sumDef_626 (fun i => (c i).eval₂ σ (x : ℂ)) e z).im = 0)
    (hX : ∀ x : ℝ, X₀ < x → (linearRecurrenceDef_60 D₀ c e).eval₂ σ (x : ℂ) ≠ 0)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ x : ℝ in Filter.atTop, ∀ z : Fin s → ℂ, IsNormEqPred z →
      0 ≤ (sumDef_626 (fun i => (c i).eval₂ σ (x : ℂ)) e z).re)
    {x : ℝ} (hx : X₀ < x) {z : Fin s → ℂ} (hz : IsNormEqPred z) :
    0 ≤ (sumDef_626 (fun i => (c i).eval₂ σ (x : ℂ)) e z).re := by
  classical
  set F : ℝ → {z : Fin s → ℂ // IsNormEqPred z} → ℝ :=
    fun x z => (sumDef_626 (fun i => (c i).eval₂ σ (x : ℂ)) e z.1).re with hF
  have hFc : Continuous (Function.uncurry F) := linear_recurrence_eq_of_cont_lem_2 σ c e
  haveI : CompactSpace {z : Fin s → ℂ // IsNormEqPred z} :=
    isCompact_iff_compactSpace.1 (compact_abs_eq_lem_4 s)
  have coeff_ne_zero_of_val_lem : (Set.univ : Set {z : Fin s → ℂ // IsNormEqPred z}).Nonempty :=
    ⟨⟨fun _ => 1, fun _ => by simp⟩, trivial⟩
  set μ : ℝ → ℝ := fun x => sInf (F x '' Set.univ) with hμ
  have h_step_hyp_6602 : Continuous μ := isCompact_univ.continuous_sInf hFc
  have artin_galois_exists_of_submodule_matrix_lem : ∀ x, ∃ z₀ : {z : Fin s → ℂ // IsNormEqPred z}, F x z₀ = μ x ∧ ∀ z, μ x ≤ F x z := by
    intro x
    have hK : IsCompact (F x '' Set.univ) :=
      isCompact_univ.image (hFc.comp (Continuous.prodMk_right x))
    obtain ⟨z₀, -, hz₀⟩ := hK.sInf_mem (coeff_ne_zero_of_val_lem.image _)
    exact ⟨z₀, hz₀, fun z => csInf_le hK.bddBelow ⟨z, trivial, rfl⟩⟩
  set p := (polyPolyMatrixDef (matrixCoeffDef_22 D₀ c e)).leadingCoeff with hp
  obtain ⟨p₁, hp₁⟩ : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have h_coeff_hyp_42 : p₁.coeff 0 = linearRecurrenceDef_60 D₀ c e := by
    have h := congrArg (fun q => q.coeff p.natTrailingDegree) hp₁
    simp only [coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at h
    rw [← h]
    rfl
  set P : ℝ → ℝ → ℂ := fun x y => (p₁.map (eval₂RingHom σ (x : ℂ))).eval (y : ℂ) with h_step_hyp_50862
  have hPc : Continuous (Function.uncurry P) := by
    have hPe : Function.uncurry P = fun q : ℝ × ℝ => ∑ k ∈ Finset.range (p₁.natDegree + 1),
        ((p₁.coeff k).map σ).eval (q.1 : ℂ) * (q.2 : ℂ) ^ k := by
      funext q
      simp only [Function.uncurry, h_step_hyp_50862]
      rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
      simp [coeff_map, eval_map]
    rw [hPe]
    exact continuous_finset_sum _ fun k _ =>
      (((p₁.coeff k).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).mul
        ((Complex.continuous_ofReal.comp continuous_snd).pow k)
  have hP0 : ∀ x, X₀ < x → P x 0 ≠ 0 := by
    intro x hx
    simp only [h_step_hyp_50862, Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, coeff_map, h_coeff_hyp_42,
      coe_eval₂RingHom]
    exact hX x hx
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x, X₀ < x → μ x = 0 ∨ P x (μ x) = 0 := by
    intro x hx
    obtain ⟨z₀, hz₀, h_step_hyp_10826⟩ := artin_galois_exists_of_submodule_matrix_lem x
    have h := poly_eq_of_abs_lem D₀ c e he (eval₂RingHom σ (x : ℂ))
      (fun z hz => h_eq_hyp_6764 x z hz) z₀.2 (fun z hz => by
        have h1 := h_step_hyp_10826 ⟨z, hz⟩
        rw [← hz₀] at h1
        exact h1)
    have mvpoly_poly_coeff_eq_lem_106 : p.map (eval₂RingHom σ (x : ℂ)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff p.natTrailingDegree) h0
      simp only [coeff_map, coeff_zero] at h1
      exact hX x hx h1
    rw [poly_eq_of_matrix_lem_8, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by
      rw [coe_mapRingHom]
      exact mvpoly_poly_coeff_eq_lem_106)] at h
    rw [coe_mapRingHom, ← hp, hp₁, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul,
      eval_pow, eval_X] at h
    have hF0 : (sumDef_626 (fun i => (eval₂RingHom σ (x : ℂ)) (c i)) e z₀.1).re = μ x := hz₀
    rw [hF0] at h
    rcases mul_eq_zero.1 h with h2 | h2
    · exact Or.inl (by exact_mod_cast pow_eq_zero_iff'.1 h2 |>.1)
    · exact Or.inr h2
  have h_step_hyp_38134 : ∀ᶠ x in Filter.atTop, 0 ≤ μ x := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with x hx'
    obtain ⟨z₀, hz₀, -⟩ := artin_galois_exists_of_submodule_matrix_lem x
    rw [← hz₀]
    exact hx' _ z₀.2
  have h := core_arithmetic_le_of_cont_lem_4 h_step_hyp_6602.continuousOn
    (fun x _ => hPc.continuousAt) hP0 witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_38134 hx
  obtain ⟨-, -, h_step_hyp_43364⟩ := artin_galois_exists_of_submodule_matrix_lem x
  exact h.trans (h_step_hyp_43364 ⟨z, hz⟩)

theorem coeff_nat_deg_eq_lem_34 {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (j : S) :
    (linearRecurrenceDef_60 D₀ c e).eval j =
      ((polyPolyMatrixDef (matrixCoeffDef_22 D₀ (fun i => (c i).eval j) e)).coeff
        (polyPolyMatrixDef (matrixCoeffDef_22 D₀ c e)).natDegree).coeff
          (polyPolyMatrixDef (matrixCoeffDef_22 D₀ c e)).leadingCoeff.natTrailingDegree := by
  have h := matrix_linear_eq_lem_9030 (evalRingHom j) D₀ c e
  simp only [coe_evalRingHom] at h
  rw [← h, poly_eq_of_matrix_lem_8, coeff_map, coe_mapRingHom, coeff_map, coe_evalRingHom]
  rfl

end Arithmetic2.Roth.Positivity
