module
public import Proofs.ArtinGalois.Subspace2FinrankStruct34

@[expose] public section

namespace Arithmetic2.Roth.Subspace2
open NumberField Polynomial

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

private lemma cont_eq_lem_112 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0) :
    ContinuousAt (fun y => (sumDef_626 c e y).re) x := by
  unfold sumDef_626 prodDef_58
  refine Complex.continuous_re.continuousAt.comp ?_
  refine tendsto_finsetSum _ fun i _ => ?_
  refine continuousAt_const.mul ?_
  refine tendsto_finsetProd _ fun j _ => ?_
  exact (continuous_apply j).continuousAt.zpow₀ _ (Or.inl (hx j))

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

theorem abs_eq_lem_964 : IsArtinGaloisEqPred464 := by
  intro h_step_hyp_11002 h_step_hyp_29370 h_step_hyp_43882 h_step_hyp_27950 hRoot _ K _ _ σ s m D₀ h c e he hc h_eq_hyp_6764
  have coeff_ne_zero_of_val_lem : ({x : Fin s → ℂ | IsNormEqPred x}).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  have hcont : ContinuousOn (fun x => (sumDef_626 (fun i => σ (c i)) e x).re)
      {x | IsNormEqPred x} :=
    continuousOn_of_forall_continuousAt fun x hx =>
      cont_eq_lem_112 _ e fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
  obtain ⟨xs, hxs, artin_galois_exists_of_submodule_matrix_lem⟩ := (compact_abs_eq_lem_4 s).exists_isMinOn coeff_ne_zero_of_val_lem hcont
  rw [isMinOn_iff] at artin_galois_exists_of_submodule_matrix_lem
  by_cases hpos : 0 ≤ (sumDef_626 (fun i => σ (c i)) e xs).re
  · exact Or.inl fun x hx => hpos.trans (artin_galois_exists_of_submodule_matrix_lem x hx)
  right
  push Not at hpos
  refine ⟨xs, hxs, ?_⟩
  obtain ⟨A, h_mem_hyp_2284, h_step_hyp_50856, h_step_hyp_5632⟩ := h_step_hyp_29370 K σ s m D₀ h c e he hc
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
    obtain ⟨x, hx, h_step_hyp_46082, h_mem_hyp_1888⟩ := h_step_hyp_11002 s m (fun i => σ (c i)) e h_eq_hyp_6764 (linearRecurrenceDef_132 s D₀) t ht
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
      exact h_step_hyp_5632 _ x hx0 (fun j => h_mem_hyp_1888 j) a
  have h_step_hyp_59918 := h_step_hyp_43882 (Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) (A.map (Polynomial.map σ))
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
  rw [poly_eq_of_matrix_lem_8 σ A, leadingCoeff_map_of_injective (map_injective σ σ.injective),
    coe_mapRingHom] at h_step_hyp_59918
  obtain ⟨hH, IsPolyCoeffNatDegLePred6⟩ := h_step_hyp_27950 K (Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) (linearRecurrenceDef_234 s D₀)
    (polyMatrixDef s m D₀ h) A h_mem_hyp_2284 h_step_hyp_50856
  have hcard : Fintype.card (Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) = (2 * linearRecurrenceDef_132 s D₀) ^ s := by simp
  rw [hcard] at hH IsPolyCoeffNatDegLePred6
  have hp : (polyPolyMatrixDef A).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (linear_recurrence_ne_zero_of_matrix_lem A)
  have core_arithmetic_eq_lem_9086 : ((sumDef_626 (fun i => σ (c i)) e xs).re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne
  have hR := hRoot K σ (polyPolyMatrixDef A).leadingCoeff _ hp (fun l => hH _ l) _ core_arithmetic_eq_lem_9086 h_step_hyp_59918
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hpos] at hR
  have hG : ((polyPolyMatrixDef A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      linearRecurrenceDef_114 ((2 * linearRecurrenceDef_132 s D₀) ^ s) (linearRecurrenceDef_234 s D₀) (polyMatrixDef s m D₀ h)) ≤
      (linearRecurrenceDef_18 (Module.finrank ℚ K) s m D₀ h : ℝ) := by
    unfold linearRecurrenceDef_18
    push_cast
    gcongr
    exact_mod_cast IsPolyCoeffNatDegLePred6 _
  have h_eq_hyp_2620 : 0 < ((polyPolyMatrixDef A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      linearRecurrenceDef_114 ((2 * linearRecurrenceDef_132 s D₀) ^ s) (linearRecurrenceDef_234 s D₀) (polyMatrixDef s m D₀ h)) := by
    positivity
  have h1 := one_div_le_one_div_of_le h_eq_hyp_2620 hG
  rw [neg_div]
  linarith

end Arithmetic2.Roth.Subspace2
