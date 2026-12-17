module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly57

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

private lemma le_of_complex_lem_106 {s : ℕ} (D : ℕ) {x : Fin s → ℂ} (hx : complexNormDef_5 x) :
    |complexSumDef_22 D x| ≤ 2 * s := by
  unfold complexSumDef_22
  calc |∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
      ≤ ∑ j, |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin s, (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
            ≤ ‖x j ^ (D : ℤ) + x j ^ (-(D : ℤ))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖x j ^ (D : ℤ)‖ + ‖x j ^ (-(D : ℤ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_zpow, norm_zpow, hx j]; norm_num
    _ = 2 * s := by simp [mul_comm]

private lemma continuous_of_complex_lem_17 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0) :
    ContinuousAt (fun y => (complexSumDef_74 c e y).re) x := by
  unfold complexSumDef_74 complexProdDef_11
  refine Complex.continuous_re.continuousAt.comp ?_
  refine tendsto_finsetSum _ fun i _ => ?_
  refine continuousAt_const.mul ?_
  refine tendsto_finsetProd _ fun j _ => ?_
  exact (continuous_apply j).continuousAt.zpow₀ _ (Or.inl (hx j))

private lemma complex_compact_lem_3 (s : ℕ) : IsCompact {x : Fin s → ℂ | complexNormDef_5 x} := by
  have h : {x : Fin s → ℂ | complexNormDef_5 x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [complexNormDef_5]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

private lemma matrix_det_eq_of_poly_lem_5 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ[X])
    (y u : ℂ) : ((polyMatrixDetDef_5 A).map (evalRingHom y)).eval u =
      (Matrix.of fun a b => (if a = b then y else 0) - (A a b).eval u).det := by
  have hC : (evalRingHom y).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := RingHom.ext fun z => by simp
  have h := RingHom.map_det ((evalRingHom u).comp (mapRingHom (evalRingHom y)))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : ℂ →+* ℂ[X]))
  unfold polyMatrixDetDef_5
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
    Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma poly_eq_of_matrix_ring_hom_lem {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X]) :
    polyMatrixDetDef_5 (A.map (Polynomial.map f)) = (polyMatrixDetDef_5 A).map (mapRingHom f) := by
  have hC : (mapRingHom f).comp (C : R →+* R[X]) = (C : S →+* S[X]).comp f :=
    RingHom.ext fun z => by simp
  have h := RingHom.map_det (mapRingHom (mapRingHom f))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : R →+* R[X]))
  rw [coe_mapRingHom] at h
  unfold polyMatrixDetDef_5
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma ne_zero_of_poly_matrix_lem {R : Type} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R[X]) : polyMatrixDetDef_5 A ≠ 0 := by
  have h1 : (polyMatrixDetDef_5 A).coeff 0 = (Matrix.of fun a b => (A a b).coeff 0).charpoly := by
    unfold polyMatrixDetDef_5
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

private lemma eval_eq_zero_of_poly_matrix_lem {s D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin s → Fin (2 * D)) (Fin s → Fin (2 * D)) ℂ[X]) (u y : ℂ) (x : Fin s → ℂ)
    (hrel : ∀ a, ∑ b, (A a b).eval u * complexProdDef_11 x (auxDef_7119 D b) =
      y * complexProdDef_11 x (auxDef_7119 D a)) :
    ((polyMatrixDetDef_5 A).map (evalRingHom y)).eval u = 0 := by
  rw [matrix_det_eq_of_poly_lem_5]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun b => complexProdDef_11 x (auxDef_7119 D b), fun aux_sym_6589 => ?_, ?_⟩
  · have h := congrFun aux_sym_6589 (fun _ => ⟨D, by omega⟩)
    simp [auxDef_7119, complexProdDef_11] at h
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, hrel a,
      sub_self]

theorem aux_lem_21068 : auxDef_2914 := by
  intro h_step_9662 h_step_25942 h_step_38770 h_step_24698 hRoot _ K _ _ σ s m D₀ h c e he hc h_step_38824
  have aux_sym_8036 : ({x : Fin s → ℂ | complexNormDef_5 x}).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  have hcont : ContinuousOn (fun x => (complexSumDef_74 (fun i => σ (c i)) e x).re)
      {x | complexNormDef_5 x} :=
    continuousOn_of_forall_continuousAt fun x hx =>
      continuous_of_complex_lem_17 _ e fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
  obtain ⟨xs, hxs, aux_sym_2099⟩ := (complex_compact_lem_3 s).exists_isMinOn aux_sym_8036 hcont
  rw [isMinOn_iff] at aux_sym_2099
  by_cases hpos : 0 ≤ (complexSumDef_74 (fun i => σ (c i)) e xs).re
  · exact Or.inl fun x hx => hpos.trans (aux_sym_2099 x hx)
  right
  push Not at hpos
  refine ⟨xs, hxs, ?_⟩
  obtain ⟨A, h_step_29732, h_step_45033, h_step_4930⟩ := h_step_25942 K σ s m D₀ h c e he hc
  have h_step_19598 : 0 < auxDef_7611 s D₀ := by simp [auxDef_7611]
  have key : ∀ t : ℝ, 0 < t → ∃ x : Fin s → ℂ,
      (complexSumDef_74 (fun i => σ (c i)) e xs).re ≤ (complexSumDef_74 (fun i => σ (c i)) e x).re ∧
      (complexSumDef_74 (fun i => σ (c i)) e x).re ≤
        (complexSumDef_74 (fun i => σ (c i)) e xs).re + 4 * s * t ∧
      (complexSumDef_74 (fun i => σ (c i)) e x).im = 0 ∧
      ((polyMatrixDetDef_5 (A.map (Polynomial.map σ))).map
        (evalRingHom (complexSumDef_74 (fun i => σ (c i)) e x))).eval
          (1 / ((t : ℂ) * (auxDef_7611 s D₀ : ℂ))) = 0 := by
    intro t ht
    obtain ⟨x, hx, h_step_40673, h_step_23867⟩ := h_step_9662 s m (fun i => σ (c i)) e h_step_38824 (auxDef_7611 s D₀) t ht
    refine ⟨x, aux_sym_2099 x hx, ?_, h_step_38824 x hx, ?_⟩
    · have h1 := h_step_40673 xs hxs
      have h2 := abs_le.mp (le_of_complex_lem_106 (auxDef_7611 s D₀) hx)
      have h3 := abs_le.mp (le_of_complex_lem_106 (auxDef_7611 s D₀) hxs)
      have h4 : complexSumDef_22 (auxDef_7611 s D₀) xs - complexSumDef_22 (auxDef_7611 s D₀) x ≤ 4 * s := by
        linarith [h2.1, h3.2]
      nlinarith [mul_le_mul_of_nonneg_left h4 ht.le]
    · refine eval_eq_zero_of_poly_matrix_lem h_step_19598 _ _ _ x fun a => ?_
      have hx0 : ∀ j, x j ≠ 0 := fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      exact h_step_4930 _ x hx0 (fun j => h_step_23867 j) a
  have h_step_53029 := h_step_38770 (Fin s → Fin (2 * auxDef_7611 s D₀)) (A.map (Polynomial.map σ))
    ((complexSumDef_74 (fun i => σ (c i)) e xs).re : ℂ) fun ε hε U => by
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = |U| + 4 * s / ε + 1 := ⟨_, rfl⟩
      have h_step_37292 : 0 < V := by rw [hV]; positivity
      have h_step_21353 : (1 : ℝ) ≤ (auxDef_7611 s D₀ : ℝ) := by exact_mod_cast h_step_19598
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((auxDef_7611 s D₀ : ℝ) * V) := ⟨_, rfl⟩
      have h_step_12154 : 0 < t := by rw [ht]; positivity
      have h_step_4707 : t * ((auxDef_7611 s D₀ : ℝ) * V) = 1 := by
        rw [ht]
        field_simp
      obtain ⟨x, h1, h2, h3, h4⟩ := key t h_step_12154
      refine ⟨1 / ((t : ℂ) * (auxDef_7611 s D₀ : ℂ)), complexSumDef_74 (fun i => σ (c i)) e x, ?_, ?_,
        h4⟩
      · have hu : 1 / ((t : ℂ) * (auxDef_7611 s D₀ : ℂ)) = ((V : ℝ) : ℂ) := by
          have hV' : V = 1 / (t * (auxDef_7611 s D₀ : ℝ)) := by
            field_simp
            linarith
          rw [hV']
          push_cast
          rfl
        rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_step_37292, hV]
        have : 0 ≤ 4 * (s : ℝ) / ε := by positivity
        linarith [le_abs_self U]
      · have hfx : complexSumDef_74 (fun i => σ (c i)) e x =
            ((complexSumDef_74 (fun i => σ (c i)) e x).re : ℂ) := by
          apply Complex.ext <;> simp [h3]
        rw [hfx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        have h_step_18803 : ε * (4 * s / ε) = 4 * s := by field_simp
        have h_step_5026 : 4 * (s : ℝ) < ε * V := by
          rw [hV]
          nlinarith [abs_nonneg U, mul_nonneg hε.le (abs_nonneg U)]
        have htV : t * V ≤ 1 := by
          nlinarith [mul_le_mul_of_nonneg_left h_step_21353 (mul_pos h_step_12154 h_step_37292).le]
        nlinarith [mul_lt_mul_of_pos_right h_step_5026 h_step_12154, mul_le_mul_of_nonneg_left htV hε.le]
  rw [poly_eq_of_matrix_ring_hom_lem σ A, leadingCoeff_map_of_injective (map_injective σ σ.injective),
    coe_mapRingHom] at h_step_53029
  obtain ⟨hH, aux_sym_8921⟩ := h_step_24698 K (Fin s → Fin (2 * auxDef_7611 s D₀)) (auxDef_13713 s D₀)
    (auxDef_1522 s m D₀ h) A h_step_29732 h_step_45033
  have hcard : Fintype.card (Fin s → Fin (2 * auxDef_7611 s D₀)) = (2 * auxDef_7611 s D₀) ^ s := by simp
  rw [hcard] at hH aux_sym_8921
  have hp : (polyMatrixDetDef_5 A).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_poly_matrix_lem A)
  have aux_sym_3988 : ((complexSumDef_74 (fun i => σ (c i)) e xs).re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne
  have hR := hRoot K σ (polyMatrixDetDef_5 A).leadingCoeff _ hp (fun l => hH _ l) _ aux_sym_3988 h_step_53029
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hpos] at hR
  have hG : ((polyMatrixDetDef_5 A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      auxDef_6472 ((2 * auxDef_7611 s D₀) ^ s) (auxDef_13713 s D₀) (auxDef_1522 s m D₀ h)) ≤
      (auxDef_1116 (Module.finrank ℚ K) s m D₀ h : ℝ) := by
    unfold auxDef_1116
    push_cast
    gcongr
    exact_mod_cast aux_sym_8921 _
  have h_step_15045 : 0 < ((polyMatrixDetDef_5 A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      auxDef_6472 ((2 * auxDef_7611 s D₀) ^ s) (auxDef_13713 s D₀) (auxDef_1522 s m D₀ h)) := by
    positivity
  have h1 := one_div_le_one_div_of_le h_step_15045 hG
  rw [neg_div]
  linarith

end aux_sym_5167.AuxNs191.AuxNs380
