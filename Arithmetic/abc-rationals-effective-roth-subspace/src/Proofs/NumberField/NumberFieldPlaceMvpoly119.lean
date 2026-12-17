import Proofs.NumberField.NumberFieldMvpolyPolyLe60
import Proofs.NumberField.NumberFieldPlaceFinrankLe80
import Proofs.NumberField.NumberFieldPlaceFinrankLe77
import Proofs.NumberField.NumberFieldPlaceFinrankLe82

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial Module aux_sym_4249 aux_sym_5167 aux_sym_5167.D

def auxDef_4872 (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

private theorem aux_le_lem_10197 (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ auxDef_4872 a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ auxDef_4872 a N d ∧
    (d : ℝ) + 2 ≤ auxDef_4872 a N d ∧ (N : ℝ) + 1 ≤ auxDef_4872 a N d ∧
    (2 : ℝ) ≤ auxDef_4872 a N d := by
  have hN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left N.cast_nonneg (by exact_mod_cast ha)
  have h_step_17771 : (d : ℝ) + 2 ≤ a * N + d + 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have h_step_44574 : (N : ℝ) + 1 ≤ a * N + d + 2 := by linarith [d.cast_nonneg (α := ℝ)]
  have hK : (auxDef_4872 a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    simp [auxDef_4872]
  rw [hK]
  generalize (a : ℝ) * N + d + 2 = S at h_step_17771 h_step_44574 ⊢
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have hS : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem aux_le_lem_6375 {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (aux_sym_6589 : v ≤ h + c * Y) :
    v ≤ 1 * (h + K * Y) := by
  nlinarith

private theorem aux_le_lem_9041 {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (h_step_41788 : Λ ≤ Y)
    (h_step_44574 : N + a * N ≤ 2 * S) (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) :
    N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have h_step_53827 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : 0 ≤ a * Y)]

private theorem mvpoly_le_lem_162 {R : Type} [CommRing R] [Nontrivial R] (m : R) :
    (MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) R).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  all_goals exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem mvpoly_coeff_le_of_number_field_lem_3 {F : Type} [Field F] [NumberField F] (m : 𝓞 F)
    (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.C m - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤
      house (m : F) + 2 := by
  have h_step_26865 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j :
      MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X]
    split_ifs <;> simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤
      house (m : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs <;> simp [NumberField.house]
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  push_cast
  refine (aux_le_lem_9123 _ _).trans ?_
  linarith [aux_le_lem_9123 (((MvPolynomial.C m : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F)
    (((MvPolynomial.X 3 * MvPolynomial.X 0 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F),
    h_step_26865 3 0, h_step_26865 4 2]

theorem number_field_place_ne_zero_lem_3 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N →
      MvpolyPolyCoeffStruct2 a N aux_sym_5294 →
      (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
      MvPolynomial.eval ![1, t'] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
      (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 →
      (∀ w : InfinitePlace F, w t' ≤ 2) →
      ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        (∀ i, (mvpolyDef_220 aux_sym_5294 m0 i).totalDegree ≤ auxDef_3609 a N d ∧
          (∀ m, Real.log (max 1 (house (((mvpolyDef_220 aux_sym_5294 m0 i).coeff m : 𝓞 F) : F))) ≤
            auxDef_4872 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
          MvPolynomial.eval z (mvpolyDef_220 aux_sym_5294 m0 i) = 0) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          auxDef_4872 a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
          auxDef_4596 a l *
            (aux_sym_4157.ht t' + auxDef_4872 a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
        (d : ℝ) *
            (aux_sym_4157.ht t' - auxDef_4872 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤
          aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z 0)) ∧
        aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z 0)) ≤
          (d : ℝ) *
            (aux_sym_4157.ht t' + auxDef_4872 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 := by
  intro a N d F _ _ hd aux_sym_5294 s' t' Λ hΛ ha hN hG hc _ h₁ aux_sym_2202 ht
  subst hd
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := (finrank ℚ F).cast_nonneg
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h_step_22339 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_step_41788 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_step_54600 : aux_sym_349.aux_sym_7133 F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by
    unfold aux_sym_349.aux_sym_7133; linarith
  generalize 1 + Λ + Real.log |(discr F : ℝ)| = Y at h_step_22339 h_step_41788 h_step_54600 ⊢
  have hY : 1 ≤ Y := by linarith
  obtain ⟨aux_sym_9174, aux_sym_5284, h_step_54158, h_step_42282, aux_sym_5555⟩ := aux_le_lem_10197 a N (finrank ℚ F) ha
  generalize (auxDef_4872 a N (finrank ℚ F) : ℝ) = K at aux_sym_9174 aux_sym_5284 h_step_54158 h_step_42282 aux_sym_5555 ⊢
  have h_step_16222 : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right aux_sym_5555 (by linarith)
  have h_step_8045 : (finrank ℚ F + 2) * Y ≤ K * Y := mul_le_mul_of_nonneg_right h_step_54158 (by linarith)
  have hh : 0 ≤ aux_sym_4157.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have h_step_11388 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨z, x, hx, hzx, h_step_13788, h_step_26775, -, h_step_21100, hm⟩ :=
    AuxNs3872.finrank_ideal_ne_zero_of_number_field_lem t'
      (Real.log 2) (Real.log_nonneg one_le_two) (fun w => by rw [Real.exp_log two_pos]; exact ht w)
  generalize aux_sym_4157.ht t' = h at hh h_step_13788 h_step_26775 h_step_21100 ⊢
  have hxh : house (x : F) ≤ Real.exp (h + Y) :=
    (exp_le_lem_274 x).trans (Real.exp_le_exp.2 (by linarith))
  have h_step_20032 : house (z : F) ≤ Real.exp (h + 2 * Y) :=
    (exp_le_lem_274 z).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z, x}
  have hI : Ideal.absNorm I ≠ 0 := fun h0 =>
    hx <| (Ideal.mem_bot).1 <| Ideal.absNorm_eq_zero_iff.1 h0 ▸ Ideal.subset_span (by simp)
  have hm₀ : house ((Ideal.absNorm I : 𝓞 F) : F) = Ideal.absNorm I := by
    simpa using house_intCast (K := F) (Ideal.absNorm I : ℤ)
  have h_step_20972 : house ((Ideal.absNorm I : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀, ← Real.exp_log (by positivity : (0 : ℝ) < Ideal.absNorm I)]
    exact Real.exp_le_exp.2 (hm.trans (mul_le_mul_of_nonneg_left h_step_54600 aux_sym_6653))
  have hN1 := AuxNs6657.norm_le_lem_86 hx
  have h_step_42499 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Real.exp_log (one_pos.trans_le hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ h_step_21100)
    nlinarith [mul_le_mul_of_nonneg_left h_step_11388 aux_sym_6653]
  obtain ⟨u₁, aux_sym_2424, hrel, hu₂, hu₁⟩ :=
    finrank_exp_le_of_ideal_lem x z _ hx hh h_step_22339 hxh h_step_20032 h_step_20972 h_step_42499 (Ideal.absNorm_mem I)
  obtain ⟨y, -, hy0, hyh⟩ := mvpoly_exp_eq_zero_of_number_field_lem hG (by omega) hc aux_sym_2202 x z hzx
    (Real.one_le_exp (by linarith)) (hxh.trans (Real.exp_le_exp.2 (by linarith))) h_step_20032
  have h_step_19852 : a * N ≤ auxDef_3609 a N (finrank ℚ F) := by
    have : a * N ≤ auxDef_6314 a N := by
      unfold auxDef_6314
      nlinarith [Nat.zero_le (auxDef_9966 a N), Nat.le_mul_of_pos_right (a * N) (by positivity :
        0 < a * N ^ 3)]
    exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h_step_16179 : 2 ≤ auxDef_3609 a N (finrank ℚ F) := le_trans (by nlinarith) h_step_19852
  have aux_sym_2101 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) = AuxNs3872.aux_sym_4393 x := by
    rw [aux_sym_5167.aux_sym_17, AuxNs3872.aux_sym_4393, max_eq_right hN1]
  have h_step_46660 : ∀ i m, house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (hc i m))
  refine ⟨Ideal.absNorm I, ![x, y, z, u₁, aux_sym_2424], fun i => ?_, ?_, fun l => ?_, ?_, ?_,
    by exact_mod_cast hI, hx, ?_⟩
  · fin_cases i
    · refine ⟨(mvpoly_le_lem_230 ha hG).trans h_step_19852,
        fun m => ?_, by simpa [mvpolyDef_220, mvpoly_eval_eq_lem_36]⟩
      have hb : house (((mvpolyEvalDef_16 aux_sym_5294).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
        refine (coeff_le_of_number_field_mvpoly_lem hG (Real.exp_pos Λ).le h_step_46660 m).trans ?_
        rw [Real.exp_add]
        gcongr
        linarith [Real.add_one_le_exp (N : ℝ)]
      refine (aux_le_lem_2355 _ (by positivity) hb).trans ?_
      linarith [mul_le_mul_of_nonneg_right h_step_42282 (by linarith : 0 ≤ Y),
        le_mul_of_one_le_right N.cast_nonneg hY]
    · refine ⟨(mvpoly_le_lem_162 _).trans (by omega), fun m => ?_, ?_⟩
      · have hb : house (((mvpolyDef_220 aux_sym_5294 (Ideal.absNorm I : 𝓞 F) 1).coeff m : 𝓞 F) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          refine (mvpoly_coeff_le_of_number_field_lem_3 _ m).trans ?_
          have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          rw [Real.exp_add]
          linarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ Real.exp (finrank ℚ F * Y))]
        refine (aux_le_lem_2355 _ (by positivity) hb).trans ?_
        linarith
      · simp [mvpolyDef_220]
        linear_combination -hrel
  · refine (aux_le_lem_2355 _ (by positivity) h_step_20972).trans ?_
    linarith
  · fin_cases l
    · change aux_sym_349.aux_sym_2211 x ≤ 1 * _
      linarith
    · change aux_sym_349.aux_sym_2211 y ≤ (a : ℝ) * _
      have hb : house (y : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        rw [← Real.exp_nat_mul]
        calc (N : ℝ) * ((a * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by
              gcongr
              · linarith [Real.add_one_le_exp (N : ℝ)]
              · exact Real.add_one_le_exp _
          _ = _ := by simp only [← Real.exp_add]; ring_nf
      refine (aux_le_lem_2355 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact aux_le_lem_9041 ha' hY h_step_41788 (S := (a : ℝ) * N + finrank ℚ F + 2)
        (by nlinarith) (by positivity) aux_sym_9174
    · change aux_sym_349.aux_sym_2211 z ≤ 1 * _
      linarith
    · exact aux_le_lem_6375 (by linarith) aux_sym_5284 (aux_le_lem_2355 _ (by positivity) hu₁)
    · exact aux_le_lem_6375 (by linarith) (by linarith) (aux_le_lem_2355 _ (by positivity) hu₂)
  · change _ ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x)
    rw [aux_sym_2101]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653) h_step_21100
  · change aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) ≤ _
    rw [aux_sym_2101]
    exact (AuxNs3872.finrank_le_lem_39 x hx).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653)
  · simpa [hzx, mul_comm] using mvpoly_eval_ne_zero_lem_14 (of_mvpoly_lem_80 hG) (by exact_mod_cast hx) h₁

end aux_sym_4781.AuxNs6255
