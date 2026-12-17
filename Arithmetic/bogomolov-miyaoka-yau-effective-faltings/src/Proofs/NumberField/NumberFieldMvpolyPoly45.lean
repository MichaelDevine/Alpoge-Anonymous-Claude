import Proofs.NumberField.NumberFieldMvpolyPolyEq15
import Proofs.NumberField.NumberFieldPlaceFinrankLe27
import Proofs.Measure.MeasureNumberFieldPlace5
import Proofs.NumberField.NumberFieldPlaceFinrankLe33

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial Module aux_sym_5167.D.AuxNs6790

def auxDef_4872 (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

theorem aux_le_lem_10197 (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ auxDef_4872 a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ auxDef_4872 a N d ∧
    (d : ℝ) + 2 ≤ auxDef_4872 a N d ∧ (N : ℝ) + 1 ≤ auxDef_4872 a N d ∧
    (2 : ℝ) ≤ auxDef_4872 a N d := by
  have hK : (auxDef_4872 a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    unfold auxDef_4872; push_cast; ring
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set S : ℝ := (a : ℝ) * N + d + 2 with hS
  have hS2 : 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                         linarith
  have hSd : (d : ℝ) + 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                                   linarith
  have h_step_34918 : (N : ℝ) + 1 ≤ S := by linarith
  have aux_sym_6639 : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  rw [hK]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem aux_le_lem_8426 {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (aux_sym_6589 : v ≤ h + c * Y) : v ≤ 1 * (h + K * Y) := by
  have := mul_le_mul_of_nonneg_right hc hY
  linarith

theorem aux_le_lem_2526 {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (h_step_41788 : Λ ≤ Y) (h_step_44574 : N + a * N ≤ 2 * S)
    (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) : N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have h_step_33655 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  have hA : S ≤ a * Y * S := le_mul_of_one_le_left hS h_step_33655
  have hB : Y ≤ a * Y := le_mul_of_one_le_left (by linarith) ha
  have hC : a * Y * (2 * S + 3) ≤ a * Y * K := mul_le_mul_of_nonneg_left hK (by linarith)
  nlinarith

theorem aux_lem_11426 : numberFieldPlaceMvpolyDef_20 auxDef_4872 := by
  intro a N d F _ _ hd aux_sym_5294 s' t' Λ hΛ ha hN h_step_41516 aux_sym_4071 aux_sym_3145 h1t aux_sym_2202 aux_sym_4050
  subst hd
  have aux_sym_1538 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_step_6018 : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have h_step_22339 : aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by unfold aux_sym_5167.aux_sym_349.aux_sym_7133; linarith
  have h_step_41788 : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  generalize h_step_47949 : 1 + Λ + Real.log |(discr F : ℝ)| = Y at h_step_22339 h_step_6018 h_step_41788 ⊢
  have h_step_40752 : 1 ≤ Y := by rw [← h_step_47949]; linarith
  have h_step_33655 : 0 ≤ Y := by linarith
  obtain ⟨aux_sym_9174, aux_sym_5284, h_step_54158, h_step_42282, aux_sym_5555⟩ := aux_le_lem_10197 a N (finrank ℚ F) ha
  generalize h_step_23840 : (auxDef_4872 a N (finrank ℚ F) : ℝ) = K at aux_sym_9174 aux_sym_5284 h_step_54158 h_step_42282 aux_sym_5555 ⊢
  have h_step_16222 : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right aux_sym_5555 h_step_33655
  have hh : 0 ≤ aux_sym_4157.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_step_33162 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨z₀, x₀, hx0, hzx, h_step_13788, h_step_26775, -, h_step_21100, hm⟩ :=
    aux_sym_5167.F.aux_lem_4970 aux_sym_5167.F.aux_lem_23573 aux_sym_5167.F.aux_lem_19110 aux_sym_5167.F.aux_lem_7820 F t' (Real.log 2)
      h_step_33162 (fun w => by rw [Real.exp_log two_pos]; exact aux_sym_4050 w)
  generalize h_step_41540 : aux_sym_4157.ht t' = h at hh h_step_13788 h_step_26775 h_step_21100 ⊢
  have hxF : (x₀ : F) ≠ 0 := by exact_mod_cast hx0
  have hxh : house (x₀ : F) ≤ Real.exp (h + Y) :=
    (exp_le_lem_274 x₀).trans (Real.exp_le_exp.2 (by linarith))
  have h_step_20032 : house (z₀ : F) ≤ Real.exp (h + 2 * Y) :=
    (exp_le_lem_274 z₀).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z₀, x₀} with h_step_23368
  have hI : I ≠ ⊥ := by
    intro hbot
    have : x₀ ∈ I := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at this
    exact hx0 this
  have aux_sym_6640 : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.2 (fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))
  set m₀ : 𝓞 F := (Ideal.absNorm I : 𝓞 F) with h_step_51321
  have h_step_53586 : ((m₀ : 𝓞 F) : F) = (Ideal.absNorm I : F) := by simp [h_step_51321]
  have h_step_46008 : house ((m₀ : 𝓞 F) : F) = Ideal.absNorm I := by
    rw [h_step_53586]
    have := house_intCast (K := F) (Ideal.absNorm I : ℤ)
    simpa using this
  have h_step_49554 : (finrank ℚ F : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ finrank ℚ F * Y := mul_le_mul_of_nonneg_left h_step_22339 aux_sym_6653
  have h_step_20972 : house ((m₀ : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [h_step_46008]
    have hpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast aux_sym_6640
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (hm.trans h_step_49554)
  have h_step_2257 : m₀ ≠ 0 := by
    intro h0
    have := congrArg (fun w : 𝓞 F => (w : F)) h0
    simp only [h_step_53586, map_zero] at this
    have aux_sym_8036 : (Ideal.absNorm I : F) ≠ 0 := by exact_mod_cast (show Ideal.absNorm I ≠ 0 by omega)
    exact aux_sym_8036 (by simpa using this)
  have hN1 := aux_sym_5167.F.NumberFieldFinrankNs4.aux_le_lem_6866 x₀ hx0
  have h_step_42499 : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x₀ : ℤ) : ℝ)| := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ h_step_21100)
    have e : (finrank ℚ F : ℝ) * (h - Real.log 2) = finrank ℚ F * h - finrank ℚ F * Real.log 2 := by ring
    have := mul_le_mul_of_nonneg_left h_step_11388 aux_sym_6653
    linarith
  obtain ⟨u₁, aux_sym_2424, hrel, hu₂, hu₁⟩ := finrank_exp_le_of_ideal_lem x₀ z₀ m₀ hx0 hh h_step_6018 hxh h_step_20032 h_step_20972 h_step_42499
    (Ideal.absNorm_mem I)
  have hM : (1 : ℝ) ≤ Real.exp (h + 2 * Y) := Real.one_le_exp (by linarith)
  obtain ⟨y, aux_sym_8175, hy0, hyh⟩ := mvpoly_exp_eq_zero_of_number_field_lem h_step_41516 (by omega) aux_sym_4071 aux_sym_2202 x₀ z₀ hzx hM
    (hxh.trans (Real.exp_le_exp.2 (by linarith))) h_step_20032
  have aux_sym_10693 : a * N ≤ aux_sym_1615 a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ aux_decl_457 a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (aux_decl_457 a N)]
  have h_step_19852 : aux_sym_1615 a N ≤ aux_sym_825 a N (finrank ℚ F) := by
    unfold aux_sym_825
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h_step_16179 : 2 ≤ aux_sym_825 a N (finrank ℚ F) := by
    have : 2 ≤ a * N := by nlinarith
    omega
  have aux_sym_2101 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x₀) = aux_sym_5167.F.aux_sym_4393 x₀ := by
    unfold aux_sym_5167.aux_sym_17 aux_sym_5167.F.aux_sym_4393
    rw [max_eq_right hN1]
  have h_step_51460 : Real.log 2 ≤ K * Y := by linarith
  refine ⟨m₀, ![x₀, y, z₀, u₁, aux_sym_2424], fun i => ?_, ?_, fun l => ?_, ?_, ?_, h_step_2257, hx0, ?_⟩
  · fin_cases i
    · refine ⟨(mvpoly_le_lem_230 ha h_step_41516).trans (aux_sym_10693.trans h_step_19852), fun m => ?_, ?_⟩
      · have hc : ∀ i m, house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := by
          intro i m
          have h1 := aux_sym_4071 i m
          rw [Real.log_le_iff_le_exp (by positivity)] at h1
          exact (le_max_right _ _).trans h1
        have hb := coeff_le_of_number_field_mvpoly_lem h_step_41516 (Real.exp_pos Λ).le hc m
        have hb' : house (((auxDef_1973 aux_sym_5294).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
          refine hb.trans ?_
          rw [Real.exp_add]
          gcongr
          linarith [Real.add_one_le_exp (N : ℝ)]
        refine (aux_le_lem_2355 _ (by positivity) hb').trans ?_
        have h_step_21492 : (N : ℝ) ≤ N * Y := le_mul_of_one_le_right (by positivity) h_step_40752
        have aux_sym_1206 : ((N : ℝ) + 1) * Y ≤ K * Y := mul_le_mul_of_nonneg_right h_step_42282 h_step_33655
        have e : ((N : ℝ) + 1) * Y = N * Y + Y := by ring
        linarith
      · show MvPolynomial.eval _ (auxDef_1973 aux_sym_5294) = 0
        rw [mvpoly_eval_eq_lem_36]
        exact hy0
    · refine ⟨?_, fun m => ?_, ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · have h_step_40395 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
        have h_step_26865 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
            𝓞 F)) : F) ≤ 1 := by
          intro i j
          classical
          rw [MvPolynomial.coeff_X_mul']
          split_ifs
          · rw [MvPolynomial.coeff_X']
            split_ifs
            · simpa using h_step_40395.le
            · simp [NumberField.house]
          · simp [NumberField.house]
        have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            house ((m₀ : 𝓞 F) : F) := by
          classical
          rw [MvPolynomial.coeff_C]
          split_ifs
          · exact le_rfl
          · simp [NumberField.house, house_nonneg]
        have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
            MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
          push_cast
          have aux_sym_7858 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have e0 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          have aux_sym_755 : 3 * Real.exp (finrank ℚ F * Y) ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) :=
            mul_le_mul_of_nonneg_right aux_sym_7858 (Real.exp_pos _).le
          calc _ ≤ house _ + house _ + house _ := by
                refine (aux_le_lem_9123 _ _).trans ?_
                gcongr
                exact aux_le_lem_9123 _ _
            _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, h_step_26865 3 0, h_step_26865 4 2]
            _ ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) := by linarith
            _ = Real.exp (finrank ℚ F * Y + 2) := by rw [← Real.exp_add, add_comm]
        show aux_sym_5167.aux_sym_349.aux_sym_2211 _ ≤ _
        refine (aux_le_lem_2355 _ (by positivity) hb).trans ?_
        have := mul_le_mul_of_nonneg_right h_step_54158 h_step_33655
        have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
        linarith
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination -hrel
  · refine (aux_le_lem_2355 _ (by positivity) h_step_20972).trans ?_
    have := mul_le_mul_of_nonneg_right h_step_54158 h_step_33655
    have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
    linarith
  · fin_cases l
    · show aux_sym_5167.aux_sym_349.aux_sym_2211 x₀ ≤ 1 * _
      linarith
    · show aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ (a : ℝ) * _
      have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
        have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
        have aux_sym_7858 : Real.exp (h + 2 * Y) ^ a = Real.exp (a * (h + 2 * Y)) := (Real.exp_nat_mul _ _).symm
        rw [aux_sym_7858]
        calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      refine (aux_le_lem_2355 _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
      exact aux_le_lem_2526 ha' h_step_40752 h_step_41788 (S := (a : ℝ) * N + finrank ℚ F + 2) (by linarith) (by positivity) aux_sym_9174
    · show aux_sym_5167.aux_sym_349.aux_sym_2211 z₀ ≤ 1 * _
      linarith
    · show aux_sym_5167.aux_sym_349.aux_sym_2211 u₁ ≤ 1 * _
      exact aux_le_lem_8426 h_step_33655 aux_sym_5284 (aux_le_lem_2355 _ (by positivity) hu₁)
    · show aux_sym_5167.aux_sym_349.aux_sym_2211 aux_sym_2424 ≤ 1 * _
      exact aux_le_lem_8426 h_step_33655 (by linarith) (aux_le_lem_2355 _ (by positivity) hu₂)
  · show _ ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x₀)
    rw [aux_sym_2101]
    refine le_trans ?_ h_step_21100
    exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653
  · show aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x₀) ≤ _
    rw [aux_sym_2101]
    refine (aux_sym_5167.F.NumberFieldFinrankNs4.finrank_le_lem_53 x₀ hx0).2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653
  · have hΔ := mvpoly_eval_ne_zero_lem_14 (of_mvpoly_lem_80 h_step_41516) hxF h1t
    have hz : (x₀ : F) * t' = (z₀ : F) := by rw [hzx, mul_comm]
    rw [hz] at hΔ
    exact hΔ

end aux_sym_5167.D
