import Proofs.MatrixLinear.AllDegreesFormMatrixLinearEqPart6
import Proofs.MatrixLinear.AllDegreesFormNormSumEqPart2
import Proofs.MatrixLinear.AllDegreesFormSumLe830Part2
import Proofs.MatrixLinear.AllDegreesFormInfPlaceNormPart3

namespace Arithmetic2.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module InnerProductSpace
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem norm_le_lem_1156 (x : F) : house x ≤ ‖infPlaceNormSumDef F 1 x‖ := by
  have h := inf_place_prop_of_norm_lem F 1 x
  unfold house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (infPlaceNormSumDef F 1 x))).2 fun σ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h]
  simpa using Finset.single_le_sum (f := fun w : InfinitePlace F => (w x) ^ 2)
      (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (InfinitePlace.mk σ))

private theorem finrank_norm_le_lem_2 (x : F) : ‖infPlaceNormSumDef F 1 x‖ ≤ finrank ℚ F * house x := by
  have h := inf_place_prop_of_norm_lem F 1 x
  have hc : (Fintype.card (InfinitePlace F) : ℝ) ≤ finrank ℚ F := by
    rw [← Embeddings.card F ℂ]
    exact_mod_cast Fintype.card_le_of_surjective _ fun w : InfinitePlace F =>
        ⟨w.embedding, w.mk_embedding⟩
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs : ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2 ≤
      (finrank ℚ F * house x) ^ 2 := by
    calc ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2
        ≤ ∑ _w : InfinitePlace F, house x ^ 2 := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Pi.one_apply, div_one, ← w.norm_embedding_eq]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_embedding_le_house x _) 2
      _ = Fintype.card (InfinitePlace F) * house x ^ 2 := by simp
      _ ≤ (finrank ℚ F * house x) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hc.trans (le_self_pow₀ hd two_ne_zero)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity [house_nonneg x]) two_ne_zero).1
      (h ▸ hs)

private theorem matrix_linear_le_lem_1738 (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2)) ≤
      Real.exp (4 * (1 + Real.log d) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hc : (Nat.clog 2 d : ℝ) ≤ 1 + 2 * Real.log d := by
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · have h : ((2 : ℝ) ^ (Nat.clog 2 d).pred) < d := by
        exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num) h1
      have h' := Real.log_lt_log (by positivity) h
      rw [Real.log_pow] at h'
      have h2 := Real.log_two_gt_d9
      have h3 : (Nat.clog 2 d : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) + 1 := by
        exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : Nat.clog 2 d ≤ (Nat.clog 2 d).pred + 1)
      have h4 : (0 : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) := Nat.cast_nonneg _
      nlinarith
    · obtain rfl : d = 1 := by omega
      simp
  have deriv_coeff_nat_deg_le_lem_6 : (d : ℝ) ^ Nat.clog 2 d = Real.exp (Nat.clog 2 d * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hd']
  rw [deriv_coeff_nat_deg_le_lem_6]
  nth_rewrite 1 [← Real.exp_log hd']
  nth_rewrite 2 [← Real.exp_log hd']
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hc hl]

theorem matrix_linear_eq_lem_10748 : MatrixLinearStruct174 := by
  intro F _ _
  set d := finrank ℚ F with h_abs_hyp_130
  have hd : 0 < d := Module.finrank_pos
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let ψ : 𝓞 F →+ euclidean.mixedSpace F :=
      (infPlaceNormSumDef F 1).comp (algebraMap (𝓞 F) F).toAddMonoidHom
  have matrix_linear_le_lem_796 : ∀ a : 𝓞 F, a ≠ 0 → 1 ≤ ‖ψ a‖ := fun a ha =>
    (one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe a) (by simpa using ha)).trans
        (norm_le_lem_1156 _)
  have hinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun a h => by
    by_contra ha
    have h1 := matrix_linear_le_lem_796 a ha
    rw [h, norm_zero] at h1
    linarith
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin d :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (integralBasis F)).symm
  let v := (RingOfIntegers.basis F).reindex e
  have h_le_hyp_120 : (fun i => algebraMap (𝓞 F) F (v i)) = (integralBasis F).reindex e := by
    funext i
    simp [v, integralBasis_apply]
  have core_arithmetic_eq_lem_15176 : LinearIndependent ℝ (ψ ∘ v) :=
    lin_indep_eq_of_inf_place_lem_2 F 1 (fun _ => one_ne_zero) _
        (h_le_hyp_120 ▸ ((integralBasis F).reindex e).linearIndependent)
  obtain ⟨b, hb, h_mem_hyp_2074, h_step_hyp_56120⟩ := abs_eq_lem_1074 _ d (ψ ∘ v) core_arithmetic_eq_lem_15176
  have hrange : Submodule.span ℤ (Set.range b) ≤ LinearMap.range ψ.toIntLinearMap := by
    rw [h_mem_hyp_2074, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  have mvpoly_poly_ideal_exists_lem_42 : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ d * Real.exp (discrFinrankLogDef_4 F) := by
    refine matrix_linear_lt_lem_184 _ d b _ hb h_step_hyp_56120 fun y _ hy h_sum_hyp_218 => ?_
    have hsub : Submodule.span ℤ (infPlaceNormSumDef F 1 '' ((1 : FractionalIdeal (𝓞 F)⁰ F) : Set F)) ≤
        Submodule.span ℤ (Set.range b) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).1 hx
      rw [h_mem_hyp_2074]
      change ψ a ∈ _
      rw [← v.sum_repr a, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_zsmul]
        exact zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := ⇑ψ ∘ ⇑v) i)) _
    have h := ideal_norm_ideal_le_of_inf_place_lem_2 F 1 one_ne_zero 1 (fun _ => one_pos) y hy fun x hx =>
        h_sum_hyp_218 x (hsub hx)
    have hD : 0 < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, FractionalIdeal.absNorm_one,
        Rat.cast_one, one_mul] at h
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero hD.ne', Real.log_one,
        zero_sub,
      neg_mul, ← div_eq_mul_inv, ← discrFinrankLogDef_4] at h
    have hs : 1 ≤ √(finrank ℚ F : ℝ) := Real.one_le_sqrt.2 core_arithmetic_eq_lem_3242
    have he := Real.exp_pos (-discrFinrankLogDef_4 F)
    calc (1 : ℝ) = Real.exp (discrFinrankLogDef_4 F) * Real.exp (-discrFinrankLogDef_4 F) := by
          rw [← Real.exp_add]; simp
      _ ≤ Real.exp (discrFinrankLogDef_4 F) * ‖y‖ := by gcongr; nlinarith
  have hΛ : 1 ≤ Real.exp (Real.log d * (1 + Real.log d / 2)) :=
    Real.one_le_exp (mul_nonneg (Real.log_nonneg core_arithmetic_eq_lem_3242) (by linarith [Real.log_nonneg core_arithmetic_eq_lem_3242]))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k, 1 / Real.exp (Real.log d * (1 + Real.log d / 2)) ≤ ‖gramSchmidt ℝ b k‖ := by
    intro k
    have h0 := gramSchmidt_def'' ℝ b ⟨0, hd⟩
    rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
        (Nat.not_lt_zero _), add_zero]
      at h0
    obtain ⟨a, ha⟩ := hrange (Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hb.ne_zero ⟨0, hd⟩ (by rw [← ha, map_zero])
    have h1 : 1 ≤ ‖gramSchmidt ℝ b ⟨0, hd⟩‖ := by
      rw [← h0, ← ha]
      exact matrix_linear_le_lem_796 a ha0
    have h2 := matrix_linear_eq_lem_8628 _ d b hb h_step_hyp_56120 ⟨0, hd⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_comm (‖gramSchmidt ℝ b k‖) (Real.exp (Real.log d * (1 + Real.log d / 2)))]
  obtain ⟨U, hU, artin_galois_le_lem_3434, h_step_hyp_46074⟩ := matrix_norm_abs_le_lem_4 b (by positivity) mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
  obtain ⟨ω, hω⟩ := sum_eq_of_lin_indep_submodule_lem_6 ψ hinj v b hb h_mem_hyp_2074 U hU
  have hS := matrix_linear_le_lem_1738 d hd
  have hK : (0 : ℝ) ≤ (d : ℝ) ^ Nat.clog 2 d := by positivity
  refine ⟨ω, fun j => ?_, fun a i => ?_⟩
  · have h := (norm_le_lem_1156 _).trans ((le_of_eq (congrArg norm (hω j))).trans (artin_galois_le_lem_3434 j))
    calc house (algebraMap (𝓞 F) F (ω j)) ≤
          d * (d : ℝ) ^ Nat.clog 2 d * (d * Real.exp (discrFinrankLogDef_4 F)) := h
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d) * 1 * Real.exp (discrFinrankLogDef_4 F) := by ring
      _ ≤ (d * d * (d : ℝ) ^ Nat.clog 2 d) * Real.exp (Real.log d * (1 + Real.log d / 2)) *
            Real.exp (discrFinrankLogDef_4 F) := by gcongr
      _ ≤ finrankLogExpDef F * Real.exp (discrFinrankLogDef_4 F) := by gcongr; exact hS
  · have hsum : ∑ k, (ω.repr a k : ℝ) • ∑ j, (U k j : ℝ) • b j = ψ a := by
      conv_rhs => rw [← ω.sum_repr a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, hω k, Int.cast_smul_eq_zsmul]
    have h := h_step_hyp_46074 (fun k => (ω.repr a k : ℝ)) i
    rw [hsum] at h
    have hn := finrank_norm_le_lem_2 (algebraMap (𝓞 F) F a)
    rw [← h_abs_hyp_130] at hn
    change ‖ψ a‖ ≤ _ at hn
    have hh := house_nonneg (algebraMap (𝓞 F) F a)
    calc |(ω.repr a i : ℝ)| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖ψ a‖ /
          (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := h
      _ ≤ d * (d : ℝ) ^ Nat.clog 2 d * (d * house (algebraMap (𝓞 F) F a)) /
            (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := by gcongr
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2))) *
            house (algebraMap (𝓞 F) F a) := by field_simp
      _ ≤ finrankLogExpDef F * house (algebraMap (𝓞 F) F a) := by gcongr; exact hS

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma matrix_linear_eq_zero_lem_972 {d : ℕ} (b : Fin d → E) (i : Fin d) {z : E}
    (hz : z ∈ span ℝ (b '' Set.Iio i)) : ⟪gramSchmidt ℝ b i, z⟫_ℝ = 0 := by
  rw [← span_gramSchmidt_Iio] at hz
  have hle : span ℝ (gramSchmidt ℝ b '' Set.Iio i) ≤ (ℝ ∙ gramSchmidt ℝ b i)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
      (gramSchmidt_orthogonal ℝ b (ne_of_gt hj))
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hz)

private lemma matrix_linear_mem_lem_1984 {d : ℕ} (b : Fin d → E) (i : Fin d) :
    b i - gramSchmidt ℝ b i ∈ span ℝ (b '' Set.Iio i) := by
  rw [← span_gramSchmidt_Iio, sub_eq_of_eq_add' (gramSchmidt_def'' ℝ b i)]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (subset_span ⟨j, ?_, rfl⟩)
  simpa using hj

private lemma norm_abs_sum_exists_lem_2 {d : ℕ} (b : Fin d → E) (k : ℕ) :
    ∀ y ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}), ∃ x ∈ span ℤ (b '' {j : Fin d | (j : ℕ) < k}),
      ‖y - x‖ ^ 2 ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin d => (j : ℕ) < k),
        ‖gramSchmidt ℝ b j‖ ^ 2) / 4 := by
  induction k with
  | zero =>
    intro y hy
    have hy0 : y = 0 := by simpa using hy
    exact ⟨0, zero_mem _, by simp [hy0]⟩
  | succ k ih =>
    by_cases hk : k < d
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, (i : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
      have h_closed_hyp_32 : {j : Fin d | (j : ℕ) < k + 1} = insert i {j : Fin d | (j : ℕ) < k} := by
        ext j; simp [Fin.ext_iff, hi]; omega
      have h_abs_lt_hyp_26 : {j : Fin d | (j : ℕ) < k} = Set.Iio i := by
        ext j; simp [Fin.lt_def, hi]
      have hfin : Finset.univ.filter (fun j : Fin d => (j : ℕ) < k + 1) =
          insert i (Finset.univ.filter (fun j : Fin d => (j : ℕ) < k)) := by
        ext j; simp [Fin.ext_iff, hi]; omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin d => (j : ℕ) < k) := by simp [hi]
      intro y hy
      rw [h_closed_hyp_32, Set.image_insert_eq, Submodule.mem_span_insert] at hy
      obtain ⟨a, w, hw, rfl⟩ := hy
      set v := gramSchmidt ℝ b i with core_arithmetic_eq_lem_15176
      set m := round a with hm
      have hbv : b i - v ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) :=
          h_abs_lt_hyp_26 ▸ matrix_linear_mem_lem_1984 b i
      have hu : w + (a - m) • (b i - v) ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) :=
        add_mem hw (smul_mem _ _ hbv)
      obtain ⟨x, hx, hle⟩ := ih _ hu
      refine ⟨m • b i + x, ?_, ?_⟩
      · rw [h_closed_hyp_32, Set.image_insert_eq, Submodule.mem_span_insert]
        exact ⟨m, x, hx, rfl⟩
      · have hxR : x ∈ span ℝ (b '' {j : Fin d | (j : ℕ) < k}) :=
          Submodule.span_le_restrictScalars ℤ ℝ _ hx
        have h_step_hyp_7524 : ⟪w + (a - m) • (b i - v) - x, (a - m) • v⟫_ℝ = 0 := by
          rw [real_inner_comm, real_inner_smul_left, core_arithmetic_eq_lem_15176,
            matrix_linear_eq_zero_lem_972 b i (h_abs_lt_hyp_26 ▸ sub_mem hu hxR), mul_zero]
        have heq : a • b i + w - (m • b i + x) = (w + (a - m) • (b i - v) - x) + (a - m) • v := by
          rw [← Int.cast_smul_eq_zsmul ℝ m (b i)]
          module
        have ha : (a - m) ^ 2 ≤ 1 / 4 := by
          have h1 := abs_sub_round a
          rw [← hm] at h1
          nlinarith [abs_nonneg (a - m), sq_abs (a - m)]
        have hsq : |a - m| * ‖v‖ * (|a - m| * ‖v‖) = (a - m) ^ 2 * ‖v‖ ^ 2 := by
          rw [← sq_abs (a - m)]; ring
        rw [heq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real h_step_hyp_7524, hfin, Finset.sum_insert hnot,
          norm_smul, Real.norm_eq_abs, hsq]
        nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)]
    · have h_closed_hyp_32 : {j : Fin d | (j : ℕ) < k + 1} = {j : Fin d | (j : ℕ) < k} := by
        ext j; have := j.isLt; simp; omega
      have hfin : Finset.univ.filter (fun j : Fin d => (j : ℕ) < k + 1) =
          Finset.univ.filter (fun j : Fin d => (j : ℕ) < k) := by
        ext j; have := j.isLt; simp; omega
      rw [h_closed_hyp_32, hfin]
      exact ih

end

theorem abs_lt_lem_392 : LinIndepSubmoduleMatrixStruct := by
  intro E _ _ d b _ y hy
  have hS : {j : Fin d | (j : ℕ) < d} = Set.univ := by ext j; simp
  have hF : Finset.univ.filter (fun j : Fin d => (j : ℕ) < d) = Finset.univ := by
    ext j; simp
  have h := norm_abs_sum_exists_lem_2 b d y (by rwa [hS, Set.image_univ])
  rwa [hS, Set.image_univ, hF] at h

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_exists_of_lin_indep_lem {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (ρ : ℝ)
    (hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → IsSubmoduleExistsPred112 (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) :
    ∀ x ∈ span ℝ (Set.range b), ∃ u ∈ span ℤ (Set.range b), ‖x - u‖ ≤ d * √d * ρ / 2 := by
  intro x hx
  obtain ⟨b', hb', h_submodule_hyp_52, h_ne_hyp_420⟩ := abs_eq_lem_1074 E d b hb
  have h_step_hyp_54386 : span ℝ (Set.range b') = span ℝ (Set.range b) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), h_submodule_hyp_52, Submodule.span_span_of_tower]
  have h_le_hyp_10960 : ∀ y ∈ span ℝ (Set.range b'), y ≠ 0 → IsSubmoduleExistsPred112 (span ℤ (Set.range b')) y → 1 ≤
      ρ * ‖y‖ := by
    rw [h_step_hyp_54386, h_submodule_hyp_52]
    exact hρ
  have hgs := matrix_linear_lt_lem_184 E d b' ρ hb' h_ne_hyp_420 h_le_hyp_10960
  obtain ⟨u, hu, hxu⟩ := abs_lt_lem_392 E d b' hb' x (by rw [h_step_hyp_54386]; exact hx)
  refine ⟨u, by rw [← h_submodule_hyp_52]; exact hu, ?_⟩
  have hc : 0 ≤ (d : ℝ) * ρ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (norm_nonneg _).trans (hgs ⟨0, hd⟩)
  have hsum : ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ d * ((d : ℝ) * ρ) ^ 2 := by
    calc ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ ∑ _i : Fin d, ((d : ℝ) * ρ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgs i) 2
      _ = d * ((d : ℝ) * ρ) ^ 2 := by simp
  have hR : 0 ≤ (d : ℝ) * √d * ρ / 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hc]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero]
  have hsq : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  calc ‖x - u‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2) / 4 := hxu
    _ ≤ d * ((d : ℝ) * ρ) ^ 2 / 4 := by gcongr
    _ = ((d : ℝ) * √d * ρ / 2) ^ 2 := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring

end Arithmetic2.AllDegreesForm

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open scoped nonZeroDivisors Classical

variable {F : Type} [Field F] [NumberField F]

private def IsInfPlaceNormInfPlaceLePred (N : InfinitePlace F → ℝ) : mixedSpace F →ₗ[ℝ] euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ ((fun w ↦ (N w.1)⁻¹, fun w ↦ ((N w.1)⁻¹ : ℂ)) : mixedSpace F)

private lemma norm_le_of_inf_place_lem_6 {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (w : InfinitePlace F)
    (x : mixedSpace F) : normAtPlace w x ≤ N w * ‖IsInfPlaceNormInfPlaceLePred N x‖ := by
  have hw := hN w
  rw [← div_le_iff₀' hw]
  by_cases hr : IsReal w
  · calc normAtPlace w x / N w = ‖(IsInfPlaceNormInfPlaceLePred N x).fst ⟨w, hr⟩‖ := by
          rw [normAtPlace_apply_of_isReal hr]
          simp [IsInfPlaceNormInfPlaceLePred, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(IsInfPlaceNormInfPlaceLePred N x).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖IsInfPlaceNormInfPlaceLePred N x‖ := WithLp.norm_fst_le (x := IsInfPlaceNormInfPlaceLePred N x)
  · have hc := not_isReal_iff_isComplex.mp hr
    calc normAtPlace w x / N w = ‖(IsInfPlaceNormInfPlaceLePred N x).snd ⟨w, hc⟩‖ := by
          rw [normAtPlace_apply_of_isComplex hc]
          simp [IsInfPlaceNormInfPlaceLePred, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(IsInfPlaceNormInfPlaceLePred N x).snd‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖IsInfPlaceNormInfPlaceLePred N x‖ := WithLp.norm_snd_le (x := IsInfPlaceNormInfPlaceLePred N x)

private lemma finrank_card_eq_of_ideal_lem_2 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = finrank ℚ F :=
  (finrank_eq_card_basis (basisOfFractionalIdeal F I)).symm

private def IsIdealDiscrFinrankLePred (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Basis (Fin (finrank ℚ F)) ℚ F :=
  (basisOfFractionalIdeal F I).reindex (Fintype.equivFinOfCardEq (finrank_card_eq_of_ideal_lem_2 I))

private lemma discr_finrank_exp_le_lem_2 {a P : ℝ} (ha : 0 < a) (hP : a ≤ P) :
    Real.exp (-discrFinrankLogDef_4 F) ≤ (P / (a * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ := by
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h1 : Real.exp (-discrFinrankLogDef_4 F) = |(discr F : ℝ)|⁻¹ ^ (finrank ℚ F : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD), Real.log_inv, discrFinrankLogDef_4]
    congr 1; ring
  rw [h1]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hD.le) ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc |(discr F : ℝ)|⁻¹ * (a * |(discr F : ℝ)|) = a := by field_simp
    _ ≤ P := hP

private theorem ideal_exists_of_inf_place_ideal_norm_lem (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : InfinitePlace F → ℝ}
    (hN : ∀ w, 0 < N w)
    (hnorm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult)
    (x : mixedSpace F) : ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w,
      normAtPlace w (x - mixedEmbedding F u) ≤ finrankExpDef_4 F * N w := by
  set d := finrank ℚ F
  set l := discrFinrankLogDef_4 F
  set b : Fin d → euclidean.mixedSpace F := fun i ↦ infPlaceNormSumDef F N (IsIdealDiscrFinrankLePred I i)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr finrank_pos
  have artin_galois_eq_lem_3870 : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.exp_pos l
  have hli : LinearIndependent ℝ b :=
    lin_indep_eq_of_inf_place_lem_2 F N (fun w ↦ (hN w).ne') _ (IsIdealDiscrFinrankLePred I).linearIndependent
  have h_mem_hyp_2074 : span ℤ (Set.range b) =
      (span ℤ (Set.range (IsIdealDiscrFinrankLePred I))).map (infPlaceNormSumDef F N).toIntLinearMap := by
    rw [← span_image, ← Set.range_comp]; rfl
  have hsub : infPlaceNormSumDef F N '' (I : Set F) ⊆ span ℤ (Set.range b) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [h_mem_hyp_2074]
    refine mem_map_of_mem ?_
    rw [IsIdealDiscrFinrankLePred, Basis.range_reindex]
    exact (mem_span_basisOfFractionalIdeal F).mpr hu
  have hI0 : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    have h0 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  set ρ := Real.exp l / √(d : ℝ)
  have hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → IsSubmoduleExistsPred112 (span ℤ (Set.range b)) y → 1 ≤
      ρ * ‖y‖ := by
    intro y _ hy0 h_step_hyp_37684
    have h_step_hyp_46560 : IsSubmoduleExistsPred112 (span ℤ (infPlaceNormSumDef F N '' (I : Set F))) y :=
      fun z hz ↦ h_step_hyp_37684 z (span_le.mpr hsub hz)
    have key := ideal_norm_ideal_le_of_inf_place_lem_2 F I (Units.ne_zero I) N hN y hy0 h_step_hyp_46560
    have matrix_linear_eq_lem_5150 := discr_finrank_exp_le_lem_2 (F := F) hI0 hnorm
    calc (1 : ℝ) = ρ * (√(d : ℝ) * Real.exp (-l)) := by
          simp only [ρ, Real.exp_neg]; field_simp
      _ ≤ ρ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by positivity)
          exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 artin_galois_eq_lem_3870.le
  have hx : IsInfPlaceNormInfPlaceLePred N x ∈ span ℝ (Set.range b) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, euclidean.finrank])]
    exact mem_top
  obtain ⟨v, core_arithmetic_eq_lem_15176, hxv⟩ := norm_exists_of_lin_indep_lem _ hli ρ hρ _ hx
  rw [h_mem_hyp_2074] at core_arithmetic_eq_lem_15176
  obtain ⟨z, hz, rfl⟩ := core_arithmetic_eq_lem_15176
  rw [IsIdealDiscrFinrankLePred, Basis.range_reindex] at hz
  refine ⟨z, (mem_span_basisOfFractionalIdeal F).mp hz, fun w ↦ ?_⟩
  have hw := hN w
  have h_norm_hyp_114 : ‖IsInfPlaceNormInfPlaceLePred N (x - mixedEmbedding F z)‖ ≤ d * √(d : ℝ) * ρ / 2 := by
    rw [map_sub]; exact hxv
  have hr : (d : ℝ) * √(d : ℝ) * ρ / 2 = d * Real.exp l / 2 := by simp only [ρ]; field_simp
  have hc : (d : ℝ) * Real.exp l / 2 ≤ finrankExpDef_4 F := by
    have h1 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    have h3 : 0 ≤ (d : ℝ) * Real.exp l := by positivity
    rw [finrankExpDef_4]
    show (d : ℝ) * Real.exp l / 2 ≤ 2 * (d : ℝ) ^ 2 * Real.exp l
    linarith
  calc normAtPlace w (x - mixedEmbedding F z) ≤ N w * ‖IsInfPlaceNormInfPlaceLePred N (x - mixedEmbedding F z)‖ :=
        norm_le_of_inf_place_lem_6 hN w _
    _ ≤ N w * (d * √(d : ℝ) * ρ / 2) := mul_le_mul_of_nonneg_left h_norm_hyp_114 hw.le
    _ ≤ finrankExpDef_4 F * N w := by rw [hr, mul_comm]; exact mul_le_mul_of_nonneg_right hc hw.le

theorem matrix_linear_eq_lem_11342 : InfPlaceIdealNormIdealStruct10 := by
  intro F _ _ I N hI hN hnorm x
  exact ideal_exists_of_inf_place_ideal_norm_lem (Units.mk0 I hI) hN hnorm x

end Arithmetic2.AllDegreesForm

end

namespace Arithmetic2.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding

private lemma finrank_lt_lem_68 (F : Type) [Field F] [NumberField F] : 0 < finrankExpDef_4 F := by
  unfold finrankExpDef_4
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

theorem core_arithmetic_eq_lem_23668 : InfPlaceIdealNormIdealStruct18 := by
  intro F _ _ I N hI hN hnorm
  set μ := finrankExpDef_4 F
  have hμ : 0 < μ := finrank_lt_lem_68 F
  obtain ⟨u, hu, h_eq_hyp_3334⟩ := matrix_linear_eq_lem_11342 F I N hI hN hnorm
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
  refine ⟨u, hu, fun w => ?_⟩
  have hx : normAtPlace w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w)) = 2 * μ * N w :=
    normAtPlace_mixedSpaceOfRealSpace (by have := hN w; positivity)
  have hu' : normAtPlace w (mixedEmbedding F u) = w u := normAtPlace_apply w u
  have h1 := normAtPlace_add_le w
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u) (mixedEmbedding F u)
  have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
    (-(mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u))
  rw [sub_add_cancel, hx, hu'] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
  have := h_eq_hyp_3334 w
  constructor <;> linarith

end Arithmetic2.AllDegreesForm

namespace Arithmetic2.AllDegreesForm
open NumberField Module

theorem witt_subspace_ne_zero_lem_8 : InfPlaceStruct2 := by
  intro F _ _ a u hu
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F,
      w (u : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_3334⟩ := matrix_linear_eq_lem_11342 F I (fun w => w (u : F)) hI0 hN hnorm
      (mixedEmbedding F (a : F))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp core_arithmetic_eq_lem_15176
  refine ⟨c, fun w => ?_⟩
  have h := h_eq_hyp_3334 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  simpa [Algebra.smul_def] using h

end Arithmetic2.AllDegreesForm
