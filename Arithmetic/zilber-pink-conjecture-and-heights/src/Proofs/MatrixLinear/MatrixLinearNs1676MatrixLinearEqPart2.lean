import Proofs.MatrixLinear.MatrixLinearNs1676MatrixIff52
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearNs1018
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open scoped BoundedContinuousFunction
theorem matrix_linear_eq_lem_10512 : CombinatoricsGraphNs1064.IsDiffAbsExistsPred → CoreArithmeticNs3740.MatrixLinearNs2684 → MatrixLinearNs2580 → MatrixLinearNs1018 → ArtinGaloisNs298 → MatrixLinearNs1680 := by
  intro h_step_hyp_47220 h_step_hyp_11368 h_step_hyp_49192 h_le_hyp_4390 h_step_hyp_60874 η hη D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨coreArithmeticDef_2748, core_arithmetic_exists_lem_776, -, hA⟩ := h_step_hyp_49192 η hη D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨artinGaloisDef_1328, h_step_hyp_36816, -, hL⟩ := h_le_hyp_4390 D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨matrixDef_390, hM⟩ := h_step_hyp_11368 D₀ h_eq_hyp_4572.matrix_linear_eq_lem_14106.1 n
  obtain ⟨c, h_step_hyp_61688, prop_fld_2202, hc⟩ := PureShimuraBounds.CoreArithmeticNs3752.core_arithmetic_eq_lem_6160 <| show ∃ c : ℕ, coreArithmeticDef_2748 ≤ c ∧ artinGaloisDef_1328 ≤ c ∧ 3 * (coreArithmeticDef_2748 + (artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748) +
      2 * (5 ^ coreArithmeticDef_2748 * 3 ^ ((artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748) * ((artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748 + 1).factorial) + 1 ≤ c from
    ⟨3 * (coreArithmeticDef_2748 + (artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748) + 2 * (5 ^ coreArithmeticDef_2748 * 3 ^ ((artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748) *
      ((artinGaloisDef_1328 + (matrixDef_390 + n + 1)) * coreArithmeticDef_2748 + 1).factorial) + 1 + coreArithmeticDef_2748 + artinGaloisDef_1328, by omega, by omega, by omega⟩
  refine ⟨c, (), trivial, ?_⟩
  intro D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 Γ Y B h_step_hyp_5480 k k₀ N z f hk hk₀ hB h_step_hyp_60506 hf
  have hΓ : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 := h_step_hyp_5480.1
  obtain ⟨-, -, -, -, C₁, c₁, hgr, -⟩ := h_step_hyp_47220 D
  have h_step_hyp_9926 : ∀ y ∈ D.X, 0 < matrixMatrixDef_4 D y := fun y hy => (hgr y hy).1
  have hc1 : 1 ≤ c := by omega
  have det_eq_lem_132 : 2 ≤ X + Y + 2 := by omega
  have h_step_hyp_60864 : c < 2 ^ c := Nat.lt_two_pow_self
  have h_card_eq_hyp_30 : 2 ^ c ≤ (X + Y + 2) ^ c := Nat.pow_le_pow_left det_eq_lem_132 c
  have h_le_hyp_7338 : coreArithmeticDef_2748 ≤ k₀ := by omega
  have h_lt_hyp_880 : (X + 2) ^ artinGaloisDef_1328 ≤ k₀ :=
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) artinGaloisDef_1328) (Nat.pow_le_pow_right (by omega) prop_fld_2202)) hk₀
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  obtain ⟨u₀, h_step_hyp_59186, h_step_hyp_27206, h_step_hyp_8704⟩ := hL D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 B k₀ h_lt_hyp_880
  have h_step_hyp_44714 : CoreArithmeticStepNs2 D Γ 1 k₀ u₀ := matrix_linear_prop_lem_1072 h_step_hyp_59186.1 hΓ
  have hde : deriv_eq_zero_lem D ≤ n := by
    unfold deriv_eq_zero_lem matrixLinearDef_510
    exact le_trans (Nat.div_le_self _ _) (le_trans (Matrix.rank_le_width _) hn)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = (X + 2) ^ matrixDef_390 * Y * (k₀ + k + 1) ^ deriv_eq_zero_lem D := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hd₀
  have h_le_hyp_12742 : d₀ ≤ (X + Y + k + k₀ + 2) ^ (matrixDef_390 + n + 1) := by
    rw [hd₀]
    have a1 : (X + 2) ^ matrixDef_390 ≤ (X + Y + k + k₀ + 2) ^ matrixDef_390 := Nat.pow_le_pow_left (by omega) matrixDef_390
    have a2 : Y ≤ X + Y + k + k₀ + 2 := by omega
    have a3 : (k₀ + k + 1) ^ deriv_eq_zero_lem D ≤ (X + Y + k + k₀ + 2) ^ n :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hde)
    calc (X + 2) ^ matrixDef_390 * Y * (k₀ + k + 1) ^ deriv_eq_zero_lem D ≤ (X + Y + k + k₀ + 2) ^ matrixDef_390 * (X + Y + k + k₀ + 2) *
          (X + Y + k + k₀ + 2) ^ n := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = (X + Y + k + k₀ + 2) ^ (matrixDef_390 + n + 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((k₀ : ℝ) + k + Real.log (B + Y + 2) + 2) ^ artinGaloisDef_1328 := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hP
  have h_le_hyp_4818 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hP0 : 0 ≤ P := by
    rw [hP]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B + Y + 2); positivity
  have h_log_le_hyp_836 : 0 ≤ Real.log ((d₀ : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d₀ : (0:ℝ) ≤ d₀)])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = ⌈P + Real.log ((d₀ : ℝ) + 2)⌉₊ := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hκ
  have h_le_hyp_2576 : P + Real.log ((d₀ : ℝ) + 2) ≤ κ := by rw [hκ]; exact Nat.le_ceil _
  have h_step_hyp_44066 : (κ : ℝ) ≤ (((k₀ + k : ℕ) : ℝ) + Real.log ((B : ℝ) + Y + 2) + 2) ^ artinGaloisDef_1328 + Real.log ((d₀ : ℝ) + 2) + 1 := by
    have := Nat.ceil_lt_add_one (add_nonneg hP0 h_log_le_hyp_836)
    rw [← hκ, hP] at this; push_cast; linarith
  have hBA : (X + Y + k + k₀ + κ + 2) ^ coreArithmeticDef_2748 ≤ B := by
    have := matrix_linear_le_of_log_lem (X + Y + k + k₀ + 2) B κ d₀ (k₀ + k) Y coreArithmeticDef_2748 artinGaloisDef_1328 (matrixDef_390 + n + 1) c (by omega) (by omega) (by omega)
      h_le_hyp_12742 (by omega) hc hB h_step_hyp_44066
    rwa [show X + Y + k + k₀ + 2 + κ = X + Y + k + k₀ + κ + 2 by omega] at this
  have hdim : ∀ (j : ℕ) (F : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) (F i)) →
      LinearIndependent ℂ (fun i (y : D.X) => F i y) → j ≤ d₀ := fun j F h1 h2 => by
    rw [hd₀]; exact hM D ι X Γ Y (k₀ + k) j F h_step_hyp_29232 hn hBC h_step_hyp_5480 h1 h2
  have h_mem_hyp_2734 : ∀ a, WittSubspaceNs580 D (coreArithmeticDef_224 ι y₀) t η Γ B (B ^ c) k (sumDef_104 f a) := fun a => sum_eq_lem_2192 (fun j => (hf j).1) a
  have h_step_hyp_24984 : ∀ a, WittSubspaceNs580 D (coreArithmeticDef_224 ι y₀) t η Γ B (B ^ coreArithmeticDef_2748) k (sumDef_104 f a) :=
    fun a => matrix_linear_prop_lem_1698 (h_mem_hyp_2734 a) (Nat.pow_le_pow_right hB1 h_step_hyp_61688)
  have h_step_hyp_41426 : ∀ j i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k (f j i l) y ≤ 1 := by
    intro j; have := (hf j).2; unfold IsMatrixLinearLePred70 CoreArithmeticNs186 at this; exact this
  have h_step_hyp_56076 : ∀ a i l, SchemesCurvesNs922 D B (t i) l → ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y ≤ ∑ j, ‖a j‖ :=
    fun a i l hl y hy => norm_sum_le_lem_12 a (fun j => f j i l) y (fun j => h_step_hyp_41426 j i l hl y hy)
  have h_step_hyp_44644 : ∀ a i l y, SchemesCurvesNs922 D B (t i) l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → CoreArithmeticStepNs2 D Γ l k (sumDef_104 f a i l) := by
    intro a i l y hl hy
    have h := h_mem_hyp_2734 a
    unfold WittSubspaceNs580 CoreArithmeticNs186 at h
    unfold CoreArithmeticStepNs2
    refine ⟨(h.1 i l hl y hy).1, fun γ hγ hcomm y' hy' => ?_⟩
    have e := (h.1 i l hl y' hy').2 γ hγ
    rwa [matrix_linear_eq_lem_3644 hcomm] at e
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ a i l y, SchemesCurvesNs922 D B (t i) l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → ∀ M : ℝ,
      (∀ y' ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * sumDef_104 f a i l) y' ≤ M) →
        norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y ≤ Real.exp P * M := by
    intro a i l y hl hy M hMb
    have coeff_ne_zero_of_val_lem : (norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).Nonempty := ⟨_, Set.mem_image_of_mem _ hy⟩
    have hbdd : BddAbove (norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) := by
      refine ⟨∑ j, ‖a j‖, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      exact h_step_hyp_56076 a i l hl y' hy'
    obtain ⟨y', hy', hC⟩ := (h_step_hyp_8704 Γ Y k (sumDef_104 f a i l) _ i l h_step_hyp_5480 hl (h_step_hyp_44644 a i l y hl hy)).2 hk
      (isLUB_csSup coeff_ne_zero_of_val_lem hbdd)
    calc norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y ≤ sSup (norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) '' SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) :=
          le_csSup hbdd (Set.mem_image_of_mem _ hy)
      _ ≤ _ := hC
      _ ≤ Real.exp P * M := by rw [← hP]; exact mul_le_mul_of_nonneg_left (hMb y' hy') (Real.exp_pos _).le
  have hgb : ∀ j (p : MatrixLinearStruct44 D t B), ‖normDef_6 (k₀ + k) (fun i l => u₀ * f j i l) p‖ ≤ 1 := by
    intro j p
    rw [norm_eq_lem_310]
    show norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * f j p.1.1 p.1.2.1) p.1.2.2 ≤ 1
    rw [matrix_linear_eq_lem_1712]
    have a1 := h_step_hyp_27206 _ (matrix_linear_le_lem_1792 p.2.2)
    have a2 := h_step_hyp_41426 j _ _ p.2.1 _ p.2.2
    have a3 := matrix_linear_eq_zero_lem_1584 D k (f j p.1.1 p.1.2.1) p.1.2.2
    have polynomial_rings_le_lem_1128 := matrix_linear_eq_zero_lem_1584 D k₀ u₀ p.1.2.2
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : Fin (N + 1) → (MatrixLinearStruct44 D t B →ᵇ ℂ),
      g = fun j => normDef_20 (k₀ + k) (fun i l => u₀ * f j i l) 1 (hgb j) := ⟨_, rfl⟩
  have h_step_hyp_2834 : ∀ (a : Fin (N + 1) → ℂ) (p : MatrixLinearStruct44 D t B),
      (∑ j, a j • g j) p = normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p := by
    intro a p
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    simp only [BoundedContinuousFunction.smul_apply, hg, matrix_linear_eq_of_norm_lem_30, normDef_6, sumDef_104, Pi.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  let V : Submodule ℂ (MatrixLinearStruct44 D t B →ᵇ ℂ) :=
    { carrier := {φ | ∃ w, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = normDef_6 (k₀ + k) (fun _ _ => w) p}
      add_mem' := by
        rintro φ ψ ⟨w, hw, e⟩ ⟨w', hw', e'⟩
        refine ⟨w + w', matrix_linear_prop_lem_330 hw hw', fun p => ?_⟩
        rw [show (φ + ψ) p = φ p + ψ p from rfl, e p, e' p]
        unfold normDef_6; simp only [Pi.add_apply]; ring
      zero_mem' := ⟨0, matrix_linear_le_lem_1522, fun p => by simp [normDef_6]⟩
      smul_mem' := by
        rintro r φ ⟨w, hw, e⟩
        refine ⟨r • w, matrix_linear_prop_lem_2474 hw r, fun p => ?_⟩
        rw [BoundedContinuousFunction.smul_apply, e p]
        unfold normDef_6; simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have h_submodule_mem_hyp_26 : ∀ φ, φ ∈ V ↔ ∃ w, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) w ∧ ∀ p, φ p = normDef_6 (k₀ + k) (fun _ _ => w) p :=
    fun φ => Iff.rfl
  have h_finrank_hyp_66 : Module.rank ℂ V ≤ ((min N d₀ : ℕ) : Cardinal) := by
    apply rank_le
    intro s hs
    have hch : ∀ φ : s, ∃ w, CoreArithmeticStepNs2 D Γ 1 (k₀ + k) w ∧
        ∀ p, ((φ : V) : MatrixLinearStruct44 D t B →ᵇ ℂ) p = normDef_6 (k₀ + k) (fun _ _ => w) p := fun φ => (h_submodule_mem_hyp_26 _).mp (φ : V).2
    choose W hW using hch
    have key : ∀ cc : s → ℂ, (∀ y ∈ D.X, ∑ φ, cc φ * W φ y = 0) → ∀ φ, cc φ = 0 := by
      intro cc hcc
      apply (Fintype.linearIndependent_iff.mp hs) cc
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro p
      rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul, Submodule.coe_zero,
        BoundedContinuousFunction.coe_zero, Pi.zero_apply]
      have e : ∀ φ : s, cc φ * ((φ : V) : MatrixLinearStruct44 D t B →ᵇ ℂ) p =
          cc φ * W φ p.1.2.2 * ((√(matrixMatrixDef_4 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ) := fun φ => by
        rw [(hW φ).2 p]; unfold normDef_6; ring
      rw [Finset.sum_congr rfl (fun φ _ => e φ), ← Finset.sum_mul, hcc _ (matrix_linear_le_lem_1792 p.2.2), zero_mul]
    have hb : ∀ φ : s, ∃ b : Fin N → ℂ, ∀ y ∈ D.X, W φ y = b ⬝ᵥ z y := fun φ => h_step_hyp_60506.2 _ (hW φ).1
    choose b hb using hb
    have h_lin_indep_hyp_10 : LinearIndependent ℂ b := by
      rw [Fintype.linearIndependent_iff]
      intro cc hcc
      apply key cc
      intro y hy
      have h0 : (∑ φ, cc φ • b φ) ⬝ᵥ z y = 0 := by rw [hcc]; simp
      rw [sum_dotProduct] at h0
      simp only [smul_dotProduct, smul_eq_mul] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun φ _ => by rw [hb φ y hy]
    have h1 : s.card ≤ N := by
      have := h_lin_indep_hyp_10.fintype_card_le_finrank
      simpa [Module.finrank_fin_fun] using this
    have h2 : s.card ≤ d₀ := by
      apply hdim s.card (fun i => W (s.equivFin.symm i)) (fun i => (hW _).1)
      rw [Fintype.linearIndependent_iff]
      intro gg hgg i
      have := key (fun φ => gg (s.equivFin φ)) (fun y hy => by
        have h3 := congrFun hgg ⟨y, hy⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [← h3, ← Equiv.sum_comp s.equivFin.symm]
        simp) (s.equivFin.symm i)
      simpa using this
    exact le_min h1 h2
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (MatrixLinearStruct44 D t B →ᵇ ℂ), U = Submodule.span ℂ (Set.range g) := ⟨_, rfl⟩
  have h_step_hyp_1224 : ∀ u ∈ U, ∃ v ∈ V, (((min N d₀ : ℕ) : ℝ) + 2) * ‖u - v‖ ≤ ‖u‖ := by
    intro u hu
    rw [hU] at hu
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
    by_cases h0 : ‖∑ j, a j • g j‖ = 0
    · exact ⟨0, V.zero_mem, by rw [sub_zero, h0]; simp⟩
    have hpos : 0 < ‖∑ j, a j • g j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.exp P * ‖∑ j, a j • g j‖ := ⟨_, rfl⟩
    have hm0 : 0 < m := by rw [hm]; positivity
    have h_measurable_hyp_90 : ∀ i l y, SchemesCurvesNs922 D B (t i) l → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y ≤ m := by
      intro i l y hl hy
      rw [hm]
      apply polynomial_rings_le_of_mvpoly_poly_lem_152 a i l y hl hy
      intro y' hy'
      have := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) (matrixLinearDef_240 i l y' hl hy')
      rw [h_step_hyp_2834, norm_eq_lem_310] at this
      exact this
    obtain ⟨a', ha'⟩ : ∃ a' : Fin (N + 1) → ℂ, a' = ((m : ℂ))⁻¹ • a := ⟨_, rfl⟩
    have h_step_hyp_6448 : ∀ i l, sumDef_104 f a i l = (m : ℂ) • sumDef_104 f a' i l := by
      intro i l; funext y
      have h_step_hyp_13410 : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [sumDef_104, ha', Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h_lt_hyp_1426 : ‖((m : ℂ))‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm0.le]
    have h_step_hyp_29198 : IsMatrixLinearLePred70 D t B k (sumDef_104 f a') 1 := by
      unfold IsMatrixLinearLePred70 CoreArithmeticNs186; intro i l hl y hy
      have h1 := h_measurable_hyp_90 i l y hl hy
      rw [h_step_hyp_6448, norm_eq_lem_70, h_lt_hyp_1426] at h1
      nlinarith [matrix_linear_eq_zero_lem_1584 D k (sumDef_104 f a' i l) y]
    obtain ⟨v', hv', h_step_hyp_55756⟩ := hA D ι X t h_step_hyp_29232 hn hBC h_step_hyp_10822 Γ Y B h_step_hyp_5480 k k₀ κ (sumDef_104 f a') u₀ h_le_hyp_7338 hBA (h_step_hyp_24984 a')
      h_step_hyp_29198 h_step_hyp_44714 h_step_hyp_27206
    unfold IsMatrixLinearLePred70 CoreArithmeticNs186 at h_step_hyp_55756
    have h_step_hyp_22132 : Real.exp (-(κ : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ κ := Nat.cast_nonneg κ; linarith
    have hdiff : ∀ p : MatrixLinearStruct44 D t B, ‖normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p -
        normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      intro p
      have hG := congrFun (h_step_hyp_6448 p.1.1 p.1.2.1) p.1.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hG
      have e : normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p - normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p =
          (m : ℂ) * normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a' i l - v') p := by
        unfold normDef_6
        simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        linear_combination (u₀ p.1.2.2 * ((√(matrixMatrixDef_4 D p.1.2.2 ^ (k₀ + k)) : ℝ) : ℂ)) * hG
      rw [e, norm_mul, h_lt_hyp_1426, norm_eq_lem_310]
      exact mul_le_mul_of_nonneg_left (h_step_hyp_55756 _ _ p.2.1 _ p.2.2) hm0.le
    have hvb : ∀ p : MatrixLinearStruct44 D t B, ‖normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p‖ ≤ ‖∑ j, a j • g j‖ + m := by
      intro p
      have h1 := hdiff p
      have h2 := BoundedContinuousFunction.norm_coe_le_norm (∑ j, a j • g j) p
      rw [h_step_hyp_2834] at h2
      have h3 := norm_sub_norm_le (normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p)
        (normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
      have h4 : m * Real.exp (-(κ : ℝ)) ≤ m := by nlinarith
      have h5 := norm_le_insert' (normDef_6 (k₀ + k) (fun _ _ => (m : ℂ) • v') p)
        (normDef_6 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) p)
      rw [norm_sub_rev] at h5
      linarith
    refine ⟨normDef_20 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb, (h_submodule_mem_hyp_26 _).mpr ⟨(m : ℂ) • v', matrix_linear_prop_lem_2474 hv' _,
      fun p => rfl⟩, ?_⟩
    have hnorm : ‖∑ j, a j • g j - normDef_20 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖ ≤ m * Real.exp (-(κ : ℝ)) := by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro p
      rw [BoundedContinuousFunction.sub_apply, matrix_linear_eq_of_norm_lem_30, h_step_hyp_2834]
      exact hdiff p
    have h_tot_deg_le_hyp_6 : (((min N d₀ : ℕ) : ℝ) + 2) ≤ (d₀ : ℝ) + 2 := by
      have : ((min N d₀ : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast min_le_right N d₀
      linarith
    have has_deriv_eq_lem_62 : (0 : ℝ) < (d₀ : ℝ) + 2 := by positivity
    have h_exp_hyp_114 : Real.exp P * Real.exp (-(κ : ℝ)) ≤ ((d₀ : ℝ) + 2)⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_log has_deriv_eq_lem_62, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc (((min N d₀ : ℕ) : ℝ) + 2) * ‖∑ j, a j • g j - normDef_20 (k₀ + k) (fun _ _ => (m : ℂ) • v') _ hvb‖
        ≤ ((d₀ : ℝ) + 2) * (m * Real.exp (-(κ : ℝ))) :=
          mul_le_mul h_tot_deg_le_hyp_6 hnorm (norm_nonneg _) has_deriv_eq_lem_62.le
      _ = ((d₀ : ℝ) + 2) * (Real.exp P * Real.exp (-(κ : ℝ))) * ‖∑ j, a j • g j‖ := by rw [hm]; ring
      _ ≤ ((d₀ : ℝ) + 2) * ((d₀ : ℝ) + 2)⁻¹ * ‖∑ j, a j • g j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h_exp_hyp_114 has_deriv_eq_lem_62.le
      _ = ‖∑ j, a j • g j‖ := by rw [mul_inv_cancel₀ has_deriv_eq_lem_62.ne', one_mul]
  have h_le_hyp_1910 := h_step_hyp_60874 (MatrixLinearStruct44 D t B →ᵇ ℂ) U V (min N d₀) h_finrank_hyp_66 h_step_hyp_1224
  have h_lin_indep_not_hyp : ¬ LinearIndependent ℂ g := by
    intro hli
    have hmem : ∀ j, g j ∈ U := fun j => by rw [hU]; exact Submodule.subset_span (Set.mem_range_self j)
    have h_lin_indep_hyp_58 : LinearIndependent ℂ (fun j => (⟨g j, hmem j⟩ : U)) := LinearIndependent.of_comp U.subtype hli
    have h1 := h_lin_indep_hyp_58.cardinal_le_rank
    rw [Cardinal.mk_fin] at h1
    have h2 := h1.trans h_le_hyp_1910
    have h3 : N + 1 ≤ min N d₀ := by exact_mod_cast h2
    omega
  obtain ⟨a, ha0, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h_lin_indep_not_hyp
  refine ⟨a, fun h => hj (by rw [h]; rfl), ?_⟩
  unfold CoreArithmeticNs186
  intro i l hl y hy
  have witt_subspace_eq_zero_lem_174 : ∀ y' ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u₀ * sumDef_104 f a i l) y' ≤ 0 := by
    intro y' hy'
    have h1 : (∑ j, a j • g j) (matrixLinearDef_240 i l y' hl hy') = 0 := by rw [ha0]; rfl
    rw [h_step_hyp_2834] at h1
    have h2 := norm_eq_lem_310 (k₀ + k) (fun i l => u₀ * sumDef_104 f a i l) (matrixLinearDef_240 i l y' hl hy')
    rw [h1, norm_zero] at h2
    exact le_of_eq h2.symm
  have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 a i l y hl hy 0 witt_subspace_eq_zero_lem_174
  rw [mul_zero] at h1
  have h2 : norm_integral_eq_of_measurable_lem D k (sumDef_104 f a i l) y = 0 := le_antisymm h1 (matrix_linear_eq_zero_lem_1584 _ _ _ _)
  unfold norm_integral_eq_of_measurable_lem at h2
  have hsq : 0 < √(matrixMatrixDef_4 D y ^ k) := Real.sqrt_pos.mpr (pow_pos (h_step_hyp_9926 y (matrix_linear_le_lem_1792 hy)) k)
  have h3 : ‖sumDef_104 f a i l y‖ = 0 := (mul_eq_zero.mp h2).resolve_right hsq.ne'
  rw [norm_eq_zero] at h3
  simpa [sumDef_104, Finset.sum_apply] using h3
end PureShimura.MatrixLinearNs1676
