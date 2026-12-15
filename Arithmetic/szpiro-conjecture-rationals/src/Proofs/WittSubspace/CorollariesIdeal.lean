module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1644CoreArithmeticNs1786

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup ModularForm Function
open scoped MatrixGroups ModularForm

open Corollaries.CoreArithmeticNs1644

private noncomputable def idealDef (G : ℍ → ℂ) (τ : ℍ) : Fin 3 → ℂ :=
  ![ModularForm.E₄ τ, ModularForm.E₆ τ, G τ]

private noncomputable def IsWittSubspaceEqZeroPred (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else -(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ)

private lemma witt_subspace_prop_lem_84 {k : ℕ} (hk : 3 ≤ k) (core_arithmetic_eq_lem_1694 : Even k) :
    CoreArithmeticNs1786 1 (ModularForm.E hk)
      (PowerSeries.map (algebraMap ℚ ℂ) (IsWittSubspaceEqZeroPred k)) := by
  intro τ
  have := ModularForm.hasSum_qExpansion (ModularForm.E hk) one_pos (by simp) τ
  convert this using 2 with m
  rw [EisensteinSeries.E_qExpansion_coeff hk core_arithmetic_eq_lem_1694 m]
  simp only [IsWittSubspaceEqZeroPred, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> push_cast <;> rfl

private lemma sum_ne_zero_of_galois_lem (log_height_finrank_le_lem_62 : IsMvpolyPolyWeightedHomogExistsPred16) {M : ℕ} (hM : 5 ≤ M)
    (g : CuspForm (Gamma1 M) 2) (abs_lt_lem_418 : ℕ → ℤ) (hbg : ∀ n, (qExpansion 1 g).coeff n = abs_lt_lem_418 n)
    (κ : ℂ) (hκ : κ ≠ 0) (bG : ℕ → ℤ)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ => (bG n : ℂ) * Periodic.qParam 1 τ ^ n)
      (κ * sumDef_166 M τ)) :
    ∃ (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ),
      (∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) ∧
      (∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4) ∧
      (∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (idealDef (fun τ => κ * sumDef_166 M τ) τ) ≠ 0) ∧
      ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (idealDef (fun τ => κ * sumDef_166 M τ) τ)) *
        g τ ^ 2 = ∑ β ∈ t, (b β : ℂ) * mono β (idealDef (fun τ => κ * sumDef_166 M τ) τ) := by
  classical
  set IsPolynomialRingsEqPred380 : ℍ → ℂ := fun τ => κ * sumDef_166 M τ with h_le_hyp_10348
  set g' : ModularForm (Gamma1 M) 2 := CuspForm.toModularFormₗ g
  have hg2 : ∀ τ, (g'.mul g') τ = g τ ^ 2 := fun τ => by
    rw [sq]
    rfl
  obtain ⟨A, B, k, hA, hB, ⟨h_lt_hyp_930, h_le_hyp_8702⟩, hrel⟩ := log_height_finrank_le_lem_62 M (g'.mul g') hM
  set Q : Fin 3 → PowerSeries ℚ := ![IsWittSubspaceEqZeroPred 4, IsWittSubspaceEqZeroPred 6,
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk bG)] with hQ
  set h_step_hyp_49378 : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk abs_lt_lem_418) with h_eq_hyp_8364
  set ι : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) with hι
  have h_step_hyp_49418 : ∀ i, CoreArithmeticNs1786 1 (fun τ => idealDef IsPolynomialRingsEqPred380 τ i) (ι (Q i)) := by
    intro i
    fin_cases i
    · exact witt_subspace_prop_lem_84 (k := 4) (by norm_num) (by decide)
    · exact witt_subspace_prop_lem_84 (k := 6) (by norm_num) (by decide)
    · intro τ
      simpa [idealDef, Q, ι, PowerSeries.coeff_map, IsPolynomialRingsEqPred380] using hG τ
  have hgexp : CoreArithmeticNs1786 1 (g : ℍ → ℂ) (ι h_step_hyp_49378) := by
    intro τ
    have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
    have := ModularForm.hasSum_qExpansion g one_pos (by simp) τ
    simpa [h_step_hyp_49378, ι, PowerSeries.coeff_map, hbg] using this
  have hmono : ∀ α, CoreArithmeticNs1786 1 (fun τ => mono α (idealDef IsPolynomialRingsEqPred380 τ)) (ι (mono α Q)) := by
    intro α
    rw [matrix_le_lem_6]
    exact CoreArithmeticNs1786.mono one_pos h_step_hyp_49418 α
  have h_step_hyp_19578 : ∀ (u : Finset (Fin 3 →₀ ℕ)) (e : (Fin 3 →₀ ℕ) → ℂ),
      CoreArithmeticNs1786 1 (fun τ => ∑ α ∈ u, e α * mono α (idealDef IsPolynomialRingsEqPred380 τ))
        (∑ α ∈ u, PowerSeries.C (e α) * ι (mono α Q)) :=
    fun u e => sum_mem_lem_1418 u _ _ fun α _ => (hmono α).sum_mem_lem_8 (e α)
  set c : (Fin 3 →₀ ℕ) → ℂ := fun α => A.coeff α / κ ^ α 2 with hc
  set d : (Fin 3 →₀ ℕ) → ℂ := fun β => B.coeff β / κ ^ β 2 with hd
  have heval : ∀ (P : MvPolynomial (Fin 3) ℂ) (τ : ℍ),
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, sumDef_166 M τ] P =
        ∑ α ∈ P.support, P.coeff α / κ ^ α 2 * mono α (idealDef IsPolynomialRingsEqPred380 τ) := by
    intro P τ
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mono, idealDef, IsPolynomialRingsEqPred380, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow]
    field_simp
  have h_step_hyp_52186 : (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)) * (ι h_step_hyp_49378 * ι h_step_hyp_49378) =
      ∑ β ∈ B.support, PowerSeries.C (d β) * ι (mono β Q) := by
    refine CoreArithmeticNs1786.convex_measure_mem_lem_14 one_pos ((h_step_hyp_19578 _ c).mul one_pos (hgexp.mul one_pos hgexp)) ?_
    convert h_step_hyp_19578 B.support d using 1
    funext τ
    rw [← heval B τ, ← hrel τ, heval A τ, hg2 τ, sq]
  have h_step_hyp_40776 : ∀ n, ∑ α ∈ A.support, c α * (((mono α Q * (h_step_hyp_49378 * h_step_hyp_49378)).coeff n : ℚ) : ℂ) =
      ∑ β ∈ B.support, d β * (((mono β Q).coeff n : ℚ) : ℂ) := by
    intro n
    have := congrArg (PowerSeries.coeff n) h_step_hyp_52186
    simpa [Finset.sum_mul, mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      map_sum, ι] using this
  have h_ne_zero_hyp_1368 : ∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q) ≠ 0 := by
    intro h0
    apply h_le_hyp_8702
    rw [heval A h_lt_hyp_930]
    have h1 := h_step_hyp_19578 A.support c h_lt_hyp_930
    rw [h0] at h1
    have h2 : HasSum (fun _ : ℕ => (0 : ℂ)) (∑ α ∈ A.support, c α * mono α (idealDef IsPolynomialRingsEqPred380 h_lt_hyp_930)) := by
      simpa using h1
    exact h2.unique hasSum_zero
  obtain ⟨n0, core_arithmetic_le_lem_1142⟩ : ∃ n, (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)).coeff n ≠ 0 := by
    by_contra! H
    exact h_ne_zero_hyp_1368 (PowerSeries.ext fun n => by simpa using H n)
  set v : ℂ := ∑ α ∈ A.support, c α * (((mono α Q).coeff n0 : ℚ) : ℂ) with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : v ≠ 0 := by
    simpa [v, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι] using core_arithmetic_le_lem_1142
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ v ≠ 0 := by
    by_contra! H
    exact abs_sum_le_lem_246 ((Module.forall_dual_apply_eq_zero_iff ℚ v).mp H)
  have h_step_hyp_26882 : ∀ (z : ℂ) (r : ℚ), φ (z * (r : ℂ)) = φ z * r := by
    intro z r
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  set a : (Fin 3 →₀ ℕ) → ℚ := fun α => φ (c α) with ha
  set b : (Fin 3 →₀ ℕ) → ℚ := fun β => φ (d β) with hb
  have h_supp_sum_mem_hyp : ∑ α ∈ A.support, PowerSeries.C (a α) * (mono α Q * (h_step_hyp_49378 * h_step_hyp_49378)) =
      ∑ β ∈ B.support, PowerSeries.C (b β) * mono β Q := by
    ext n
    have := congrArg φ (h_step_hyp_40776 n)
    simp only [map_sum, h_step_hyp_26882] at this
    simpa [PowerSeries.coeff_C_mul, map_sum, a, b] using this
  have hw : ∀ {P : MvPolynomial (Fin 3) ℂ} {m : ℕ}, P.IsWeightedHomogeneous ![4, 6, 4] m →
      ∀ α ∈ P.support, 4 * α 0 + 6 * α 1 + 4 * α 2 = m := by
    intro P m hP α hα
    have := hP (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, mul_comm] using this
  refine ⟨A.support, B.support, a, b, k, hw hA, hw hB, ?_, ?_⟩
  · by_contra! H
    have h1 : CoreArithmeticNs1786 1 (fun _ => 0) (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) *
        ι (mono α Q)) := fun τ => by
      convert h_step_hyp_19578 A.support (fun α => (a α : ℂ)) τ using 1
      exact (H τ).symm
    have h0 := congrArg (PowerSeries.coeff n0) (CoreArithmeticNs1786.polynomial_rings_eq_zero_lem_8 one_pos h1)
    apply hφ
    have h3 : φ v = ∑ α ∈ A.support, a α * (mono α Q).coeff n0 := by
      simp only [v, map_sum, h_step_hyp_26882, a]
    rw [h3]
    exact_mod_cast (by simpa [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι]
      using h0 : ∑ α ∈ A.support, ((a α : ℚ) : ℂ) * (((mono α Q).coeff n0 : ℚ) : ℂ) = 0)
  · intro τ
    have hL := (h_step_hyp_19578 A.support (fun α => (a α : ℂ))).mul one_pos (hgexp.mul one_pos hgexp)
    have hR := h_step_hyp_19578 B.support (fun β => (b β : ℂ))
    have h_le_hyp_10214 : (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) * ι (mono α Q)) * (ι h_step_hyp_49378 * ι h_step_hyp_49378) =
        ∑ β ∈ B.support, PowerSeries.C ((b β : ℚ) : ℂ) * ι (mono β Q) := by
      have := congrArg ι h_supp_sum_mem_hyp
      simpa [map_sum, map_mul, Finset.sum_mul, mul_assoc, ι] using this
    have h1 := hL τ
    rw [h_le_hyp_10214] at h1
    rw [sq]
    exact h1.unique (hR τ)

private lemma sum_mem_lem_670 (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) (j : ℂ) (x : Fin 3 → ℂ) :
    ∑ α ∈ s, (a α : ℂ) * mono α ![j ^ 4 * x 0, j ^ 6 * x 1, j ^ 4 * x 2] =
      j ^ k * ∑ α ∈ s, (a α : ℂ) * mono α x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [core_arithmetic_eq_lem_1750, hs α hα]
  ring

private lemma witt_subspace_eq_lem_58 {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = denom γ τ ^ k * f τ :=
  SlashInvariantForm.slash_action_eqn'' f (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ

private lemma witt_subspace_dvd_lem_2 (G : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    idealDef G (γ • τ) = ![denom γ τ ^ 4 * idealDef (G ∣[(4 : ℤ)] γ) τ 0,
      denom γ τ ^ 6 * idealDef (G ∣[(4 : ℤ)] γ) τ 1,
      denom γ τ ^ 4 * idealDef (G ∣[(4 : ℤ)] γ) τ 2] := by
  have hd := denom_ne_zero γ τ
  have h4 := witt_subspace_eq_lem_58 ModularForm.E₄ γ τ
  have core_arithmetic_eq_lem_23628 := witt_subspace_eq_lem_58 ModularForm.E₆ γ τ
  have hG : (G ∣[(4 : ℤ)] γ) τ = G (γ • τ) * denom γ τ ^ (-4 : ℤ) := SL_slash_apply _ _ _
  generalize denom γ τ = j at hd h4 core_arithmetic_eq_lem_23628 hG
  ext m
  fin_cases m
  · simpa [idealDef] using h4
  · simpa [idealDef] using core_arithmetic_eq_lem_23628
  · simp only [idealDef, Fin.reduceFinMk, Matrix.cons_val]
    rw [hG, zpow_neg]
    field_simp

private lemma sum_mem_lem_2164 (g G : ℍ → ℂ) (γ : SL(2, ℤ)) (c : ℂ)
    (hg : g ∣[(2 : ℤ)] γ = c • g)
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (idealDef G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (idealDef G τ)) (τ : ℍ) :
    (∑ α ∈ s, (a α : ℂ) * mono α (idealDef (G ∣[(4 : ℤ)] γ) τ)) * c ^ 2 * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (idealDef (G ∣[(4 : ℤ)] γ) τ) := by
  have hd := denom_ne_zero γ τ
  have h1 := hrel (γ • τ)
  have h_mem_hyp_3232 : (g ∣[(2 : ℤ)] γ) τ = g (γ • τ) * denom γ τ ^ (-2 : ℤ) := SL_slash_apply _ _ _
  rw [hg] at h_mem_hyp_3232
  rw [witt_subspace_dvd_lem_2, sum_mem_lem_670 s a k hs, sum_mem_lem_670 t b (k + 4) ht] at h1
  generalize denom γ τ = j at hd h1 h_mem_hyp_3232
  simp only [Pi.smul_apply, smul_eq_mul, zpow_neg] at h_mem_hyp_3232
  have h_step_hyp_47896 : g (γ • τ) = j ^ 2 * (c * g τ) := by
    rw [h_mem_hyp_3232]
    field_simp
  rw [h_step_hyp_47896] at h1
  have hj : j ^ (k + 4) ≠ 0 := pow_ne_zero _ hd
  apply mul_left_cancel₀ hj
  rw [← h1]
  ring

private lemma sum_mem_lem_2058 {M N : ℕ} (g : CuspForm (Gamma1 M) 2) (G : ℍ → ℂ) (z : ℂ)
    (hg : (g : ℍ → ℂ) ∣[(2 : ℤ)] matrixDetDef_74 N = z • (g : ℍ → ℂ))
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (idealDef G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (idealDef G τ)) (i : ℕ) :
    (∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (idealDef (G ∣[(4 : ℤ)] (matrixDetDef_74 N ^ i)) τ)) *
      (z ^ i) ^ 2 * g τ ^ 2 =
        ∑ β ∈ t, (b β : ℂ) * mono β (idealDef (G ∣[(4 : ℤ)] (matrixDetDef_74 N ^ i)) τ)) ∧
    ((∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (idealDef G τ) ≠ 0) →
      ∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (idealDef (G ∣[(4 : ℤ)] (matrixDetDef_74 N ^ i)) τ) ≠ 0) := by
  have hgi : ∀ n : ℕ, (g : ℍ → ℂ) ∣[(2 : ℤ)] (matrixDetDef_74 N ^ n) = z ^ n • (g : ℍ → ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hg, smul_smul, pow_succ]
  refine ⟨sum_mem_lem_2164 g G _ _ (hgi i) s t a b k hs ht hrel, ?_⟩
  rintro ⟨τ₀, h_step_hyp_15398⟩
  refine ⟨(matrixDetDef_74 N ^ i)⁻¹ • τ₀, fun h0 => h_step_hyp_15398 ?_⟩
  have := witt_subspace_dvd_lem_2 G (matrixDetDef_74 N ^ i) ((matrixDetDef_74 N ^ i)⁻¹ • τ₀)
  rw [smul_inv_smul] at this
  rw [this, sum_mem_lem_670 s a k hs, h0, mul_zero]

private lemma sum_mem_lem_602 {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} {c : Fin 3 → PowerSeries ℂ}
    (h0 : CoreArithmeticNs1786 h ModularForm.E₄ (c 0)) (h1 : CoreArithmeticNs1786 h ModularForm.E₆ (c 1))
    (h2 : CoreArithmeticNs1786 h G (c 2)) (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) :
    CoreArithmeticNs1786 h (fun τ => ∑ α ∈ s, (a α : ℂ) * mono α (idealDef G τ))
      (∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α c) := by
  refine sum_mem_lem_1418 s _ _ fun α _ => ?_
  have hF : ∀ j, CoreArithmeticNs1786 h (![⇑ModularForm.E₄, ⇑ModularForm.E₆, G] j) (c j) := by
    intro j; fin_cases j <;> assumption
  refine ((CoreArithmeticNs1786.mono hh hF α).sum_mem_lem_8 (a α : ℂ)).congr fun τ => ?_
  congr 2
  funext j; fin_cases j <;> rfl

theorem abs_eq_lem_1344 : IsWittSubspaceEqPred204 := by
  intro log_height_finrank_le_lem_62 matrix_linear_eq_lem_5150 M h _ g b t h_le_hyp_3720 h_step_hyp_33772 hg0 hb h_eventually_hyp_76 u
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have : h = 1 := by have := NeZero.pos h; omega
    subst this
    exact Subsingleton.elim _ _
  obtain ⟨κ, hκ, hE⟩ := matrix_linear_eq_lem_5150
  obtain ⟨bG, r, hG, hS⟩ := hE M h h_le_hyp_3720 (by omega)
  have h_step_hyp_43756 : 5 ≤ M := by have := Nat.div_le_self M h; omega
  obtain ⟨s, tt, a, matrix_det_ne_zero_of_lin_indep_lem_4, k, hs, ht, coeff_ne_zero_of_val_lem, hrel⟩ := sum_ne_zero_of_galois_lem log_height_finrank_le_lem_62 h_step_hyp_43756 g b hb κ hκ bG hG
  set N := M / h with hN
  set MatrixLinearNs1836 : ℍ → ℂ := fun τ => κ * sumDef_166 M τ with hGf
  have h_step_hyp_11556 : (0 : ℝ) < h := by exact_mod_cast NeZero.pos h
  have hpos : 0 < h := NeZero.pos h
  have h_step_hyp_21882 : ∀ (i : ℕ) (τ : ℍ), (MatrixLinearNs1836 ∣[(4 : ℤ)] (matrixDetDef_74 N ^ i)) τ =
      κ * (sumDef_166 M ∣[(4 : ℤ)] (matrixDetDef_74 N ^ i)) τ := by
    intro i τ
    have : MatrixLinearNs1836 = κ • sumDef_166 M := rfl
    rw [this, SL_smul_slash]
    rfl
  let S : ℕ → PowerSeries ℂ := fun i => PowerSeries.mk fun n =>
    ∑ d : ZMod h, (r n (i * d) : ℂ) * ZMod.stdAddChar d
  have h_step_hyp_40278 : ∀ i : ℕ, i.Coprime h → CoreArithmeticNs1786 h (MatrixLinearNs1836 ∣[(4 : ℤ)] (matrixDetDef_74 N ^ i)) (S i) := by
    intro i hi τ
    simpa [S, h_step_hyp_21882, PowerSeries.coeff_mk] using hS i hi τ
  let CoreArithmeticNs1234 : PowerSeries ℚ := IsCoeffLtPred10 h (IsWittSubspaceEqZeroPred 4)
  let PolynomialRingsNs220 : PowerSeries ℚ := IsCoeffLtPred10 h (IsWittSubspaceEqZeroPred 6)
  have val_fld_2596 : CoreArithmeticNs1786 h ModularForm.E₄ (PowerSeries.map (algebraMap ℚ ℂ) CoreArithmeticNs1234) := by
    simpa [CoreArithmeticNs1234, core_arithmetic_eq_lem_5396] using (witt_subspace_prop_lem_84 (k := 4) (by norm_num) (by decide)).IsCoeffLtPred10 hpos
  have h_le_hyp_14786 : CoreArithmeticNs1786 h ModularForm.E₆ (PowerSeries.map (algebraMap ℚ ℂ) PolynomialRingsNs220) := by
    simpa [PolynomialRingsNs220, core_arithmetic_eq_lem_5396] using (witt_subspace_prop_lem_84 (k := 6) (by norm_num) (by decide)).IsCoeffLtPred10 hpos
  have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
  have hg1 : CoreArithmeticNs1786 1 g (qExpansion 1 g) := fun τ =>
    ModularForm.hasSum_qExpansion g one_pos (by simp) τ
  let MatrixLinearNs1248 : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk b)
  have h_step_hyp_25968 : PowerSeries.map (algebraMap ℚ ℂ) MatrixLinearNs1248 = qExpansion 1 g := by
    ext n
    simp [MatrixLinearNs1248, hb]
  let h_step_hyp_18306 : PowerSeries ℚ := IsCoeffLtPred10 h (MatrixLinearNs1248 * MatrixLinearNs1248)
  let h_step_hyp_36112 : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) h_step_hyp_18306
  have hg2 : CoreArithmeticNs1786 h (fun τ => g τ ^ 2) h_step_hyp_36112 := by
    have := ((hg1.mul one_pos hg1).IsCoeffLtPred10 hpos).congr fun τ => (sq (g τ)).symm
    simpa [h_step_hyp_36112, h_step_hyp_18306, core_arithmetic_eq_lem_5396, h_step_hyp_25968] using this
  have val_fld_4718 : h_step_hyp_36112 ≠ 0 := by
    have hq : qExpansion 1 g ≠ 0 := by
      intro h0
      apply hg0
      ext τ
      simpa [h0] using (hg1 τ).tsum_eq.symm
    simp only [h_step_hyp_36112, h_step_hyp_18306, core_arithmetic_eq_lem_5396, map_mul, h_step_hyp_25968]
    exact core_arithmetic_ne_zero_lem_700 hpos (mul_ne_zero hq hq)
  let V : (ZMod h)ˣ → Fin 3 → PowerSeries ℂ := fun w =>
    ![PowerSeries.map (algebraMap ℚ ℂ) CoreArithmeticNs1234, PowerSeries.map (algebraMap ℚ ℂ) PolynomialRingsNs220,
      S ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val]
  let X : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α (V w)
  let Y : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ β ∈ tt, PowerSeries.C (matrix_det_ne_zero_of_lin_indep_lem_4 β : ℂ) * mono β (V w)
  have hz : ∀ (x : ZMod h) (n : ℕ), ZMod.stdAddChar x ^ n = ZMod.stdAddChar ((n : ZMod h) * x) :=
    fun x n => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hB : ∀ w : (ZMod h)ˣ,
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * h_step_hyp_36112 -
        Y w = 0 := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val := ⟨_, rfl⟩
    have hcop : i.Coprime h := hi ▸ ZMod.val_coe_unit_coprime _
    obtain ⟨h_sum_hyp_324, -⟩ := sum_mem_lem_2058 g MatrixLinearNs1836 (ZMod.stdAddChar t) h_eventually_hyp_76 s tt a matrix_det_ne_zero_of_lin_indep_lem_4 k hs ht hrel i
    have h_step_hyp_31806 := h_step_hyp_40278 i hcop
    subst hi
    have hX := sum_mem_lem_602 (c := V w) h_step_hyp_11556 val_fld_2596 h_le_hyp_14786 h_step_hyp_31806 s a
    have hY := sum_mem_lem_602 (c := V w) h_step_hyp_11556 val_fld_2596 h_le_hyp_14786 h_step_hyp_31806 tt matrix_det_ne_zero_of_lin_indep_lem_4
    have h_eq_hyp_7932 : (ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2 =
        ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h)) := by
      rw [← pow_mul, hz]
      congr 1
      push_cast [ZMod.natCast_val, ZMod.cast_id]
      ring
    have hc := core_arithmetic_eq_lem_12760 (h : ℝ) ((ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2)
    rw [h_eq_hyp_7932] at hc
    have core_arithmetic_eq_lem_7230 := ((hX.mul h_step_hyp_11556 hc).mul h_step_hyp_11556 hg2).core_arithmetic_prop_lem_12 hY
    have h0 : CoreArithmeticNs1786 h (fun _ => 0)
        (X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * h_step_hyp_36112 -
          Y w) :=
      core_arithmetic_eq_lem_7230.congr fun τ => by
        have := h_sum_hyp_324 τ
        rw [h_eq_hyp_7932] at this
        rw [this, sub_self]
    exact CoreArithmeticNs1786.polynomial_rings_eq_zero_lem_8 h_step_hyp_11556 h0
  let CP : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) := PowerSeries.map Polynomial.C
  let T : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun n =>
    ∑ d : ZMod h, Polynomial.C (r n d) * Polynomial.X ^ d.val
  let LinearRecurrenceNs96 : Fin 3 → PowerSeries (Polynomial ℚ) := ![CP CoreArithmeticNs1234, CP PolynomialRingsNs220, T]
  let Φ : PowerSeries (Polynomial ℚ) :=
    (∑ α ∈ s, PowerSeries.C (Polynomial.C (a α)) * mono α LinearRecurrenceNs96) *
      PowerSeries.C (Polynomial.X ^ (2 * t).val) * CP h_step_hyp_18306 -
    ∑ β ∈ tt, PowerSeries.C (Polynomial.C (matrix_det_ne_zero_of_lin_indep_lem_4 β)) * mono β LinearRecurrenceNs96
  let ev : (ZMod h)ˣ → PowerSeries (Polynomial ℚ) →+* PowerSeries ℂ := fun w =>
    PowerSeries.map (Polynomial.aeval (ZMod.stdAddChar (w : ZMod h))).toRingHom
  have h_eq_hyp_8762 : ∀ w (Q : PowerSeries ℚ), ev w (CP Q) = PowerSeries.map (algebraMap ℚ ℂ) Q := by
    intro w Q
    ext n
    simp [ev, CP]
  have h_step_hyp_7280 : ∀ w, (fun j => ev w (LinearRecurrenceNs96 j)) = V w := by
    intro w
    funext j
    fin_cases j
    · exact h_eq_hyp_8762 w CoreArithmeticNs1234
    · exact h_eq_hyp_8762 w PolynomialRingsNs220
    · ext n
      simp only [ev, LinearRecurrenceNs96, T, V, S, PowerSeries.coeff_map]
      simp [map_sum, sum_mem_lem_1816]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ w, ev w Φ =
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) * h_step_hyp_36112 - Y w := by
    intro w
    have h_step_hyp_24368 : ∀ q : ℚ, ev w (PowerSeries.C (Polynomial.C q)) = PowerSeries.C (q : ℂ) := by
      intro q
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp
    have h_step_hyp_41838 : ev w (PowerSeries.C (Polynomial.X ^ (2 * t).val)) =
        PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) := by
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
      rw [hz, ZMod.natCast_zmod_val, mul_comm]
    simp only [Φ, map_sub, map_mul, map_sum, matrix_le_lem_6, h_step_hyp_7280, h_eq_hyp_8762, h_step_hyp_24368, h_step_hyp_41838, X, Y, h_step_hyp_36112]
  have h_eventually_hyp_10 : ev 1 Φ = 0 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    simpa using hB 1
  have h_step_hyp_61040 : ∀ w, ev w Φ = 0 := by
    intro w
    ext n
    have h1 := congrArg (PowerSeries.coeff n) h_eventually_hyp_10
    simp only [ev, PowerSeries.coeff_map, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Units.val_one] at h1 ⊢
    exact poly_zmod_eq_zero_lem h1 w
  have key := (matrix_linear_eq_of_mvpoly_poly_lem_12 u).symm.trans (h_step_hyp_61040 u)
  have core_arithmetic_eq_of_matrix_lem_356 := hB u
  have h_det_hyp_82 : X u ≠ 0 := by
    obtain ⟨-, hne'⟩ := sum_mem_lem_2058 g MatrixLinearNs1836 (ZMod.stdAddChar t) h_eventually_hyp_76 s tt a matrix_det_ne_zero_of_lin_indep_lem_4 k hs ht hrel
      ((u⁻¹ : (ZMod h)ˣ) : ZMod h).val
    obtain ⟨h_le_hyp_8912, hτ1⟩ := hne' coeff_ne_zero_of_val_lem
    exact (sum_mem_lem_602 (c := V u) h_step_hyp_11556 val_fld_2596 h_le_hyp_14786 (h_step_hyp_40278 _ (ZMod.val_coe_unit_coprime _)) s a).matrix_linear_ne_zero_lem_18
      hτ1
  have hdiff : X u * h_step_hyp_36112 * (PowerSeries.C (ZMod.stdAddChar (2 * t * (u : ZMod h))) -
      PowerSeries.C (ZMod.stdAddChar (2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)))) = 0 := by
    linear_combination key - core_arithmetic_eq_of_matrix_lem_356
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact absurd h0 (mul_ne_zero h_det_hyp_82 val_fld_4718)
  · have h1 := congrArg (PowerSeries.coeff 0) (sub_eq_zero.mp h0)
    simp only [PowerSeries.coeff_zero_C] at h1
    have h2 := ZMod.injective_stdAddChar h1
    have hu : ((u⁻¹ : (ZMod h)ˣ) : ZMod h) * u = 1 := Units.inv_mul u
    calc 2 * t * ((u : ZMod h) ^ 2 - 1)
        = (2 * t * (u : ZMod h) - 2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)) * u := by
          linear_combination (2 * t) * hu
      _ = 0 := by rw [h2, sub_self, zero_mul]

end Corollaries
