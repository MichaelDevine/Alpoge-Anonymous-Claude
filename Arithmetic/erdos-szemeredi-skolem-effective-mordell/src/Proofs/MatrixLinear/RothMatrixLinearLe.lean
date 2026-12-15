module
public import Proofs.PolynomialRings.RothMvpolyPolySqrt
public import Proofs.WittSubspace.RothWittSubspaceLe
public import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem matrix_linear_le_of_prime_lem_40 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (h : k ≤ k') : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := by
  unfold submoduleAbsDef_20
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans ?_)
  exact_mod_cast h

private theorem matrix_linear_le_of_prime_lem_10 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem witt_subspace_mem_of_submodule_lem_22 {A : Type} [CommSemiring A] {R : Type} [Semiring R] [Algebra A R]
    {M M' N N' : Submodule A R} (hM : M ≤ M') (hN : N ≤ N') {x : R} (hx : x ∈ M * N) : x ∈ M' * N' :=
  have h : M * N ≤ M' * N' := mul_le_mul' hM hN
  h hx

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_30 (hMin : IsMvpolyPolyPrimeDvdPred) (h_eq_hyp_244 : IsPrimeCoprimeNeZeroPred2) (h_step_hyp_55878 : IsMatrixLinearLePred6) (h_computable_hyp_72 : IsCoprimeNeZeroPred)
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hF : F.IsHomogeneous d) (hr : 2 ≤ r) (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0) (ha₀ : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0) (j : PolynomialRingsStruct322 (r ^ 2 + 1)) :
    eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyAbsDef_42 F (r ^ 2 + 1) j) = 0 := by
  rcases j with j | j
  · fin_cases j
    · show eval (mvpolyPolyPrimeDef_20 r F x y) (X (Sum.inl 2) - rename (mvpolyPolyDef_292 (r ^ 2 + 1)) F) = 0
      rw [map_sub, eval_X, eval_rename]
      have hz : mvpolyPolyPrimeDef_20 r F x y ∘ mvpolyPolyDef_292 (r ^ 2 + 1) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [hz]
      exact sub_self (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y)
    · show eval (mvpolyPolyPrimeDef_20 r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      rw [map_sub, map_mul, eval_X, eval_X, eval_X]
      have hs := (h_eq_hyp_244 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) ha₀ hy.ne' hm
        fun l k hl h1 h2 => hMin d F x y l k hF hxy hl h1 h2).1
      show y - (wittSubspaceDef_428 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) * (IsProdLePred4 (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) = 0
      rw [← Nat.cast_mul, hs, Int.natAbs_of_nonneg hy.le, sub_self]
  · show eval (mvpolyPolyPrimeDef_20 r F x y) (X (Sum.inl 2) - X (Sum.inr (j, 0)) ^ (j : ℕ) * X (Sum.inr (j, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X]
    have hd := (h_computable_hyp_72 h_step_hyp_55878 r (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) hr hm).1 j
    have hd' : ((mvpolyPolyProdDef_24 r j (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) ^ (j : ℕ)) ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.2 hd
    show polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y - (mvpolyPolyProdDef_24 r j (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) ^ (j : ℕ) *
      (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y / (mvpolyPolyProdDef_24 r j (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) y (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) : ℤ) ^ (j : ℕ)) = 0
    rw [Int.mul_ediv_cancel' hd', sub_self]

private theorem supp_le_of_mvpoly_poly_lem_18 {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ PolynomialRingsNs2010 F := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.2 hm))

theorem matrix_linear_eq_lem_1230 : IsSqrtLePred6 := by
  intro h_step_hyp_61488 h_subset_hyp_210 hS hY hE IsConvexMeasureExistsPred82 h_step_hyp_14894 h_step_hyp_55878 h_eq_hyp_244 h_computable_hyp_72 hMin d k r ν e h hd hν h5 h_dvd_hyp_98 hr h_mem_hyp_4110 he F hF ha₀
  have hW : Roth.wt 1 1 = 1 := by
    funext i
    fin_cases i <;> rfl
  have h_step_hyp_12456 : Data2 1 1 d F := ⟨one_pos, le_rfl, Nat.coprime_one_left 1, by omega, hW ▸ hF.1, hF.2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨D, hD0, h_discr_eq_hyp_4, h_eq_hyp_986⟩ := h_step_hyp_61488 1 1 d F h_step_hyp_12456
  refine ⟨D, hD0, ?_, ?_⟩
  · have hF0 : F ≠ 0 := by
      rintro rfl
      exact ha₀ (by simp [polynomial_rings_eq_of_mvpoly_poly_lem_288])
    have val_fld_5668 := supp_le_of_mvpoly_poly_lem_18 hF0
    have h_le_hyp_4022 : 0 ≤ Real.log (PolynomialRingsNs2010 F) := Real.log_nonneg val_fld_5668
    rw [max_eq_right val_fld_5668] at h_discr_eq_hyp_4
    have h_le_hyp_2760 : ((8 * d * (d + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast h_dvd_hyp_98
    push_cast at h_le_hyp_2760
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine h_discr_eq_hyp_4.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_2760 (by linarith : (0 : ℝ) ≤ 1 + Real.log (PolynomialRingsNs2010 F)), mul_nonneg core_arithmetic_exists_lem_828 h_le_hyp_4022,
      mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 core_arithmetic_exists_lem_828) h_le_hyp_4022]
  intro x y hx hy hxy hm p hpf hkp hpd lam s M τ val_fld_4140 hs hM h_log_hyp_324 hτ h_le_hyp_8702 hτ1 hτ2
  have witt_subspace_eq_lem_1574 : (d + ν + 2) ^ 3 + e ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h_mem_hyp_4110
  have h_le_hyp_4358 : (d + ν + 2) ^ 3 ≤ k := by omega
  have h_le_hyp_332 : (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by exact_mod_cast witt_subspace_eq_lem_1574
  have prop_fld_1748 : (d + ν + 2) ^ 5 < p := lt_of_le_of_lt h5 hkp
  have core_arithmetic_prop_of_abs_lem_6 : d < p := by nlinarith
  have h_nat_deg_hyp : ¬ (p : ℤ) ∣ D := fun h' => hpd (dvd_mul_of_dvd_right h' _)
  have matrix_linear_eq_lem_7668 : ¬ (p : ℤ) ∣ x * y * polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y := fun h' => hpd (dvd_mul_of_dvd_left h' _)
  obtain ⟨E, B, h_step_hyp_4904, hB, h_sum_mem_hyp_72, h_step_hyp_53676, h_step_hyp_28428⟩ :=
    h_subset_hyp_210 p d ν F x y hF (by omega) (by omega) prop_fld_1748 (h_eq_hyp_986 p hpf h_nat_deg_hyp core_arithmetic_prop_of_abs_lem_6) matrix_linear_eq_lem_7668
  have h_step_hyp_9670 : E ≤ (((d + ν + 2) ^ 3 : ℕ) : ℝ) + e := by
    push_cast
    linarith
  have h_exp_eq_hyp_8 : E ≤ (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) := by
    push_cast at h_step_hyp_9670 ⊢
    linarith
  obtain ⟨P, hP, hR⟩ := hS p 2 d ((d + ν + 2) ^ 3 + e) ν (r ^ 2 + 1) F _ E lam s M τ (by norm_num) (by omega) hF.1 h_sum_mem_hyp_72
    h_exp_eq_hyp_8 h_step_hyp_53676 val_fld_4140 hs hM h_log_hyp_324 hτ h_le_hyp_8702 hτ1 hτ2
  obtain ⟨hP', h_step_hyp_1450⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, h_step_hyp_37492⟩ := Submodule.mem_inf.1 hP'
  have h_mem_hyp_1110 : P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k : ℝ) := matrix_linear_le_of_prime_lem_10 h_le_hyp_332 hP1
  have h_mem_hyp_1184 : P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => 2) (MatrixLinearNs370.AlgClosureLoc6 p) τ
      (lam * ((1 + s) * ((((d + ν + 2) ^ 3 : ℕ) : ℝ) + e) - ((ν : ℝ) - 1) * ((1 + s) * d - M))) :=
    matrix_linear_le_of_prime_lem_10 (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left h_step_hyp_9670 (by linarith)) _) val_fld_4140) h_step_hyp_37492
  have h_le_hyp_15350 : primeDef_244 p 2 (r ^ 2 + 1) (IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ ((d + ν + 2) ^ 3) * B) - P ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) 2 k (mvpolyPolyDef_1302 p 2 (r ^ 2 + 1) F) *
        IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k :=
    witt_subspace_mem_of_submodule_lem_22 (matrix_linear_le_of_prime_lem_40 _ witt_subspace_eq_lem_1574) (matrix_linear_le_of_prime_lem_10 h_le_hyp_332) hR
  have h_sum_hyp_130 : primeDef_244 p 2 (r ^ 2 + 1) B ∈
      IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
    have hle : E - (((d + ν + 2) ^ 3 : ℕ) : ℝ) ≤ ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h_le_hyp_4358]
      push_cast at h_step_hyp_9670 h_le_hyp_332 ⊢
      linarith
    exact WittSubspaceNs372.witt_subspace_mem_lem_462 (φ := mvpolyPolyDef_292 (r ^ 2 + 1)) (fun _ => rfl) (matrix_linear_le_of_prime_lem_10 hle hB)
  have h_ne_zero_hyp_810 : P ∈ (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p)
      {IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _)
        (X (Sum.inl 3) : MvPolynomial (PolynomialRingsStruct234 (r ^ 2 + 1)) ℤ)) ^ ((d + ν + 2) ^ 3)} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) 2 k (mvpolyPolyDef_1302 p 2 (r ^ 2 + 1) F)) *
          IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
    have h1 := hY p 2 k (r ^ 2 + 1) ((d + ν + 2) ^ 3) F _ (by norm_num) h_le_hyp_4358 h_sum_hyp_130
    rw [← mvpoly_poly_eq_of_prime_lem_24 (by norm_num : 1 ≤ 2)] at h1
    have h2 := sub_mem h1 (witt_subspace_mem_of_submodule_lem_22 le_sup_right le_rfl h_le_hyp_15350)
    rwa [sub_sub_cancel] at h2
  have hg : ((ν - 2 : ℕ) : ℝ) + 1 = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h_tot_deg_le_hyp_60 : P ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ⊓
      IsSubmoduleAbsLePred4 p (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_618 (r ^ 2 + 1)) (((ν - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, h_step_hyp_1450⟩
  have h_step_hyp_13926 : ∀ j : Fin (r ^ 2 + 1), ((j : ℕ) + 1 : ℝ) * (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by
    intro j
    have : ((j : ℕ) + 1) * ((d + ν + 2) ^ 3 + e) ≤ k := le_trans (Nat.mul_le_mul_right _ j.isLt) h_mem_hyp_4110
    exact_mod_cast this
  have hrel := matrix_linear_eq_zero_of_mvpoly_poly_lem_30 hMin h_eq_hyp_244 h_step_hyp_55878 h_computable_hyp_72 hF.1 hr hy hxy hm ha₀
  have hz := IsConvexMeasureExistsPred82 p 2 k (r ^ 2 + 1) F (mvpolyPolyPrimeDef_20 r F x y) _ (by norm_num) hrel h_le_hyp_15350
  rw [map_sub, h_step_hyp_14894 p 2 r F x y, sub_eq_zero] at hz
  refine ⟨P, Submodule.mem_sup_left ?_, hz ▸ h_step_hyp_28428⟩
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_mem_hyp_1110, h_mem_hyp_1184⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun j => ?_⟩)⟩)
  · exact witt_subspace_mem_of_submodule_lem_22 le_sup_left le_rfl h_ne_zero_hyp_810
  · have hU : IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => 2) (MatrixLinearNs370.AlgClosureLoc6 p)
        (MvPolynomial.map (Int.castRingHom _) (mvpolyPolyDef_512 (r ^ 2 + 1) 0 (Sum.inl 1))) ^
          absDef_68 (r ^ 2 + 1) (2 - 1) ((d + ν + 2) ^ 3) (3 * h) ν 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 (r ^ 2 + 1) => 2)) h_mem_hyp_1110
    rw [one_mul] at h1
    simp only [hU]
    exact witt_subspace_mem_of_submodule_lem_22 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact witt_subspace_mem_of_submodule_lem_22 le_sup_left le_rfl (hE p 2 k (r ^ 2 + 1) F (ν - 2) j _ P (by norm_num) (h_step_hyp_13926 j) h_tot_deg_le_hyp_60)

end Arithmetic2.Roth
