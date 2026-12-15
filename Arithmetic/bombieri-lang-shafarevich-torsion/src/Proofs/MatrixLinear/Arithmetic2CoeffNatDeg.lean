module
public import Proofs.MatrixLinear.Arithmetic2FinrankLogNat

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
namespace MatrixLinearNs2584
open NumberField Polynomial

theorem coeff_prop_of_nat_deg_sum_lem_6 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) (d : ℕ) (r : R[X])
    (h : r.natDegree < d) : aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]

variable {F : Type} [Field F] [NumberField F]

theorem coeff_eq_of_nat_deg_lem_62 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) : b.repr (aeval θ r) i = (r.coeff i : ℚ) := by
  have e : aeval θ r = ∑ a : Fin d, ((r.coeff a : ℤ) : ℚ) • b a := by
    rw [coeff_prop_of_nat_deg_sum_lem_6 θ d r h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

theorem matrix_linear_eq_zero_of_nat_deg_lem_8 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (h0 : aeval θ r = 0) : r = 0 := by
  ext i
  by_cases hi : i < d
  · have := coeff_eq_of_nat_deg_lem_62 d θ b hb r h ⟨i, hi⟩
    rw [h0, map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this.symm
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem matrix_linear_dvd_of_nat_deg_lem (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (f : ℤ[X]) (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = d) (hd : 0 < d) (hf : aeval θ f = 0)
    (R : ℤ[X]) (h0 : aeval θ R = 0) : f ∣ R := by
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at IsPolyCoeffNatDegLePred6; omega
  rw [← modByMonic_eq_zero_iff_dvd h_step_hyp_18768]
  refine matrix_linear_eq_zero_of_nat_deg_lem_8 d θ b hb _ (IsPolyCoeffNatDegLePred6 ▸ natDegree_modByMonic_lt R h_step_hyp_18768 hf1) ?_
  have e : R %ₘ f + f * (R /ₘ f) = R := by simpa using modByMonic_add_div (p := R) (q := f)
  have : aeval θ R = aeval θ (R %ₘ f) + aeval θ f * aeval θ (R /ₘ f) := by
    conv_lhs => rw [← e]
    rw [map_add, map_mul]
  rw [hf, zero_mul, add_zero, h0] at this
  exact this.symm

theorem mvpoly_poly_exists_lem_72 (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p := by
  have := aeval_algebraMap_apply F θ p
  exact this.symm

theorem lin_indep_eq_lem_2 {x y : 𝓞 F} (h : (x : F) = (y : F)) : x = y := RingOfIntegers.ext h

theorem lin_indep_eq_lem_12 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hind.map' ((algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap)
      (LinearMap.ker_eq_bot.2 (fun x y h => lin_indep_eq_lem_2 h))
    convert this using 1
    funext a
    simp
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1

theorem matrix_linear_eq_of_lin_indep_nat_deg_lem (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := IsIntegral.of_finite ℚ θ
  have hm := minpoly.monic hint
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ θ (by rw [aeval_map_algebraMap]; exact hf)
  have hdm : (f.map (algebraMap ℤ ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), IsPolyCoeffNatDegLePred6]
  refine (eq_of_monic_of_dvd_of_natDegree_le hm (h_step_hyp_18768.map _) hdvd ?_).symm
  rw [hdm]
  by_contra hlt
  push_neg at hlt
  have e := coeff_prop_of_nat_deg_sum_lem_6 θ d (minpoly ℚ θ) hlt
  rw [minpoly.aeval] at e
  have := (Fintype.linearIndependent_iff.1 hind) (fun a => (minpoly ℚ θ).coeff a) e.symm ⟨_, hlt⟩
  simp only at this
  have h1 : (minpoly ℚ θ).coeff (minpoly ℚ θ).natDegree = 1 := hm
  rw [h1] at this
  exact one_ne_zero this

theorem matrix_linear_eq_lem_9690 {S : Type} [CommRing S] [Algebra ℤ S] (θ : S) (f : ℤ[X]) (hf : aeval θ f = 0) (p : ℤ[X]) :
    aeval θ (p %ₘ f) = aeval θ p := by
  have e : p %ₘ f + f * (p /ₘ f) = p := by simpa using modByMonic_add_div (p := p) (q := f)
  conv_rhs => rw [← e]
  rw [map_add, map_mul, hf, zero_mul, add_zero]

def finrankLinIndepDef_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (core_arithmetic_prop_of_abs_lem_6 : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, core_arithmetic_prop_of_abs_lem_6⟩⟩; basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp

theorem matrix_linear_eq_of_finrank_lin_indep_lem_6 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (a : Fin d) : (finrankLinIndepDef_2 d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis a = θ ^ (a : ℕ) :=
  (finrankLinIndepDef_2 d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis_eq_pow a

theorem mvpoly_poly_discr_eq_lem (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (f : ℤ[X]) (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (finrankLinIndepDef_2 d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  rw [Algebra.discr_powerBasis_eq_norm, hd]
  have hg : (finrankLinIndepDef_2 d θ hind hd core_arithmetic_prop_of_abs_lem_6).gen = θ := rfl
  rw [hg, matrix_linear_eq_of_lin_indep_nat_deg_lem d θ hind f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 hf, derivative_map, aeval_map_algebraMap]

theorem matrix_linear_prop_of_discr_finrank_lem_4 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (f : ℤ[X]) (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = d)
    (hf : aeval θ f = 0) (Δ : ℤ) (hΔ : (Δ : ℚ) = Algebra.discr ℚ (finrankLinIndepDef_2 d (θ : F) hind hd core_arithmetic_prop_of_abs_lem_6).basis)
    (x : 𝓞 F) : ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have h_mem_hyp_1680 : aeval (θ : F) f = 0 := by rw [← mvpoly_poly_exists_lem_72, hf]; rfl
  have hg : IsIntegral ℤ (finrankLinIndepDef_2 d (θ : F) hind hd core_arithmetic_prop_of_abs_lem_6).gen := RingOfIntegers.isIntegral_coe θ
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hg (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at IsPolyCoeffNatDegLePred6; omega
  have hlt : (p %ₘ f).natDegree < d := IsPolyCoeffNatDegLePred6 ▸ natDegree_modByMonic_lt p h_step_hyp_18768 hf1
  refine ⟨fun a => (p %ₘ f).coeff a, ?_⟩
  rw [← coeff_prop_of_nat_deg_sum_lem_6 θ d _ hlt]
  apply lin_indep_eq_lem_2
  rw [mvpoly_poly_exists_lem_72, matrix_linear_eq_lem_9690 (θ : F) f h_mem_hyp_1680 p]
  have hp' : aeval (θ : F) p = Algebra.discr ℚ (finrankLinIndepDef_2 d (θ : F) hind hd core_arithmetic_prop_of_abs_lem_6).basis • (x : F) := hp
  rw [hp', ← hΔ, Algebra.smul_def, map_intCast]
  simp

def IsFinrankLinIndepMatrixExistsPred (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i

theorem artin_galois_eq_lem_1140 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (f : ℤ[X]) (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = d)
    (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  have hb := matrix_linear_eq_of_finrank_lin_indep_lem_6 d θ hind hd core_arithmetic_prop_of_abs_lem_6
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at IsPolyCoeffNatDegLePred6; omega
  have hM : Algebra.leftMulMatrix (finrankLinIndepDef_2 d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis (aeval θ (derivative f)) =
      (IsFinrankLinIndepMatrixExistsPred d f).map (algebraMap ℤ ℚ) := by
    refine Matrix.ext fun i j => ?_
    show _ = algebraMap ℤ ℚ (((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i)
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j]
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) = aeval θ ((derivative f * X ^ (j : ℕ)) %ₘ f) := by
      rw [matrix_linear_eq_lem_9690 θ f hf, map_mul, map_pow, aeval_X]
    have hlt : ((derivative f * X ^ (j : ℕ)) %ₘ f).natDegree < d := by
      have := natDegree_modByMonic_lt (derivative f * X ^ (j : ℕ)) h_step_hyp_18768 hf1
      omega
    rw [e]
    refine (coeff_eq_of_nat_deg_lem_62 d θ _ hb _ hlt i).trans ?_
    simp
  have hP : aeval (aeval θ (derivative f)) (IsFinrankLinIndepMatrixExistsPred d f).charpoly = 0 := by
    have h1 : aeval (Algebra.leftMulMatrix (finrankLinIndepDef_2 d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis (aeval θ (derivative f)))
        ((IsFinrankLinIndepMatrixExistsPred d f).charpoly.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hM, ← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [aeval_algHom_apply] at h1
    have h2 := Algebra.leftMulMatrix_injective (finrankLinIndepDef_2 d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis (h1.trans (map_zero _).symm)
    rwa [aeval_map_algebraMap] at h2
  have diff_det_eq_of_matrix_lem_6 : (((IsFinrankLinIndepMatrixExistsPred d f).det : ℤ) : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) := by
    rw [Algebra.norm_eq_matrix_det (finrankLinIndepDef_2 d θ hind hd core_arithmetic_prop_of_abs_lem_6).basis, hM, ← RingHom.mapMatrix_apply]
    exact RingHom.map_det (algebraMap ℤ ℚ) (IsFinrankLinIndepMatrixExistsPred d f)
  have h_step_hyp_63322 : (IsFinrankLinIndepMatrixExistsPred d f).det = (-1) ^ d * (IsFinrankLinIndepMatrixExistsPred d f).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hR : aeval θ (derivative f * (divX (IsFinrankLinIndepMatrixExistsPred d f).charpoly).comp (derivative f) +
      C ((IsFinrankLinIndepMatrixExistsPred d f).charpoly.coeff 0)) = 0 := by
    have e := X_mul_divX_add (IsFinrankLinIndepMatrixExistsPred d f).charpoly
    have : aeval θ (derivative f * (divX (IsFinrankLinIndepMatrixExistsPred d f).charpoly).comp (derivative f) +
        C ((IsFinrankLinIndepMatrixExistsPred d f).charpoly.coeff 0)) = aeval (aeval θ (derivative f)) (IsFinrankLinIndepMatrixExistsPred d f).charpoly := by
      conv_rhs => rw [← e]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
    rw [this, hP]
  obtain ⟨g, hg⟩ := matrix_linear_dvd_of_nat_deg_lem d θ _ hb f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 core_arithmetic_prop_of_abs_lem_6 hf _ hR
  refine ⟨(IsFinrankLinIndepMatrixExistsPred d f).det, diff_det_eq_of_matrix_lem_6, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX (IsFinrankLinIndepMatrixExistsPred d f).charpoly).comp (derivative f)), ?_⟩
  rw [h_step_hyp_63322, C_mul]
  linear_combination (-(C ((-1 : ℤ) ^ d))) * hg

theorem schemes_curves_eq_lem_22 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem sum_le_lem_332 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem abs_sum_ne_zero_lem {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s, house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem matrix_linear_le_lem_796 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem deriv_coeff_nat_deg_le_lem_6 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using matrix_linear_le_lem_796
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (schemes_curves_eq_lem_22 _ _).trans (mul_le_mul_of_nonneg_right ih (sum_le_lem_332 _))

theorem deriv_le_of_coeff_nat_deg_lem_2 (d : ℕ) (θ : F) (f : ℤ[X]) (IsPolyCoeffNatDegLePred6 : f.natDegree = d) (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (M : ℝ) (prop_fld_1538 : 0 ≤ M)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (H : ℝ) (h_le_hyp_1782 : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * ((M * d) * H ^ (d - 1)) := by
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [coeff_prop_of_nat_deg_sum_lem_6 θ d _ hlt]
  refine (abs_sum_ne_zero_lem _ _).trans ?_
  have h_abs_hyp_36 : ∀ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ (M * d) * H ^ (d - 1) := by
    intro a
    rw [zsmul_eq_mul]
    refine (schemes_curves_eq_lem_22 _ _).trans ?_
    apply mul_le_mul _ _ (sum_le_lem_332 _) (by positivity)
    · refine (hint _).trans ?_
      rw [coeff_derivative]
      push_cast
      rw [abs_mul]
      have ha : |((a : ℕ) : ℝ) + 1| ≤ d := by
        rw [abs_of_nonneg (by positivity)]
        have : (a : ℕ) + 1 ≤ d := a.2
        exact_mod_cast this
      exact mul_le_mul (hc _) ha (abs_nonneg _) prop_fld_1538
    · refine (deriv_coeff_nat_deg_le_lem_6 _ _).trans ?_
      calc house θ ^ (a : ℕ) ≤ H ^ (a : ℕ) := pow_le_pow_left₀ (sum_le_lem_332 _) hθ _
        _ ≤ H ^ (d - 1) := pow_le_pow_right₀ h_le_hyp_1782 (by have := a.2; omega)
  calc ∑ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ ∑ a : Fin d, (M * d) * H ^ (d - 1) :=
        Finset.sum_le_sum fun a _ => h_abs_hyp_36 a
    _ = d * ((M * d) * H ^ (d - 1)) := by simp

theorem finrank_abs_le_lem_4 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem coeff_abs_le_of_finrank_lem (d : ℕ) (θ : F) (hd : Module.finrank ℚ F = d) (f : ℤ[X])
    (artin_galois_exists_of_submodule_matrix_lem : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ (max 1 (house θ)) ^ d * 2 ^ d := by
  have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [artin_galois_exists_of_submodule_matrix_lem, Polynomial.coeff_map, hd] at hc
  have e : ‖(algebraMap ℤ ℚ) (f.coeff i)‖ = |(f.coeff i : ℝ)| := by
    simp [Int.norm_eq_abs]
  rw [e, max_comm] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

theorem matrix_linear_le_of_log_abs_lem_4 (d : ℕ) (core_arithmetic_prop_of_abs_lem_6 : 0 < d) (N : ℤ) (H X : ℝ) (h_le_hyp_1782 : 1 ≤ H) (hX : 1 ≤ X)
    (hL : Real.log H ≤ 2 * ((d : ℝ) + 1) * X)
    (hN : |(N : ℝ)| ≤ ((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :
    artinGaloisDef N ≤ 4 * ((d : ℝ) + 1) ^ 3 * X := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_prop_of_abs_lem_6
  have core_arithmetic_exists_lem_828 : (d : ℝ) ≠ 0 := by positivity
  have h_ne_zero_hyp_280 : H ≠ 0 := by positivity
  have prop_fld_1538 : H ^ d * 2 ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_280) (by norm_num)
  have h_log_hyp_324 : H ^ d * 2 ^ d * (d : ℝ) ≠ 0 := mul_ne_zero prop_fld_1538 core_arithmetic_exists_lem_828
  have hP : H ^ (d - 1) ≠ 0 := pow_ne_zero _ h_ne_zero_hyp_280
  have hX1 : H ^ d * 2 ^ d * (d : ℝ) * H ^ (d - 1) ≠ 0 := mul_ne_zero h_log_hyp_324 hP
  have hB1 : (1 : ℝ) ≤ (d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1)) := by
    have e1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ h_le_hyp_1782
    have e2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have matrix_linear_eq_lem_9940 : (1 : ℝ) ≤ H ^ (d - 1) := one_le_pow₀ h_le_hyp_1782
    have matrix_linear_eq_lem_662 : (1 : ℝ) ≤ H ^ d * 2 ^ d := one_le_mul_of_one_le_of_one_le e1 e2
    have matrix_linear_eq_lem_8308 : (1 : ℝ) ≤ H ^ d * 2 ^ d * d := one_le_mul_of_one_le_of_one_le matrix_linear_eq_lem_662 hdR
    exact one_le_mul_of_one_le_of_one_le hdR (one_le_mul_of_one_le_of_one_le matrix_linear_eq_lem_8308 matrix_linear_eq_lem_9940)
  unfold artinGaloisDef
  have h1 : Real.log (max 1 |(N : ℝ)|) ≤ Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :=
    Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hN)
  have h2 : Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) =
      (d : ℝ) * (2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d - 1 : ℕ) : ℝ)) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul core_arithmetic_exists_lem_828 hX1, Real.log_mul h_log_hyp_324 hP, Real.log_mul prop_fld_1538 core_arithmetic_exists_lem_828,
      Real.log_mul (pow_ne_zero _ h_ne_zero_hyp_280) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub core_arithmetic_prop_of_abs_lem_6]; simp
  rw [hc] at h2
  have h_diff_hyp_84 : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_le_hyp_4022 : 0 ≤ Real.log H := Real.log_nonneg h_le_hyp_1782
  have a1 : (2 * (d : ℝ) - 1) * Real.log H ≤ (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1) * X) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have a2 : (d : ℝ) * Real.log 2 ≤ d := mul_le_of_le_one_right (by positivity) polynomial_rings_mem_of_mvpoly_poly_lem_170
  have a3 : (d : ℝ) ≤ d * X := le_mul_of_one_le_right (by positivity) hX
  have core_arithmetic_le_lem_4728 : 2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d : ℝ) - 1)) * Real.log H ≤
      (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) * X := by
    nlinarith
  have core_arithmetic_le_lem_2850 := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_4728 (show (0 : ℝ) ≤ d by positivity)
  have core_arithmetic_le_lem_3670 : (d : ℝ) * (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) ≤ 4 * ((d : ℝ) + 1) ^ 3 := by
    nlinarith
  have core_arithmetic_le_lem_3792 := mul_le_mul_of_nonneg_right core_arithmetic_le_lem_3670 (show (0 : ℝ) ≤ X by linarith)
  rw [h2] at h1
  nlinarith

end MatrixLinearNs2584

open MatrixLinearNs2584 Polynomial NumberField in
theorem mvpoly_poly_ne_zero_lem_194 : PolyFinrankLinIndepStruct := by
  intro F _ _ d θ f hd h_step_hyp_18768 IsPolyCoeffNatDegLePred6 witt_subspace_prop_of_mvpoly_poly_lem_138 hind hH
  have core_arithmetic_prop_of_abs_lem_6 : 0 < d := hd ▸ Module.finrank_pos
  have h_eq_hyp_6332 := lin_indep_eq_lem_12 d θ hind
  have h_mem_hyp_1680 : aeval (θ : F) f = 0 := by rw [← mvpoly_poly_exists_lem_72, witt_subspace_prop_of_mvpoly_poly_lem_138]; rfl
  have artin_galois_exists_of_submodule_matrix_lem := matrix_linear_eq_of_lin_indep_nat_deg_lem d (θ : F) h_eq_hyp_6332 f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 h_mem_hyp_1680
  obtain ⟨N, hN, A, B, hAB⟩ := artin_galois_eq_lem_1140 d (θ : F) h_eq_hyp_6332 hd core_arithmetic_prop_of_abs_lem_6 f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 h_mem_hyp_1680
  have h_log_hyp_246 : N = Algebra.norm ℤ (aeval θ (derivative f)) := by
    have h1 := Algebra.coe_norm_int (aeval θ (derivative f))
    rw [mvpoly_poly_exists_lem_72, ← hN] at h1
    exact_mod_cast h1.symm
  have hs : ((-1 : ℤ) ^ (d * (d - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h_abs_hyp_118 : |(((-1 : ℤ) ^ (d * (d - 1) / 2) : ℤ) : ℝ)| = 1 := by simp
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A, C ((-1) ^ (d * (d - 1) / 2)) * B, ?_⟩, ?_, ?_⟩
  · refine mul_ne_zero hs ?_
    intro val_fld_4070
    have hY : aeval (θ : F) (derivative f) = 0 := by
      have : Algebra.norm ℚ (aeval (θ : F) (derivative f)) = 0 := by rw [← hN, val_fld_4070]; simp
      exact (Algebra.norm_eq_zero_iff).1 this
    have hlt : (derivative f).natDegree < d := by
      have := natDegree_derivative_lt (p := f) (by omega)
      omega
    have h0 := matrix_linear_eq_zero_of_nat_deg_lem_8 d (θ : F) _ (matrix_linear_eq_of_finrank_lin_indep_lem_6 d (θ : F) h_eq_hyp_6332 hd core_arithmetic_prop_of_abs_lem_6) _ hlt hY
    have hc := congrArg (fun p => Polynomial.coeff p (d - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have e : d - 1 + 1 = d := by omega
    rw [e] at hc
    have hlead : f.coeff d = 1 := by rw [← IsPolyCoeffNatDegLePred6]; exact h_step_hyp_18768
    rw [hlead, one_mul] at hc
    have : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by push_cast [Nat.cast_sub core_arithmetic_prop_of_abs_lem_6]; ring
    rw [this] at hc
    omega
  · rw [C_mul, ← hAB]
    ring
  · have hX := discr_abs_le_lem_20 F
    have h_le_hyp_1782 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    have hc := coeff_abs_le_of_finrank_lem d (θ : F) hd f artin_galois_exists_of_submodule_matrix_lem
    have h_step_hyp_7268 := deriv_le_of_coeff_nat_deg_lem_2 d (θ : F) f IsPolyCoeffNatDegLePred6 core_arithmetic_prop_of_abs_lem_6 _ (by positivity) hc _ h_le_hyp_1782 (le_max_right _ _)
    have hnorm := finrank_abs_le_lem_4 (aeval θ (derivative f))
    rw [mvpoly_poly_exists_lem_72, hd, ← h_log_hyp_246] at hnorm
    have hN' : |(N : ℝ)| ≤ ((d : ℝ) * ((max 1 (house (θ : F)) ^ d * 2 ^ d * d) * max 1 (house (θ : F)) ^ (d - 1))) ^ d :=
      hnorm.trans (pow_le_pow_left₀ (sum_le_lem_332 _) h_step_hyp_7268 _)
    have hb := matrix_linear_le_of_log_abs_lem_4 d core_arithmetic_prop_of_abs_lem_6 N _ _ h_le_hyp_1782 hX hH hN'
    have e : artinGaloisDef ((-1) ^ (d * (d - 1) / 2) * N) = artinGaloisDef N := by
      unfold artinGaloisDef
      rw [Int.cast_mul, abs_mul, h_abs_hyp_118, one_mul]
    rw [e]
    exact hb
  · refine matrix_linear_prop_of_discr_finrank_lem_4 d θ h_eq_hyp_6332 hd core_arithmetic_prop_of_abs_lem_6 f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 witt_subspace_prop_of_mvpoly_poly_lem_138 _ ?_
    rw [mvpoly_poly_discr_eq_lem d (θ : F) h_eq_hyp_6332 hd core_arithmetic_prop_of_abs_lem_6 f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 h_mem_hyp_1680, ← hN]
    push_cast
    ring

end Arithmetic2
