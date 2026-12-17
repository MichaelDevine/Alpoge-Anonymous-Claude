module
public import Proofs.NumberField.NumberFieldMvpolyPoly13

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
namespace NumberFieldPolyNs9
open NumberField Polynomial

theorem sum_lem_47 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) (d : ℕ) (r : R[X])
    (h : r.natDegree < d) : aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]

variable {F : Type} [Field F] [NumberField F]

theorem aux_lem_31750 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) : b.repr (aeval θ r) i = (r.coeff i : ℚ) := by
  have e : aeval θ r = ∑ a : Fin d, ((r.coeff a : ℤ) : ℚ) • b a := by
    rw [sum_lem_47 θ d r h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

theorem eq_zero_of_aeval_lem_5 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (h0 : aeval θ r = 0) : r = 0 := by
  ext i
  by_cases hi : i < d
  · have := aux_lem_31750 d θ b hb r h ⟨i, hi⟩
    rw [h0, map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this.symm
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem of_aeval_lem_2 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (f : ℤ[X]) (h_step_16576 : f.Monic) (aux_sym_8921 : f.natDegree = d) (hd : 0 < d) (hf : aeval θ f = 0)
    (R : ℤ[X]) (h0 : aeval θ R = 0) : f ∣ R := by
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at aux_sym_8921; omega
  rw [← modByMonic_eq_zero_iff_dvd h_step_16576]
  refine eq_zero_of_aeval_lem_5 d θ b hb _ (aux_sym_8921 ▸ natDegree_modByMonic_lt R h_step_16576 hf1) ?_
  have e : R %ₘ f + f * (R /ₘ f) = R := by simpa using modByMonic_add_div (p := R) (q := f)
  have : aeval θ R = aeval θ (R %ₘ f) + aeval θ f * aeval θ (R /ₘ f) := by
    conv_lhs => rw [← e]
    rw [map_add, map_mul]
  rw [hf, zero_mul, add_zero, h0] at this
  exact this.symm

theorem aeval_eq_lem_38 (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p := by
  have := aeval_algebraMap_apply F θ p
  exact this.symm

theorem aux_eq_lem_198 {x y : 𝓞 F} (h : (x : F) = (y : F)) : x = y := RingOfIntegers.ext h

theorem lin_indep_lem_7 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hind.map' ((algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap)
      (LinearMap.ker_eq_bot.2 (fun x y h => aux_eq_lem_198 h))
    convert this using 1
    funext a
    simp
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1

theorem aux_eq_lem_276 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (h_step_16576 : f.Monic) (aux_sym_8921 : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := IsIntegral.of_finite ℚ θ
  have hm := minpoly.monic hint
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ θ (by rw [aeval_map_algebraMap]; exact hf)
  have hdm : (f.map (algebraMap ℤ ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), aux_sym_8921]
  refine (eq_of_monic_of_dvd_of_natDegree_le hm (h_step_16576.map _) hdvd ?_).symm
  rw [hdm]
  by_contra hlt
  push_neg at hlt
  have e := sum_lem_47 θ d (minpoly ℚ θ) hlt
  rw [minpoly.aeval] at e
  have := (Fintype.linearIndependent_iff.1 hind) (fun a => (minpoly ℚ θ).coeff a) e.symm ⟨_, hlt⟩
  simp only at this
  have h1 : (minpoly ℚ θ).coeff (minpoly ℚ θ).natDegree = 1 := hm
  rw [h1] at this
  exact one_ne_zero this

theorem aeval_eq_of_poly_lem_42 {S : Type} [CommRing S] [Algebra ℤ S] (θ : S) (f : ℤ[X]) (hf : aeval θ f = 0) (p : ℤ[X]) :
    aeval θ (p %ₘ f) = aeval θ p := by
  have e : p %ₘ f + f * (p /ₘ f) = p := by simpa using modByMonic_add_div (p := p) (q := f)
  conv_rhs => rw [← e]
  rw [map_add, map_mul, hf, zero_mul, add_zero]

def finrankLinIndepDef_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (aux_sym_4142 : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, aux_sym_4142⟩⟩; basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp

theorem eq_of_finrank_lin_indep_lem_3 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (aux_sym_4142 : 0 < d) (a : Fin d) : (finrankLinIndepDef_2 d θ hind hd aux_sym_4142).basis a = θ ^ (a : ℕ) :=
  (finrankLinIndepDef_2 d θ hind hd aux_sym_4142).basis_eq_pow a

theorem aux_sym_9128 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (aux_sym_4142 : 0 < d) (f : ℤ[X]) (h_step_16576 : f.Monic) (aux_sym_8921 : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (finrankLinIndepDef_2 d θ hind hd aux_sym_4142).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  rw [Algebra.discr_powerBasis_eq_norm, hd]
  have hg : (finrankLinIndepDef_2 d θ hind hd aux_sym_4142).gen = θ := rfl
  rw [hg, aux_eq_lem_276 d θ hind f h_step_16576 aux_sym_8921 hf, derivative_map, aeval_map_algebraMap]

theorem sum_eq_of_poly_finrank_lem_2 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (aux_sym_4142 : 0 < d) (f : ℤ[X]) (h_step_16576 : f.Monic) (aux_sym_8921 : f.natDegree = d)
    (hf : aeval θ f = 0) (Δ : ℤ) (hΔ : (Δ : ℚ) = Algebra.discr ℚ (finrankLinIndepDef_2 d (θ : F) hind hd aux_sym_4142).basis)
    (x : 𝓞 F) : ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have h_step_20863 : aeval (θ : F) f = 0 := by rw [← aeval_eq_lem_38, hf]; rfl
  have hg : IsIntegral ℤ (finrankLinIndepDef_2 d (θ : F) hind hd aux_sym_4142).gen := RingOfIntegers.isIntegral_coe θ
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hg (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at aux_sym_8921; omega
  have hlt : (p %ₘ f).natDegree < d := aux_sym_8921 ▸ natDegree_modByMonic_lt p h_step_16576 hf1
  refine ⟨fun a => (p %ₘ f).coeff a, ?_⟩
  rw [← sum_lem_47 θ d _ hlt]
  apply aux_eq_lem_198
  rw [aeval_eq_lem_38, aeval_eq_of_poly_lem_42 (θ : F) f h_step_20863 p]
  have hp' : aeval (θ : F) p = Algebra.discr ℚ (finrankLinIndepDef_2 d (θ : F) hind hd aux_sym_4142).basis • (x : F) := hp
  rw [hp', ← hΔ, Algebra.smul_def, map_intCast]
  simp

def polyMatrixCoeffDef_4 (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i

theorem aux_sym_1393 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (aux_sym_4142 : 0 < d) (f : ℤ[X]) (h_step_16576 : f.Monic) (aux_sym_8921 : f.natDegree = d)
    (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  have hb := eq_of_finrank_lin_indep_lem_3 d θ hind hd aux_sym_4142
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at aux_sym_8921; omega
  have hM : Algebra.leftMulMatrix (finrankLinIndepDef_2 d θ hind hd aux_sym_4142).basis (aeval θ (derivative f)) =
      (polyMatrixCoeffDef_4 d f).map (algebraMap ℤ ℚ) := by
    refine Matrix.ext fun i j => ?_
    show _ = algebraMap ℤ ℚ (((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i)
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j]
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) = aeval θ ((derivative f * X ^ (j : ℕ)) %ₘ f) := by
      rw [aeval_eq_of_poly_lem_42 θ f hf, map_mul, map_pow, aeval_X]
    have hlt : ((derivative f * X ^ (j : ℕ)) %ₘ f).natDegree < d := by
      have := natDegree_modByMonic_lt (derivative f * X ^ (j : ℕ)) h_step_16576 hf1
      omega
    rw [e]
    refine (aux_lem_31750 d θ _ hb _ hlt i).trans ?_
    simp
  have hP : aeval (aeval θ (derivative f)) (polyMatrixCoeffDef_4 d f).charpoly = 0 := by
    have h1 : aeval (Algebra.leftMulMatrix (finrankLinIndepDef_2 d θ hind hd aux_sym_4142).basis (aeval θ (derivative f)))
        ((polyMatrixCoeffDef_4 d f).charpoly.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hM, ← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [aeval_algHom_apply] at h1
    have h2 := Algebra.leftMulMatrix_injective (finrankLinIndepDef_2 d θ hind hd aux_sym_4142).basis (h1.trans (map_zero _).symm)
    rwa [aeval_map_algebraMap] at h2
  have aux_sym_6395 : (((polyMatrixCoeffDef_4 d f).det : ℤ) : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) := by
    rw [Algebra.norm_eq_matrix_det (finrankLinIndepDef_2 d θ hind hd aux_sym_4142).basis, hM, ← RingHom.mapMatrix_apply]
    exact RingHom.map_det (algebraMap ℤ ℚ) (polyMatrixCoeffDef_4 d f)
  have h_step_56076 : (polyMatrixCoeffDef_4 d f).det = (-1) ^ d * (polyMatrixCoeffDef_4 d f).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hR : aeval θ (derivative f * (divX (polyMatrixCoeffDef_4 d f).charpoly).comp (derivative f) +
      C ((polyMatrixCoeffDef_4 d f).charpoly.coeff 0)) = 0 := by
    have e := X_mul_divX_add (polyMatrixCoeffDef_4 d f).charpoly
    have : aeval θ (derivative f * (divX (polyMatrixCoeffDef_4 d f).charpoly).comp (derivative f) +
        C ((polyMatrixCoeffDef_4 d f).charpoly.coeff 0)) = aeval (aeval θ (derivative f)) (polyMatrixCoeffDef_4 d f).charpoly := by
      conv_rhs => rw [← e]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
    rw [this, hP]
  obtain ⟨g, hg⟩ := of_aeval_lem_2 d θ _ hb f h_step_16576 aux_sym_8921 aux_sym_4142 hf _ hR
  refine ⟨(polyMatrixCoeffDef_4 d f).det, aux_sym_6395, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX (polyMatrixCoeffDef_4 d f).charpoly).comp (derivative f)), ?_⟩
  rw [h_step_56076, C_mul]
  linear_combination (-(C ((-1 : ℤ) ^ d))) * hg

theorem aux_lem_237 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem aux_sym_2555 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem aux_decl_294 {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s, house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem aux_sym_3753 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem aux_sym_5406 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using aux_sym_3753
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (aux_lem_237 _ _).trans (mul_le_mul_of_nonneg_right ih (aux_sym_2555 _))

theorem aeval_le_of_poly_coeff_lem_3 (d : ℕ) (θ : F) (f : ℤ[X]) (aux_sym_8921 : f.natDegree = d) (aux_sym_4142 : 0 < d) (M : ℝ) (aux_sym_7333 : 0 ≤ M)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (H : ℝ) (h_step_6656 : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * ((M * d) * H ^ (d - 1)) := by
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [sum_lem_47 θ d _ hlt]
  refine (aux_decl_294 _ _).trans ?_
  have h_step_12338 : ∀ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ (M * d) * H ^ (d - 1) := by
    intro a
    rw [zsmul_eq_mul]
    refine (aux_lem_237 _ _).trans ?_
    apply mul_le_mul _ _ (aux_sym_2555 _) (by positivity)
    · refine (hint _).trans ?_
      rw [coeff_derivative]
      push_cast
      rw [abs_mul]
      have ha : |((a : ℕ) : ℝ) + 1| ≤ d := by
        rw [abs_of_nonneg (by positivity)]
        have : (a : ℕ) + 1 ≤ d := a.2
        exact_mod_cast this
      exact mul_le_mul (hc _) ha (abs_nonneg _) aux_sym_7333
    · refine (aux_sym_5406 _ _).trans ?_
      calc house θ ^ (a : ℕ) ≤ H ^ (a : ℕ) := pow_le_pow_left₀ (aux_sym_2555 _) hθ _
        _ ≤ H ^ (d - 1) := pow_le_pow_right₀ h_step_6656 (by have := a.2; omega)
  calc ∑ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ ∑ a : Fin d, (M * d) * H ^ (d - 1) :=
        Finset.sum_le_sum fun a _ => h_step_12338 a
    _ = d * ((M * d) * H ^ (d - 1)) := by simp

theorem finrank_norm_le_lem_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem aux_le_lem_10105 (d : ℕ) (θ : F) (hd : Module.finrank ℚ F = d) (f : ℤ[X])
    (aux_sym_2099 : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ (max 1 (house θ)) ^ d * 2 ^ d := by
  have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [aux_sym_2099, Polynomial.coeff_map, hd] at hc
  have e : ‖(algebraMap ℤ ℚ) (f.coeff i)‖ = |(f.coeff i : ℝ)| := by
    simp [Int.norm_eq_abs]
  rw [e, max_comm] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

theorem le_of_log_lem_46 (d : ℕ) (aux_sym_4142 : 0 < d) (N : ℤ) (H X : ℝ) (h_step_6656 : 1 ≤ H) (hX : 1 ≤ X)
    (hL : Real.log H ≤ 2 * ((d : ℝ) + 1) * X)
    (hN : |(N : ℝ)| ≤ ((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :
    aux_sym_17 N ≤ 4 * ((d : ℝ) + 1) ^ 3 * X := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_4142
  have aux_sym_6653 : (d : ℝ) ≠ 0 := by positivity
  have h_step_8519 : H ≠ 0 := by positivity
  have aux_sym_7333 : H ^ d * 2 ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ h_step_8519) (by norm_num)
  have h_step_33150 : H ^ d * 2 ^ d * (d : ℝ) ≠ 0 := mul_ne_zero aux_sym_7333 aux_sym_6653
  have hP : H ^ (d - 1) ≠ 0 := pow_ne_zero _ h_step_8519
  have hX1 : H ^ d * 2 ^ d * (d : ℝ) * H ^ (d - 1) ≠ 0 := mul_ne_zero h_step_33150 hP
  have hB1 : (1 : ℝ) ≤ (d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1)) := by
    have e1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ h_step_6656
    have e2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have aux_sym_7858 : (1 : ℝ) ≤ H ^ (d - 1) := one_le_pow₀ h_step_6656
    have aux_sym_755 : (1 : ℝ) ≤ H ^ d * 2 ^ d := one_le_mul_of_one_le_of_one_le e1 e2
    have aux_sym_6595 : (1 : ℝ) ≤ H ^ d * 2 ^ d * d := one_le_mul_of_one_le_of_one_le aux_sym_755 hdR
    exact one_le_mul_of_one_le_of_one_le hdR (one_le_mul_of_one_le_of_one_le aux_sym_6595 aux_sym_7858)
  unfold aux_sym_17
  have h1 : Real.log (max 1 |(N : ℝ)|) ≤ Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :=
    Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hN)
  have h2 : Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) =
      (d : ℝ) * (2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d - 1 : ℕ) : ℝ)) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul aux_sym_6653 hX1, Real.log_mul h_step_33150 hP, Real.log_mul aux_sym_7333 aux_sym_6653,
      Real.log_mul (pow_ne_zero _ h_step_8519) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub aux_sym_4142]; simp
  rw [hc] at h2
  have h_step_42921 : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have aux_sym_7560 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_step_14704 : 0 ≤ Real.log H := Real.log_nonneg h_step_6656
  have a1 : (2 * (d : ℝ) - 1) * Real.log H ≤ (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1) * X) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have a2 : (d : ℝ) * Real.log 2 ≤ d := mul_le_of_le_one_right (by positivity) aux_sym_7560
  have a3 : (d : ℝ) ≤ d * X := le_mul_of_one_le_right (by positivity) hX
  have aux_sym_7635 : 2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d : ℝ) - 1)) * Real.log H ≤
      (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) * X := by
    nlinarith
  have aux_sym_4725 := mul_le_mul_of_nonneg_left aux_sym_7635 (show (0 : ℝ) ≤ d by positivity)
  have aux_sym_5959 : (d : ℝ) * (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) ≤ 4 * ((d : ℝ) + 1) ^ 3 := by
    nlinarith
  have aux_sym_6145 := mul_le_mul_of_nonneg_right aux_sym_5959 (show (0 : ℝ) ≤ X by linarith)
  rw [h2] at h1
  nlinarith

end NumberFieldPolyNs9

open NumberFieldPolyNs9 Polynomial NumberField in
theorem aux_lem_21336 : numberFieldPolyFinrankDef_3 := by
  intro F _ _ d θ f hd h_step_16576 aux_sym_8921 aux_sym_5102 hind hH
  have aux_sym_4142 : 0 < d := hd ▸ Module.finrank_pos
  have h_step_36468 := lin_indep_lem_7 d θ hind
  have h_step_20863 : aeval (θ : F) f = 0 := by rw [← aeval_eq_lem_38, aux_sym_5102]; rfl
  have aux_sym_2099 := aux_eq_lem_276 d (θ : F) h_step_36468 f h_step_16576 aux_sym_8921 h_step_20863
  obtain ⟨N, hN, A, B, hAB⟩ := aux_sym_1393 d (θ : F) h_step_36468 hd aux_sym_4142 f h_step_16576 aux_sym_8921 h_step_20863
  have h_step_25476 : N = Algebra.norm ℤ (aeval θ (derivative f)) := by
    have h1 := Algebra.coe_norm_int (aeval θ (derivative f))
    rw [aeval_eq_lem_38, ← hN] at h1
    exact_mod_cast h1.symm
  have hs : ((-1 : ℤ) ^ (d * (d - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h_step_40789 : |(((-1 : ℤ) ^ (d * (d - 1) / 2) : ℤ) : ℝ)| = 1 := by simp
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A, C ((-1) ^ (d * (d - 1) / 2)) * B, ?_⟩, ?_, ?_⟩
  · refine mul_ne_zero hs ?_
    intro aux_sym_6804
    have hY : aeval (θ : F) (derivative f) = 0 := by
      have : Algebra.norm ℚ (aeval (θ : F) (derivative f)) = 0 := by rw [← hN, aux_sym_6804]; simp
      exact (Algebra.norm_eq_zero_iff).1 this
    have hlt : (derivative f).natDegree < d := by
      have := natDegree_derivative_lt (p := f) (by omega)
      omega
    have h0 := eq_zero_of_aeval_lem_5 d (θ : F) _ (eq_of_finrank_lin_indep_lem_3 d (θ : F) h_step_36468 hd aux_sym_4142) _ hlt hY
    have hc := congrArg (fun p => Polynomial.coeff p (d - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have e : d - 1 + 1 = d := by omega
    rw [e] at hc
    have hlead : f.coeff d = 1 := by rw [← aux_sym_8921]; exact h_step_16576
    rw [hlead, one_mul] at hc
    have : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by push_cast [Nat.cast_sub aux_sym_4142]; ring
    rw [this] at hc
    omega
  · rw [C_mul, ← hAB]
    ring
  · have hX := le_of_number_field_lem_57 F
    have h_step_6656 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    have hc := aux_le_lem_10105 d (θ : F) hd f aux_sym_2099
    have h_step_6378 := aeval_le_of_poly_coeff_lem_3 d (θ : F) f aux_sym_8921 aux_sym_4142 _ (by positivity) hc _ h_step_6656 (le_max_right _ _)
    have hnorm := finrank_norm_le_lem_2 (aeval θ (derivative f))
    rw [aeval_eq_lem_38, hd, ← h_step_25476] at hnorm
    have hN' : |(N : ℝ)| ≤ ((d : ℝ) * ((max 1 (house (θ : F)) ^ d * 2 ^ d * d) * max 1 (house (θ : F)) ^ (d - 1))) ^ d :=
      hnorm.trans (pow_le_pow_left₀ (aux_sym_2555 _) h_step_6378 _)
    have hb := le_of_log_lem_46 d aux_sym_4142 N _ _ h_step_6656 hX hH hN'
    have e : aux_sym_17 ((-1) ^ (d * (d - 1) / 2) * N) = aux_sym_17 N := by
      unfold aux_sym_17
      rw [Int.cast_mul, abs_mul, h_step_40789, one_mul]
    rw [e]
    exact hb
  · refine sum_eq_of_poly_finrank_lem_2 d θ h_step_36468 hd aux_sym_4142 f h_step_16576 aux_sym_8921 aux_sym_5102 _ ?_
    rw [aux_sym_9128 d (θ : F) h_step_36468 hd aux_sym_4142 f h_step_16576 aux_sym_8921 h_step_20863, ← hN]
    push_cast
    ring

end aux_sym_5167
