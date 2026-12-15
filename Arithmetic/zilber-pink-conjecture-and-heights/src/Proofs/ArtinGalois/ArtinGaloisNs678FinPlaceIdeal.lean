import Proofs.MatrixLinear.ArtinGaloisNs678MatrixLinearEqPart2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 abs_sum_iff_lem_2 matrix_le_lem_102 norm_le_lem_690)
open B (linear_recurrence_iff_lem_16 sum_exists_of_lin_indep_lem)
variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {𝔱 V : MatrixLinearNs1520 D.n} {N d : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℤ} {f : Polynomial ℤ}

theorem fin_place_ideal_val_le_lem_4 (h : ¬ l ∣ N) : ‖(N : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Fact.out : l.Prime).coprime_iff_not_dvd.2 h)
theorem core_arithmetic_eq_lem_19620 (h : MatrixLinearNs862 D 𝔱 N z f d) (n : ¬ l ∣ d) : IsCoreArithmeticEqPred1610 D.L (matrix_linear_eq_lem_11738 (submoduleDef_248 z) : IsPolynomialRingsEqPred490 D.n ℚ_[l]) := by
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa [matrix_linear_eq_lem_11738, submoduleDef_248] using Padic.norm_int_le_one (z i), ?_, f, h.matrix_linear_eq_of_mvpoly_poly_lem_274.1, ?_, ?_⟩
  · rw [matrix_linear_exists_lem_362 h]
    exact core_arithmetic_le_lem_6452 (S := (Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] (matrix_linear_eq_lem_11738 (submoduleDef_248 z))}).toSubmodule.comap (matrixDef_478 D.L ℚ_[l])) fun x m => by
      show ad D.L ℚ_[l] (matrix_linear_eq_lem_11738 x) ∈ Algebra.adjoin _ _
      rw [matrix_linear_eq_lem_8448, matrix_linear_eq_lem_8448]; exact ArtinGaloisNs896.B.artin_galois_mem_lem_616 (Rat.castHom ℚ_[l]) ((h.ker x).2 m)
  · rw [show ad D.L ℚ_[l] (matrix_linear_eq_lem_11738 (submoduleDef_248 z)) = (IsAbsPropPred2 ℚ_[l]).toIntAlgHom (ad D.L ℤ z) from
      ((matrix_sum_eq_lem_132 (Int.castRingHom ℚ_[l]) z).trans (congrArg _ (funext fun i => (Rat.cast_intCast _).symm))).symm,
      Polynomial.aeval_algHom_apply, h.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.1, map_zero]
  · obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 h.artin_galois_exists_lem_598.2.2
    refine ⟨Polynomial.C (d : ZMod l)⁻¹ * u.map (Int.castRingHom _), Polynomial.C (d : ZMod l)⁻¹ * v.map (Int.castRingHom _), ?_⟩
    rw [Polynomial.derivative_map, mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e,
      Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff _ _).1 n), map_one]
theorem artin_galois_exists_lem_312 {x : IsPolynomialRingsEqPred490 D.n ℚ} (h : ∀ b ∈ V, ad D.L ℚ x *ᵥ b ∈ V) : matrix_linear_eq_lem_11738 x ∈ matrix_linear_prop_lem_2132 D.L (sumDef_80 l V) := submodule_iff_lem_76.2 (matrix_linear_eq_lem_8448 (l := l) x ▸ matrix_linear_mem_lem_340 h)
theorem idealSumDef (s : D.Sub V) (h : D.SchemesCurvesNs30 V N) (n : ¬ l ∣ N) : ∃ π, MatrixLinearNs342 D.L π (sumDef_80 l V) := by
  obtain ⟨P, p⟩ := MatrixLinearNs806.submodule_exists_lem_24 h
  have MatrixLinearNs996 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.1.ne'
  obtain ⟨π, e⟩ : ∃ π, π = (N : ℚ)⁻¹ • matrixMatrixDef_106 P := ⟨_, rfl⟩
  have a : ∀ x, π *ᵥ x ∈ V ∧ x - π *ᵥ x ∈ MatrixLinearNs806.core_arithmetic_eq_of_tendsto_lem D V := fun x => let ⟨u, v⟩ := (MatrixLinearNs806.matrix_linear_iff_lem_776.1 p).2 ((N : ℚ)⁻¹ • x)
    ⟨by rwa [e, smul_mulVec, ← mulVec_smul], by
      rwa [sub_mulVec, smul_mulVec, one_mulVec, smul_inv_smul₀ MatrixLinearNs996, mulVec_smul, ← smul_mulVec, show _ • MatrixLinearNs806.matrixMatrixDef_106 P = π from e.symm] at v⟩
  have b : ∀ x ∈ V, π *ᵥ x = x := fun x m => (sub_eq_zero.1 (MatrixLinearNs806.matrix_linear_le_lem_2470 p ⟨sub_mem m (a x).1, (a x).2⟩)).symm
  have c : ∀ x y, x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ π *ᵥ y = (π *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    have := MatrixLinearNs806.submodule_iff_lem_112.1 (a x).2 _ (a y).1
    rwa [MatrixLinearNs806.matrixLinearDef_2, sub_dotProduct, sub_eq_zero] at this
  refine ⟨coeff_deg_sum_mem_lem ℚ_[l] π, (norm_iff_lem_82 zero_le_one).2 ?_, (map_mul _ _ _).symm.trans (congrArg _ (ext_iff_mulVec.2 fun x =>
    (mulVec_mulVec _ _ _).symm.trans (b _ (a x).1))), ?_, le_antisymm ?_ (core_arithmetic_le_lem_6452 fun x m => ⟨matrix_linear_eq_lem_11738 x, (matrix_linear_eq_lem_4550 π x).trans (congrArg _ (b x m))⟩),
    fun x m => submodule_iff_lem_76.1 (core_arithmetic_le_lem_6452 (fun x m => artin_galois_exists_lem_312 (s x m)) m)⟩
  · rw [e, matrix_eq_lem_1030, norm_smul, Rat.cast_inv, Rat.cast_natCast, norm_inv, fin_place_ideal_val_le_lem_4 n, inv_one, one_mul]; exact sum_eq_lem_1310 P
  · rw [← ideal_matrix_prime_exists_lem (Rat.castHom ℚ_[l]), ← abs_ne_zero_lem_234, ← map_mul, ← map_mul]
    refine congrArg _ (mvpoly_poly_coeff_eq_lem_76 fun x y => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, c, matrix_linear_eq_lem_2948, c, matrix_linear_eq_lem_2948]
  · rintro _ ⟨x, rfl⟩
    exact matrix_linear_mem_lem_1264.2 fun φ => (E7.matrix_linear_eq_zero_lem_1356 φ π x).symm ▸ (a _).1
theorem ideal_finrank_nat_deg_eq_lem_2 (m : f.Monic) (S : Finset ℂ) (h : ∀ z ∈ S, Polynomial.aeval z f = 0) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ∧
    finrank ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ≤ f.natDegree ^ S.card := by
  have i : ∀ z, Polynomial.aeval z f = 0 → IsIntegral ℚ (z : ℂ) := fun z p => IsIntegral.tower_top (R := ℤ) ⟨f, m, p⟩
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z p => i z (h z p), ?_⟩
  induction S using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]; simp
  | cons z S n ih =>
    rw [Finset.coe_cons, Set.insert_eq, IntermediateField.adjoin_union, Finset.card_cons, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (ih fun x p => h x (by simp [p])))
    rw [IntermediateField.adjoin.finrank (i z (h z (by simp)))]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ z (m.map (algebraMap ℤ ℚ)) (by
      rw [Polynomial.aeval_map_algebraMap]; exact h z (by simp)))).trans Polynomial.natDegree_map_le
theorem polynomialRingsDef_528 (h : MatrixLinearNs862 D 𝔱 N z f d) : let F := IntermediateField.adjoin ℚ (f.rootSet ℂ)
    FiniteDimensional ℚ F ∧ finrank ℚ F ≤ (D.n + 1) ^ (D.n + 1) ∧ (∀ σ : LinearRecurrenceNs94, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ) ∧ ∀ σ : LinearRecurrenceNs94, ∀ x ∈ F, σ x ∈ F := by
  obtain ⟨a, b⟩ := ideal_finrank_nat_deg_eq_lem_2 h.matrix_linear_eq_of_mvpoly_poly_lem_274.1 (f.rootSet_finite ℂ).toFinset fun z p => Polynomial.aeval_eq_zero_of_mem_rootSet (by simpa using p)
  rw [Set.Finite.coe_toFinset] at a b
  have r : ∀ σ : LinearRecurrenceNs94, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ := fun σ x p => Polynomial.rootSet_mapsTo σ.toRingHom.toIntAlgHom p
  refine ⟨a, b.trans ((Nat.pow_le_pow_left h.matrix_linear_eq_of_mvpoly_poly_lem_274.2.1 _).trans (Nat.pow_le_pow_right (by omega) ?_)), r, fun σ =>
    (IntermediateField.adjoin_le_iff (T := .comap σ.toRingHom.toRatAlgHom (.adjoin ℚ (f.rootSet ℂ)))).2 fun x p =>
      show σ x ∈ IntermediateField.adjoin ℚ _ from IntermediateField.subset_adjoin ℚ _ (r σ x p)⟩
  exact (Set.ncard_eq_toFinset_card _ _).ge.trans ((f.ncard_rootSet_le ℂ).trans h.matrix_linear_eq_of_mvpoly_poly_lem_274.2.1)
theorem witt_subspace_eq_of_fin_place_val_lem {C : D.LinearRecurrenceNs6} {y t p} {v : ArtinGaloisNs2550 p} {E x w δ₀} (st : IsAbsMemPred40) (G : CoreArithmeticNs4008 D y V t N) (h : IsArtinGaloisPropPred68 C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ coreArithmeticDef_62 D V = coreArithmeticDef_62 D V ⊔ prod_eq_of_matrix_sum_lem D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ coreArithmeticDef_62 D V, ad D.L ℚ a *ᵥ b ∈ coreArithmeticDef_62 D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.IsSumPrimeExistsPred2.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [matrix_linear_eq_lem_7480, add_mulVec]
  · rw [matrix_linear_iff_lem_1120.1 (s2.ge m.1) s p, G.core_arithmetic_eq_lem_13896.2.2 c' q c m.2, add_zero]
  · rw [matrix_eq_lem_1910 c', matrix_linear_iff_lem_1120.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
