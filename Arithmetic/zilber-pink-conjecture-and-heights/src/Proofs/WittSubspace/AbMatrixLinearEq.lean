import Proofs.WittSubspace.AbPolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.Ab
open Matrix PureShimura.L PureShimura.MatrixLinearNs1270 PureShimura.ArtinGaloisNs880.M
open MatrixLinearNs2372 (AbelianHeightsNs14 combinatoricsGraphDef_32 artinGaloisDef_1040)
open E (AlgClosureLoc10)
variable {g : ℕ} {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U V : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} {k k' : AlgClosureLoc10}
  {O : ValuationSubring ℂ}

lemma matrix_linear_eq_lem_10708 {M : Type} [AddCommGroup M] [Module ℂ M] (f : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ u ∈ U, ∀ v ∈ V, f (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u)) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v)) = 0) : ∀ a ∈ core_arithmetic_le_lem U, ∀ b ∈ core_arithmetic_le_lem V, f a b = 0 := fun _ p b q =>
  submodule_le_lem_38 (W := LinearMap.ker (f.flip b)) (fun u m => submodule_le_lem_38 (W := LinearMap.ker (f (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u)))) (h u m) q) p
lemma matrix_linear_eq_zero_lem_916 (u v : IsPolynomialRingsEqPred490 D.n ℚ) : ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u)) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ u *ᵥ v)) := (matrix_linear_mem_lem_1208 _ _).trans (congrArg mvpoly_poly_eq_lem_10 (matrix_linear_eq_lem_6016 u v))
lemma matrix_linear_eq_zero_lem_1242 (h : U ≤ D.cen V) : ∀ a ∈ core_arithmetic_le_lem U, ConvexMeasureCellNs6 D.L a (core_arithmetic_le_lem V) := matrix_linear_eq_lem_10708 (mulVecBilin ℂ ℂ ∘ₗ matrixDef_478 D.L ℂ) fun u p v q =>
  (matrix_linear_eq_zero_lem_916 u v).trans (by rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1120.1 (h p) v q]; exact funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26])
lemma witt_subspace_mem_lem_22 (r : Real D U ρ y τ) : ∀ a ∈ core_arithmetic_le_lem U, ∀ b ∈ core_arithmetic_le_lem U, coreArithmeticDef_1672 ρ ℂ (ad D.L ℂ a *ᵥ b) = coreArithmeticDef_1672 ρ ℂ a * coreArithmeticDef_1672 ρ ℂ b - coreArithmeticDef_1672 ρ ℂ b * coreArithmeticDef_1672 ρ ℂ a :=
  fun a p b q => sub_eq_zero.1 (matrix_linear_eq_lem_10708 ((mulVecBilin ℂ ℂ ∘ₗ matrixDef_478 D.L ℂ).compr₂ (coreArithmeticDef_1672 ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (coreArithmeticDef_1672 ρ ℂ) (coreArithmeticDef_1672 ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (coreArithmeticDef_1672 ρ ℂ) (coreArithmeticDef_1672 ρ ℂ)).flip)) (fun u p v q => sub_eq_zero.2 (by
      change coreArithmeticDef_1672 ρ ℂ (ad D.L ℂ _ *ᵥ _) = coreArithmeticDef_1672 ρ ℂ _ * coreArithmeticDef_1672 ρ ℂ _ - coreArithmeticDef_1672 ρ ℂ _ * coreArithmeticDef_1672 ρ ℂ _
      rw [matrix_linear_eq_zero_lem_916, matrix_eq_lem_1794, matrix_eq_lem_1794, matrix_eq_lem_1794, matrix_eq_lem_1150, matrix_eq_lem_1150, matrix_eq_lem_1150, (r.2.2.2.1 u p).2 v q]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) a p b q)
lemma matrix_le_lem_204 (R : Type) [CommRing R] : matrix_linear_mem_lem_2370 D.L R = (Int.castRingHom R).mapMatrix (matrix_linear_mem_lem_2370 D.L ℤ) := Matrix.ext fun _ _ => rfl
lemma matrix_linear_eq_zero_lem_1342 {u : IsPolynomialRingsEqPred490 D.n ℚ} (h : ∀ x ∈ V, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) : ∀ z ∈ core_arithmetic_le_lem V, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ z = 0 := fun _ m =>
  (toBilin'_apply' _ _ _).symm.trans (submodule_le_lem_38 (W := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℂ) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u)))) (fun x p =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [matrix_le_lem_204 ℚ, matrix_le_lem_204 ℂ, mulVec, dotProduct, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26] using congrArg (Rat.cast : ℚ → ℂ) (h x p))) m)
lemma matrix_mem_of_det_lem (x : IsPolynomialRingsEqPred490 D.n ℂ) : ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℂ) • x = (Int.castRingHom ℂ).mapMatrix (matrix_linear_mem_lem_2370 D.L ℤ).adjugate *ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ x := by
  rw [mulVec_mulVec, matrix_le_lem_204 ℂ, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
lemma witt_subspace_eq_of_prime_norm_lem (q : ℚ) (h : ∀ (l : ℕ) (_ : Fact l.Prime), ‖(q : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, q = z :=
  ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p c => by
    have := Fact.mk p
    exact (PadicInt.norm_int_lt_one_iff_dvd (q.den : ℤ)).not.1 (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q (h l this))).not_lt
      (Int.natCast_dvd_natCast.2 c))).symm⟩
lemma val_iff_lem_160 {t β : ℕ} {z : ℂ} (h : t ∣ β) (m : t * z ∈ O) : β * z ∈ O := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, mul_right_comm]
  exact mul_mem m (natCast_mem O c)
lemma det_mem_lem_12 {N : ℕ} (h : D.SchemesCurvesNs30 V N) : CoreArithmeticNs466 D.L O ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * N : ℕ) (core_arithmetic_le_lem V) := fun x m o i => by
  have k : ∀ j, N * (matrix_linear_mem_lem_2370 D.L ℂ *ᵥ x) j ∈ O := fun j => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h.2 (Pi.single j 1)
    have := matrix_linear_eq_zero_lem_1342 polynomial_rings_eq_lem_4406 x m
    rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • submoduleDef_248 (Pi.single j 1) - submoduleDef_248 b)) = Pi.single j (N : ℂ) - matrix_linear_eq_of_matrix_lem_1332 ℂ b from funext fun i => by
      by_cases e : i = j <;> simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrix_linear_eq_of_matrix_lem_1332, e], sub_dotProduct, single_dotProduct, sub_eq_zero, matrix_linear_eq_lem_2948] at this
    exact this ▸ o _ (submodule_iff_lem_14.1 le_rfl b mvpoly_poly_eq_lem_1986) fun i => intCast_mem O _
  have e : N * ((matrix_linear_mem_lem_2370 D.L ℤ).det * x i) ∈ O := by
    rw [show (matrix_linear_mem_lem_2370 D.L ℤ).det * x i = _ from congrFun (matrix_mem_of_det_lem x) i, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem O _) (k j)
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_left_comm, Nat.cast_natAbs]
  rcases abs_choice (matrix_linear_mem_lem_2370 D.L ℤ).det with c | c <;> rw [c]
  exacts [e, by rw [Int.cast_neg, neg_mul, mul_neg]; exact neg_mem e]
lemma det_sum_exists_lem {t : ℕ} (h : MatrixLinearNs2372.SchemesCurvesNs30 (ρ '' U) t) {x} (m : x ∈ core_arithmetic_le_lem U) (o : ∀ a ∈ core_arithmetic_le_lem U, IsMatrixMemPred10 O (coreArithmeticDef_1672 ρ ℂ a) → (coreArithmeticDef_1672 ρ ℂ x * coreArithmeticDef_1672 ρ ℂ a).trace ∈ O)
    (i j : artinGaloisDef_1040 g) : t * coreArithmeticDef_1672 ρ ℂ x i j ∈ O := by
  obtain ⟨B, ⟨u, p, e⟩, q⟩ := h.2 (single j i 1)
  have z : (((t : ℚ) • combinatoricsGraphDef_32 (single j i 1) - combinatoricsGraphDef_32 B).map (Rat.castHom ℂ) * coreArithmeticDef_1672 ρ ℂ x).trace = 0 :=
    submodule_le_lem_38 (W := LinearMap.ker (traceLinearMap (artinGaloisDef_1040 g) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ
      (((t : ℚ) • combinatoricsGraphDef_32 (single j i 1) - combinatoricsGraphDef_32 B).map (Rat.castHom ℂ)) ∘ₗ coreArithmeticDef_1672 ρ ℂ)) (fun v s => by
      change trace (_ * coreArithmeticDef_1672 ρ ℂ _) = 0
      rw [matrix_eq_lem_1794, matrix_eq_lem_1150]
      exact (congrArg trace (Matrix.map_mul (f := Rat.castHom ℂ)).symm).trans ((AddMonoidHom.map_trace (Rat.castHom ℂ) _).symm.trans
        (by rw [q _ ⟨v, s, rfl⟩, map_zero]))) m
  have e' : coreArithmeticDef_1672 ρ ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u)) = B.map (Int.cast : ℤ → ℂ) := by rw [matrix_eq_lem_1794, matrix_eq_lem_1150, e, MatrixLinearNs806.MatrixLinearNs812.matrix_eq_lem_2968]
  rw [show ((t : ℚ) • combinatoricsGraphDef_32 (single j i 1) - combinatoricsGraphDef_32 B).map (Rat.castHom ℂ) = single j i (t : ℂ) - B.map (Int.cast : ℤ → ℂ) from
    Matrix.ext fun a b => by by_cases c : j = a ∧ i = b <;> simp [combinatoricsGraphDef_32, single_apply, c], sub_mul, trace_sub, trace_single_mul,
    sub_eq_zero, trace_mul_comm, ← e'] at z
  exact (show t * coreArithmeticDef_1672 ρ ℂ x i j = _ from z) ▸ o _ (Submodule.subset_span ⟨u, p, rfl⟩) fun a b => e' ▸ intCast_mem O _
lemma core_arithmetic_eq_lem_236 (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (t1 : IsMatrixLinearEqPred1402) {l : ℕ} [Fact l.Prime] (P : CoreArithmeticNs226 l) (i : C.ArtinGaloisNs846 k y) (le : k ≤ k')
    (d : CoreArithmeticNs518 y U V) (r : Real D U ρ y τ) {m c₀ c t N : ℕ} (m0 : m ≠ 0) (hm : ∀ a, submoduleDef_248 a ∈ U → ∃ A, combinatoricsGraphDef_32 A = (m : ℚ) • ρ (submoduleDef_248 a))
    (IsIntegralExistsPred : ∀ σ ∈ IsPolynomialRingsEqPred380 k', ∃ u v, C.SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 ∧ WittSubspaceMainNs U ρ u v)
    (op : ∀ N, 0 < N → ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧ ∀ σ ∈ IsPolynomialRingsEqPred380 k', ∃ v, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 ∧ MatrixLinearNs2372.TensorLiouvilleNs68 N (v N) 1)
    (lc : ∀ β U (d : Loc D.L (artinGaloisDef_1040 g) c₀ P.O β U), d.MatrixLinearNs1724 → CoreArithmeticNs466 D.L P.O ((c.factorial * β) ^ c) U)
    (supp_coeff_eq_lem_16 : SubmoduleAbsStruct D.L c₀ (core_arithmetic_le_lem (submoduleDef_176 y)) (core_arithmetic_le_lem V) (core_arithmetic_le_lem U) (matrixLinearDef_1370 C k y P)) {e} (tor : WittSubspaceNs24 D.L P.O t (core_arithmetic_le_lem (submoduleDef_176 y)) (matrixLinearDef_1370 C k y P) e) (deriv_norm_integral_le_lem_2 : D.SchemesCurvesNs30 V N)
    (B : ℕ) : ∃ (H : Subgroup (IsPolynomialRingsEqPred380 k')) (k₁ : AlgClosureLoc10), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeight H k₁ ∧ ∀ k₂ b (β : ℕ), k' ≤ k₂ → CutOutInWeight H k₂ →
      b ≤ B → IsMultiplicativeSpectrumPoint U ρ τ k₂ b → t ∣ β → b ∣ β → m ∣ β → (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * N ∣ β → CoreArithmeticNs466 D.L P.O ((c.factorial * β) ^ c) (core_arithmetic_le_lem U) := by
  classical
  obtain ⟨a, b, h⟩ := hom (l := l) l1 sqrtNormIntegralDef i le fun σ s => (IsIntegralExistsPred σ s).elim fun _ h => h.imp fun _ h => ⟨h.2.1, h.2.2.1⟩
  obtain ⟨Φ, p1, p2⟩ : ∃ Φ : IsPolynomialRingsEqPred380 k' →* GL (Fin D.n) ℂ × GL (artinGaloisDef_1040 g) ℂ, (∀ σ, (Φ σ).1.1 = (a σ).map (matrixDetDef_42 P)) ∧ ∀ σ, (Φ σ).2.1 = (b σ).map (matrixDetDef_42 P) :=
    ⟨((matrixDetDef_42 P).mapMatrix.toMonoidHom.comp a).toHomUnits.prod ((matrixDetDef_42 P).mapMatrix.toMonoidHom.comp b).toHomUnits, fun _ => rfl, fun _ => rfl⟩
  let W := fun (Γ : Subgroup (GL (Fin D.n) ℂ × GL (artinGaloisDef_1040 g) ℂ)) (z : ℂ) => ∀ x ∈ core_arithmetic_le_lem U, IsMatrixMemPred10 P.O (coreArithmeticDef_1672 ρ ℂ x) →
    z • coreArithmeticDef_1672 ρ ℂ x ∈ Submodule.span P.O ((·.2.1) '' (Γ : Set (GL (Fin D.n) ℂ × GL (artinGaloisDef_1040 g) ℂ)))
  have matrix_linear_mem_lem_2754 : ∀ Γ z (c : P.O), W Γ z → W Γ (z * c) := fun Γ z c w x p q => by
    rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ c (w x p q)
  obtain ⟨Γ, ⟨g1, g2, π, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩, mvpolyPolySumDef_62⟩ := (InvImage.wf (fun Γ => (Finset.range (B + 1)).filter fun t : ℕ => W Γ t) wellFounded_lt).has_min
    {Γ | Γ.relIndex Φ.range ≠ 0 ∧ Γ.relIndex Φ.range ≤ g + g + 1 ∧ ∃ π : ℂ, π ≠ 0 ∧ ∀ γ ∈ Φ.range, IsMatrixMemPred10 P.O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ}
    ⟨⊤, by simp, by simp, 1, one_ne_zero, fun _ _ _ => trivial⟩
  obtain ⟨j, hj⟩ := finrankSubmoduleDef_8 P π⁻¹
  obtain ⟨k₁, f, o⟩ := op _ (idealSumDef (p := l) (j := j))
  refine ⟨Γ.comap Φ, k₁, (Γ.index_comap Φ).symm ▸ g1, (Γ.index_comap Φ).symm ▸ g2, ⟨f, fun σ s => artin_galois_eq_lem_10278 _ ⟨σ, rfl⟩ fun p q => ?_⟩,
    fun k₂ s β le' matrix_linear_le_lem_368 artin_galois_le_lem_508 sp d1 d2 d3 core_arithmetic_le_lem_3474 => lc β _ ⟨_, _, _, e, coreArithmeticDef_1672 ρ ℂ, Φ.range, supp_coeff_eq_lem_16, ⟨tor.1, fun χ p q => val_iff_lem_160 d1 (tor.2.1 χ p q), tor.2.2⟩,
      ⟨natCast_mem _ _, fun x p q j => val_iff_lem_160 core_arithmetic_le_lem_3474 (det_mem_lem_12 deriv_norm_integral_le_lem_2 x p q j)⟩, ⟨matrix_mem_lem_238 r.2.2.1, fun x p => ⟨witt_subspace_mem_lem_22 r x p, fun o p' q => val_iff_lem_160 d3 ?_,
        fun o p' q => val_iff_lem_160 d2 (det_sum_exists_lem sp.1 p o p' q)⟩⟩, ?_⟩ fun Γ' _ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 => ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := o σ s
    obtain ⟨w, e⟩ := ideal_matrix_zmod_exists_lem ((witt_subspace_exists_lem_34 l1 sqrtNormIntegralDef (h σ).2 v1 v2 j).trans ((MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.1 v3).trans ((map_one _).trans (map_one (polynomial_rings_eq_lem_3886 j)).symm)))
    rw [p2, eq_add_of_sub_eq e, ← RingHom.mapMatrix_apply, map_add, map_one, add_sub_cancel_right]
    convert mul_mem hj (witt_subspace_exists_lem_104 P (w p q)) using 1
    simp [mul_left_comm, mul_assoc]
  · obtain ⟨B, -, e⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem hm
    rw [show m * coreArithmeticDef_1672 ρ ℂ x p' q = _ from congrFun (congrFun (e x p).symm p') q, MatrixLinearNs806.MatrixLinearNs812.witt_subspace_eq_lem_3044, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (o i) (intCast_mem _ _)
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨u, v, u1, v1, v2, complex_analytic_eq_lem_432⟩ := IsIntegralExistsPred σ σ.2
    rw [p1, p2]
    exact ⟨fun _ _ => witt_subspace_exists_lem_104 P _, fun _ _ => witt_subspace_exists_lem_104 P _, fun x p => ⟨core_arithmetic_prop_of_tendsto_lem_2 P core_arithmetic_eq_lem_19620 r.1 (h σ).1 p, fun q => polynomial_rings_prop_lem_2038 P core_arithmetic_eq_lem_19620 t1 d
      (fun z m => σ.2 z (le m)) (h σ).1 q, matrix_linear_eq_lem_6714 P core_arithmetic_eq_lem_19620 r.1 m0 hm (h σ).1 u1 (witt_subspace_exists_lem_34 l1 sqrtNormIntegralDef (h σ).2 v1 v2) complex_analytic_eq_lem_432 x p⟩⟩
  have w : W Γ s := artin_galois_le_of_submodule_sum_lem P l1 sqrtNormIntegralDef sp fun σ m _ _ => ⟨_, (h ⟨σ, fun z p => m z (le' p)⟩).2, Submodule.subset_span ⟨_, matrix_linear_le_lem_368.2 _ m, p2 _⟩⟩
  change W Γ' β
  obtain ⟨q, hq⟩ := id d2
  rw [hq, Nat.cast_mul]
  refine matrix_linear_mem_lem_2754 Γ' s ⟨q, natCast_mem _ _⟩ (by_contra fun n => mvpolyPolySumDef_62 Γ' ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850.trans (by simp), core_arithmetic_le_lem_3670⟩ (lt_of_le_not_ge (fun t p => ?_) fun p =>
    n (Finset.mem_filter.1 (p (Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2 artin_galois_le_lem_508, w⟩))).2))
  rw [Finset.mem_filter] at p ⊢
  obtain ⟨z, e | e⟩ := ValuationRing.cond (⟨s, natCast_mem _ _⟩ : P.O) ⟨t, natCast_mem _ _⟩
  exacts [⟨p.1, (show (s : ℂ) * z = t from congrArg Subtype.val e) ▸ matrix_linear_mem_lem_2754 _ _ z w⟩,
    (n ((show (t : ℂ) * z = s from congrArg Subtype.val e) ▸ matrix_linear_mem_lem_2754 _ _ z p.2)).elim]
lemma tac_step_26 {N M : ℕ} (h : D.SchemesCurvesNs30 U N) (M0 : 0 < M) (u : ∀ l ∈ N.primeFactors, ∃ (_ : Fact l.Prime) (P : CoreArithmeticNs226 l), CoreArithmeticNs466 D.L P.O M (core_arithmetic_le_lem U)) :
    D.SchemesCurvesNs30 U M := ⟨M0, fun a => by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h.2 a
  have MatrixLinearNs996 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have m := U.smul_mem (N : ℚ)⁻¹ mvpoly_poly_eq_lem_1986
  have o : ∀ x ∈ U, (submoduleDef_248 a - (N : ℚ)⁻¹ • submoduleDef_248 b) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0 := fun x p => by
    rw [← inv_smul_smul₀ MatrixLinearNs996 (submoduleDef_248 a), ← smul_sub, smul_dotProduct, polynomial_rings_eq_lem_4406 x p, smul_zero]
  choose z hz using fun i => witt_subspace_eq_of_prime_norm_lem (((M : ℚ) • (N : ℚ)⁻¹ • submoduleDef_248 b) i) fun l hl => by
    by_cases c : l ∣ N
    · obtain ⟨_, P, u⟩ := u l (hl.out.mem_primeFactors c h.1.ne')
      have := u _ (Submodule.subset_span ⟨_, m, rfl⟩) (fun x p q => by
        have := matrix_linear_eq_zero_lem_1342 o x p
        rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a - (N : ℚ)⁻¹ • submoduleDef_248 b)) = matrix_linear_eq_of_matrix_lem_1332 ℂ a - mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 ((N : ℚ)⁻¹ • submoduleDef_248 b)) from funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrix_linear_eq_of_matrix_lem_1332],
          sub_dotProduct, sub_eq_zero] at this
        rw [← this]
        simp only [dotProduct, mulVec]
        exact sum_mem fun i _ => mul_mem (intCast_mem _ _) (sum_mem fun j _ => mul_mem (intCast_mem _ _) (q j))) i
      rw [← P.int, map_ratCast]
      simpa [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26] using this
    rw [show ((M : ℚ) • (N : ℚ)⁻¹ • submoduleDef_248 b) i = (M * b i : ℤ) / N by simp [submoduleDef_248]; ring, Padic.eq_padicNorm, padicNorm.div,
      (padicNorm.nat_eq_one_iff N).2 c, div_one]
    exact_mod_cast padicNorm.of_int (p := l) (M * b i)
  rw [← funext_iff] at hz
  exact ⟨z, (show _ = submoduleDef_248 z from hz) ▸ U.smul_mem _ m, fun x p => by
    rw [← show _ = submoduleDef_248 z from hz, ← smul_sub, smul_dotProduct, o x p, smul_zero]⟩⟩
lemma artinGaloisDef_26 (A : ℕ) {N : ℕ} (MatrixLinearNs996 : 0 < N) : (A + 1) ^ N.primeFactors.card ≤ (A + 1) ^ (A + 1) * N := by
  rw [← Finset.card_filter_add_card_filter_not (fun p => p < A + 1), pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right A.succ_pos ((Finset.card_le_card fun p h => Finset.mem_range.2
    (Finset.mem_filter.1 h).2).trans_eq (Finset.card_range _))) ((Finset.pow_card_le_prod _ id _ fun p h => not_lt.1
      (Finset.mem_filter.1 h).2).trans (Nat.le_of_dvd MatrixLinearNs996 ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        N.prod_primeFactors_dvd)))
def AbelianHeightsNs314 (Y : ℝ) (x e : ℕ) : Prop := (x : ℝ) ≤ Y ^ e
section
variable {Y : ℝ} {x x' e e' : ℕ} (WittSubspaceNs1126 : 2 ≤ Y)
lemma AbelianHeightsNs314.mul (h : AbelianHeightsNs314 Y x e) (h' : AbelianHeightsNs314 Y x' e') : AbelianHeightsNs314 Y (x * x') (e + e') := by
  rw [AbelianHeightsNs314, Nat.cast_mul, pow_add]; exact mul_le_mul h h' x'.cast_nonneg (x.cast_nonneg.trans h)
lemma AbelianHeightsNs314.pow (h : AbelianHeightsNs314 Y x e) (c : ℕ) : AbelianHeightsNs314 Y (x ^ c) (e * c) := by rw [AbelianHeightsNs314, Nat.cast_pow, pow_mul]; exact pow_le_pow_left₀ x.cast_nonneg h c
lemma AbelianHeightsNs314.convexMeasureDef_16 (h : AbelianHeightsNs314 Y x e) (l : x' ≤ x) : AbelianHeightsNs314 Y x' e := (Nat.cast_le.2 l).trans h
include WittSubspaceNs1126
lemma AbelianHeightsNs314.IsAbelianHeightsLePred24 (x : ℕ) : AbelianHeightsNs314 Y x x := (show (x : ℝ) ≤ 2 ^ x by exact_mod_cast x.lt_two_pow_self.le).trans (pow_le_pow_left₀ zero_le_two WittSubspaceNs1126 x)
lemma AbelianHeightsNs314.IsCoreArithmeticEqPred2 (h : AbelianHeightsNs314 Y x e) : AbelianHeightsNs314 Y (x + 2) (e + 2) := by
  have := one_le_pow₀ (n := e) (one_le_two.trans WittSubspaceNs1126)
  rw [AbelianHeightsNs314] at h ⊢
  rw [pow_add, Nat.cast_add, Nat.cast_two]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two WittSubspaceNs1126 2) (zero_le_one.trans this)]
lemma AbelianHeightsNs314.fin (x0 : 0 < x) (h : AbelianHeightsNs314 (Y * 2 ^ x.primeFactors.card) x e) : AbelianHeightsNs314 Y x (e * 2 + (4 ^ e + 1) ^ (4 ^ e + 1)) := by
  have k : ((4 : ℝ) ^ e) ^ x.primeFactors.card ≤ Y ^ (4 ^ e + 1) ^ (4 ^ e + 1) * x := le_trans (by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (artinGaloisDef_26 (4 ^ e) x0)) (mul_le_mul_of_nonneg_right (AbelianHeightsNs314.IsAbelianHeightsLePred24 WittSubspaceNs1126 _) x.cast_nonneg)
  have := h.pow 2
  rw [AbelianHeightsNs314, mul_pow, ← pow_mul, mul_comm _ (e * 2), pow_mul 2, mul_comm e, pow_mul 2, mul_comm 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
    Nat.cast_pow, sq] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (Nat.cast_pos.2 x0)
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left k (by positivity)
end

theorem core_arithmetic_prop_lem_3956 (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (a1 : MatrixLinearNs2372.IsArtinGaloisExistsPred268) (cont_sum_eq_lem_2 : MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992)
    (val_fld_3346 : F.PolynomialRingsNs1912) (t1 : IsMatrixLinearEqPred1402) (S : WittSubspaceNs1120) : IsCoreArithmeticEqPred1776 S := fun pl mvpoly_poly_ideal_mem_lem_34 re sp lc core_arithmetic_eq_lem_19620 sum_eq_lem_1098 IsIntegralExistsPred ge tor fl D U₀ s => by
  classical
  obtain ⟨c₀, mvpoly_poly_ideal_mem_lem_34⟩ := mvpoly_poly_ideal_mem_lem_34 D
  obtain ⟨matrixDef_284, re⟩ := re D
  obtain ⟨IsSumEqPred54, sum_eq_lem_1098⟩ := sum_eq_lem_1098 D
  obtain ⟨convexMeasureDef_830, tor⟩ := tor D U₀ s
  obtain ⟨cF, fl⟩ := fl D U₀ s
  choose coreArithmeticDef_2748 IsIntegralExistsPred using IsIntegralExistsPred D
  choose cS sp using sp
  choose artinGaloisDef_1328 lc using fun g => lc D.n D.L (artinGaloisDef_1040 g) c₀ ⟨_, D.mem⟩
  obtain ⟨E, hE⟩ := Finite.exists_le fun p : Σ g : Fin (matrixDef_284 + 1), Fin (coreArithmeticDef_2748 g + 1) => ((artinGaloisDef_1328 p.2).factorial + (convexMeasureDef_830 + convexMeasureDef_830 + (1 + coreArithmeticDef_2748 p.1 +
    (cF + 2) * coreArithmeticDef_2748 p.1 + (p.2 + p.2 + 1) + 2) * cS p.2 + (coreArithmeticDef_2748 p.1).factorial + ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + IsSumEqPred54))) * artinGaloisDef_1328 p.2
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), fun y hy k η i h U V d => ?_⟩
  have ex := (core_arithmetic_le_lem_6338 D U y d.2.1.1).1
  have deriv_norm_integral_le_lem_2 := Nat.find_spec ex
  have mvpolyPolySumDef_62 := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at deriv_norm_integral_le_lem_2 mvpolyPolySumDef_62
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, deriv_norm_integral_le_lem_2, AbelianHeightsNs314.fin PolynomialRingsNs1210 deriv_norm_integral_le_lem_2.1 ?_⟩
  obtain ⟨g₀, matrixLinearDef_936, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, IsIntegralExistsPred⟩ := IsIntegralExistsPred g₀ y k U N ρ₀ τ₀ i₀ r i u₀ r1 deriv_norm_integral_le_lem_2
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := sum_eq_lem_1098 y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, matrix_linear_le_lem_2088⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, h_eq_hyp_5686, h_eq_hyp_7284, -, h_eq_hyp_6612⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace IsIntegralExistsPred : ∀ σ ∈ IsPolynomialRingsEqPred380 k', ∃ u v, (S.C D).SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 ∧ WittSubspaceMainNs U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := witt_subspace_eq_lem_3200 (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (IsIntegralExistsPred σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have matrix_linear_eventually_lem_124 : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (IsIntegralExistsPred σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, witt_subspace_eq_lem_2272⟩ := mvpoly_poly_ideal_mem_lem_34 y i.1
  have lm : V ⊔ U ≤ D.submoduleDef_14 y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (IsPolynomialRingsEqPred380 k')) (k₁ : AlgClosureLoc10), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeight H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : CoreArithmeticNs226 l), ∀ k₂ b, k' ≤ k₂ → CutOutInWeight H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        IsMultiplicativeSpectrumPoint U ρ τ k₂ b → CoreArithmeticNs466 D.L P.O (((artinGaloisDef_1328 g).factorial * (t * t' * b * (coreArithmeticDef_2748 g₀).factorial * ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * N') : ℕ)) ^ artinGaloisDef_1328 g)
          (core_arithmetic_le_lem U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ WittSubspaceNs24 D.L P.O t₁ (core_arithmetic_le_lem (submoduleDef_176 y)) (matrixLinearDef_1370 (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(h_eq_hyp_6612 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (matrix_linear_le_lem_2088 l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := core_arithmetic_eq_lem_236 l1 sqrtNormIntegralDef core_arithmetic_eq_lem_19620 t1 P i le d u.re (Nat.factorial_ne_zero _) hm IsIntegralExistsPred
      (fun N => artin_galois_exists_lem_250 l1 sqrtNormIntegralDef base a1 cont_sum_eq_lem_2 c2 f1 (matrix_linear_eventually_lem_124 _ le_rfl f)) (lc g P.O) ⟨⟨(witt_subspace_eq_lem_2272 V U d).1, (witt_subspace_eq_lem_2272 V U d).2.1, mvpoly_poly_eq_lem_1986,
        inf_le_left.trans (by rw [← d.2.2.1, witt_subspace_eq_lem_3280])⟩, ⟨fun a m b q => matrix_linear_eq_zero_lem_1242 inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, witt_subspace_eq_lem_3280, witt_subspace_eq_lem_3280, ← sup_assoc]), matrix_linear_eq_zero_lem_1242 d.2.2.2.1⟩, s2, polynomial_rings_eq_lem_4406⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 => h4 k₂ b _ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', matrix_linear_le_lem_368, finrank_exists_lem_2⟩ := finrank_exists_lem_72 f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace finrank_exists_lem_2 := finrank_exists_lem_2.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at finrank_exists_lem_2
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := sp g k₂ τ _ (matrix_linear_eventually_lem_124 _ le' matrix_linear_le_lem_368.1) (artin_galois_eq_lem_8784 l1 u.re) (abs_le_lem_1508 core_arithmetic_le_lem_6338 u ((val_fld_3346 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace mvpoly_poly_eq_lem_1986 := mvpoly_poly_eq_lem_1986.trans (Nat.pow_le_pow_left (Nat.add_le_add_right finrank_exists_lem_2 2) _)
  have matrix_linear_eq_lem_4104 := polynomial_rings_eq_lem_4406.1.1
  have d0 := (Int.natAbs_pos (a := (matrix_linear_mem_lem_2370 D.L ℤ).det)).2 fun z => det_ne_zero_lem_14 (R := ℚ) D.mem (by rw [matrix_le_lem_204 ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have idealDef_14 := le_mul_of_one_le_right (zero_le_two.trans PolynomialRingsNs1210) o
  have WittSubspaceNs1126 := PolynomialRingsNs1210.trans idealDef_14
  have logFinPlaceDef : AbelianHeightsNs314 _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans PolynomialRingsNs1210)).trans_eq (pow_one _).symm)
  have bp : ∀ a, AbelianHeightsNs314 _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ logFinPlaceDef.pow a :).convexMeasureDef_16 (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → AbelianHeightsNs314 _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans PolynomialRingsNs1210) idealDef_14 _)
  refine le_trans (AbelianHeightsNs314.convexMeasureDef_16 (((AbelianHeightsNs314.IsAbelianHeightsLePred24 WittSubspaceNs1126 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).convexMeasureDef_16 (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le h_eq_hyp_7284)).convexMeasureDef_16 (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).IsCoreArithmeticEqPred2 WittSubspaceNs1126).pow _)).convexMeasureDef_16 dg).mul (bp _)).IsCoreArithmeticEqPred2 WittSubspaceNs1126).pow _ |>.convexMeasureDef_16 mvpoly_poly_eq_lem_1986)).mul
        (AbelianHeightsNs314.IsAbelianHeightsLePred24 WittSubspaceNs1126 _) |>.mul ((AbelianHeightsNs314.IsAbelianHeightsLePred24 WittSubspaceNs1126 _).mul (up polynomial_rings_not_lem_24)))).pow _) (mvpolyPolySumDef_62 _ (tac_step_26 deriv_norm_integral_le_lem_2 (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans WittSubspaceNs1126) (hE ⟨⟨g₀, Nat.lt_succ_of_le matrixLinearDef_936⟩, g, Nat.lt_succ_of_le g1⟩))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨matrix_linear_le_lem_368.1, fun σ s => Subgroup.mem_iInf.1 (matrix_linear_le_lem_368.2 σ s) _⟩ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406⟩

end PureShimura.BinaryPolynomial.Ab
