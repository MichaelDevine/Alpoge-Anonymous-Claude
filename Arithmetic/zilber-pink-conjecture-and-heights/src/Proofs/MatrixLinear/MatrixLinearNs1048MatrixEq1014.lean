import Proofs.MatrixLinear.MatrixLinearNs1048MatrixLinear1582
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem
import Proofs.ComplexAnalytic.LComplexAnalyticExists
import Proofs.MatrixLinear.EAlgClosureLoc10

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.E.MatrixLinearNs1048
open Matrix Module PureShimura.L PureShimura.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {ε : CoreArithmeticNs1920 n F}
  {P : Matrix (Fin n) (Fin m) F}

theorem matrix_eq_lem_1014 (f : F →+* ℝ) (A : Matrix (Fin m) (Fin k) ℚ) : (mvpolyPolyMvpolyDef_106 F A).map f = mvpolyPolyMvpolyDef_106 ℝ A := Matrix.ext fun _ _ => map_ratCast f _
theorem log_height_eq_zero_lem_26 (f : F →+* ℝ) (l : MatrixLinearNs2806 L' L P) : MatrixLinearNs2806 L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * matrixDef_478 L' ℝ (Pi.single i 1) = matrixDef_478 L ℝ (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, matrix_sum_eq_lem_132, sum_eq_lem_322] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem combinatorics_graph_eq_lem_168 [IsTotallyReal F] : ∃ ρ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ x, (Algebra.trace ℚ F x : ℝ) = ∑ τ, ρ τ x :=
  ⟨fun τ => (IsTotallyReal.complexEmbedding_isReal τ.toRingHom).embedding, fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ComplexEmbedding.IsReal.coe_embedding_apply, Complex.ofReal_ratCast]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))⟩
theorem ArtinGaloisFramesNs.IsConvexMeasureExistsPred2 [IsTotallyReal F] (h : ArtinGaloisFramesNs L ε P) (l : MatrixLinearNs2806 L' L P) {ι : Matrix (Fin m) (Fin n) ℚ} (e : P * mvpolyPolyMvpolyDef_106 F ι = ε)
    {y : IsPolynomialRingsEqPred490 n ℝ} (p : y ∈ matrix_linear_nonempty_lem_12 L) : mvpolyPolyMvpolyDef_106 ℝ ι *ᵥ y ∈ matrix_linear_nonempty_lem_12 L' := by
  obtain ⟨ρ, hρ⟩ := combinatorics_graph_eq_lem_168 (F := F)
  have key : ∀ f : F →+* ℝ, P.map f * ad L' ℝ (mvpolyPolyMvpolyDef_106 ℝ ι *ᵥ y) = ad L ℝ y * P.map f := fun f => by
    have c : ε.map f ∈ MatrixLinearNs1048.coeff_eq_lem_6 L ℝ := matrix_linear_mem_lem_206 fun x => by
      rw [← matrix_eq_lem_1014 f, ← Matrix.map_mul, ← Matrix.map_mul, ← matrix_eq_lem_2538, mvpoly_poly_eq_lem_914.1 h.cf]
    rw [log_height_eq_zero_lem_26 f l, mulVec_mulVec, ← matrix_eq_lem_1014 f, ← Matrix.map_mul, e, submodule_matrix_mem_lem_6 c, mvpoly_poly_eq_lem_914.1 c, Matrix.mul_assoc, ← Matrix.map_mul, h.polynomial_rings_exists_lem]
  have tensorPower : ∀ (f : F →+* ℝ) (s : ℕ), P.map f * ad L' ℝ (mvpolyPolyMvpolyDef_106 ℝ ι *ᵥ y) ^ s = ad L ℝ y ^ s * P.map f := fun f s => by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, key, pow_succ, Matrix.mul_assoc]
  have kl : matrix_linear_mem_lem_2370 L' ℝ = ∑ τ, (P.map (ρ τ))ᵀ * matrix_linear_mem_lem_2370 L ℝ * P.map (ρ τ) := Matrix.ext fun i j => by
    have := h.coreArithmeticDef_26 l (Pi.single i 1) (Pi.single j 1)
    rw [matrix_linear_lt_lem_236, matrix_linear_lt_lem_236, mulVec_single_one, mulVec_single_one, mulVec_single_one, single_one_dotProduct] at this
    rw [Matrix.sum_apply, show matrix_linear_mem_lem_2370 L' ℝ i j = ((matrix_linear_mem_lem_2370 L' ℚ).col j i : ℚ) from (Rat.cast_intCast _).symm, this, hρ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Matrix.mul_assoc]
    simp [mul_apply, mulVec, dotProduct, matrix_linear_mem_lem_2370]
  have d : (matrix_linear_mem_lem_2370 L' ℝ).det ≠ 0 := fun z => h.det l p ((Int.cast_det (matrix_linear_mem_lem_2370 L' ℤ)).symm.trans
    (Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((Int.cast_det (R := ℝ) (matrix_linear_mem_lem_2370 L' ℤ)).trans z))))
  have matrix_eq_lem_2552 : ∀ u, (∀ τ, P.map (ρ τ) *ᵥ u = 0) → u = 0 := fun u z => eq_zero_of_mulVec_eq_zero d (by
    rw [kl, sum_mulVec]
    exact Finset.sum_eq_zero fun τ _ => by rw [← mulVec_mulVec, z, mulVec_zero])
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (matrix_eq_lem_2552 _ fun τ => ?_), ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, tensorPower, p.1, Matrix.mul_neg, key, Matrix.neg_mul, sub_self]
  have q : -(matrix_linear_mem_lem_2370 L' ℝ * (1 + (2 : ℝ) • ad L' ℝ (mvpolyPolyMvpolyDef_106 ℝ ι *ᵥ y) ^ 2)) =
      ∑ τ, (P.map (ρ τ))ᴴ * -(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2)) * P.map (ρ τ) := by
    rw [kl, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_add (P.map _),
      Matrix.mul_smul, tensorPower, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [q]
  refine posDef_iff_dotProduct_mulVec.2 ⟨(posSemidef_sum _ fun τ _ => p.2.posSemidef.conjTranspose_mul_mul_same _).1, fun u u0 => ?_⟩
  obtain ⟨τ, hτ⟩ := not_forall.1 (mt (matrix_eq_lem_2552 u) u0)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun τ _ => (p.2.posSemidef.conjTranspose_mul_mul_same _).dotProduct_mulVec_nonneg u)
    ⟨τ, Finset.mem_univ _, ?_⟩
  have := p.2.dotProduct_mulVec_pos hτ
  rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
theorem ArtinGaloisFramesNs.artinGaloisDef_26 (h : ArtinGaloisFramesNs L ε P) : ∃ ω : F →+* CoreArithmeticNs1920 m ℚ, ∀ f, P * mvpolyPolyMvpolyDef_106 F (ω f) = f • P := by
  choose ω e using fun f : F => h.matrix_eq_lem_888 (f • P)
  simp only [Matrix.mul_smul, h.polynomial_rings_exists_lem] at e
  exact ⟨⟨⟨⟨ω, h.matrix_exists_lem_128 (by rw [e, one_smul, matrix_eq_lem_1778, Matrix.mul_one])⟩, fun a b => h.matrix_exists_lem_128 (by
      rw [e, matrix_eq_lem_2100, ← Matrix.mul_assoc, e, Matrix.smul_mul, e, smul_smul])⟩, h.matrix_exists_lem_128 (by rw [e, zero_smul, matrix_sum_eq_zero_lem_10, Matrix.mul_zero]),
    fun a b => h.matrix_exists_lem_128 (by
      rw [e, show mvpolyPolyMvpolyDef_106 F (ω a + ω b) = mvpolyPolyMvpolyDef_106 F (ω a) + mvpolyPolyMvpolyDef_106 F (ω b) from Matrix.ext fun _ _ => Rat.cast_add _ _, Matrix.mul_add, e, e,
        add_smul])⟩, e⟩
theorem matrix_linear_eq_lem_11428 {D : PolynomialRingsNs280} (sumDef_200 : D.y₀ ≠ 0) (c : ∀ a ∈ coeff_eq_lem_6 D.L ℚ, a ≠ 0 → ∃ b, a * b = 1) : W.IsPolynomialRingsNeZeroPred D := ⟨sumDef_200, fun U s => by
  obtain ⟨N, v, p⟩ := complex_analytic_exists_lem_92 (U := U) ⟨mem_connectedComponentIn D.mem, fun x _ => s x, fun x a => matrix_linear_iff_lem_1258.2 fun φ => by
    rw [submodule_mem_lem_92]; exact s _ x a⟩
  obtain ⟨MatrixLinearNs996, q⟩ := MatrixLinearNs806.matrix_linear_iff_lem_776.1 p
  have m : MatrixLinearNs806.matrixMatrixDef_106 v ∈ coeff_eq_lem_6 D.L ℚ := mvpoly_poly_eq_lem_914.2 fun z => ext_iff_mulVec.2 fun a => sub_eq_zero.1 (MatrixLinearNs806.matrix_linear_le_lem_2470 p ⟨?_, ?_⟩)
  rotate_left
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (q _).1 (s z _ (q a).1)
  · have : (MatrixLinearNs806.matrixMatrixDef_106 v * ad D.L ℚ z) *ᵥ a - (ad D.L ℚ z * MatrixLinearNs806.matrixMatrixDef_106 v) *ᵥ a = ad D.L ℚ z *ᵥ ((N : ℚ) • (1 : CoreArithmeticNs1920 D.n ℚ) - MatrixLinearNs806.matrixMatrixDef_106 v) *ᵥ a -
        ((N : ℚ) • (1 : CoreArithmeticNs1920 D.n ℚ) - MatrixLinearNs806.matrixMatrixDef_106 v) *ᵥ ad D.L ℚ z *ᵥ a := by
      simp only [sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul, one_mulVec, ← mulVec_mulVec]
      abel
    rw [this]
    refine sub_mem (MatrixLinearNs806.submodule_iff_lem_112.2 fun x b => ?_) (q _).2
    rw [MatrixLinearNs806.matrixLinearDef_2, matrix_eq_lem_1636]
    exact neg_eq_zero.2 (MatrixLinearNs806.submodule_iff_lem_112.1 (q a).2 _ (s z x b))
  by_cases z : MatrixLinearNs806.matrixMatrixDef_106 v = 0
  · refine .inl (le_bot_iff.1 fun x a => MatrixLinearNs806.matrix_linear_le_lem_2470 p ⟨a, ?_⟩)
    have := (q x).2
    rw [z, sub_zero, smul_mulVec, one_mulVec] at this
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')).1 this
  · obtain ⟨b, e⟩ := c _ m z
    exact .inr (top_le_iff.1 fun x _ => by rw [← one_mulVec x, ← e, ← mulVec_mulVec]; exact (q _).1)⟩

theorem ideal_exists_of_prime_lem [IsTotallyReal F] {D₀ : PolynomialRingsNs280} (s : W.IsPolynomialRingsNeZeroPred D₀) (j : CoreArithmeticNs1920 D₀.n ℚ → F) (mvpolyPolyDef_950 : j 1 = 1)
    (polynomial_rings_eq_of_mvpoly_poly_lem_1282 : ∀ a ∈ W.IsMvpolyPolyExistsPred54 D₀, ∀ b ∈ W.IsMvpolyPolyExistsPred54 D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    ∃ (D : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* CoreArithmeticNs1920 D.n ℚ), W.IsPolynomialRingsNeZeroPred D ∧ D.n ≤ D₀.n * finrank ℚ F ∧
      W.IsMatrixPrimeNormExistsPred4 D₀ D ι 1 X ∧ X ≤ ((discr F).natAbs * (matrix_linear_mem_lem_2370 D₀.L ℤ).det.natAbs) ^ D.n ∧ Set.range ω = W.IsMvpolyPolyExistsPred54 D ∧
      (∀ a ∈ W.IsMvpolyPolyExistsPred54 D₀, ι * a = ω (j a) * ι) ∧
      Set.range submoduleDef_248 = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : IsPolynomialRingsEqPred490 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ submoduleDef_248 x} : Set (IsPolynomialRingsEqPred490 D.n ℚ)) := by
  obtain ⟨ε, c, id, ε0, e1, e2⟩ := finrank_submodule_matrix_exists_lem s j mvpolyPolyDef_950 fun a u b v => polynomial_rings_eq_of_mvpoly_poly_lem_1282 a (mvpoly_poly_eq_lem_914.1 u) b (mvpoly_poly_eq_lem_914.1 v)
  obtain ⟨m, P, hm, h⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem c id
  obtain ⟨L', l⟩ := h.sum_eq_lem_6
  obtain ⟨ω, hω⟩ := h.artinGaloisDef_26
  obtain ⟨ι, hι⟩ := h.matrix_eq_lem_218 (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ matrix_linear_nonempty_lem_12 D₀.L) => h.IsConvexMeasureExistsPred2 l hι p
  have gen : ∀ f x, P *ᵥ polynomialRingsDef_1212 F (ω f *ᵥ matrixMatrixDef_106 ι *ᵥ x) = ε *ᵥ (f • polynomialRingsDef_1212 F x) := fun f x => by
    rw [← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have supp_coeff_eq_lem_16 : ∀ x w, P *ᵥ polynomialRingsDef_1212 F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ matrixMatrixDef_106 ι *ᵥ Pi.single i 1 := fun x w q => h.matrix_eq_lem_410 (by
    rw [show polynomialRingsDef_1212 F (∑ i, ω (w i) *ᵥ matrixMatrixDef_106 ι *ᵥ Pi.single i 1) = ∑ i, polynomialRingsDef_1212 F (ω (w i) *ᵥ matrixMatrixDef_106 ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [polynomialRingsDef_1212, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, matrix_linear_lt_lem_236])
  have dq := fun x => supp_coeff_eq_lem_16 x (P *ᵥ polynomialRingsDef_1212 F x) (by rw [mulVec_mulVec, h.polynomial_rings_exists_lem])
  have core_arithmetic_le_lem_4580 : ∀ x, P * mvpolyPolyMvpolyDef_106 F (ad L' ℚ (matrixMatrixDef_106 ι *ᵥ x)) = mvpolyPolyMvpolyDef_106 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← matrix_eq_lem_2538, l, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, hι, h.matrix_exists_lem_132, matrix_eq_lem_2538]
  have logHeightFinrankDef_2 : ∀ x, matrixMatrixDef_106 ι * ad D₀.L ℚ x = ad L' ℚ (matrixMatrixDef_106 ι *ᵥ x) * matrixMatrixDef_106 ι := fun x => h.matrix_exists_lem_128 (by
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, core_arithmetic_le_lem_4580, Matrix.mul_assoc _ P, hι, ← matrix_eq_lem_2538, mvpoly_poly_eq_lem_914.1 c])
  have ker := (s.2 (LinearMap.ker (matrixMatrixDef_106 ι).mulVecLin) fun x y (e : matrixMatrixDef_106 ι *ᵥ y = 0) => show matrixMatrixDef_106 ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, logHeightFinrankDef_2, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show matrixMatrixDef_106 ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_sum_eq_zero_lem_10, Matrix.mul_zero])
  have core_arithmetic_eq_lem_3926 : ∀ f, ω f ∈ coeff_eq_lem_6 L' ℚ := fun f => mvpoly_poly_eq_lem_914.2 fun z => h.matrix_exists_lem_128 (by
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← matrix_eq_lem_2538, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have cen : ∀ ψ ∈ coeff_eq_lem_6 L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * mvpolyPolyMvpolyDef_106 F (ψ * matrixMatrixDef_106 ι) ∈ coeff_eq_lem_6 D₀.L F := matrix_linear_mem_lem_206 fun x => by
      rw [Matrix.mul_assoc, ← matrix_eq_lem_2100, Matrix.mul_assoc, logHeightFinrankDef_2, ← Matrix.mul_assoc ψ, mvpoly_poly_eq_lem_914.1 a, Matrix.mul_assoc, matrix_eq_lem_2100,
        ← Matrix.mul_assoc, core_arithmetic_le_lem_4580, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [matrix_linear_eq_lem_2360 D₀.mem b c, ← Matrix.mul_assoc, h.polynomial_rings_exists_lem, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← matrix_eq_lem_2100] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, matrix_linear_eq_lem_2360 (pt _ D₀.mem) (core_arithmetic_eq_lem_3926 t) (core_arithmetic_eq_lem_3926 _), matrix_linear_eq_lem_2360 (pt _ D₀.mem) a (core_arithmetic_eq_lem_3926 _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.matrix_exists_lem_128 q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, matrixMatrixDef_106 ι, (matrix_linear_mem_lem_2370 L' ℤ).det.natAbs, ω, matrix_linear_eq_lem_11428 (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, logHeightFinrankDef_2, fun y a => artin_galois_mem_of_cont_lem pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, Set.ext fun ψ => ⟨?_, fun a => cen ψ (mvpoly_poly_eq_lem_914.2 a)⟩, fun a u => h.matrix_exists_lem_128 ?_,
    Set.Subset.antisymm ?_ ?_⟩
  · have : D₀.y₀ ∈ matrixLinearDef_666 ((⊥ : MatrixLinearNs1520 m).comap (matrixMatrixDef_106 ι).mulVecLin) := submodule_matrix_iff_lem_6.2 ((show submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (submodule_iff_lem_198 (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cen a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mvpoly_poly_eq_lem_914.1 (core_arithmetic_eq_lem_3926 _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact mvpoly_poly_eq_lem_914.1 (core_arithmetic_eq_lem_3926 f)
  · rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, ← e1 a (mvpoly_poly_eq_lem_914.2 u),
      matrix_linear_eq_lem_2360 D₀.mem c (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 u))]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨P₀, q⟩ := h.int
    rw [supp_coeff_eq_lem_16 (submoduleDef_248 x) (matrixLinearDef_1582 F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [sum_eq_lem_322, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (matrixLinearDef_1582 F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [complex_analytic_eq_zero_lem_32]; rfl⟩
  · refine (Submodule.span_le (p := LinearMap.range ((Int.castAddHom ℚ).compLeft (Fin m)).toIntLinearMap)).2 ?_
    rintro _ ⟨b, x, rfl⟩
    obtain ⟨x', q⟩ := h.combinatorics_graph_eq_lem_462 fun i => b * (x i : 𝓞 F)
    refine ⟨x', h.matrix_eq_lem_410 (q.trans (Eq.trans (congrArg _ (funext fun i => ?_)) (gen b (submoduleDef_248 x)).symm))⟩
    simp [polynomialRingsDef_1212, submoduleDef_248]

theorem core_arithmetic_eq_lem_2456 : WittSubspaceStruct140 := fun D₀ s f => ⟨((matrix_linear_mem_lem_2370 D₀.L ℤ).det.natAbs + 1) * (D₀.n * f), fun F _ _ j hf mvpolyPolyDef_950 polynomial_rings_eq_of_mvpoly_poly_lem_1282 => by
  obtain ⟨D, ι, X, ω, a, b, c, d, e⟩ := ideal_exists_of_prime_lem s j mvpolyPolyDef_950 polynomial_rings_eq_of_mvpoly_poly_lem_1282
  have b' : D.n ≤ D₀.n * f := b.trans (Nat.mul_le_mul_left _ (by convert hf))
  refine ⟨D, ι, X, ω, a, b'.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), c, d.trans ?_, e⟩
  rw [pow_mul, pow_succ']
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
    (Nat.pow_le_pow_right (by positivity) b')⟩

end PureShimura.E.MatrixLinearNs1048
