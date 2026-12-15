import Proofs.CoreArithmetic.MatrixLinearNs150ConvexMeasureExists
import Proofs.WittSubspace.MatrixLinearNs1982WittSubspaceEq
import Proofs.MatrixLinear.CoreArithmeticNs4000Term

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs150
open Matrix Finset CoreArithmeticNs170 PureShimura.L PureShimura.Top.U Polynomial NumberField Filter
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 Pair IsMatrixMatrixExistsPred24)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 ArtinGaloisNs2300 IsSubmoduleExistsPred28)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914 ArtinGaloisFramesNs matrixLinearDef_1582)
variable {F : Type} [Field F] [NumberField F] {b c d m Q i j : ℕ} {A : Matrix (Fin b) (Fin c) F}
variable (Q i A) in
def MatrixLinearNs442 : Prop := ∀ u v, (Q : F) ^ i * A u v ∈ integralClosure ℤ F
theorem MatrixLinearNs442.mul {B : Matrix (Fin c) (Fin d) F} (h : MatrixLinearNs442 Q i A) (k : MatrixLinearNs442 Q j B) : MatrixLinearNs442 Q (i + j) (A * B) := fun u v => by
  rw [mul_apply, mul_sum]
  exact sum_mem fun l _ => by rw [pow_add, mul_mul_mul_comm]; exact mul_mem (h u l) (k l v)
theorem MatrixLinearNs442.prod_eq_of_mvpoly_poly_lem_28 {ρ : Fin b → CoreArithmeticNs1920 m ℚ} (h : MatrixLinearNs442 Q i A) (k : ∀ l, MatrixLinearNs442 Q j (mvpolyPolyMvpolyDef_106 F (ρ l))) (l) : MatrixLinearNs442 Q (i + j) (prod_eq_of_mvpoly_poly_lem_28 F ρ (Aᵀ l)) := fun u v => by
  rw [sum_eq_lem_786, Matrix.sum_apply, mul_sum]
  exact sum_mem fun l' _ => by rw [pow_add, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm]; exact mul_mem (h l' l) (k l' u v)
theorem matrix_linear_eq_of_matrix_lem_258 {A : Matrix (Fin b) (Fin c) ℚ} (h : ∀ u v, (A u v).den ∣ Q ^ i) : MatrixLinearNs442 Q i (mvpolyPolyMvpolyDef_106 F A) := fun u v => by
  obtain ⟨k, e⟩ := h u v
  rw [← Nat.cast_pow, e, mul_comm _ k, Nat.cast_mul, mul_assoc, show (_ : F) * mvpolyPolyMvpolyDef_106 F A u v = ((A u v).num : ℤ) by
    rw [← Rat.cast_intCast, ← Rat.den_mul_eq_num, Rat.cast_mul, Rat.cast_natCast]; rfl]
  exact mul_mem (natCast_mem _ _) (intCast_mem _ _)
theorem MatrixLinearNs442.mvpoly_poly_eq_lem_4 (h : MatrixLinearNs442 Q i A) (u v) : ((Q ^ i : ℕ) : ℚ) * A.map (IsSuppCoeffTotDegExistsPred F) u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (h u v))
  exact Subring.mem_bot.2 ⟨z, e.trans (by rw [← Nat.cast_pow, ← Rat.cast_natCast]; exact pm _ _ _)⟩
theorem MatrixLinearNs442.deriv_norm_integral_le_lem_2 {L : MatrixMatrixSumStruct b} {η : CoreArithmeticNs1920 b F} {P : Matrix (Fin b) (Fin m) F} (l : ArtinGaloisFramesNs L η P) (h : MatrixLinearNs442 Q i A) {B : Matrix (Fin m) (Fin c) ℚ}
    (e : P * mvpolyPolyMvpolyDef_106 F B = η * A) (u v) :
    ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨Z, k⟩ := l.matrix_eq_lem_218 (of fun u v => ⟨_, h u v⟩)
  exact Subring.mem_bot.2 ⟨Z u v, congrFun₂ (l.matrix_exists_lem_128 (B := ((Q ^ i : ℕ) : ℚ) • B) (k.trans (by
    rw [show mvpolyPolyMvpolyDef_106 F (_ • B) = (Q : F) ^ i • mvpolyPolyMvpolyDef_106 F B from Matrix.ext fun _ _ => by simp [mvpolyPolyMvpolyDef_106], Matrix.mul_smul, e, ← Matrix.mul_smul]; rfl))) u v⟩
theorem sum_dvd_lem_14 (A : Matrix (Fin b) (Fin c) ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem matrix_linear_exists_lem_936 {A : CoreArithmeticNs1920 b ℝ} {S : Matrix (Fin c) (Fin b) ℝ} {x : ℝ} (h : S * A = x • S) (n : S ≠ 0) : ∃ v ≠ 0, A *ᵥ v = x • v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 n
  obtain ⟨v, a, e⟩ := exists_mulVec_eq_zero_iff.2 (exists_vecMul_eq_zero_iff.1 ⟨S u, hu, (congrFun (show S * (A - x • (1 : CoreArithmeticNs1920 b ℝ)) = 0 by
    rw [Matrix.mul_sub, h, Matrix.mul_smul, Matrix.mul_one, sub_self]) u :)⟩)
  exact ⟨v, a, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e⟩
theorem matrix_linear_prop_lem_304 {ω : F →+* CoreArithmeticNs1920 b ℚ} (i : Function.Injective ω) {w : F} {Z : CoreArithmeticNs1920 b ℤ} (e : PolynomialRingsNs1684.matrixMatrixDef_106 Z = ω w) : IsIntegral ℤ w :=
  ⟨Z.charpoly, Z.charpoly_monic, i (by
    rw [map_zero, ← map_zero (Int.castRingHom ℚ).mapMatrix, ← Z.aeval_self_charpoly]
    exact (aeval_algHom_apply ω.toIntAlgHom w _).symm.trans ((congrArg (aeval · Z.charpoly) e.symm).trans
      (aeval_algHom_apply (Int.castRingHom ℚ).mapMatrix.toIntAlgHom Z _)))⟩
theorem polynomial_rings_eq_lem_3488 (τ : F →+* ℝ) (h : A ≠ 0) : A.map τ ≠ 0 := fun e => h (Matrix.ext fun u v => (map_eq_zero τ).1 (congrFun₂ e u v))
theorem matrix_eq_lem_598 (τ : F →+* ℝ) (f : F) : (f • A).map τ = τ f • A.map τ := Matrix.ext fun _ _ => map_mul τ _ _

theorem IsCoreArithmeticEqPred2272 (matrix_linear_iff_lem_946 : IsSubmoduleExistsPred28) (matrix_linear_eq_lem_3886 : IsSubmoduleExistsPred8) : IsMatrixExistsPred128 := fun D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀ matrix_linear_eq_lem_14106 pos n => by
  have p := matrix_linear_eq_lem_14106.pair.1
  obtain ⟨s₀, -, -, h₀⟩ := matrix_linear_eq_lem_14106.cut.matrix_linear_eq_lem_14106
  have f₀ := fun i => (matrix_linear_eq_lem_14106.cut.inv i).2.2.2
  have matrix_linear_eq_lem_13958 := fun i => (p.inv i).2.2.2.2.2.1
  obtain ⟨q, q0, hq⟩ := matrix_linear_lt_lem_138 p h₀ f₀
  obtain ⟨B, hB⟩ := poly_deriv_ne_zero_of_inf_place_finrank_lem p pos matrix_linear_eq_lem_14106.convex_measure_eq_lem_564 s₀.1
  obtain ⟨Z₀, IsConvexMeasureExistsPred82⟩ := Algebra.adjoin_mem_exists_aeval _ _ p.cm.2.2.2.2.2.1
  obtain ⟨N, ⟨⟨n1, polynomial_rings_not_lem_24⟩, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩, polynomial_rings_le_lem_1756, polynomial_rings_le_lem_1080, val_fld_6070⟩ := ((((eventually_all.2 fun k => sum_dvd_lem_14 (ρ₀ k)).and (eventually_all.2 fun k => sum_dvd_lem_14 (B k))).and
    ((eventually_all.2 fun k => sum_dvd_lem_14 (e₀ k)).and (sum_dvd_lem_14 h_eq_hyp_6376))).and ((sum_dvd_lem_14 h_eq_hyp_6376⁻¹).and ((sum_dvd_lem_14 a₀).and (sum_dvd_lem_14 (matrix_linear_mem_lem_2370 D₀.L ℚ)⁻¹)))).exists
  have MatrixLinearNs996 := N.factorial_pos
  generalize N.factorial = N at *
  obtain ⟨C₁, c1⟩ := matrix_linear_eq_lem_10708 (MatrixLinearNs2372.CoreArithmeticNs4000.sum_le_of_matrix_lem_58 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h₀)) (of fun k l => (artin_galois_iff_lem_86 (ρ₀ k) * artin_galois_iff_lem_86 (ρ₀ l)).trace)
  obtain ⟨C₂, c2⟩ := matrix_linear_eq_lem_10708 (Q := 1) (MatrixLinearNs2372.CoreArithmeticNs4000.sum_le_of_matrix_lem_58 .one) (artin_galois_iff_lem_86 a₀ * artin_galois_iff_lem_86 a₀)
  obtain ⟨submoduleDef_248, matrix_linear_iff_lem_946⟩ := matrix_linear_iff_lem_946 n
  obtain ⟨_, _, -, matrix_linear_eq_lem_3886⟩ := matrix_linear_eq_lem_3886 D₀ y₀ t₀ matrix_linear_eq_lem_14106.cut n
  obtain ⟨matrix_deriv_coeff_eq_lem, artin_galois_eq_lem_3910⟩ := artin_galois_eq_lem_3910 (n * n)
  choose matrix_linear_le_lem_368 hct using fun i => MatrixLinearNs2072.ext s₀ (matrix_linear_eq_lem_14106.cut.inv i).2.2.1
  generalize hK : N + 1 + (submoduleDef_248 + 1) * matrix_deriv_coeff_eq_lem = K
  refine ⟨K * 20 + (matrix_linear_le_lem_368 0 + matrix_linear_le_lem_368 1 + C₁ + n * n * N ^ 2 * C₂ * m₀), q, fun D ι X t s₁ deriv_norm_integral_le_lem_2 b ex => ?_⟩
  generalize hc : K * 20 + (matrix_linear_le_lem_368 0 + matrix_linear_le_lem_368 1 + C₁ + n * n * N ^ 2 * C₂ * m₀) = c
  have tensorPower : ∀ {i j}, i ≤ j → (X + 2) ^ i ≤ (X + 2) ^ j := Nat.pow_le_pow_right (by omega)
  obtain ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, -, absMeasurableDef, core_arithmetic_iff_lem_206⟩ := matrix_linear_eq_lem_3886 D ι X t s₁ deriv_norm_integral_le_lem_2 b ex
  obtain ⟨-, S, coreArithmeticDef_2286, artinGaloisDef_1354⟩ := matrix_linear_iff_lem_946 D X deriv_norm_integral_le_lem_2 s₁ b.2.2.2.2.1
  obtain ⟨F, _, _, _, ω, -, hω⟩ := CoreArithmeticNs3740.MatrixLinearNs1982.FinrankStruct70 s₁ matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨ε, G, g⟩ := matrix_linear_exists_lem_138 s₀ b hω
  have h₁ := b.2.2.2.1 _ h₀
  obtain ⟨τ, h_tendsto_hyp_70⟩ : ∃ τ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ φ x, φ x = τ φ x := ⟨fun φ => (IsTotallyReal.complexEmbedding_isReal φ.toRingHom).embedding,
    fun φ x => (ComplexEmbedding.IsReal.coe_embedding_apply _ x).symm⟩
  have hτ : ∀ x, (IsSuppCoeffTotDegExistsPred F x : ℝ) = ∑ φ, τ φ x := fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ← h_tendsto_hyp_70, Complex.ofReal_ratCast]; exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))
  obtain ⟨h_step_hyp_41136, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := hat (R := F) p
  obtain ⟨η, a2, hη⟩ := complexAnalyticDef_38 ε g.c
  obtain ⟨j, -, hj⟩ := g.coreArithmeticDef_96 b s₀ polynomial_rings_lt_lem_158
  have core_arithmetic_eq_lem_9840 : mvpolyPolyMvpolyDef_106 F a₀ * mvpolyPolyMvpolyDef_106 F a₀ * η = j • η := (linear_recurrence_eq_of_matrix_lem_16 rfl a2).trans (matrix_linear_eq_lem_11058 hB fun u =>
    (artin_galois_le_lem_212 hη abelianHeightsDef_260 u).symm.trans ((congrArg (prod_eq_of_mvpoly_poly_lem_28 F ρ₀ <| · *ᵥ u) hj).trans (matrix_linear_mem_lem_394 hη j u)))
  have h_le_hyp_2028 : η * η = η := matrix_linear_eq_lem_11058 hB fun u => (artin_galois_le_lem_212 hη hη u).symm.trans ((congrArg (prod_eq_of_mvpoly_poly_lem_28 F ρ₀ <| · *ᵥ u) g.g.polynomial_rings_eq_lem_6).trans (hη u))
  have h_card_le_hyp_152 : ∀ k, η * mvpolyPolyMvpolyDef_106 F (ρ₀ k) = prod_eq_of_mvpoly_poly_lem_28 F ρ₀ (εᵀ k) := fun k => by rw [← matrix_sum_eq_lem_106, ← hη, mulVec_single_one]; rfl
  have h_eq_hyp_5004 : (D₀.n : ℚ) • η.map (IsSuppCoeffTotDegExistsPred F) = (D.n : ℚ) • 1 := by
    rw [← mul_one (η.map _), ← hB, mul_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := fun l => congrFun₂ (g.submoduleMvpolyPolyDef b s₀ s₁) l k
    rw [← mul_assoc, ← matrix_eq_lem_2338, h_card_le_hyp_152, matrix_sum_eq_lem_164, ← smul_mul_assoc, ← smul_mul_assoc, smul_sum]
    simp only [Matrix.smul_apply, map_apply, smul_eq_mul, one_apply] at this
    simp [smul_smul, this]
  have := nontrivial_of_ne _ _ matrix_linear_eq_lem_14106.pair.2
  have n0 := Nat.cast_ne_zero (R := ℚ).2 (MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s₀).ne'
  have val_fld_3528 : η ≠ 0 := fun e => smul_ne_zero (Nat.cast_ne_zero.2 (MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s₁).ne') one_ne_zero (h_eq_hyp_5004.symm.trans (by simp [e]))
  have MatrixLinearNs1222 : G ≠ 0 := fun e => val_fld_3528 (matrix_linear_eq_lem_11058 hB fun u => (hη u).symm.trans (by simp [← g.i, e]))
  have h_step_hyp_28084 : ∀ σ : F →+* ℝ, artin_galois_iff_lem_86 a₀ * artin_galois_iff_lem_86 a₀ * η.map σ = σ j • η.map σ := fun σ => by
    rw [← matrix_eq_lem_598, ← core_arithmetic_eq_lem_9840, Matrix.map_mul, Matrix.map_mul, matrix_mem_lem_174]; rfl
  have matrix_linear_eq_lem_8260 := fun σ => mvpoly_poly_eq_lem_14 p pos matrix_linear_eq_lem_14106.pair.2 (h_step_hyp_28084 σ) (polynomial_rings_eq_lem_3488 σ val_fld_3528)
  have φ₀ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : Nonempty (Fin D.n) := ⟨⟨0, MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s₁⟩⟩
  have fr : Module.finrank ℚ F ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ω.toRatAlgHom.toLinearMap) ω.injective).trans (by
    simpa [Module.finrank_matrix] using Nat.mul_le_mul deriv_norm_integral_le_lem_2 deriv_norm_integral_le_lem_2)
  obtain ⟨Δ, s, d0, d1, cod, s0, sum_eq_lem_636, artin_galois_le_lem_2234, pr⟩ := artin_galois_eq_lem_3910 F (ω.toRatAlgHom.toLinearMap ⁻¹' (PolynomialRingsNs1684.matrixMatrixDef_106 '' S)) ((X + 2) ^ (submoduleDef_248 + 1) : ℕ) (N ^ 2 * j) fr
    (by exact_mod_cast (show 2 ≤ (X + 2) ^ 1 by simp).trans (tensorPower (by omega)))
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')) fun e => (matrix_linear_eq_lem_8260 (τ φ₀)).ne (by rw [e, map_zero])) (fun f _ => by
      rw [← Submodule.apply_mem_span_image_iff_mem_span (f := ω.toRatAlgHom.toLinearMap) ω.injective, Set.image_preimage_eq_of_subset
        (f := ω.toRatAlgHom.toLinearMap)
        fun w m => (hω w).1 (coreArithmeticDef_2286.le (Submodule.subset_span m))]
      exact coreArithmeticDef_2286.ge ((hω _).2 ⟨f, rfl⟩)) fun w ⟨A, m, e⟩ => ⟨matrix_linear_prop_lem_304 ω.injective e, fun φ => by
      obtain ⟨v, v0, k⟩ := matrix_linear_exists_lem_936 ((matrix_eq_lem_184 (τ φ) (g.artinGaloisDef_26 w)).trans (by rw [← Matrix.map_mul, Matrix.smul_mul, Matrix.one_mul, matrix_eq_lem_598])) (polynomial_rings_eq_lem_3488 _ MatrixLinearNs1222)
      have := artinGaloisDef_1354 A m _ h₁ v
      rw [show A.map Int.cast = artin_galois_iff_lem_86 (ω w) from (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm).trans (congrArg artin_galois_iff_lem_86 e), k, euclid_norm_eq_lem_8, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_smul] at this
      have := le_of_mul_le_mul_right this ((WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h₁).dotProduct_mulVec_pos v0)
      rw [h_tendsto_hyp_70, Complex.norm_real]
      exact abs_le_of_sq_le_sq ((pow_two _).trans_le (this.trans (by rw [← Nat.cast_pow, ← pow_mul]; exact_mod_cast tensorPower (by omega)))) (by positivity)⟩
  obtain ⟨m, P, -, lt⟩ := E.MatrixLinearNs1048.polynomial_rings_ne_zero_of_matrix_abs_lem (L := ⟨0, by simp, by simp⟩) (mvpoly_poly_eq_lem_914.2 fun x => by simp [ad]) h_le_hyp_2028
  have lq : MatrixLinearNs2718 η P := ⟨lt.polynomial_rings_exists_lem, lt.inj, lt.matrix_linear_exists_lem_1328⟩
  have core_arithmetic_eq_lem_22240 := fun A (h : Commute A (mvpolyPolyMvpolyDef_106 F a₀)) => show Commute A η from linear_recurrence_eq_of_matrix_lem_16 h (det_eq_of_matrix_lem_74 a2)
  choose ρ hρ using fun k => lq.ex (core_arithmetic_eq_lem_22240 _ (matrix_linear_exists_lem_314 p (Gᵀ k)))
  obtain ⟨a, ha⟩ := lq.ex (core_arithmetic_eq_lem_22240 _ ((Commute.refl _).smul_left (s * N)))
  have V : LinearRecurrenceNs162 ε G ρ₀ a₀ η P (s * N) j ρ a := ⟨lq, a2, hη, core_arithmetic_eq_lem_9840, hρ, ha, mul_ne_zero s0 (Nat.cast_ne_zero.2 MatrixLinearNs996.ne'), val_fld_3528, by
    rwa [mul_pow, mul_assoc]⟩
  choose e he using fun i => lq.ex (V.matrix_linear_prop_of_prime_lem_26 (matrix_linear_eq_lem_13958 i))
  obtain ⟨a', matrix_linear_eq_lem_2192, ha'⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  have hz := fun Z φ => matrix_linear_eq_lem_4822.1 (matrix_linear_mem_lem_2152 (matrix_linear_eq_lem_4822.2 ((matrix_eq_lem_184 (τ φ) ha').trans (congrArg (· * _) (matrix_mem_lem_174 _ _))) :) Z :)
  have hz₀ := fun φ => (hz Z₀ φ).trans (congrArg (· * P.map (τ φ)) IsConvexMeasureExistsPred82)
  have ht := fun i => g.absDef_436 b (ex i).1 (ex i).2 (matrix_linear_eq_lem_14106.cut.inv i).2.2.1
  have h_step_hyp_21974 : ∀ x y, (mvpolyPolyMvpolyDef_106 F x, y) ∈ PolynomialRingsNs756 P → D₀.n * y.trace = D.n * x.trace := fun x y h => by
    rw [lq.mvpoly_poly_eq_lem_4 h, AddMonoidHom.map_trace (IsSuppCoeffTotDegExistsPred F), matrix_eq_lem_902, ← smul_eq_mul, ← trace_smul, ← mul_smul_comm, h_eq_hyp_5004, mul_smul_comm, mul_one, trace_smul,
      smul_eq_mul]
  have pp := V.mvpoly_poly_eq_lem_28 hτ p g he ht f₀ (matrix_linear_eq_lem_8260 (τ φ₀)) hz₀ (Algebra.adjoin_le (Set.singleton_subset_iff.2 (matrix_linear_mem_lem_538 matrix_linear_eq_lem_2192)) (aeval_mem_adjoin_singleton _ _))
    h₀ h₁ (fun i => ⟨(core_arithmetic_iff_lem_206 i).1, (core_arithmetic_iff_lem_206 i).2.1, (ex i).2, (core_arithmetic_iff_lem_206 i).2.2.1⟩) absMeasurableDef (mul_left_cancel₀ n0 (by
      rw [h_step_hyp_21974 _ _ (he 0), h_step_hyp_21974 _ _ (he 1), matrix_linear_eq_lem_11092 (p.inv 0).2.2.2.1, matrix_linear_eq_lem_11092 (p.inv 1).2.2.2.1, p.cross.1]))
  have d := V.det p
  obtain ⟨r, abelianHeightsDef_526, r1, r2⟩ := b.1
  generalize hQ : N * r * Δ = Q
  have fin : ∀ i ≤ 20, ∀ A : CoreArithmeticNs1920 m ℚ, (∀ u v, ((Q ^ i : ℕ) : ℚ) * A u v ∈ (⊥ : Subring ℚ)) → IsMatrixMatrixExistsPred24 ((X + 2) ^ c) A := fun i l A h =>
    MatrixLinearNs2072.matrix_linear_iff_lem_1012.2 ⟨_, by rw [← hQ]; positivity, (Nat.pow_le_pow_left (show Q ≤ (X + 2) ^ K by
      rw [← hQ, ← hK, pow_add, pow_succ, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (MatrixLinearNs2072.matrix_linear_exists_lem_1464 _ _) (by omega)) (by exact_mod_cast d1)) _).trans
      ((pow_mul _ _ _).symm.trans_le (tensorPower ((Nat.mul_le_mul_left _ l).trans (by omega)))), h⟩
  have iN : ∀ {b} {A : CoreArithmeticNs1920 b ℚ}, (∀ u v, (A u v).den ∣ N) → MatrixLinearNs442 Q 1 (mvpolyPolyMvpolyDef_106 F A) := fun h => matrix_linear_eq_of_matrix_lem_258 fun u v =>
    (h u v).trans ⟨r * Δ, by rw [← hQ, pow_one, mul_assoc]⟩
  have tensorLiouvilleDef_188 : ∀ {b c} {A : Matrix (Fin b) (Fin c) F}, (∀ w, ∀ Z ∈ S, PolynomialRingsNs1684.matrixMatrixDef_106 Z = ω w → ∀ u v, (r : ℚ) * (w • A).map (IsSuppCoeffTotDegExistsPred F) u v ∈ (⊥ : Subring ℚ)) →
      MatrixLinearNs442 Q 1 A := fun {_ _ A} h u v => by
    have := cod (r * A u v) fun w ⟨Z, m, e⟩ => (Subring.mem_bot.1 (h w Z m e u v)).imp fun z e => by
      rw [e, mul_left_comm, ← Rat.cast_natCast]; exact pm _ _ _
    convert mul_mem (natCast_mem _ N) (show _ ∈ integralClosure ℤ F from this) using 1
    rw [← hQ]; push_cast; ring
  have cl : ∀ {b c} {ψ : CoreArithmeticNs1920 b ℚ} (A : Matrix (Fin b) (Fin c) F), ψ.det ≠ 0 → mvpolyPolyMvpolyDef_106 F ψ⁻¹ * (mvpolyPolyMvpolyDef_106 F ψ * A) = A := fun A h => by
    rw [← Matrix.mul_assoc, ← matrix_eq_lem_2100, nonsing_inv_mul _ h.isUnit, matrix_eq_lem_1778, Matrix.one_mul]
  have h_mem_hyp_3874 := (iN val_fld_6070).mul (tensorLiouvilleDef_188 (A := mvpolyPolyMvpolyDef_106 F (matrix_linear_mem_lem_2370 D₀.L ℚ) * G) fun w Z _ e u v => by
    have k : mvpolyPolyMvpolyDef_106 F (matrix_linear_mem_lem_2370 D₀.L ℚ) = matrix_linear_mem_lem_2370 D₀.L F := Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [g.g.det_sum_exists_lem (k ▸ MatrixLinearNs826.MatrixLinearNs1796.LinearRecurrenceNs142.matrix_linear_mem_lem_2370 fun x => (mvpoly_poly_eq_lem_914.1 g.c x).symm) (C := ω w * ι) (by
      rw [matrix_eq_lem_2100, ← Matrix.mul_assoc, g.o, Matrix.smul_mul, g.i]), ← g.matrix_linear_mem_lem_2370, ← e]
    simp only [mul_apply, transpose_apply, mul_sum, sum_mul, ← mul_assoc, mul_right_comm (r : ℚ)]
    refine sum_mem fun _ _ => sum_mem fun l _ => mul_mem (mul_mem ?_ (intCast_mem _ _)) (intCast_mem _ _)
    obtain ⟨k, e⟩ := r2 l u
    rw [e, mul_comm _ k, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
    exact mul_mem (natCast_mem _ _) (intCast_mem _ _))
  rw [cl _ (det_ne_zero_lem_14 D₀.mem)] at h_mem_hyp_3874
  have h_step_hyp_9884 : MatrixLinearNs442 Q 5 η := fun u v => by
    rw [← mul_one η, ← matrix_eq_lem_1778, ← hB, matrix_sum_eq_lem_100, mul_sum, Matrix.sum_apply, mul_sum]
    refine sum_mem fun k _ => ?_
    rw [matrix_eq_lem_2100, ← mul_assoc η, h_card_le_hyp_152, ← g.i]
    exact (((h_mem_hyp_3874.mul (matrix_linear_eq_of_matrix_lem_258 (i := 1) fun u v => (r2 u v).trans ⟨N * Δ, by rw [← hQ]; ring⟩)).prod_eq_of_mvpoly_poly_lem_28 (fun l => iN (n1 l)) k).mul (iN (polynomial_rings_not_lem_24 k))) u v
  obtain ⟨O, hO⟩ := lt.int
  have h_step_hyp_610 : MatrixLinearNs442 Q 0 (O.map (matrixLinearDef_1582 F)) := fun u v => by rw [pow_zero, one_mul]; exact (O u v).2
  have val_fld_2604 : MatrixLinearNs442 Q 5 P := hO ▸ h_step_hyp_9884.mul h_step_hyp_610
  have deriv_norm_integral_le_lem_2 : ∀ i A B, (A, B) ∈ PolynomialRingsNs756 P → Commute A η → MatrixLinearNs442 Q i A → ∀ u v, ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := fun i A B h c k =>
    (k.mul h_step_hyp_610).deriv_norm_integral_le_lem_2 lt ((matrix_linear_iff_lem_120.1 h).trans (by rw [hO, ← Matrix.mul_assoc, c.eq, Matrix.mul_assoc]))
  have IsCoreArithmeticLtPred24 : ∀ x : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)), a₀ * x = x * a₀ := fun x => Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
    (by rintro _ (rfl | ⟨k, rfl⟩); exacts [rfl, (p.lie k k).2.2])
  choose κ hκ using fun x => lq.ex (V.matrix_linear_prop_of_prime_lem_26 (IsCoreArithmeticLtPred24 x))
  refine ⟨m, ρ, polynomial_rings_iff_lem_218 P h_eq_hyp_6376, a, _, e, ⟨⟨s₁, h₁, b.2.2.2.2.1.trans (by exact_mod_cast (show X ≤ (X + 2) ^ 1 by simp).trans (tensorPower (by omega))),
    fun i => (core_arithmetic_iff_lem_206 i).2.2.1⟩, ⟨pp, (V.tensor_liouville_prop_lem_2 p (matrix_linear_eq_lem_8260 (τ φ₀))).1, ?_⟩, fun x h k => ?_, fun i x h k => ?_, ⟨fun k => fin 3 (by omega) _
      (deriv_norm_integral_le_lem_2 _ _ _ (hρ k) (core_arithmetic_eq_lem_22240 _ (matrix_linear_exists_lem_314 p _)) (h_mem_hyp_3874.prod_eq_of_mvpoly_poly_lem_28 (fun l => iN (n1 l)) k)), fin 11 (by omega) _
      (((show MatrixLinearNs442 Q 5 Pᵀ from fun u v => val_fld_2604 v u).mul (iN polynomial_rings_le_lem_1608)).mul val_fld_2604).mvpoly_poly_eq_lem_4, fin 2 (by omega) _ ?_, MatrixLinearNs2072.matrix_linear_iff_lem_1012.2 ⟨_, one_pos, le_rfl,
      deriv_norm_integral_le_lem_2 0 _ _ ha (core_arithmetic_eq_lem_22240 _ ((Commute.refl _).smul_left _)) fun u v => ?_⟩, ?_, fun i => ⟨?_, fin 1 (by omega) _
      (deriv_norm_integral_le_lem_2 _ _ _ (he i) (V.matrix_linear_prop_of_prime_lem_26 (matrix_linear_eq_lem_13958 i)) (iN (convexMeasureDef_106 i)))⟩⟩, q0, fun i v h f => ?_, fun v => ?_⟩,
    ⟨⟨⟨⟨κ, lq.cont_eq_zero_lem (hκ 1) matrix_linear_mem_lem_242 matrix_eq_lem_1778⟩, fun x y => lq.cont_eq_zero_lem (hκ _) (artin_galois_le_lem_212 (hκ x) (hκ y)) (matrix_eq_lem_2100 _ _)⟩, lq.cont_eq_zero_lem (hκ 0) polynomial_rings_iff_lem_170 matrix_sum_eq_zero_lem_10,
      fun x y => lq.cont_eq_zero_lem (hκ _) (core_arithmetic_eq_lem_14088 (hκ x) (hκ y)) (map_add (coeff_sum_mem_lem_80 F) _ _)⟩, fun r => lq.cont_eq_zero_lem (A' := algebraMap ℚ _ r) (hκ _) (algebraMap_mem (PolynomialRingsNs756 P) r)
      ((coeff_sum_mem_lem_80 F).commutes r)⟩, fun x => ⟨lq.polynomialRingsDef_124 (hκ x) ha ((Commute.map (IsCoreArithmeticLtPred24 x).symm (coeff_sum_mem_lem_80 F)).smul_right _), fun ⟨k, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, h⟩ => fin 0 (by omega) _
      (deriv_norm_integral_le_lem_2 _ _ _ (hκ x) (V.matrix_linear_prop_of_prime_lem_26 (IsCoreArithmeticLtPred24 x)) (matrix_linear_eq_of_matrix_lem_258 fun u v => (h u v).trans (le_antisymm linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_476).dvd)), fun k h => lq.cont_eq_zero_lem (hκ x) (V.sum_mem_lem_1294 p g k) (congrArg _ h),
      fun i h => lq.cont_eq_zero_lem (hκ x) (he i) (congrArg _ h), fun y h => matrix_linear_eventually_lem_2 (hκ x) (hκ y) ((matrix_eq_lem_2100 _ᵀ _).symm.trans ((congrArg _ h).trans (matrix_eq_lem_2100 _ _))),
      fun h => ?_⟩, ?_⟩
  · have J := fun φ => matrix_linear_eq_lem_4822.1 (matrix_linear_mem_lem_556 (matrix_linear_mem_lem_394 (matrix_linear_eq_lem_4822.2 (V.J (y := coreArithmeticDef_224 ι y₀) (y₀ := y₀) p (τ φ) (hz₀ φ)) :) (Real.pi / 2)) :)
    simp only [g.polynomial_rings_eq_lem_3212] at J
    exact .of_dotProduct_mulVec_pos ((matrix_sum_eq_lem_208 hτ J).symm ▸ isSelfAdjoint_sum _ fun φ _ => isHermitian_conjTranspose_mul_mul _ pos.1 :
      IsHermitian (_ * wittSubspaceDef_1018 ρ _ _)) fun v n => IsSumLePred hτ d J n fun φ => pos.dotProduct_mulVec_pos
  · obtain ⟨C, u, w, l⟩ := V.ideal_prime_eq_zero_lem h
    obtain ⟨B, m, h⟩ := V.up (matrix_linear_mem_of_submodule_matrix_lem_34 (Algebra.adjoin F {mvpolyPolyMvpolyDef_106 F a₀}).toSubmodule fun φ => matrix_linear_mem_lem_538 (matrix_linear_eq_lem_14106.convex_measure_eq_lem_564 _ (polynomial_rings_eq_lem_4618 φ w) fun i =>
      l _ _ (V.sum_mem_lem_1294 p g i) (p.lie i i).2.2 (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (k i) _) φ))
    exact lq.cont_eq_zero_lem h u rfl ▸ m
  · obtain ⟨C, u, w, l⟩ := V.ideal_prime_eq_zero_lem h
    exact lq.polynomialRingsDef_124 u (he i) (matrix_linear_mem_of_submodule_matrix_lem_34 (LinearMap.eqLocus (.mulRight F (mvpolyPolyMvpolyDef_106 F (e₀ i))) (.mulLeft F (mvpolyPolyMvpolyDef_106 F (e₀ i)))) fun φ => Commute.map
      (matrix_linear_eq_lem_14106.cen i _ (polynomial_rings_eq_lem_4618 φ w) fun y f => l _ _ (V.sum_le_lem_556 p g y) (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (p.lie i i).2.2 _)
        (k _ (by rw [mulVec_mulVec, (ex i).1, ← mulVec_mulVec, f])) φ) (coeff_sum_mem_lem_80 F))
  · have := (iN polynomial_rings_le_lem_1756).mul (tensorLiouvilleDef_188 (A := mvpolyPolyMvpolyDef_106 F h_eq_hyp_6376 * (P * mvpolyPolyMvpolyDef_106 F (polynomial_rings_iff_lem_218 P h_eq_hyp_6376)⁻¹)) fun w Z m e u v => by
      obtain ⟨C, k⟩ := lq.matrix_eq_lem_888 (w • 1 : CoreArithmeticNs1920 m₀ F)
      have := MatrixLinearNs442.deriv_norm_integral_le_lem_2 (Q := 1) (i := 0) lt (fun u v => by
        rw [pow_zero, one_mul, Matrix.smul_apply, one_apply]; split_ifs
        exacts [mul_mem (matrix_linear_prop_lem_304 ω.injective e) (one_mem _), mul_mem (matrix_linear_prop_lem_304 ω.injective e) (zero_mem _)]) k v u
      rw [← Matrix.mul_assoc, ← Matrix.smul_mul, matrix_eq_lem_2338, lq.det_sum_exists_lem (V.polynomialRingsDef_692 p) (k.trans (by rw [mul_smul_comm, mul_one])),
        mul_nonsing_inv_cancel_right _ _ d.isUnit]
      exact mul_mem (natCast_mem _ _) (by simpa using this))
    rw [cl _ p.cm.2.1] at this
    exact this.deriv_norm_integral_le_lem_2 lt (by rw [← Matrix.mul_assoc, lq.fix])
  · rw [pow_zero, one_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_mem sum_eq_lem_636 (by simpa using matrix_linear_eq_of_matrix_lem_258 (F := F) (Q := N) (i := 1) (by simpa using polynomial_rings_le_lem_1080) u v)
  · rw [lq.mvpoly_poly_eq_lem_4 V.matrix_linear_eq_lem_2192, smul_mul_assoc, one_mul, trace_smul, matrix_linear_eq_lem_11092 h_le_hyp_2028, ← Rat.cast_le (K := ℝ), Rat.cast_neg, hτ, ← sum_neg_distrib]
    refine (sum_le_card_nsmul _ _ (((X + 2) ^ (K * 2) * (N ^ 2 * C₂ * m₀) : ℕ) : ℝ) fun φ _ => ?_).trans ?_
    · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := not_forall.1 (mt ext_iff_mulVec.2 (polynomial_rings_eq_lem_3488 (τ φ) val_fld_3528))
      have k := c2 (η.map (τ φ) *ᵥ v)
      have l := PosDef.one.dotProduct_mulVec_pos (zero_mulVec v ▸ core_arithmetic_eq_lem_15176)
      rw [star_trivial, one_mulVec] at l
      rw [mulVec_mulVec, h_step_hyp_28084, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, one_mulVec, abs_of_pos l, abs_of_neg (matrix_linear_eq_lem_8260 _)] at k
      have linear_recurrence_eq_lem_486 := artin_galois_le_lem_2234 φ
      rw [h_tendsto_hyp_70, Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_pow, ← pow_mul] at linear_recurrence_eq_lem_486
      have linear_recurrence_eq_lem_500 := pow_le_pow_left₀ (abs_nonneg _) (linear_recurrence_eq_lem_486.trans (Nat.cast_le.2 (tensorPower (show _ ≤ K by omega)))) 2
      have linear_recurrence_eq_lem_320 : (η.rank : ℝ) ≤ m₀ := Nat.cast_le.2 η.rank_le_width
      have := (matrix_linear_eq_lem_8260 (τ φ)).le
      rw [smul_eq_mul, map_mul, map_mul, map_pow, map_mul, map_natCast, map_natCast, mul_pow, ← sq_abs (τ φ s), mul_assoc, mul_assoc, ← mul_neg,
        ← mul_neg, ← neg_mul, pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow N, mul_assoc]
      exact mul_le_mul linear_recurrence_eq_lem_500 (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_mul_le_mul_right k l) linear_recurrence_eq_lem_320 (by positivity) (by positivity)) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
    · rw [nsmul_eq_mul, Rat.cast_natCast, ← Nat.cast_mul, Nat.cast_le, card_univ, AlgHom.card, mul_left_comm]
      refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ fr).trans (MatrixLinearNs2072.matrix_linear_exists_lem_1464 _ X))).trans ((pow_add _ _ _).symm.trans_le (tensorPower ?_))
      rw [← mul_assoc, ← mul_assoc]; omega
  · obtain ⟨t', u, w, l⟩ := hct i D ι X X b
    exact MatrixLinearNs2072.matrix_linear_eq_of_mvpoly_poly_lem_8 b w (ex i).2 (u.trans (ex i).1.symm) ▸ MatrixLinearNs2072.matrix_linear_eq_lem_4126 l (tensorPower (by fin_cases i <;> simp <;> omega))
  · rw [euclid_norm_eq_lem_8, matrix_linear_iff_lem_772 ((submodule_iff_lem_126 h₁).1 h)]
    exact V.matrix_linear_prop_lem_1924 hτ p g he ht f₀ (fun k => by rw [g.polynomial_rings_eq_lem_3212]; exact hq i) h f
  · have := V.mvpoly_poly_eq_lem_1896 hτ p g (b := 1) (B := 1) (matrix_eq_lem_1778 (R := F) ▸ matrix_linear_mem_lem_242) (Commute.one_right _) v
    simp only [sum_eq_lem_954, map_one, mul_one] at this
    rw [this, (g.euclid_norm_eq_lem_8 hτ).2, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ((congrArg _ ?_).trans_le (c1 _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((MatrixLinearNs2072.matrix_linear_exists_lem_1464 _ X).trans (tensorPower (by omega)))) (MatrixLinearNs2072.matrix_linear_le_lem_2120 h₀ _)))
    generalize G.map (τ φ) *ᵥ v = u
    rw [combinatoricsGraphDef_26, pow_two, sum_mul_sum]
    simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, of_apply, mul_sum, smul_eq_mul, mul_assoc, mul_comm (trace _)]
  · obtain rfl : κ x = a' := lq.cont_eq_zero_lem (hκ x) ha' (congrArg _ h)
    exact ⟨matrix_linear_eq_lem_2192, fun Z k => matrix_inj_eq_lem_10 hτ d fun φ => (hz₀ φ).trans (k ▸ (hz Z φ).symm)⟩
  · have := h_step_hyp_21974 1 1 (matrix_eq_lem_1778 (R := F) ▸ matrix_linear_mem_lem_242)
    rw [trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, mul_comm, mul_comm (D.n : ℚ)] at this
    exact_mod_cast this

end PureShimura.MatrixLinearNs1676.MatrixLinearNs150
