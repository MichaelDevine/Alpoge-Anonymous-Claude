import Proofs.MatrixLinear.MatrixLinearNs1282MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs1282MatrixLinearEq
import Proofs.MatrixLinear.PolynomialRingsNs606CombinatoricsGraphNs978
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix Polynomial NumberField
open E (AlgClosureLoc10)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open W (coreArithmeticDef_224)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

section
variable {a b c : Type} {p q n m k : ℕ}
theorem matrix_eq_lem_2654 [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (x : PolynomialRingsNs1866 p A) (y : PolynomialRingsNs1866 q B) : PolynomialRingsNs1866 (p * q) (A * B) := fun i j => by
  rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact IsIntegral.sum _ fun k _ => (x i k).mul (y k j)
theorem matrix_prime_exists_of_zmod_lem {A : Matrix a b ℂ} (x : PolynomialRingsNs1866 q A) (σ : LinearRecurrenceNs94) : PolynomialRingsNs1866 q (A.map σ) := fun i j => by
  simpa using (x i j).map (σ : ℂ →+* ℂ).toIntAlgHom
theorem matrix_sum_exists_lem_6 {ι : Type} {s : Finset ι} {A : ι → Matrix a b ℂ} (x : ∀ i ∈ s, PolynomialRingsNs1866 q (A i)) : PolynomialRingsNs1866 q (∑ i ∈ s, A i) := fun i j => by
  rw [Finset.smul_sum, Matrix.sum_apply]; exact IsIntegral.sum _ fun k m => x k m i j
theorem artin_galois_exists_lem_972 {A : CoreArithmeticNs1920 n ℚ} (x : PolynomialRingsNs1866 q (polynomial_rings_eq_of_matrix_lem_166 A)) : ∃ B, PolynomialRingsNs1684.matrixMatrixDef_106 B = (q : ℚ) • A := by
  choose B h using fun i j => matrix_linear_eq_lem_3486 (r := q * A i j) (by simpa [polynomial_rings_eq_of_matrix_lem_166] using x i j)
  exact ⟨of B, Matrix.ext h⟩
theorem matrix_linear_eq_of_matrix_lem_776 (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin k) ℚ) (y : IsPolynomialRingsEqPred490 k ℝ) : coreArithmeticDef_224 A (coreArithmeticDef_224 B y) = coreArithmeticDef_224 (A * B) y :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (complexAnalyticDef_6 (Rat.castHom ℝ) A B).symm)
theorem submodule_iff_lem_192 {U : MatrixLinearNs1520 n} {x : IsPolynomialRingsEqPred490 n ℚ} : Rat.castHom ℂ ∘ x ∈ core_arithmetic_le_lem U ↔ x ∈ U :=
  ⟨fun h => PureShimura.L.matrix_linear_iff_lem_854.1 (PureShimura.L.matrix_linear_iff_lem_1258.2 fun φ => by
    simpa [Function.comp_def, matrix_linear_prop_of_prime_lem_26] using PureShimura.L.convex_measure_iff_lem_52.1 h (φ ∘ₗ Complex.reLm.restrictScalars ℚ)),
  fun h => Submodule.subset_span ⟨x, h, funext fun i => Complex.ofReal_ratCast _⟩⟩
theorem submodule_le_lem_38 {U : MatrixLinearNs1520 n} {V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (h : ∀ x ∈ U, Rat.castHom ℂ ∘ x ∈ V) : core_arithmetic_le_lem U ≤ V := Submodule.span_le.2 <| by
  rintro _ ⟨x, m, rfl⟩
  exact (congrArg (· ∈ V) (funext fun i => Complex.ofReal_ratCast (x i))).mpr (h x m)
theorem artin_galois_eq_lem_6658 {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} (h : D.Sub U) : Lie.Sub D.L (core_arithmetic_le_lem U) := fun x p y r => by
  rw [Lie.matrix_linear_le_of_matrix_lem_2, PureShimura.L.matrix_eq_lem_1910]
  refine neg_mem (submodule_le_lem_38 (V := (core_arithmetic_le_lem U).comap (ad D.L ℂ y).mulVecLin) (fun x p => show ad D.L ℂ y *ᵥ _ ∈ core_arithmetic_le_lem U from ?_) p)
  rw [PureShimura.L.matrix_eq_lem_1910]
  refine neg_mem (submodule_le_lem_38 (V := (core_arithmetic_le_lem U).comap (ad D.L ℂ _).mulVecLin) (fun y r => show ad D.L ℂ _ *ᵥ _ ∈ core_arithmetic_le_lem U from ?_) r)
  rw [← val_eq_lem_8, ← matrix_linear_eq_lem_120]; exact submodule_iff_lem_192.2 (h x p y r)
end

variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)
theorem matrix_eq_lem_2552 (σ : LinearRecurrenceNs94) : b.J'.map σ * polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_208 ℚ b.ι) = ε.map σ := by
  rw [← matrix_eq_lem_348 σ, ← complexAnalyticDef_6, show polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_208 ℚ b.ι) = matrixMatrixDef_208 ℂ b.ι from Matrix.ext fun _ _ => Rat.cast_intCast _]
  have := congrArg (b.J' * ·) b.combinatoricsGraphDef_306.2.2.2.1
  simp only [← Matrix.mul_assoc, b.combinatoricsGraphDef_306.1, b.combinatoricsGraphDef_306.2.2.1] at this
  rw [this]
theorem matrix_inj_eq_lem_46 {A : MatrixLinearNs1452 D₁.n} {t : GL (Fin D.n) ℂ} (u : b.CoreArithmeticNs3786 A t.1) {p : ℕ} (p0 : 0 < p) (x : PolynomialRingsNs1866 p t.1) (y : PolynomialRingsNs1866 p t⁻¹.1) :
    CoreArithmeticNs3878 (q * (p * q)) A.1 := by
  have H {B : CoreArithmeticNs1920 D₁.n ℚ} {s} (e : b.J' * polynomial_rings_eq_of_matrix_lem_166 B = s * b.J') (x : PolynomialRingsNs1866 p s) := artin_galois_exists_lem_972 (A := B) (q := q * (p * q)) (by
    rw [matrix_sum_mem_lem_16 b (polynomial_rings_eq_of_matrix_lem_166 B)]
    exact matrix_sum_exists_lem_6 fun σ _ => matrix_eq_lem_2654 (matrix_prime_exists_of_zmod_lem b.rat.2.2.1 σ) (by rw [← matrix_eq_lem_348 σ, ← complexAnalyticDef_6, e]; exact matrix_prime_exists_of_zmod_lem (matrix_eq_lem_2654 x b.rat.2.2.2.1) σ))
  obtain ⟨B, hB⟩ := H u.2 x
  obtain ⟨B', hB'⟩ := H (B := A⁻¹.1) (by
    rw [← Matrix.one_mul (b.J' * _), ← t.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc t.1, ← u.2, Matrix.mul_assoc,
      show polynomial_rings_eq_of_matrix_lem_166 A.1 * polynomial_rings_eq_of_matrix_lem_166 A⁻¹.1 = 1 from (GeneralLinearGroup.map (Rat.castHom ℂ) A).mul_inv, Matrix.mul_one]; rfl) y
  have := b.complexAnalyticDef_134.2.1
  exact ⟨by positivity, ((isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero, B, B', hB, Matrix.coe_units_inv A ▸ hB'⟩
theorem schemes_curves_eq_lem_18 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (A : CoreArithmeticNs1920 D.n K) : (b.ext K A).map f = b.ext K' (A.map f) := by
  rw [MatrixLinearNs2072.ext, ← RingHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, complexAnalyticDef_6, complexAnalyticDef_6]
  congr 1
  · exact congrArg (· * A.map f) (Matrix.ext fun _ _ => map_intCast f _)
  · exact Matrix.ext fun _ _ => map_intCast f _
theorem core_arithmetic_exists_lem_1084 (hE : IsMatrixExistsPred210) (hA : IsCoprimeNormIffPred) (hε : ε ∈ cen D.L ℂ) (M : ℕ) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) :
    ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_208 ℚ b.ι * PolynomialRingsNs1684.matrixMatrixDef_106 γ.1 = PolynomialRingsNs1684.matrixMatrixDef_106 β.1 * matrixMatrixDef_208 ℚ b.ι := fun γ m => by
  obtain ⟨a, c⟩ := (((hA D).2.1 M _ M0).2 LinearRecurrenceNs110).1 ⟨γ, m, rfl⟩
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ b hε).1 ℚ (Rat.castHom ℂ)
  have e := (hΦ ⟨_, a.1⟩).2.1
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨β, p, r⟩ := (((hA D₁).2.1 M (Φ ⟨_, a.1⟩).1 M0).2 LinearRecurrenceNs110).2 ⟨((hA D₁).1 _ (Φ _).2).2.2 ⟨_, b.complexAnalyticDef_134.2.2.1.2.2.2.1 _ sumDef_200, by
    rw [matrix_linear_eq_of_matrix_lem_776, e, ← matrix_linear_eq_of_matrix_lem_776]; exact b.complexAnalyticDef_134.2.2.1.2.2.2.1 _ ((((hA D).1 _ a.1).2.1.1 a).2.2.2 _ sumDef_200)⟩, fun l => by
      have H (k : G D.L ℚ) (h : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (convexMeasureDef_662 l k.1).1 ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(M : ℚ_[l])‖| ((convexMeasureDef_662 l k.1).1 - 1)) :
          MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (convexMeasureDef_662 l (Φ k).1).1 ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) |‖(M : ℚ_[l])‖| ((convexMeasureDef_662 l (Φ k).1).1 - 1) := by
        rw [show (convexMeasureDef_662 l (Φ k).1).1 = b.ext _ (convexMeasureDef_662 l k.1).1 from (congrArg (Matrix.map · _) (hΦ k).1).trans (schemes_curves_eq_lem_18 b _ _), core_arithmetic_eq_lem_4766]
        exact ⟨matrix_le_lem_146 b one_pos.le h.1, matrix_le_lem_146 b (abs_nonneg _) h.2⟩
      refine abs_iff_lem_78.2 ⟨matrix_linear_mem_lem_1398 _ (Φ _).2, H _ (abs_iff_lem_78.1 (c l)).2.1, ?_⟩
      simpa only [map_inv, Subgroup.coe_inv] using H ⟨_, a.1⟩⁻¹ (abs_iff_lem_78.1 (c l)).2.2⟩
  rw [← r] at e
  exact ⟨β, p, e.symm⟩

theorem artin_galois_eq_lem_5348 (fx : ∀ (F : AlgClosureLoc10) [FiniteDimensional ℚ F] z, (∀ σ : LinearRecurrenceNs94, CoreArithmeticNs3388 F σ (.refl ℂ) → σ z = z) → z ∈ F) : PolynomialRingsNs606.IsMatrixLinearEqPred1076 := by
  intro hC hO hT hR hD hB hE hA D h_step_hyp_36044
  obtain ⟨convexMeasureDef_830, hT⟩ := hT D
  obtain ⟨matrixDef_284, hR⟩ := hR D h_step_hyp_36044
  obtain ⟨q₀, q0, hC⟩ := hC D.n
  obtain ⟨cont_deriv_norm_eq_lem_4, hD⟩ := hD ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  obtain ⟨artinGaloisDef_92, hB⟩ := hB D h_step_hyp_36044 ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  refine ⟨artinGaloisDef_92, (((convexMeasureDef_830 + 2) * matrixDef_284 + 2) * cont_deriv_norm_eq_lem_4 + 2) * artinGaloisDef_92 + ((convexMeasureDef_830 + 2) * matrixDef_284 + (((convexMeasureDef_830 + 2) * matrixDef_284 + 2) * cont_deriv_norm_eq_lem_4 + 2) * artinGaloisDef_92) + 1, fun y U B am deriv_norm_integral_le_lem_2 IsMatrixLinearLePred76 => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am deriv_norm_integral_le_lem_2 IsMatrixLinearLePred76
  obtain ⟨R, q, hq, IsMvpolyPolyCoeffNeZeroPred, dg, matrixLinearDef_666⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := norm_iff_lem_50 (minpoly.ne_zero_of_finite ℚ δ) q0 matrixLinearDef_666
  obtain ⟨M, core_arithmetic_le_lem_5014⟩ : ∃ M : AlgClosureLoc10, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, coreArithmeticDef_1410, hS⟩, fd, rk, cm⟩ := polynomialRingsDef_528 (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) IsMvpolyPolyCoeffNeZeroPred.pt.2.1 r2 core_arithmetic_le_lem_5014
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have h_mem_hyp_3510 : ζ ∈ M := core_arithmetic_le_lem_5014 ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have h_eq_hyp_7908 (j) : IsMatrixMemPred6 M (R.π j) := fun a c => core_arithmetic_le_lem_5014 ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((IsMvpolyPolyCoeffNeZeroPred.pr j).2.2.1 a c)
  have h_step_hyp_4124 := hζ.ne_zero q0.ne'
  have h_eq_hyp_8240 (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, h_eq_hyp_9372, mF⟩ : ∃ F : AlgClosureLoc10, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ PolynomialRingsNs1974, inf_le_left, fun _ => Iff.rfl⟩
  have polynomial_rings_eq_lem_2938 {A : CoreArithmeticNs1920 D.n ℂ} (p : IsMatrixMemPred6 M A) (r : A.map (starRingAut : LinearRecurrenceNs94) = A) : IsMatrixMemPred6 F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion h_eq_hyp_9372).toLinearMap (IntermediateField.inclusion h_eq_hyp_9372).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : LinearRecurrenceNs94) = R.π (R.matrix_linear_eq_lem_8260 j) := (IsMvpolyPolyCoeffNeZeroPred.pr j).2.2.2.2.1
  have IsPolynomialRingsEqPred1002 : core_arithmetic_le_lem 𝔱 ≤ core_arithmetic_le_lem U := Submodule.span_mono (Set.image_mono le)
  have artin_galois_le_lem_2234 {a} (m : a ∈ core_arithmetic_le_lem U) := matrix_linear_eq_zero_of_submodule_lem_14 R (fun s p => artin_galois_eq_lem_6658 am.2.1 s (IsPolynomialRingsEqPred1002 p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => h_step_hyp_36044.1 (artin_galois_mem_lem_416 Complex.ofRealHom (((PureShimura.L.matrix_linear_eq_zero_lem_210 D.mem
    (matrix_eq_lem_776 fun a => ((R.norm_le_of_matrix_abs_lem_2 _ (convex_measure_le_lem_1734 R le_rfl e.elim)).1 _ (convex_measure_le_lem_1734 R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (artin_galois_eq_zero_lem _).symm))
  obtain ⟨ε, hε, e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_eq_lem_4842 R D.mem i
  have h_step_hyp_3768 {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := matrix_eq_lem_776 fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have matrix_linear_eq_lem_662 (σ : LinearRecurrenceNs94) (g : CoreArithmeticNs3388 F σ (.refl ℂ)) : ε * ε.map σ = ε := (matrix_linear_eq_lem_9940 _ (polynomial_rings_eq_of_mvpoly_poly_lem_762 σ hε) 1 (by
    have p : (R.π i + R.π (R.matrix_linear_eq_lem_8260 i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.matrix_linear_iff_of_submodule_lem_24 i).2.1, (R.matrix_linear_iff_of_submodule_lem_24 i).2.2.1 _ fun e => by have := abs_exists_lem_76 R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.matrix_linear_eq_lem_8260 i)).map σ = R.π i + R.π (R.matrix_linear_eq_lem_8260 i) := matrix_eq_lem_1710 (polynomial_rings_eq_lem_2938 (A := R.π i + R.π (R.matrix_linear_eq_lem_8260 i)) (fun a c => add_mem (h_eq_hyp_7908 _ a c) (h_eq_hyp_7908 _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, sum_mem_lem_1670 R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← complexAnalyticDef_6, mul_add, h_step_hyp_3768 e1, h_step_hyp_3768 e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (h_eq_hyp_9372 m) σ).1, by
      rw [← (cm z (h_eq_hyp_9372 m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion h_eq_hyp_9372).toLinearMap) (IntermediateField.inclusion h_eq_hyp_9372).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← matrix_linear_eq_lem_662 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, complexAnalyticDef_6, submodule_le_lem_138, matrix_eq_lem_2616 D (polynomial_rings_eq_of_mvpoly_poly_lem_762 σ hε) hε, matrix_linear_eq_lem_662 σ g,
        matrix_linear_eq_lem_662 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (matrix_linear_eq_lem_662 _ matrix_linear_eq_lem_5766)
    (fun z => (R.matrix_linear_iff_of_submodule_lem_24 i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (matrix_linear_eq_lem_14064 R (fun s _ => c s) i).2.imp (matrix_linear_eq_lem_9940 ω c)
  have schemesCurvesDef_654 {A : CoreArithmeticNs1920 D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ core_arithmetic_le_lem 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : PolynomialRingsNs1866 q A := fun a c => by
    rw [sum_eq_lem_708 R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (matrix_sum_exists_lem_6 (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((h_eq_hyp_8240 _).sub isIntegral_one).mul ((IsMvpolyPolyCoeffNeZeroPred.pr j).2.1 a c)
  have : ∀ j, ∃ A : MatrixLinearNs1452 D₁.n, (D₁.Hom D₁ A.1 ∧ CoreArithmeticNs3878 (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ matrixMatrixDef_208 ℚ b.ι *ᵥ a = matrixMatrixDef_208 ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ matrixMatrixDef_208 ℚ b.ι *ᵥ a = matrixMatrixDef_208 ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ core_arithmetic_le_lem U) := fun j => by
    obtain ⟨ν, n1, polynomial_rings_not_lem_24⟩ : ∃ ν, (R.z j ∉ core_arithmetic_le_lem U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ core_arithmetic_le_lem U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ core_arithmetic_le_lem U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (matrix_linear_le_lem_814 R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (artin_galois_eq_lem_6658 am.2.1)
          (fun k m => (artin_galois_le_lem_2234 (artin_galois_iff_lem_156 starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← matrix_linear_eq_lem_120, (R.matrix_linear_iff_of_submodule_lem_24 k).2.1, ← artin_galois_eq_zero_lem (starRingAut : LinearRecurrenceNs94)]; exact mt (artin_galois_mem_lem_416 _) (R.matrix_linear_iff_of_submodule_lem_24 k).1
    obtain ⟨t, g, t1, t2⟩ := matrix_linear_exists_lem_1166 R ν h_step_hyp_4124
    have h_mem_hyp_1832 : ∀ s ∈ core_arithmetic_le_lem U, t.1 *ᵥ s = s := fun s m => convex_measure_le_lem_1734 R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (artin_galois_le_lem_2234 m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (polynomial_rings_not_lem_24 k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [sum_eq_lem_708 R t1 t2]
      refine polynomial_rings_eq_lem_2938 (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem h_mem_hyp_3510 _) (one_mem _)) (h_eq_hyp_7908 k a c)
      · rw [Matrix.map_add _ (map_add _), prod_eq_lem_6]
        refine congrArg _ ((map_sum (starRingAut : LinearRecurrenceNs94).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (sum_mem_lem_1670 R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, abs_exists_lem_76, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ core_arithmetic_le_lem U, polynomial_rings_eq_of_matrix_lem_166 A.1 *ᵥ polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_208 ℚ b.ι) *ᵥ s = polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_208 ℚ b.ι) *ᵥ s := fun s m => matrix_linear_eq_lem_5444 b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, matrix_eq_lem_2552, ← complexAnalyticDef_6, ← (submodule_iff_lem_66.1 g).2 _ hε, ← matrix_eq_lem_1418 σ s, ← matrix_linear_eq_lem_120, ← matrix_linear_eq_lem_120,
        ← mulVec_mulVec, h_mem_hyp_1832 _ (artin_galois_iff_lem_156 σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ coreArithmeticDef_224 C w = polynomial_rings_eq_of_matrix_lem_166 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (matrix_linear_eq_lem_120 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have artinGaloisDef_632 := b.complexAnalyticDef_134.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, artinGaloisDef_632, ?_⟩)).2.2, matrix_inj_eq_lem_46 b u IsMvpolyPolyCoeffNeZeroPred.pt.2.1 (schemesCurvesDef_654 t1 t2)
      (schemesCurvesDef_654 (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => artin_galois_iff_lem_228.1 (inv_mem (artin_galois_iff_lem_228.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => artin_galois_mem_lem_416 (Rat.castHom ℂ) (by rw [matrix_linear_eq_lem_120, matrix_linear_eq_lem_120]; exact fU _ (submodule_iff_lem_192.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [artin_galois_mem_lem_416 Complex.ofRealHom (x := coreArithmeticDef_224 A.1 (coreArithmeticDef_224 _ y)) (y := coreArithmeticDef_224 _ y) (by
        rw [rc, rc]
        exact fU _ (PureShimura.L.convex_measure_iff_lem_52.2 fun φ => PureShimura.L.matrix_linear_iff_lem_1258.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ h_step_hyp_4124), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_208 ℚ b.ι) = ε := matrix_eq_lem_2552 b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [matrix_linear_eq_lem_120] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (matrix_linear_eq_lem_14064 R (fun s m => by rw [(submodule_iff_lem_66.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have complexAnalyticDef_134 := b.complexAnalyticDef_134.2.2.1
  have h1 := tensorPower le_rfl hq
  have IsPolynomialRingsExistsPred146 := b.complexAnalyticDef_134.2.1
  refine ⟨D₁, matrixMatrixDef_208 ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.complexAnalyticDef_134.1, n1, ⟨complexAnalyticDef_134.1.imp fun _ p => ⟨p.1, p.2.1.trans IsPolynomialRingsExistsPred146, p.2.2⟩, complexAnalyticDef_134.2⟩,
    matrixLinearDef_270 h1 (tensorPower (tensorPower h1 (hD M F S q rk coreArithmeticDef_1410 h_eq_hyp_9372 hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => submodule_iff_lem_192.1 ?_⟩,
    core_arithmetic_exists_lem_1084 b hE hA hε⟩
  have m := convex_measure_le_lem_1734 R IsPolynomialRingsEqPred1002 fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := artin_galois_le_lem_3720 complexAnalyticDef_134.2.1
  refine convex_measure_le_lem_1734 R IsPolynomialRingsEqPred1002 fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← prod_eq_lem_6 (Rat.castHom ℂ), ← hI, complexAnalyticDef_6, ← mulVec_mulVec]
  refine (congrArg _ (matrix_linear_eq_lem_5444 b fun σ => ?_)).trans (mulVec_zero _)
  have := (artin_galois_le_lem_2234 (artin_galois_iff_lem_156 σ m) j).resolve_right n
  rw [matrix_linear_eq_lem_120, mulVec_mulVec, ← (matrix_linear_eq_lem_14064 R (fun s _ => polynomial_rings_eq_of_mvpoly_poly_lem_762 σ hε s) j).1, ← matrix_eq_lem_2552 b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
