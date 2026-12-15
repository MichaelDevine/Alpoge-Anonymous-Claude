import Proofs.LinearRecurrence.BAbsLe1792
import Proofs.CoreArithmetic.MatrixLinearNs1282CoreArithmeticEqPart3
import Proofs.MatrixLinear.MatrixLinearNs2326PolynomialRings2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix Polynomial NumberField
open E (AlgClosureLoc10)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open W (coreArithmeticDef_224)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
theorem artin_galois_mem_lem_460 (hO : PolynomialRingsNs606.IsAbsEventuallyPred4) (hE : IsMatrixExistsPred210) (hA : IsCoprimeNormIffPred) : PureShimuraBounds.PolynomialRingsNs78.IsMatrixLinearIffPred98 := by
  rintro hC D R₀ submoduleAbsDef_18 h_step_hyp_36044 abs_lt_lem_418 _ h_le_hyp_12506 ⟨convexMeasureDef_830, _, hT⟩ ⟨matrixDef_284, _, hR⟩ hf
  have fx : ∀ (F : AlgClosureLoc10) [FiniteDimensional ℚ F] z, (∀ σ : LinearRecurrenceNs94, CoreArithmeticNs3388 F σ (.refl ℂ) → σ z = z) → z ∈ F := fun _ _ _ => ArtinGaloisNs2498.artin_galois_mem_lem_222
  obtain ⟨q₀, _, q0, hC⟩ : ∃ q ≤ PureShimuraBounds.A 4 R₀, PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : PolynomialRingsNs606.IsSubmoduleAbsExistsPred32 => h D.n) q := ⟨_, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, hC D.n⟩
  obtain ⟨⟨cont_deriv_norm_eq_lem_4, _, hD⟩, artinGaloisDef_92, h_le_hyp_10052, hB⟩ := hf ((D.n + q₀ + 1) ^ (D.n + q₀ + 1)) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  replace abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18 := le_trans abs_lt_lem_418 h_le_hyp_12506
  refine ⟨artinGaloisDef_92, h_le_hyp_10052, (((convexMeasureDef_830 + 2) * matrixDef_284 + 2) * cont_deriv_norm_eq_lem_4 + 2) * artinGaloisDef_92 + ((convexMeasureDef_830 + 2) * matrixDef_284 + (((convexMeasureDef_830 + 2) * matrixDef_284 + 2) * cont_deriv_norm_eq_lem_4 + 2) * artinGaloisDef_92) + 1, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun y U B am deriv_norm_integral_le_lem_2 IsMatrixLinearLePred76 => ?_⟩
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
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs2326
open Matrix PureShimura.Z.ConvexMeasureSitesNs PolynomialRingsNs1828
open PureShimura.MatrixLinearNs806 (core_arithmetic_le_lem_6248 matrix_linear_eq_lem_4446)
open PureShimura.CombinatoricsGraphNs1064.P (core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248)
open PureShimura.H (matrix_linear_eq_lem_120)
open W (coreArithmeticDef_224)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
theorem artin_galois_prop_lem_1326 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (ch : ComplexAnalyticNs6.IsDiffExistsPred10) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (al : ArtinGaloisStruct436) (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (re : IsMatrixLinearExistsPred202) (combinatoricsGraphDef_40 : NcardStruct4) (S : WittSubspaceNs1120) :
    PureShimuraBounds.PolynomialRingsNs78.artinGaloisDef_446 S := by
  rintro D n submoduleAbsDef_18 cr abs_lt_lem_418 h_step_hyp_9676 _ ⟨c₁, _, ta⟩ ⟨c₂, _, r, z, mvpolyPolyDef_720⟩
  have sum_eq_lem_636 : W.IsPolynomialRingsNeZeroPred D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.matrix_linear_eq_lem_14106.1
  obtain ⟨w₀, E₀, -⟩ := (mvpolyPolyDef_720 D 1 ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) 3 sum_eq_lem_636 (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (submodule_eq_lem_66 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  have h_det_le_hyp_10 : ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 := by
    have := PureShimuraBounds.ArtinGaloisNs2270.det_le_lem_40 abs_lt_lem_418 h_step_hyp_9676
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  generalize ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀ h_det_le_hyp_10
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.deriv_eq_zero_lem D ^ 2, by
    have := (le_self_add.trans E₀.pos.2.2.2.2).trans h_det_le_hyp_10
    have := h_step_hyp_9676.1
    have := (PureShimuraBounds.PolynomialRingsNs78.B.finrank_submodule_le_lem_8 D).trans this
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun y U B M₀ a d IsMatrixLinearLePred76 m0 abelian_heights_eq_lem_2914 => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, complexAnalyticDef_134, sz, MatrixLinearNs996, ht, hU, ex⟩ := ta y U B a d IsMatrixLinearLePred76
  obtain rfl : U = polynomialRingsDef_2 ι τ := Submodule.ext fun v => (hU v).trans convex_measure_iff_lem_118.symm
  obtain ⟨w, E, -⟩ := (mvpolyPolyDef_720 D₁ ι (X + 3) 3 s₁ (by omega) ⟨complexAnalyticDef_134.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, complexAnalyticDef_134.2.1, complexAnalyticDef_134.2.2.1, complexAnalyticDef_134.2.2.2.1,
    complexAnalyticDef_134.2.2.2.2.1.trans (by push_cast; omega), complexAnalyticDef_134.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, ideal_zmod_eventually_lem, re⟩ := re D D₁ ι X X sum_eq_lem_636 s₁ complexAnalyticDef_134
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have LinearRecurrenceNs110 : 3 ∣ M := hM ▸ abelian_heights_eq_lem_2914.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D M M0 LinearRecurrenceNs110
  obtain ⟨K, G⟩ := polynomial_rings_exists_lem_170 b
  have A := al D M _ θ 𝒯 M0 LinearRecurrenceNs110 b
  have I := fun j => det_card_eq_lem_12 (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3, τ j * submoduleDef_162 γ = submoduleDef_162 β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := val_exists_lem_92 (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (core_arithmetic_mem_lem_1012 g)
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_le_lem_2804 (det_eq_lem_328 (det_eq_lem_328 (I j) (core_arithmetic_mem_lem_410 g)) (det_eq_lem_346 (I j))) s1 s2
    exact ⟨β, mvpoly_poly_eq_lem_1986, by rw [polynomial_rings_eq_lem_4406, nonsing_inv_mul_cancel_right _ _ (det_mem_lem_28 (I j))]⟩
  obtain ⟨T, u, v⟩ := abs_exists_lem_494 I l cn c E LinearRecurrenceNs110
  have im := complexAnalyticDef_134.2.2.2.1
  have up : ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β₁ ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3, (∀ x, coreArithmeticDef_224 ι (arithmeticAction β x) = arithmeticAction β₁ (coreArithmeticDef_224 ι x)) ∧ ∀ j, ∃ ε ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x,
      matrix_linear_eq_lem_120 D₁ (τ j) (arithmeticAction β₁ x) = arithmeticAction ε (matrix_linear_eq_lem_120 D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 LinearRecurrenceNs110 β g
    refine ⟨β₁, core_arithmetic_le_lem_6248 LinearRecurrenceNs110 p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← core_arithmetic_mem_lem_614, ← core_arithmetic_mem_lem_614]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 q).trans (L.matrix_eq_lem_2850 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← core_arithmetic_mem_lem_614, ← core_arithmetic_mem_lem_614, ← submodule_eq_lem_418, t.2, submodule_eq_lem_418]
  have h := matrix_linear_iff_lem_944.1 a.2.2
  have ws := (mvpoly_poly_le_of_submodule_lem complexAnalyticDef_134.2.2.1 I a.1 (im y a.1) h).2
  have matrixMatrixDef_208 : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (coreArithmeticDef_224 ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ coreArithmeticDef_224 ι x ∈ PolynomialRingsNs988 τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (ideal_zmod_eventually_lem x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩
  rw [show abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact polynomial_rings_mem_lem_224 g n.1)
    fun y n => artin_galois_mem_lem_1248 ⟨n, L.matrix_linear_mem_lem_2534⟩] at t1 t2
  replace t2 : MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) D.X = W.deriv_eq_zero_lem D := by rw [t2, PolynomialRingsNs280.finrankDef_12, inf_eq_right.2 fun _ _ => L.matrix_linear_mem_lem_2534]; rfl
  obtain ⟨-, -, -, polynomial_rings_lt_lem_158, wd⟩ := E.pos
  refine fun k => matrix_linear_le_lem_828 (combinatoricsGraphDef_40 _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) _ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) (ex M M0 LinearRecurrenceNs110) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (polynomial_rings_exists_lem_530 (core_arithmetic_le_lem_6248 ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.abelian_heights_eq_lem_404 a)).2,
      ⟨(A _ _ (L.abelian_heights_eq_lem_404 a)).1, ?_⟩, fun W ⟨core_arithmetic_mem_lem_1062, le⟩ ge => ?_⟩, artin_galois_mem_lem_1248 m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.core_arithmetic_eq_zero_lem_48 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, polynomial_rings_exists_lem_530 (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) (E₀.polynomial_rings_iff_lem_218 a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (matrixMatrixDef_208 _).2 ⟨polynomial_rings_mem_lem_224 g n.1, im _ (polynomial_rings_mem_lem_224 g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]⟩
  · haveI : Countable (CoreArithmeticNs1920 D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (matrixLinearDef_768 D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := card_le_of_mvpoly_poly_lem_20 linear_recurrence_eq_lem_320 p2 b.model core_arithmetic_mem_lem_1062 ((Set.to_countable {γ : Fin s → matrixLinearDef_768 D₁.n | (∀ j, γ j ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3) ∧
        ∃ y ∈ D.X, ∀ j, matrix_linear_eq_lem_120 D₁ (submoduleDef_162 (γ j) * τ j) (coreArithmeticDef_224 ι y) = coreArithmeticDef_224 ι y}).image fun γ => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M)
          {y ∈ D.X | ∀ j, matrix_linear_eq_lem_120 D₁ (submoduleDef_162 (γ j) * τ j) (coreArithmeticDef_224 ι y) = coreArithmeticDef_224 ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := mvpoly_poly_le_of_submodule_lem complexAnalyticDef_134.2.2.1 (fun j => det_eq_lem_328 (core_arithmetic_mem_lem_410 (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.abelian_heights_eq_lem_404 p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (matrixMatrixDef_208 y).1 (le n)
      choose γ g e using q
      have : ∀ j, matrix_linear_eq_lem_120 D₁ (submoduleDef_162 (γ j)⁻¹ * τ j) (coreArithmeticDef_224 ι y) = coreArithmeticDef_224 ι y := fun j => by rw [submodule_eq_lem_418, e, core_arithmetic_mem_lem_614, matrix_linear_eq_lem_4446]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, artin_galois_mem_lem_1248 ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (artin_galois_mem_lem_1248 (polynomial_rings_eq_zero_lem_156 a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨polynomial_rings_mem_lem_224 u n'.1, fun j => ?_⟩, by rw [core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, matrix_linear_eq_lem_120 D₁ (submoduleDef_162 (γ j) * τ j) y = y → arithmeticAction (β₁ * γ j) (matrix_linear_eq_lem_120 D₁ (τ j) y) = arithmeticAction β₁ y := fun y a => by
      rw [core_arithmetic_eq_lem_24950, ← core_arithmetic_mem_lem_614 (γ j), ← submodule_eq_lem_418, a]
    rw [q, t2, polynomial_rings_exists_lem_340 t1 (mul_mem p (g j)) (core_arithmetic_mem_lem_602 (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have h_val_hyp_172 : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]
end PureShimura.PolynomialRingsNs606.MatrixLinearNs2326
