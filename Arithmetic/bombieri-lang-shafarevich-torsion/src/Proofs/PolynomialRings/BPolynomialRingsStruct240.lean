import Proofs.AbelianHeights.BDefsSumStruct
import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
import Proofs.ArtinGalois.GeneralPositionCutOutIn

noncomputable section

open MvPolynomial NumberField IsDedekindDomain SmoothHypersurfaces IntermediateField

namespace ProjectiveVarieties.B

def PolynomialRingsStruct240 : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)), ArtinGaloisNs30 K → T.Finite →
  Finite (R ≃ₐ[Ω] R) → (∀ W ∈ 𝓕, UniformBounds.ArtinGaloisNs K W ∧ UniformBounds.CoreArithmeticNs184 K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    IsCoreArithmeticLePred428 O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.Finite

def ArtinGaloisNs1820 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (π : O) (J : Ideal (CombinatoricsGraphNs8 N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := IsDiscreteValuationRing V ∧ UniformBounds.MatrixLinearNs1134 V (algebraMap K R π) ∧
  (∀ (f : CombinatoricsGraphNs8 N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ IsAbsExistsPred10 (J ⊔ Ideal.span {C π}))) ∧
  ∀ w ∈ V, ∃ (f g : CombinatoricsGraphNs8 N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ IsAbsExistsPred10 (J ⊔ Ideal.span {C π}) ∧
    w = aeval x (map O.subtype f) / aeval x (map O.subtype g)

def IsIdealPropPred6 (Q : ∀ (N _n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (_ : O)
    (_ : Ideal (CombinatoricsGraphNs8 N O)) (_ : Fin N → R), Prop) : Prop := ∀ (N n d : ℕ) (K R : Type) [Field K] [CharZero K] [Field R]
  [Algebra K R] (O : ValuationSubring K) (π : O) (I : Ideal (CombinatoricsGraphNs8 N K)) (x : Fin N → R), IsDiscreteValuationRing O →
    Irreducible π → IsModel n d 0 0 I → SmoothCase.IsSmooth n (I.comap (map O.subtype)) → BirationalCase.IsFunctionField I x →
      Q N n K R O π (I.comap (map O.subtype)) x

def ArtinGaloisNs2006 : Prop := IsIdealPropPred6 fun _ _ _ _ _ _ _ _ π J x => ∃ V, ArtinGaloisNs1820 π J x V

def IsPolynomialRingsPropPred54 {n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (V : ValuationSubring R)
    (D : Fin n → Derivation K R R) : Prop := ∃ ρ : R, ρ ≠ 0 ∧
  (∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (MatrixLinearNs2160.MatrixLinearNs718.J.IsDerivExistsPred14 D u) ≤ V.valuation ρ) ∧ ∀ m g, UniformBounds.ArtinGaloisNs636 D m (fun _ => 1) g →
    V.valuation g ≤ V.valuation ρ ^ m → ∀ V' : ValuationSubring R, (∀ c ∈ O, algebraMap K R c ∈ V') → UniformBounds.ArtinGaloisNs1958 D V' m g 1

def IsPolynomialRingsEqPred454 : Prop := IsIdealPropPred6 fun _ n K R _ _ _ O π J x => ∀ V (y : Fin n → R) (D : Fin n → Derivation K R R),
  ArtinGaloisNs1820 π J x V → UniformBounds.ArtinGaloisNs1316 y D → IsPolynomialRingsPropPred54 O V D

def IsIdealEqPred18 : Prop := IsIdealPropPred6 fun N n K R _ _ _ O π J x => ∀ (d' : ℕ) (I' : Ideal (CombinatoricsGraphNs8 N K)) (x' : Fin N → R) V V',
  IsModel n d' 0 0 I' → SmoothCase.IsSmooth n (I'.comap (map O.subtype)) → BirationalCase.IsFunctionField I' x' →
  Algebra.trdeg K R = n → GT.GeneralType K R → ArtinGaloisNs1820 π J x V → ArtinGaloisNs1820 π (I'.comap (map O.subtype)) x' V' → V = V'

def ValStruct74 : Prop := ∀ (R : Type) [Field R] (V : ValuationSubring R) (π : R) (γ : R ≃+* R) (e : ℕ),
  IsDiscreteValuationRing V → UniformBounds.MatrixLinearNs1134 V π → γ π = π → IsCoreArithmeticLePred428 V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def IsPrimeSpectrumIdealCardMemPred : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (S : Finset (HeightOneSpectrum (𝓞 K))) (I I' : Ideal (CombinatoricsGraphNs8 N K))
  (x x' : Fin N → R) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), BirationalCase.ArtinGaloisNs20 n d S I →
  BirationalCase.ArtinGaloisNs20 n d S I' → BirationalCase.IsFunctionField (I.map (map (algebraMap K Ω))) x →
  BirationalCase.IsFunctionField (I'.map (map (algebraMap K Ω))) x' →
  O.valuation ((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : Ω) = 1 → IsCoreArithmeticLePred428 O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

structure PolynomialRingsStruct298 : Prop extends CoreArithmeticNs14, CoreArithmeticStruct16 where
  artin_galois_prop_lem_1672 : ComplexAnalyticNs154
  rings : SchemesCurvesNs112
  product : WittSubspaceNs80
  root : ComplexAnalyticNs2
  val_fld_5812 : PolynomialRingsStruct264
  val_fld_5772 : IsPolynomialRingsExistsPred162
  val_fld_5140 : IsPolynomialRingsIffPred42
  resolve : IsPolynomialRingsExistsPred216
  polynomial_rings_le_lem_78 : WittSubspaceVanishingNs2
  val_fld_404 : CombinatoricsGraphNs1060
  val_fld_6412 : IsAbsExistsPred228
  val_fld_2658 : IsMvpolyPolyDerivNeZeroPred
  core_arithmetic_eq_lem_1296 : IsMonoNeZeroPred
  bounded : Bounded2
  val_fld_5226 : PolynomialRingsNs858
  val_fld_4512 : IsMatrixSumExistsPred20
  val_fld_5634 : IsMatrixNormSumLePred
  val_fld_3276 : IsMatrixLinearEqPred1236
  core_arithmetic_eq_lem_8462 : PolynomialRingsNs2126
  matrix_linear_mem_of_val_lem : ValStruct42
  val_fld_3980 : IsArtinGaloisEqPred2126
  val_fld_6650 : IsArtinGaloisMemPred12
  val_fld_4608 : MatrixLinearStruct172
  val_fld_1066 : IsPolynomialRingsNeZeroPred34
  val_fld_6188 : IsMatrixLinearEqPred1886
  glue : SmoothHypersurfaces.ArtinGaloisNs760
  val_fld_1660 : SmoothHypersurfaces.ArtinGaloisStruct560
  witt_subspace_eq_of_mvpoly_poly_lem_350 : W.CoreArithmeticNs134
  cut : W.CutOutInWeight
  val_fld_4270 : W.IsSubmoduleIffPred44
  order : W.Order
  val_fld_4660 : W.IsIdealLePred
  eta : UniformBounds.IsPolyEqPred8
  polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2
  deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred
  core_arithmetic_eq_lem_10920 : UniformBounds.IsMatrixLinearExistsPred566
  sub : UniformBounds.IsMatrixLinearEqPred912
  down : UniformBounds.MatrixLinearNs2428
  core_arithmetic_eq_lem_25274 : UniformBounds.GeneralPosition.SchemesCurvesNs14
  val_fld_1060 : ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], GT.GeneralType k K →
    Finite (K ≃ₐ[k] K)

structure CoreArithmeticStruct358 : Prop where
  val_fld_6150 : PolynomialRingsStruct298 → IsPolynomialRingsMemPred24
  val_fld_4226 : PolynomialRingsStruct298 → IsPolynomialRingsMemPred24 → IsCoeffExistsPred4
  val_fld_6424 : PolynomialRingsStruct298 → IsPolynomialRingsExistsPred470
  val_fld_1328 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred1230
  val_fld_1772 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred1232
  val_fld_372 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred1292
  dom : PolynomialRingsStruct298 → CombinatoricsGraphNs12
  val_fld_168 : PolynomialRingsStruct298 → CombinatoricsGraphNs12 → IsPolynomialRingsEqPred274
  val_fld_3558 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734
  val_fld_6140 : PolynomialRingsStruct298 → IsPolynomialRingsExistsPred272
  val_fld_6528 : PolynomialRingsStruct298 → IsPolynomialRingsExistsPred272 → IsMatrixCoeffSumExistsPred4
  val_fld_5938 : PolynomialRingsStruct298 → IsPolynomialRingsExistsPred182 → IsCoeffExistsPred4 → IsPolynomialRingsExistsPred470 → IsPolynomialRingsEqPred1230 → IsPolynomialRingsEqPred1232 → IsPolynomialRingsEqPred1292 → IsPolynomialRingsEqPred274 → IsPolynomialRingsEqPred734 → IsPolynomialRingsExistsPred272 → IsPolynomialRingsExistsPred458
  val_fld_1202 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734 → IsMatrixCoeffSumExistsPred4 → IsPolynomialRingsExistsPred458 → IsMatrixCoeffExistsPred
  spec : PolynomialRingsStruct298 → Spec
  drop : PolynomialRingsStruct298 → Spec → CoreArithmeticNs162
  descend : PolynomialRingsStruct298 → PolynomialRingsNs920
  absDef_170 : PolynomialRingsStruct298 → CoreArithmeticNs162 → PolynomialRingsNs920 → IsMvpolyPolyExistsPred170
  val_fld_2494 : PolynomialRingsStruct298 → CoreArithmeticNs162 → IsPolynomialRingsEqPred414
  val_fld_5064 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734 → IsMatrixCoeffExistsPred → IsPolynomialRingsEqPred414 → IsMatrixExistsPred236
  adapt : PolynomialRingsStruct298 → IsMvpolyPolyCoeffIffPred
  SchemesCurvesStruct118 : PolynomialRingsStruct298 → IsMvpolyPolyCoeffIffPred → MatrixLinearNs24
  artin_galois_mem_of_ideal_separable_lem : PolynomialRingsStruct298 → MatrixLinearNs24 → ConvexMeasureNs56
  artin_galois_eq_lem_6802 : PolynomialRingsStruct298 → PolynomialRingsStruct400
  val_fld_5454 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734 → Spec → CoreArithmeticNs162 → PolynomialRingsNs920 → IsMvpolyPolyExistsPred170 → IsMatrixExistsPred236 → ConvexMeasureNs56 → PolynomialRingsStruct306 → PolynomialRingsStruct400 → IsPolynomialRingsExistsPred294
  wittSubspaceDef_840 : PolynomialRingsStruct298 → ValSumStruct → ValAbsSumStruct2
  val_fld_4792 : PolynomialRingsStruct298 → MvpolyPolyFinPlaceStruct6
  val_fld_4734 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240
  val_fld_1260 : PolynomialRingsStruct298 → IsPrimeExistsPred184
  val_fld_6184 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → IsPrimeExistsPred184 → IsAbelianHeightsExistsPred20
  val_fld_4018 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → IsAbelianHeightsExistsPred20 → IsMvpolyPolyExistsPred118
  ideal_det_eq_lem_2 : PolynomialRingsStruct298 → ArtinGaloisNs490
  val_fld_30 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred70
  val_fld_6472 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → ArtinGaloisNs490 → IsAbelianHeightsExistsPred70 → IsMvpolyPolyExistsPred310
  val_fld_3036 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred734 → IsPolynomialRingsExistsPred294 → IsMvpolyPolyFinrankExistsPred22 → IsAbelianHeightsExistsPred240 → IsMvpolyPolyExistsPred118 → IsMvpolyPolyExistsPred310 → IsDiscrFinrankAbsExistsPred26
  val_fld_1516 : PolynomialRingsStruct298 → IsIdealDiscrFinrankIffPred
  val_fld_4606 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → IsPrimeExistsPred184 → IsIdealDiscrFinrankIffPred → IsPrimeSpectrumIdealNormIdealExistsPred54
  core_arithmetic_eq_lem_10868 : PolynomialRingsStruct298 → IsDiscrFinrankAbsExistsPred26 → IsPrimeSpectrumIdealNormIdealExistsPred54 → BirationalCase.Szpiro
  schemes_curves_eq_lem_1644 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → IsPrimeExistsPred184 → BirationalCase.Szpiro → BirationalCase.CoreArithmeticNs184
  val_fld_1512 : PolynomialRingsStruct298 → PolynomialRingsStruct240
  core_arithmetic_eq_lem_17382 : PolynomialRingsStruct298 → ArtinGaloisNs2006
  val_fld_5776 : PolynomialRingsStruct298 → IsPolynomialRingsMemPred24 → IsPolynomialRingsEqPred454
  val_fld_1650 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred454 → IsIdealEqPred18
  val_fld_4222 : PolynomialRingsStruct298 → ValStruct74
  val_fld_596 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → IsPrimeExistsPred184 → ArtinGaloisNs2006 → IsIdealEqPred18 → ValStruct74 → IsPrimeSpectrumIdealCardMemPred
  core_arithmetic_eq_lem_12806 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → IsPrimeExistsPred184 → PolynomialRingsStruct240 → IsPrimeSpectrumIdealCardMemPred → BirationalCase.CoreArithmeticNs184 → BirationalCase.ArtinGaloisNs1736

theorem core_arithmetic_prop_lem_2122 (o : PolynomialRingsStruct298) (q : CoreArithmeticStruct358) (h_step_hyp_12038 : IsPolynomialRingsExistsPred182) (h_step_hyp_35300 : PolynomialRingsStruct306) : IsPolynomialRingsExistsPred294 :=
  have h_eq_hyp_4518 := q.val_fld_6150 o
  have h_eq_hyp_980 := q.val_fld_4226 o h_eq_hyp_4518
  have h_eq_hyp_4744 := q.val_fld_6424 o
  have h_eq_hyp_2430 := q.val_fld_1328 o
  have h_eq_hyp_8448 := q.val_fld_1772 o
  have h_eq_hyp_988 := q.val_fld_372 o
  have h_step_hyp_7180 := q.dom o
  have h_eq_hyp_3442 := q.val_fld_168 o h_step_hyp_7180
  have h_eq_hyp_3964 := q.val_fld_3558 o
  have h_eq_hyp_3358 := q.val_fld_6140 o
  have h_eq_hyp_6344 := q.val_fld_6528 o h_eq_hyp_3358
  have h_eq_hyp_8370 := q.val_fld_5938 o h_step_hyp_12038 h_eq_hyp_980 h_eq_hyp_4744 h_eq_hyp_2430 h_eq_hyp_8448 h_eq_hyp_988 h_eq_hyp_3442 h_eq_hyp_3964 h_eq_hyp_3358
  have h_eq_hyp_1276 := q.val_fld_1202 o h_eq_hyp_3964 h_eq_hyp_6344 h_eq_hyp_8370
  have h_eq_hyp_4994 := q.spec o
  have h_eq_hyp_184 := q.drop o h_eq_hyp_4994
  have h_eq_hyp_4484 := q.descend o
  have h_eq_hyp_2868 := q.absDef_170 o h_eq_hyp_184 h_eq_hyp_4484
  have h_eq_hyp_1552 := q.val_fld_2494 o h_eq_hyp_184
  have h_eq_hyp_694 := q.val_fld_5064 o h_eq_hyp_3964 h_eq_hyp_1276 h_eq_hyp_1552
  have h_eq_hyp_8488 := q.adapt o
  have h_eq_hyp_4030 := q.SchemesCurvesStruct118 o h_eq_hyp_8488
  have h_eq_hyp_5092 := q.artin_galois_mem_of_ideal_separable_lem o h_eq_hyp_4030
  have h_eq_hyp_1660 := q.artin_galois_eq_lem_6802 o
  have h_step_hyp_12060 := q.val_fld_5454 o h_eq_hyp_3964 h_eq_hyp_4994 h_eq_hyp_184 h_eq_hyp_4484 h_eq_hyp_2868 h_eq_hyp_694 h_eq_hyp_5092 h_step_hyp_35300 h_eq_hyp_1660
  h_step_hyp_12060

theorem matrix_linear_prop_lem_2180 (o : PolynomialRingsStruct298) (q : CoreArithmeticStruct358) (h_step_hyp_12060 : IsPolynomialRingsExistsPred294) (h_step_hyp_62680 : IsMvpolyPolyFinrankExistsPred22) :
    BirationalCase.Szpiro ∧ BirationalCase.CoreArithmeticNs184 ∧ BirationalCase.ArtinGaloisNs1736 :=
  have h_eq_hyp_4518 := q.val_fld_6150 o
  have h_eq_hyp_3964 := q.val_fld_3558 o
  have h_eq_hyp_9352 := q.val_fld_4734 o
  have h_eq_hyp_7206 := q.val_fld_1260 o
  have h_eq_hyp_7146 := q.val_fld_6184 o h_eq_hyp_9352 h_eq_hyp_7206
  have h_eq_hyp_2198 := q.val_fld_4018 o h_eq_hyp_9352 h_eq_hyp_7146
  have h_eq_hyp_4846 := q.ideal_det_eq_lem_2 o
  have h_eq_hyp_9558 := q.val_fld_30 o
  have h_eq_hyp_484 := q.val_fld_6472 o h_eq_hyp_9352 h_eq_hyp_4846 h_eq_hyp_9558
  have h_eq_hyp_8950 := q.val_fld_3036 o h_eq_hyp_3964 h_step_hyp_12060 h_step_hyp_62680 h_eq_hyp_9352 h_eq_hyp_2198 h_eq_hyp_484
  have h_eq_hyp_7660 := q.val_fld_1516 o
  have h_eq_hyp_1428 := q.val_fld_4606 o h_eq_hyp_9352 h_eq_hyp_7206 h_eq_hyp_7660
  have h_eq_hyp_286 := q.core_arithmetic_eq_lem_10868 o h_eq_hyp_8950 h_eq_hyp_1428
  have h_eq_hyp_5120 := q.schemes_curves_eq_lem_1644 o h_eq_hyp_9352 h_eq_hyp_7206
  have h_eq_hyp_2022 := q.val_fld_1512 o
  have h_eq_hyp_7440 := q.core_arithmetic_eq_lem_17382 o
  have h_eq_hyp_4890 := q.val_fld_5776 o h_eq_hyp_4518
  have h_eq_hyp_5432 := q.val_fld_1650 o h_eq_hyp_4890
  have h_eq_hyp_3772 := q.val_fld_4222 o
  have h_eq_hyp_7270 := q.val_fld_596 o h_eq_hyp_9352 h_eq_hyp_7206 h_eq_hyp_7440 h_eq_hyp_5432 h_eq_hyp_3772
  have h_eq_hyp_7674 := q.core_arithmetic_eq_lem_12806 o h_eq_hyp_9352 h_eq_hyp_7206 h_eq_hyp_2022 h_eq_hyp_7270
  ⟨h_eq_hyp_286, h_eq_hyp_5120 h_eq_hyp_286, h_eq_hyp_7674 (h_eq_hyp_5120 h_eq_hyp_286)⟩

end ProjectiveVarieties.B
