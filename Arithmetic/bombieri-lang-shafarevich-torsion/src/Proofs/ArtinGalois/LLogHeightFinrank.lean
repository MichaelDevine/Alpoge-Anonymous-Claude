import Proofs.AbelianHeights.GeneralCaseGeneral
import Proofs.ArtinGalois.GeneralPositionArtinGaloisNs42
import Proofs.PolynomialRings.FHom
import Proofs.PolynomialRings.GCoreArithmeticNs2390

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C ProjectiveVarieties.K.GeneralPosition

namespace ProjectiveVarieties.L

def IsLogHeightFinrankLePred10 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → CombinatoricsGraphNs8 N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p ≤ σ → 1 ≤ B → IsAbelianHeightsExistsPred108 n d G →
  IsAbsExistsPred196 n k (complexAnalyticDef_134 φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) →
    LogHeightFinrankCoeffStruct n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * B) (IsAbsExistsPred10 (gen G))

def IsPrimeSpectrumDiscrFinrankLePred : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → CombinatoricsGraphNs8 N K),
  N + d + s ≤ σ → 0 < M → IsModel n d 0 0 (IsAbsExistsPred10 (gen G)) → IsAbelianHeightsExistsPred108 n d G → (MatrixLinearNs2764 M fun O => IsPolynomialRingsExistsPred106 (N - (n + 1)) O G) →
    LogHeightFinrankCoeffStruct n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (IsAbsExistsPred10 (gen G))

def IsPrimeSpectrumPropPred10 (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d ≤ σ → Q c N n d K S

def IsIdealFinrankEqPred : Prop := IsPrimeSpectrumPropPred10 fun c N n d K _ _ S => ∀ I : Ideal (CombinatoricsGraphNs8 N K), BirationalCase.ArtinGaloisNs20 n d S I →
  LogHeightFinrankCoeffStruct n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces.EffectiveCase.cond_2 S) I

def IsIdealFinrankExpExistsPred2 : Prop := IsPrimeSpectrumPropPred10 fun c N n d K _ _ S => ∃ T : Finset (Ideal (CombinatoricsGraphNs8 N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces.EffectiveCase.cond_2 S) ∧ ∀ I, BirationalCase.ArtinGaloisNs20 n d S I →
    ∃ J ∈ T, BirationalCase.ArtinGaloisNs20 n d S J ∧ BirationalCase.Birational (AlgebraicClosure K) I J

def IsIdealCardLePred2 : Prop := IsPrimeSpectrumPropPred10 fun c N n d K _ _ S => ∀ (I : Ideal (CombinatoricsGraphNs8 N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), BirationalCase.ArtinGaloisNs20 n d S I →
  BirationalCase.IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def GaloisDiscrFinrankStruct : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (M : ℕ),
  0 < M → (∀ O : ValuationSubring L, (M : L)⁻¹ ∈ O → ∀ σ : L ≃ₐ[K] L, IsCoreArithmeticLePred428 O σ → σ = 1) →
    (discr L).natAbs ≤ (discr K).natAbs ^ finrank K L * (finrank K L * M) ^ finrank ℚ L

def IsDiscrFinrankCardExistsPred6 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), 0 < M → ∃ T : Finset (IntermediateField K Ω),
    (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ (2 * finrank ℚ K) ^ c ∧
      ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, ArtinGaloisNs1938 {(M : K)⁻¹} y) → L ∈ T

def IsIdealFinrankExpExistsPred : Prop := IsPrimeSpectrumPropPred10 fun c N n d K _ _ S => ∃ T : Finset (Ideal (CombinatoricsGraphNs8 N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * SmoothHypersurfaces.EffectiveCase.cond_2 S) ∧ ∀ I, BirationalCase.ArtinGaloisNs20 n d S I →
    ∃ J ∈ T, BirationalCase.Birational K I J

structure ArtinGaloisStruct250 : Prop where
  val_fld_4798 : PolynomialRingsStruct340 → IsLogHeightFinrankLePred10
  val_fld_736 : PolynomialRingsStruct340 → IsAbelianHeightsLePred102 → IsPrimeIffPred8 → IsLogHeightDiscrFinrankExistsPred8 → IsLogHeightFinrankLePred10 → IsAbelianHeightsExistsPred66 → PolynomialRingsNs1106 ArtinGaloisNs42 → IsPrimeSpectrumDiscrFinrankLePred
  val_fld_4284 : PolynomialRingsStruct340 → IsPrimeSpectrumDiscrFinrankLePred → IsPrimeSpectrumIdealNormIdealExistsPred24 → IsIdealFinrankEqPred
  val_fld_4780 : PolynomialRingsStruct340 → IsIdealFinrankEqPred → IsIdealFinrankExpExistsPred2
  val_fld_1150 : PolynomialRingsStruct340 → IsIdealCardLePred2
  val_fld_2252 : PolynomialRingsStruct340 → GaloisDiscrFinrankStruct
  val_fld_4710 : PolynomialRingsStruct340 → GaloisDiscrFinrankStruct → IsDiscrFinrankCardExistsPred6
  countP : PolynomialRingsStruct340 → IsIdealFinrankExpExistsPred2 → IsIdealCardLePred2 → IsDiscrFinrankCardExistsPred6 → CardStruct68 → IsIdealFinrankExpExistsPred
  core_arithmetic_eq_lem_6186 : PolynomialRingsStruct340 → IsIdealFinrankEqPred → IsIdealFinrankExpExistsPred → F.PolynomialRingsNs1922 → G.IsPolynomialRingsEqPred1116 → G.IsPolynomialRingsEqPred1490 → G.IsIdealEqPred8 → G.WittSubspaceNs224 → GeneralCase.General

theorem core_arithmetic_prop_lem_1172 (o : PolynomialRingsStruct340) (f : PolynomialRingsStruct114) (c : PolynomialRingsStruct406) (q : ArtinGaloisStruct250) (polynomial_rings_eq_lem_2330 : E.ArtinGaloisNs50) (fb : IsPolynomialRingsExistsPred294) (matrix_linear_eq_zero_of_norm_lem_2 : K.ValAbsStruct4)
    (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ValAbsStruct6) (ch : IsLogHeightDiscrFinrankExistsPred8) : F.PolynomialRingsNs1922 → G.IsPolynomialRingsEqPred1116 → G.IsPolynomialRingsEqPred1490 → G.IsIdealEqPred8 → G.WittSubspaceNs224 → GeneralCase.General :=
  have ga := c.gauge o
  have sz := q.val_fld_4284 o (q.val_fld_736 o (c.val_fld_24 o ga (c.coreArithmeticDef_2010 o)) (c.val_fld_5734 o) ch (q.val_fld_4798 o) (c.val_fld_1904 o)
    (polynomial_rings_eq_lem_2330 _ (polynomial_rings_eq_lem_4466 f (c.val_fld_3466 f) (c.val_fld_1108 f)) (all o fb (c.val_fld_2602 o ga) (c.val_fld_5734 o) matrix_linear_eq_zero_of_norm_lem_2 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (c.val_fld_6530 o) (c.val_fld_1904 o))))
    (c.val_fld_6196 o)
  q.core_arithmetic_eq_lem_6186 o sz (q.countP o (q.val_fld_4780 o sz) (q.val_fld_1150 o) (q.val_fld_4710 o (q.val_fld_2252 o)) (c.val_fld_3454 o))

end ProjectiveVarieties.L
