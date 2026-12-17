import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly42
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly40
import Proofs.NumberField.NumberFieldMvpolyIdeal3
import Proofs.Derivation.DerivationMvpolyPoly21

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.B aux_sym_7646.C aux_sym_7646.K.AuxStruct27

namespace aux_sym_7646.L

def numberFieldFinrankRingHomDef_29 : Prop := aux_sym_7783 fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → aux_sym_123 N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p ≤ σ → 1 ≤ B → auxDef_5538 n d G →
  optionEvalDef_3 n k (aux_sym_10091 φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) →
    numberFieldMvpolyFinrankDef_72 n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * B) (aux_decl_279 (gen G))

def numberFieldFinrankLogDef_3 : Prop := aux_sym_7783 fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → aux_sym_123 N K),
  N + d + s ≤ σ → 0 < M → AuxNs6188 n d 0 0 (aux_decl_279 (gen G)) → auxDef_5538 n d G → (aux_sym_10349 M fun O => auxDef_3249 (N - (n + 1)) O G) →
    numberFieldMvpolyFinrankDef_72 n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (aux_decl_279 (gen G))

def numberFieldFinsetDef_4 (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := aux_sym_7783 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d ≤ σ → Q c N n d K S

def finrankIdealDef : Prop := numberFieldFinsetDef_4 fun c N n d K _ _ S => ∀ I : Ideal (aux_sym_123 N K), BirationalCaseInternal.AuxNs168 n d S I →
  numberFieldMvpolyFinrankDef_72 n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * aux_sym_4033.AuxNs954.aux_decl_449 S) I

def finrankIdealExpDef_2 : Prop := numberFieldFinsetDef_4 fun c N n d K _ _ S => ∃ T : Finset (Ideal (aux_sym_123 N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * aux_sym_4033.AuxNs954.aux_decl_449 S) ∧ ∀ I, BirationalCaseInternal.AuxNs168 n d S I →
    ∃ J ∈ T, BirationalCaseInternal.AuxNs168 n d S J ∧ BirationalCaseInternal.AuxNs164 (AlgebraicClosure K) I J

def idealAlgHomCardDef_2 : Prop := numberFieldFinsetDef_4 fun c N n d K _ _ S => ∀ (I : Ideal (aux_sym_123 N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), BirationalCaseInternal.AuxNs168 n d S I →
  BirationalCaseInternal.auxDef_3164 (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def galoisNumberFieldFinrankDef_10 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (M : ℕ),
  0 < M → (∀ O : ValuationSubring L, (M : L)⁻¹ ∈ O → ∀ σ : L ≃ₐ[K] L, auxDef_11916 O σ → σ = 1) →
    (discr L).natAbs ≤ (discr K).natAbs ^ finrank K L * (finrank K L * M) ^ finrank ℚ L

def intermediateFieldNumberFieldFinrankDef_64 : Prop := aux_sym_7783 fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), 0 < M → ∃ T : Finset (IntermediateField K Ω),
    (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ (2 * finrank ℚ K) ^ c ∧
      ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, AuxNs4222 {(M : K)⁻¹} y) → L ∈ T

def finsetDef_24 : Prop := numberFieldFinsetDef_4 fun c N n d K _ _ S => ∃ T : Finset (Ideal (aux_sym_123 N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * aux_sym_4033.AuxNs954.aux_decl_449 S) ∧ ∀ I, BirationalCaseInternal.AuxNs168 n d S I →
    ∃ J ∈ T, BirationalCaseInternal.AuxNs164 K I J

structure AuxStruct144 : Prop where
  fld_2108 : AuxStruct259 → numberFieldFinrankRingHomDef_29
  fld_341 : AuxStruct259 → auxDef_12709 → auxDef_5359 → numberFieldFinrankLogDef_19 → numberFieldFinrankRingHomDef_29 → numberFieldRingHomDef_8 → AuxNs3287 aux_sym_207 → numberFieldFinrankLogDef_3
  fld_1890 : AuxStruct259 → numberFieldFinrankLogDef_3 → numberFieldFinrankIdealDef_15 → finrankIdealDef
  fld_2095 : AuxStruct259 → finrankIdealDef → finrankIdealExpDef_2
  fld_536 : AuxStruct259 → idealAlgHomCardDef_2
  fld_1001 : AuxStruct259 → galoisNumberFieldFinrankDef_10
  fld_2065 : AuxStruct259 → galoisNumberFieldFinrankDef_10 → intermediateFieldNumberFieldFinrankDef_64
  countP : AuxStruct259 → finrankIdealExpDef_2 → idealAlgHomCardDef_2 → intermediateFieldNumberFieldFinrankDef_64 → intermediateFieldRingHomAlgHomDef_5 → finsetDef_24
  aux_sym_2811 : AuxStruct259 → finrankIdealDef → finsetDef_24 → F.AuxNs5742 → G.auxDef_9492 → G.auxDef_12549 → G.auxDef_4669 → G.AuxNs1492 → GeneralCaseInternal.AuxNs1889

theorem aux_lem_10032 (o : AuxStruct259) (f : AuxStruct91) (c : AuxStruct295) (q : AuxStruct144) (aux_sym_3644 : E.AuxNs255) (fb : ringHomAlgHomDef_46) (aux_sym_6746 : K.auxDef_6560)
    (aux_sym_3081 : intermediateFieldEventuallyFilterDef) (ch : numberFieldFinrankLogDef_19) : F.AuxNs5742 → G.auxDef_9492 → G.auxDef_12549 → G.auxDef_4669 → G.AuxNs1492 → GeneralCaseInternal.AuxNs1889 :=
  have ga := c.gauge o
  have sz := q.fld_1890 o (q.fld_341 o (c.fld_8 o ga (c.aux_sym_7512 o)) (c.fld_2531 o) ch (q.fld_2108 o) (c.fld_846 o)
    (aux_sym_3644 _ (aux_sym_6762 f (c.fld_1542 f) (c.fld_513 f)) (all o fb (c.fld_1156 o ga) (c.fld_2531 o) aux_sym_6746 aux_sym_3081 (c.fld_2893 o) (c.fld_846 o))))
    (c.fld_2740 o)
  q.aux_sym_2811 o sz (q.countP o (q.fld_2095 o sz) (q.fld_536 o) (q.fld_2065 o (q.fld_1001 o)) (c.fld_1535 o))

end aux_sym_7646.L
