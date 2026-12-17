import Proofs.NumberField.NumberFieldMatrixFinrank42

open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

def numberFieldFinrankLogDef_17 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2

def numberFieldPlaceFinrankDef_91 {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F

def numberFieldDef_154 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), numberFieldPlaceFinrankDef_91 x ε I ∧ numberFieldPlaceFinrankDef_91 x ε I'

def AuxNs1148 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → submoduleInnerProdNormDef_2 (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖

def numberFieldFinrankExpDef_7 {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)

def numberFieldFinrankDef_50 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), numberFieldFinrankExpDef_7 e

section Laws
variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F]

structure AuxNs1473 {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : AuxNs4244 A F) extends NumberFieldMatrixFinrankStruct (ω := ω) B where
  pow : ∀ ℓ, AuxNs1018 (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  fld_607 : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.aux_sym_2528 ℓ S) = A.aux_sym_2528 ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (aux_decl_46 ω t)

namespace AuxNs4244
variable (B : AuxNs4244 A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def matrixEnnrealNnrealDef_3 (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.aux_sym_2528 ℓ (S.map (aux_sym_137 t))) (B.op ℓ t (B.aux_sym_2528 ℓ S))
def aux_decl_355 (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end AuxNs4244

structure MatrixStruct3 (B : AuxNs4244 A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  fld_1968 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.aux_decl_355 ℓ n → B.aux_sym_7820 ℓ (S.map (aux_sym_137 t) : B.M.Sub ι) n = B.aux_sym_7820 ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.AuxNs1526 y → B.aux_decl_355 ℓ ((B.pl ℓ).aux_sym_344 y)

def matrixFinrankLogDef {d : AuxNs273 A} {B : AuxNs4244 A F} (dg : NumberFieldMatrixLogStruct d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.AuxNs457 S →
    0 ≤ c → (∀ k i, aux_sym_2211 (t k i) ≤ c) → (∀ ℓ, B.matrixEnnrealNnrealDef_3 ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (aux_sym_137 t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.matrixEnnrealNnrealDef_3 ℓ t S).toReal ≤ aux_sym_3844.aux_sym_6360 (S.map (aux_sym_137 t) : B.M.Sub κ) * (c + numberFieldFinrankLogDef_17 F) +
      2 * (aux_sym_9945 (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws

def numberFieldDef_189 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (F : Type) [Field F] [NumberField F], matrixDef_145 A →
  ∃ (B : AuxNs4244 A F) (dg : NumberFieldMatrixLogStruct d B), MatrixStruct3 B ∧ matrixFinrankLogDef dg

def auxDef_8562 : Prop := submoduleLinIndepInnerProdDef_2 → submoduleLinIndepInnerProdDef_3 → linIndepInnerProdNormDef → matrixLogDef →
  AuxNs1148
def auxDef_4653 : Prop := numberFieldDef_154 → AuxNs1148 → numberFieldFinrankDef_50
def auxDef_8024 : Prop := auxDef_9308 → auxDef_1446 → numberFieldFinrankDef_36 fun {A} {𝔽} _ _ {ω} E => E.aux_decl_592 →
  (E.matrixNormEnnrealDef fun _ _ _ => True) → E.AuxNs2956 → E.auxDef_2777 → E.matrixFinrankRingHomDef →
  ∃ B : AuxNs4244 A 𝔽, Nonempty (AuxNs1473 (ω := ω) B)
def numberFieldFinrankDef_60 : Prop := ∀ (A : aux_sym_279) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : AuxNs4244 A F), AuxNs1473 (ω := ω) B → MatrixStruct3 B
def numberFieldFinrankDef_10 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : AuxNs4244 A F), numberFieldFinrankExpDef_7 e → AuxNs1473 (ω := ω) B → ∃ dg : NumberFieldMatrixLogStruct d B, matrixFinrankLogDef dg

theorem aux_lem_19824 (aux_sym_3472 : numberFieldFinrankDef_50) (power : auxDef_9308) (act : auxDef_1446) (aux_sym_940 : auxDef_8419)
    (aux_sym_8746 : numberFieldFinrankDef_26) (char : numberFieldDef_226) (prime : numberFieldRingHomCoeffDef) (aux_sym_4681 : auxDef_7433) (aux_sym_2220 : auxDef_11319)
    (aux_sym_6198 : auxDef_7159) (aux_sym_1168 : auxDef_6173) (rw : auxDef_1555) (aux_sym_4713 : auxDef_11885) (powers : auxDef_8024)
    (h_step_34842 : numberFieldFinrankDef_60) (degree : numberFieldFinrankDef_10) : numberFieldDef_189 := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := aux_sym_8746 aux_sym_940 A.toAuxStruct53 F ω
  have index := aux_sym_6198 aux_sym_4681 (aux_sym_2220 char aux_sym_4681)
  obtain ⟨B, ⟨aux_sym_8134⟩⟩ := powers power act A F ω E (aux_sym_4681 A F ω E) (index A F ω E) (aux_sym_1168 prime index A F ω E frob)
    (rw A F ω E) (aux_sym_4713 prime A F ω E)
  obtain ⟨e, he⟩ := aux_sym_3472 F
  obtain ⟨dg, aux_sym_4448⟩ := degree A d F ω e B he aux_sym_8134
  exact ⟨B, dg, h_step_34842 A F ω B aux_sym_8134, aux_sym_4448⟩

end aux_sym_5167.aux_sym_10058
