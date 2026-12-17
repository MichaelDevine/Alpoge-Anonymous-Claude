import Proofs.WittVector.IntegralWittNumberField

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

def aux_decl_46 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R := Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def matrixDef_199 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) : Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure AuxNs1018 (T T' : aux_sym_223) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) = (e ι S).map (matrixDef_199 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.aux_sym_254 t) = (e κ S).aux_sym_254 (matrixDef_199 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  aux_sym_9569 : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.aux_sym_9569 t S) = T.aux_sym_9569 t (e ι S)

def auxDef_9308 : Prop := ∀ (T : aux_sym_223) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : aux_sym_223, Nonempty (AuxNs1018 T T' n)

def auxDef_1446 : Prop := ∀ (T T' : aux_sym_223) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (h : AuxNs1018 T T' n)
  (a : T.AuxStruct247 (aux_sym_4202 aux_sym_247)), ∃ a' : T'.AuxStruct247 (aux_sym_4202 aux_sym_247), ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a'.app g S) = a.app g (h.e ι S)

structure AuxNs4089 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : aux_sym_3844.{0} ℚ)
    (N : aux_sym_3844.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  aux_sym_6360 : ∀ {ι} [Fintype ι] (S : N.Sub ι), aux_sym_3844.aux_sym_6360 (e ι S) = Fintype.card n * aux_sym_3844.aux_sym_6360 S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) = (e ι S).map (aux_decl_46 b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.aux_sym_254 t) = (e κ S).aux_sym_254 (aux_decl_46 b t)
  aux_sym_1139 : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def auxDef_8419 : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : aux_sym_3844.{0} ℚ), ∃ N : aux_sym_3844.{0} 𝔽, Nonempty (AuxNs4089 b M N)

structure AuxNs3692 (A : AuxStruct53 ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : AuxStruct53 𝔽
  st : AuxNs4089 b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  aux_sym_2495 : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = AuxStruct26.Sub.aux_decl_151 fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def numberFieldFinrankDef_26 : Prop := auxDef_8419 → ∀ (A : AuxStruct53 ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (AuxNs3692 A 𝔽 ω)

section AuxNs5867
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω)

def AuxNs3692.aux_decl_592 : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.AuxNs457 S → A.AuxNs457 (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.AuxNs457 U → E.B.AuxNs457 (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.AuxNs457 S' ∧ AuxStruct315.aux_decl_247 S S' < ε

def AuxNs3692.matrixNormEnnrealDef (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_46 ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * aux_sym_3844.aux_sym_6360 S)

def matrixDef_132 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (aux_sym_7243 π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.aux_sym_81 (ω i.2) else 0

def AuxNs3692.aux_sym_27 (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (matrixDef_132 ω π ι)

def AuxNs3692.AuxNs2956 : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  aux_sym_3844.aux_sym_6360 (M := (A.res π.1).M) (E.aux_sym_27 π S) = aux_sym_3844.aux_sym_6360 S

def AuxNs3692.auxDef_2777 : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.aux_sym_27 π ((E.B.act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (E.aux_sym_27 π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.aux_sym_27 π (S.aux_sym_6126 S' : E.B.M.Sub (ι ⊕ κ)) = (E.aux_sym_27 π S).aux_sym_6126 (E.aux_sym_27 π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.aux_sym_27 π S).map (t.map π.aux_sym_81) ≤ E.aux_sym_27 π (S.map (aux_sym_137 t))) ∧
  ∀ U, E.aux_sym_27 π (E.ext Unit U) = A.red π.1 U

def AuxNs3692.matrixFinrankRingHomDef : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* AuxNs265 P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.aux_sym_27 ⟨P, τ⟩ (S.map (aux_sym_9362 𝔽 t))) ((E.aux_sym_27 ⟨P, τ⟩ S).map (aux_sym_9362 _ t)) ≤
      A.matrixEnnrealNnrealDef_2 P (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end AuxNs5867

def numberFieldFinrankDef_36 (Q : ∀ {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    AuxNs3692 A.toAuxStruct53 𝔽 ω → Prop) : Prop :=
  ∀ (A : aux_sym_279) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : AuxNs3692 A.toAuxStruct53 𝔽 ω), Q E

def numberFieldDef_226 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * aux_sym_2211 a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * aux_sym_17 q) → ∀ a, a ≠ 0 → χ a = c * aux_sym_4393 a

def numberFieldRingHomCoeffDef : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* AuxNs265 P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.aux_sym_81 ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* AuxNs265 P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def numberFieldRingHomDef_15 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* aux_sym_7243 P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* AuxNs265 P, Pair.aux_sym_81 ⟨P, τ⟩ = ψ

def auxDef_3395 : Prop := numberFieldRingHomCoeffDef → numberFieldRingHomDef_15 → AuxNs2340
def auxDef_7433 : Prop := numberFieldFinrankDef_36 fun E => E.aux_decl_592
def auxDef_11319 : Prop := numberFieldDef_226 → auxDef_7433 → numberFieldFinrankDef_36 fun E => E.matrixNormEnnrealDef fun _ _ S => E.B.AuxNs457 S
def auxDef_7159 : Prop := auxDef_7433 → (numberFieldFinrankDef_36 fun E => E.matrixNormEnnrealDef fun _ _ S => E.B.AuxNs457 S) →
  numberFieldFinrankDef_36 fun E => E.matrixNormEnnrealDef fun _ _ _ => True
def auxDef_6173 : Prop := numberFieldRingHomCoeffDef → (numberFieldFinrankDef_36 fun E => E.matrixNormEnnrealDef fun _ _ _ => True) →
  numberFieldFinrankDef_36 fun {A} _ _ _ _ E => matrixDef_145 A → E.AuxNs2956
def auxDef_1555 : Prop := numberFieldFinrankDef_36 fun E => E.auxDef_2777
def auxDef_11885 : Prop := numberFieldRingHomCoeffDef → numberFieldFinrankDef_36 fun E => E.matrixFinrankRingHomDef

structure NumberFieldMatrixFinrankStruct {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : AuxNs4244 A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : AuxNs4089 b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.AuxNs457 S → A.AuxNs457 (st.e ι S)
  aux_sym_2495 : ∀ U, st.e Unit (B.ext U) = AuxStruct26.Sub.aux_decl_151 fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.matrixEnnrealNnrealDef_2 ℓ t S = A.matrixEnnrealNnrealDef_2 ℓ (matrixDef_199 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

def auxDef_4774 : Prop := auxDef_9308 → auxDef_1446 → numberFieldFinrankDef_36 fun {A} {𝔽} _ _ {ω} E => E.aux_decl_592 →
  (E.matrixNormEnnrealDef fun _ _ _ => True) → E.AuxNs2956 → E.auxDef_2777 → E.matrixFinrankRingHomDef →
  ∃ B : AuxNs4244 A 𝔽, Nonempty (NumberFieldMatrixFinrankStruct (ω := ω) B)

def numberFieldFinrankDef_45 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (B : AuxNs4244 A 𝔽), FinrankExpStruct 𝔽 ω → NumberFieldMatrixFinrankStruct (ω := ω) B →
  Nonempty (NumberFieldMatrixLogStruct d B)

theorem aux_lem_12212 (basis : numberFieldDef_100) (power : auxDef_9308) (act : auxDef_1446) (aux_sym_940 : auxDef_8419)
    (aux_sym_8746 : numberFieldFinrankDef_26) (char : numberFieldDef_226) (prime : numberFieldRingHomCoeffDef) (aux_sym_4681 : auxDef_7433) (aux_sym_2220 : auxDef_11319)
    (aux_sym_6198 : auxDef_7159) (aux_sym_1168 : auxDef_6173) (rw : auxDef_1555) (aux_sym_4713 : auxDef_11885) (arith : auxDef_4774)
    (degree : numberFieldFinrankDef_45) : numberFieldDef_98 := by
  intro A d 𝔽 _ _ frob
  obtain ⟨ω, good⟩ := basis 𝔽
  obtain ⟨E⟩ := aux_sym_8746 aux_sym_940 A.toAuxStruct53 𝔽 ω
  have all := aux_sym_6198 aux_sym_4681 (aux_sym_2220 char aux_sym_4681)
  obtain ⟨B, ⟨aux_sym_8134⟩⟩ := arith power act A 𝔽 ω E (aux_sym_4681 A 𝔽 ω E) (all A 𝔽 ω E) (aux_sym_1168 prime all A 𝔽 ω E frob) (rw A 𝔽 ω E)
    (aux_sym_4713 prime A 𝔽 ω E)
  exact ⟨B, degree A d 𝔽 ω B good aux_sym_8134⟩

end aux_sym_5167.aux_sym_10058
