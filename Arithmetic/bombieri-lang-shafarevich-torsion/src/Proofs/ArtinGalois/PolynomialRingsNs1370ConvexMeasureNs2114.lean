import Proofs.ArtinGalois.ArtinGaloisNs2840ArtinGaloisNs82
import Proofs.MatrixLinear.PolynomialRingsNsMatrixLinearNs2040
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs Matrix
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 IsPolynomialRingsExistsPred112 Lift PolynomialRingsNs1702 MvpolyPolyStruct118 IsMvpolyPolyMemPred14 IsPolynomialRingsEqPred1598 IsAnalyticExistsPred8 IsPolyDiffExistsPred)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

def ConvexMeasureNs2114 (f : ArtinGaloisNs82 κ 2) (q : MatrixLinearNs2040 κ 2) : Prop := Prime q ∧ PolynomialRingsNs232 q ∧ ∃ l, 0 < l ∧ q ∣ (f.pow l).pull q
def MatrixLinearNs1334 (f : ArtinGaloisNs82 κ 2) (A : MatrixLinearNs2040 κ 2) : Prop := PolynomialRingsNs232 A ∧ ∀ E, Prime E → E ∣ A → ∃ q m, ConvexMeasureNs2114 f q ∧ E ∣ (f.pow m).pull q
def IsClosedSchemeExistsPred (f : ArtinGaloisNs82 κ 2) : Prop := ∀ G : MatrixLinearNs2040 κ 2, G ≠ 0 → ∃ E, Prime E ∧ MatrixLinearNs1334 f E ∧ ¬ E ∣ G
def MatrixLinearNs278 (f : ArtinGaloisNs82 κ 2) : Prop := ∃ (l m : ℕ) (A : Fin 2 → MatrixLinearNs2040 κ 2) (ψ : ArtinGaloisNs82 κ 1), 0 < l ∧ 2 ≤ ψ.d ∧
  (∀ i, (A i).IsHomogeneous m) ∧ LinearIndependent κ A ∧ ∀ i, (f.pow l).pull (A i) = bind₁ A (ψ.F i)
structure AbelianHeightsNs16 (f : ArtinGaloisNs82 κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (u : Ω) : Prop where
  lift : Lift f.F x φ
  alg : IsAlgebraic (adjoin κ (linear_recurrence_le_lem x)) u
  matrixLinearDef_916 : Transcendental κ u
  keep : IsAlgebraic κ⟮u⟯ (φ u)
def up (Ω : Type) [Field Ω] [Algebra κ Ω] (f : ArtinGaloisNs82 κ 2) : MatrixLinearNs2040 Ω 2 →ₐ[Ω] MatrixLinearNs2040 Ω 2 := bind₁ fun i => map (algebraMap κ Ω) (f.F i)
def IsSumExistsPred2 (f : ArtinGaloisNs82 κ 2) (b : ℕ) (q : MatrixLinearNs2040 Ω 2) : Prop :=
  Prime q ∧ PolynomialRingsNs232 q ∧ ∀ i, ∃ r, PolynomialRingsNs232 r ∧ r.totalDegree ≤ b ∧ q ∣ up Ω (f.pow i) r
def coeff_eq_lem_6 (q : MatrixLinearNs2040 Ω 2) : Set Ω := {c | ∃ α β, c = q.coeff α / q.coeff β}
def Base (x : Fin 3 → Ω) (u : Ω) (y : Fin 3 → κ) : Prop := ∀ P : MvPolynomial (Option (Fin 3)) κ,
  aeval (fun o => o.elim u x) P = 0 → aeval (fun o => o.elim u fun i => algebraMap κ Ω (y i)) P = 0
structure CoreArithmeticInjNs2 (m : ℕ) (ι : Fin 3 → MatrixLinearNs2040 κ 1) (q : MatrixLinearNs2040 κ 2) : Prop where
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  nz : ∀ t, (∀ i, eval t (ι i) = 0) → t = 0
  prime : Prime q
  on : bind₁ ι q = 0
def IsConvexMeasureExistsPred2 (ι : Fin 3 → MatrixLinearNs2040 κ 1) (t : Fin 2 → Ω) : Fin 3 → Ω := fun i => aeval t (ι i)
abbrev MatrixLinearNs848 : Type := Fin 3 ⊕ Fin 2
def PolynomialRingsNs2090 (P : MvPolynomial MatrixLinearNs848 κ) (e : ℕ × ℕ) : Prop :=
  P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)) e
def CoreArithmeticNs1934 (R : Finset (MvPolynomial MatrixLinearNs848 κ)) (y : Fin 3 → Ω) (s : Fin 2 → Ω) : Prop := ∀ P ∈ R, aeval (Sum.elim y s) P = 0
structure MatrixLinearNs510 (f : ArtinGaloisNs82 κ 2) (l : ℕ) (ψ : ArtinGaloisNs82 κ 1) (R : Finset (MvPolynomial MatrixLinearNs848 κ)) : Prop where
  pos : 0 < l ∧ 2 ≤ ψ.d
  prop_fld_2218 : ∀ P ∈ R, ∃ e, PolynomialRingsNs2090 P e
  fwd : ∀ (y : Fin 3 → κ) s, CoreArithmeticNs1934 R y s → CoreArithmeticNs1934 R ((f.pow l).matrix_linear_exists_lem_20 y) (ψ.matrix_linear_exists_lem_20 s)
  base : ∀ y : Fin 3 → κ, (∀ s, CoreArithmeticNs1934 R ((f.pow l).matrix_linear_exists_lem_20 y) s) → ∀ s, CoreArithmeticNs1934 R y s
def FinrankStruct108 (f : ArtinGaloisNs82 κ 2) (Y : Set (MatrixLinearNs848 → κ)) : Prop := ∀ l ψ R (A : Fin 2 → MvPolynomial MatrixLinearNs848 κ) e, MatrixLinearNs510 f l ψ R →
  (∀ i, PolynomialRingsNs2090 (A i) e) → (∀ z ∈ Y, CoreArithmeticNs1934 R (z ∘ .inl) fun i => eval z (A i)) →
  (∀ z ∈ Y, ∀ s, CoreArithmeticNs1934 R (z ∘ .inl) s) ∨ ∃ c : Fin 2 → κ, c ≠ 0 ∧ ∀ z ∈ Y, ∑ i, c i * eval z (A i) = 0
def LinearRecurrenceNs12 (Y : Set (MatrixLinearNs848 → κ)) : Prop := ∀ G : MatrixLinearNs2040 κ 2, PolynomialRingsNs232 G → ∃ z ∈ Y, eval (z ∘ .inl) G ≠ 0
def MatrixLinearNs1090 (f : ArtinGaloisNs82 κ 2) (kt : Subfield κ) (Y : Set (MatrixLinearNs848 → κ)) : Prop := ∀ A B, MatrixLinearNs1334 f A → MatrixLinearNs1334 f B →
  A.totalDegree = B.totalDegree → ∀ z ∈ Y, ∀ z' ∈ Y,
    eval (z ∘ .inl) A * eval (z' ∘ .inl) B / (eval (z ∘ .inl) B * eval (z' ∘ .inl) A) ∈ kt

structure CoreArithmeticNs418 (f : ArtinGaloisNs82 κ 2) {P : Type} (p : ℤ → P → Fin 3 → Ω) (φ : ℤ → P → P) (e : ℤ → ℕ) (N : ℤ → Set P → Prop)
    (Z₂ : ℤ → MatrixLinearNs2040 κ 2 → Set P) : Prop where
  ne : ∀ j a, p j a ≠ 0
  app : ∀ j a, ∃ c : Ω, p (j + 1) (φ j a) = c • f.matrix_linear_exists_lem_20 (p j a)
  deg : (∀ j, 0 < e j ∧ e j ≤ f.d ^ 2) ∧ ∀ i : ℕ, f.d ^ i ≤ f.d * ∏ l ∈ Finset.range i, e l
  mono : ∀ j s s', s ⊆ s' → N j s' → N j s
  union : ∀ j s s', N j s → N j s' → N j (s ∪ s')
  pre : ∀ j s, N (j + 1) s ↔ N j (φ j ⁻¹' s)
  IsAbsExistsPred156 : ∀ j s, N j s → N (j + 1) (φ j '' s)
  card : ∀ j, N (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ e j}
  inj : ∀ j a a', φ j a = φ j a' → (∃ c : Ω, p j a' = c • p j a) → aeval (p j a) f.matrix_linear_eq_lem_128 ≠ 0 → a = a'
  sub : ∀ j A, ∀ a ∈ Z₂ j A, aeval (p j a) A = 0
  mul : ∀ j A B a, PolynomialRingsNs232 A → PolynomialRingsNs232 B →
    (a ∈ Z₂ j (A * B) ↔ a ∈ Z₂ j A ∨ a ∈ Z₂ j B ∨ aeval (p j a) A = 0 ∧ aeval (p j a) B = 0)
  pull : ∀ j, ∃ s, N j s ∧ ∀ A, PolynomialRingsNs232 A → ∀ a ∉ s, (a ∈ Z₂ j (f.pull A) ↔ φ j a ∈ Z₂ (j + 1) A)
  core_arithmetic_eq_of_prime_lem_4 : ∀ j (A B : MatrixLinearNs2040 κ 2), PolynomialRingsNs232 A → PolynomialRingsNs232 B → IsRelPrime A B → N j {a | aeval (p j a) A = 0 ∧ aeval (p j a) B = 0}
  sq : ∀ j H, PolynomialRingsNs232 H → (∀ u, Squarefree ((f.pow u).pull H)) → N j (Z₂ j H)
abbrev MatrixLinearNs718 (κ : Type) [Field κ] : Type := FractionRing (MatrixLinearNs2040 κ 2)
def matrix_linear_exists_lem (A B : MatrixLinearNs2040 κ 2) : MatrixLinearNs718 κ := algebraMap _ _ A / algebraMap _ _ B
def MatrixLinearNs1918 (κ : Type) [Field κ] : IntermediateField κ (MatrixLinearNs718 κ) := adjoin κ (Set.range fun i : Fin 3 × Fin 3 => matrix_linear_exists_lem (X i.1) (X i.2))
structure CoreArithmeticNs930 (f : ArtinGaloisNs82 κ 2) (T : Set (MatrixLinearNs2040 κ 2)) (O : IntermediateField κ (MatrixLinearNs718 κ)) : Prop where
  lt : O < MatrixLinearNs1918 κ
  tac_step_34 : ∀ a ∈ MatrixLinearNs1918 κ, IsAlgebraic O a → a ∈ O
  pull : ∀ A B, matrix_linear_exists_lem A B ∈ O → matrix_linear_exists_lem (f.pull A) (f.pull B) ∈ O
  mvpoly_poly_le_lem_86 : ∀ (r m : ℕ) (A : Fin (r + 1) → MatrixLinearNs2040 κ 2), (∀ i, A i ∈ T ∧ A i ≠ 0 ∧ (A i).IsHomogeneous m) → ∑ i, A i = 0 →
    LinearIndependent κ (fun i : Fin r => A i.succ) → ∀ i, matrix_linear_exists_lem (A i) (A 0) ∈ O

structure ArtinGaloisStruct630 (f : ArtinGaloisNs82 κ 2) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → MatrixLinearNs2040 Ω 1) (q : ℕ → MatrixLinearNs2040 Ω 2) (φ : ℕ → ArtinGaloisNs82 Ω 1) : Prop where
  pr : ∀ j, m j ≤ b ∧ CoreArithmeticInjNs2 (m j) (ι j) (q j)
  step : ∀ j, ∃ c : Ω, ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (map (algebraMap κ Ω) (f.F i))
def One (f : ArtinGaloisNs82 κ 2) (ι : Fin 3 → MatrixLinearNs2040 Ω 1) : Prop := ∀ (l : ℕ) (Z : Finset (MatrixLinearNs2040 κ 2)), 0 < l → Z.Nonempty →
  (∀ G ∈ Z, PolynomialRingsNs232 G) → (∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).matrix_linear_exists_lem_20 y) G = 0) →
  ∀ t t' : Fin 2 → Ω, t ≠ 0 → (∀ G ∈ Z, aeval (IsConvexMeasureExistsPred2 ι t) G = 0 ∧ aeval (IsConvexMeasureExistsPred2 ι t') G = 0) → ∃ c : Ω, t' = c • t
structure ConvexMeasureCalculusNs (f : ArtinGaloisNs82 κ 2) (kt : Subfield κ) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → MatrixLinearNs2040 κ 1) (q : ℕ → MatrixLinearNs2040 κ 2)
    (φ : ℕ → ArtinGaloisNs82 κ 1) (Y : ℕ → Set (MatrixLinearNs848 → κ)) : Prop where
  mvpoly_poly_deriv_eq_lem_24 : ArtinGaloisStruct630 f b m ι q φ
  polynomial_rings_exists_lem_300 : ∀ j i, ArtinGaloisNs846 kt ((φ j).F i)
  ne : ∀ i j, q i ∣ q j → i = j
  one : ∀ j, One f (ι j)
  abelian_heights_exists_lem_188 : ∀ j, (∀ z ∈ Y j, z ∘ .inl = IsConvexMeasureExistsPred2 (ι j) (z ∘ .inr)) ∧ ∀ G : MatrixLinearNs2040 κ 1, PolynomialRingsNs232 G → ∃ z ∈ Y j, eval (z ∘ .inr) G ≠ 0
  fx : ∀ j, FinrankStruct108 f (Y j)
structure CoreArithmeticNs3620 (f : ArtinGaloisNs82 κ 2) (kt : Subfield κ) (h_step_hyp_28982 : Subfield Ω) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → MatrixLinearNs2040 Ω 1)
    (q : ℕ → MatrixLinearNs2040 Ω 2) (φ : ℕ → ArtinGaloisNs82 Ω 1) : Prop where
  mvpoly_poly_deriv_eq_lem_24 : ArtinGaloisStruct630 f b m ι q φ
  tac_step_34 : ArtinGaloisNs1262 h_step_hyp_28982
  polynomial_rings_exists_lem_300 : ∀ j i, ArtinGaloisNs846 h_step_hyp_28982 ((φ j).F i)
  matrix_linear_nonempty_lem_12 : PolynomialRingsNs1702 kt (Subtype.val : h_step_hyp_28982 → Ω)
  gen : ∀ G : MatrixLinearNs2040 κ 2, q 0 ∣ map (algebraMap κ Ω) G → G = 0
  one : One f (ι 0)
  fx : ∀ l ψ R (M : Matrix (Fin 2) (Fin 2) Ω), MatrixLinearNs510 f l ψ R → M.det ≠ 0 → (∀ t, CoreArithmeticNs1934 R (IsConvexMeasureExistsPred2 (ι 0) t) (M *ᵥ t)) → ∀ P ∈ R, P = 0
def comp (φ : ℕ → ArtinGaloisNs82 Ω 1) : ℕ → ArtinGaloisNs82 Ω 1
  | 0 => ArtinGaloisNs82.mvpoly_poly_eq_lem Ω 1
  | n + 1 => (comp φ n).matrixLinearDef_6 (φ n)
def CoreArithmeticNs128 (Φ : ArtinGaloisNs82 Ω 1) : Prop := ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧
  ∀ t ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M *ᵥ t) Φ.matrix_linear_eq_lem_128 = 0

def CombinatoricsGraphNs6 (P : ∀ (κ : Type) [Field κ], ArtinGaloisNs82 κ 2 → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (f : ArtinGaloisNs82 κ 2), 2 ≤ f.d → P κ f
def MatrixLinearNs2 (P : ∀ (κ Ω : Type) [Field κ] [Field Ω] [Algebra κ Ω], ArtinGaloisNs82 κ 2 → Prop) : Prop :=
  ∀ (κ Ω : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] (f : ArtinGaloisNs82 κ 2), 2 ≤ f.d → P κ Ω f

def PrimeBijStruct : Prop := (∀ (κ : Type) [Field κ] [IsAlgClosed κ] (N : ℕ) (f : ArtinGaloisNs82 κ N), (∀ p, Prime p → ∃ q, Prime q ∧
    (PolynomialRingsNs232 p → PolynomialRingsNs232 q) ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a) ∧ ∀ a b, IsRelPrime a b → IsRelPrime (f.pull a) (f.pull b)) ∧
  MatrixLinearNs2 fun κ Ω _ _ _ f => ∀ x : Fin 3 → Ω, AlgebraicIndependent κ x → (∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a) →
    ∃ φ : Ω →ₐ[κ] Ω, Function.Bijective φ ∧ ∀ l, Lift (f.pow l).F x (φ ^ l)
def IsPolynomialRingsNeZeroPred12 : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] m (ι : Fin 3 → MatrixLinearNs2040 κ 1) q, CoreArithmeticInjNs2 m ι q →
  (∀ G, PolynomialRingsNs232 G → (bind₁ ι G = 0 ↔ q ∣ G)) ∧
  (∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (t : Fin 2 → Ω), Transcendental κ (t 0 / t 1) → t 0 / t 1 ∈ adjoin κ (linear_recurrence_le_lem (IsConvexMeasureExistsPred2 ι t))) ∧
  (∀ ι', CoreArithmeticInjNs2 m ι' q → ∃ M : Matrix (Fin 2) (Fin 2) κ, M.det ≠ 0 ∧ ∀ t : Fin 2 → κ, IsConvexMeasureExistsPred2 ι' t = IsConvexMeasureExistsPred2 ι (M *ᵥ t)) ∧
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω], CoreArithmeticInjNs2 m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q)) ∧
  ∀ (f : ArtinGaloisNs82 κ 2) (φ : ArtinGaloisNs82 κ 1) (ι' : Fin 3 → MatrixLinearNs2040 κ 1) m' (c : κ), (∀ i, (ι' i).IsHomogeneous m') → c ≠ 0 →
    (∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) → ∀ (t t' : Fin 2 → κ) (a a' : κ), φ.matrix_linear_exists_lem_20 t' = a • φ.matrix_linear_exists_lem_20 t →
      IsConvexMeasureExistsPred2 ι t' = a' • IsConvexMeasureExistsPred2 ι t → eval (IsConvexMeasureExistsPred2 ι t) f.matrix_linear_eq_lem_128 ≠ 0 → ∃ a'' : κ, t' = a'' • t
def IsPrimeNePred2 : Prop := CombinatoricsGraphNs6 fun _ _ f => ∀ q c, Prime q → q.IsHomogeneous 3 → f.pull q ≠ C c * q ^ f.d
def IsArtinGaloisEqPred908 : Prop := CombinatoricsGraphNs6 fun _ _ f => MatrixLinearNs1334 f f.matrix_linear_eq_lem_128 → IsClosedSchemeExistsPred f ∨ MatrixLinearNs278 f
def IsFinrankExistsPred154 : Prop := MatrixLinearNs2 fun κ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → AbelianHeightsNs16 (f.pow l) x φ u → u ∈ adjoin κ (linear_recurrence_le_lem x) → MatrixLinearNs278 f
def IsArtinGaloisExistsPred328 : Prop := MatrixLinearNs2 fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  ∃ G : MatrixLinearNs2040 Ω 2, G ≠ 0 ∧ ∀ q, IsSumExistsPred2 f b q → eval x q = 0 → q ∣ G
def IsBijExistsPred2 : Prop := MatrixLinearNs2 fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  (∀ q, IsSumExistsPred2 f b q → eval x q = 0 → (∀ c ∈ coeff_eq_lem_6 q, IsAlgebraic (adjoin κ (linear_recurrence_le_lem x)) c) ∧ mvpoly_poly_eq_lem_4 κ (coeff_eq_lem_6 q) = 1) ∧
  ∀ φ : Ω →ₐ[κ] Ω, (∀ i, φ (x i) = f.matrix_linear_exists_lem_20 x i) → Function.Bijective φ → ∃ l, 0 < l ∧ ∀ q, IsSumExistsPred2 f b q → eval x q = 0 →
    q ∣ up Ω (f.pow l) (map ((φ ^ l : Ω →ₐ[κ] Ω) : Ω →+* Ω) q) ∧ ∀ c ∈ coeff_eq_lem_6 q, (φ ^ l) c ∈ adjoin κ (coeff_eq_lem_6 q)
def IsMatrixLePred6 : Prop := MatrixLinearNs2 fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ (q : MatrixLinearNs2040 Ω 2), Lift f.F x φ → Prime q → PolynomialRingsNs232 q → eval x q = 0 →
  mvpoly_poly_eq_lem_4 κ (coeff_eq_lem_6 q) = 1 → q ∣ up Ω f (map (φ : Ω →+* Ω) q) → ∀ x', f.matrix_linear_exists_lem_20 x' = f.matrix_linear_exists_lem_20 x →
    ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = x' ∧ ∀ c ∈ coeff_eq_lem_6 q, σ (φ c) = φ c
def IsConvexMeasureEqPred2 : Prop := MatrixLinearNs2 fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ u, AbelianHeightsNs16 f x φ u → ∀ y : Fin 3 → κ, Base x u (f.matrix_linear_exists_lem_20 y) → Base x u y
def IsArtinGaloisLtPred36 : Prop := MatrixLinearNs2 fun _ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → AbelianHeightsNs16 (f.pow l) x φ u → IsClosedSchemeExistsPred f
def IsArtinGaloisEqPred1398 : Prop := CombinatoricsGraphNs6 fun κ _ f => ∀ b (E : MatrixLinearNs2040 κ 2), IsSumExistsPred2 f b E → MatrixLinearNs1334 f E ∨ IsClosedSchemeExistsPred f
def IsPrimeProdMemPred : Prop := CombinatoricsGraphNs6 fun κ _ f => ∀ (T : Set (MatrixLinearNs2040 κ 2)) O E, CoreArithmeticNs930 f T O → Prime E → PolynomialRingsNs232 E → ¬ MatrixLinearNs1334 f E →
  (∀ A n u, A ∣ (∏ i ∈ Finset.range u, (f.pow i).pull E) ^ n → A ∈ T) → MatrixLinearNs278 f
def IsPrimeAbsExistsPred6 : Prop := MatrixLinearNs2 fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ E j, CoreArithmeticNs418 f p φ e N Z₂ → Prime E →
  E ∣ f.matrix_linear_eq_lem_128 → ¬ MatrixLinearNs1334 f E → ¬ N j {a | aeval (p j a) E = 0} → ∃ b, IsSumExistsPred2 f b E
def IsArtinGaloisEqPred1504 : Prop := CombinatoricsGraphNs6 fun _ _ f => ∀ kt Y, ArtinGaloisNs1262 kt → IsClosedSchemeExistsPred f → LinearRecurrenceNs12 Y → MatrixLinearNs1090 f kt Y → IsPolynomialRingsExistsPred112 kt f.d f.F ∨ MatrixLinearNs278 f
def IsMatrixLinearEqPred1306 : Prop := MatrixLinearNs2 fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ O kt Y, CoreArithmeticNs418 f p φ e N Z₂ →
  CoreArithmeticNs930 f {A | ∀ j, N j {a | aeval (p j a) A = 0}} O → ArtinGaloisNs1262 kt → LinearRecurrenceNs12 Y → MatrixLinearNs1090 f kt Y → FinrankStruct108 f Y → IsPolynomialRingsExistsPred112 kt f.d f.F
def PolynomialRingsNs1888 : Prop := CombinatoricsGraphNs6 fun κ _ f => ∀ kt b m ι q φ Y, ArtinGaloisNs1262 kt → ConvexMeasureCalculusNs f kt b m ι q φ Y → ∃ (Ω : Type) (_ : Field Ω)
  (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (h_step_hyp_28982 : Subfield Ω), ∃ m ι q φ, CoreArithmeticNs3620 f kt h_step_hyp_28982 b m ι q φ
def ArtinGaloisStruct596 : Prop := MatrixLinearNs2 fun _ Ω _ _ _ f => ∀ kt (h_step_hyp_28982 : Subfield Ω) b m ι q φ, CoreArithmeticNs3620 f kt h_step_hyp_28982 b m ι q φ → ∃ n, CoreArithmeticNs128 (comp φ n)
def IsMatrixLinearEqPred502 : Prop := MatrixLinearNs2 fun _ Ω _ _ _ f => ∀ kt (h_step_hyp_28982 : Subfield Ω) b m ι q φ n, ArtinGaloisNs1262 kt → CoreArithmeticNs3620 f kt h_step_hyp_28982 b m ι q φ →
  CoreArithmeticNs128 (comp φ n) → IsPolynomialRingsExistsPred112 kt f.d f.F

def IsArtinGaloisEqPred334 : Prop := PrimeBijStruct → IsPrimeNePred2 → IsArtinGaloisEqPred908
def IsPolynomialRingsEqPred712 : Prop := PrimeBijStruct → IsFinrankExistsPred154
def IsArtinGaloisEqPred1540 : Prop := PrimeBijStruct → IsArtinGaloisExistsPred328
def IsArtinGaloisEqPred338 : Prop := PrimeBijStruct → IsArtinGaloisExistsPred328 → IsBijExistsPred2
def IsArtinGaloisEqPred84 : Prop := PrimeBijStruct → IsMatrixLePred6 → IsConvexMeasureEqPred2
def IsArtinGaloisEqPred1458 : Prop := PrimeBijStruct → MvpolyPolyStruct118 → IsConvexMeasureEqPred2 → IsArtinGaloisLtPred36
def IsArtinGaloisEqPred1148 : Prop := PrimeBijStruct → IsBijExistsPred2 → IsArtinGaloisLtPred36 → IsArtinGaloisEqPred1398
def IsArtinGaloisEqPred12 : Prop := PrimeBijStruct → IsFinrankExistsPred154 → IsPrimeProdMemPred
def IsArtinGaloisEqPred1700 : Prop := PrimeBijStruct → IsPrimeAbsExistsPred6
def IsArtinGaloisEqPred1402 : Prop := PrimeBijStruct → IsPolynomialRingsEqPred1598 → IsFinrankExistsPred154 → IsArtinGaloisEqPred1504
def IsArtinGaloisEqPred816 : Prop := IsArtinGaloisEqPred908 → IsArtinGaloisEqPred1398 → IsPrimeProdMemPred → IsPrimeAbsExistsPred6 → IsArtinGaloisEqPred1504 → IsMatrixLinearEqPred1306
def IsMatrixLinearEqPred454 : Prop := IsPolynomialRingsNeZeroPred12 → PolynomialRingsNs1888
def IsArtinGaloisEqPred1352 : Prop := PrimeBijStruct → IsPolynomialRingsNeZeroPred12 → IsBijExistsPred2 → IsMatrixLePred6 → ArtinGaloisStruct596
def IsArtinGaloisEqPred1748 : Prop := PrimeBijStruct → IsPolynomialRingsNeZeroPred12 → IsBijExistsPred2 → IsConvexMeasureEqPred2 → IsMvpolyPolyMemPred14 → IsPolyDiffExistsPred → IsMatrixLinearEqPred502

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
