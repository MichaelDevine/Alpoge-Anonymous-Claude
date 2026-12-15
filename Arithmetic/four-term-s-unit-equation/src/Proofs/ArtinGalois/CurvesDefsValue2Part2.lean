module
public import Proofs.ArtinGalois.CurvesFinrankNcardStruct2
public import Proofs.PolynomialRings.CurvesSubadditiveTensorNormPart2
public import Proofs.WittSubspace.CurvesDefsBase
public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

open Classical in
def value_2 (O : points_2 F K) (f : K) : F := if h : f ∈ O.1 then (O.2.2 f h).choose else 0

def CoreArithmeticNs42 (F : Type) [Field F] [NumberField F] [Algebra F K] (t y : K) (g : ℕ) (H : ℝ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ DegreeLe A g ∧ B.natDegree ≤ g ∧ (∀ i j, ht ((A.coeff i).coeff j) ≤ H) ∧
    (∀ j, ht (B.coeff j) ≤ H) ∧ aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

structure Sized2 (𝓑 : CombinatoricsGraphNs10 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ) : Prop where
  polynomial_rings_mem_of_has_deriv_deriv_lem : MatrixLinearNs232 F K
  model : IsModel P 𝓑.t y
  degree : DegreeLe P g
  height_le : height_2 P ≤ H
  smooth : 𝓑.Smooth2
  integral : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l
  integral_inv : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)
  card_le : Fintype.card 𝓑.WittSubspaceNs16 ≤ g
  card_le_lem_162 : ∀ l, 𝓑.d l ≤ g
  basis : ∀ l, CoreArithmeticNs42 F 𝓑.t y g H (𝓑.ω l) ∧ CoreArithmeticNs42 F 𝓑.t y g H (𝓑.dual l)
  table : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H

def WittSubspaceSystemNs (𝓑 : CombinatoricsGraphNs10 F K) (y : K) (H : ℝ) (O : points_2 F K) : Prop := (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (value_2 O 𝓑.t) ≠ 0 ∧
  ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1 ∧ ht (value_2 O f) ≤ H

def SchemesCurvesNs390 (𝓑 : CombinatoricsGraphNs10 F K) (q : 𝓑.WittSubspaceNs16 → points_2 F K) : Prop :=
  Function.Injective (fun j => value_2 (q j) 𝓑.t) ∧ (∀ j, ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, value_2 (q j) 𝓑.t ≠ (e : ℕ)) ∧
    (Matrix.of fun j b => value_2 (q j) (𝓑.s b)).det ≠ 0

structure ArtinGaloisStruct94 {D : Derivation F K K} {ι : Type} [DecidableEq ι] (P : MatrixLinearDefsNs2 D ι) (z : CoreArithmeticNs62 P.L F)
    (O : ι → points_2 F K) : Prop where
  mem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ z.A ∧ z.val (P.x i f) = value_2 (O i) f
  const : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c
  schemes_curves_eq_lem_248 : ∀ i, ∀ a ∈ z.A, P.pd i a ∈ z.A
  inv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A

def absZmodDef_42 {L A : Type} [Field L] (z : CoreArithmeticNs62 L F) (H : MvPolynomial A L) : MvPolynomial A F :=
  ∑ β ∈ H.support, MvPolynomial.monomial β (z.val (H.coeff β))

structure ArtinGaloisStruct170 (𝓑 : CombinatoricsGraphNs10 F K) (q : 𝓑.WittSubspaceNs16 → points_2 F K) {M : Type} [DecidableEq M] (x : M → points_2 F K)
    (Γ : Finset K) {L : ℕ} (S : IsSubadditiveTensorNorm F M L) : Prop where
  deriv : ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ ∀ j : ℕ, j ≤ L → value_2 (x i) (𝓑.D^[j] f) ∈ S.V (Pi.single i (j : ℤ)) 1 0
  diff : ∀ i (c : F), (∃ l ≠ i, c = value_2 (x l) 𝓑.t) ∨ (∃ j, c = value_2 (q j) 𝓑.t) ∨
    (∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, c = (e : ℕ)) → value_2 (x i) 𝓑.t ≠ c ∧ (value_2 (x i) 𝓑.t - c)⁻¹ ∈ S.V (Pi.single i 1) 0 0
end Defs

variable (G : ℕ → ℕ)

def matrix_linear_eq_lem_1754 (g : ℕ) : ℕ := 12 * g ^ 3

def IsConvexMeasureExistsPred98 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K)
  (D : Derivation F K K) (g : ℕ) (H : ℝ), IsModel P t y → D t = 1 → DegreeLe P g → height_2 P ≤ H →
    {O : points_2 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G g ∧
    ∀ a b, CoreArithmeticNs42 F t y g H a → CoreArithmeticNs42 F t y g H b →
      (∀ f, f = a + b ∨ f = a * b ∨ f = a⁻¹ ∨ f = D a → CoreArithmeticNs42 F t y (G g) (G g * (1 + H)) f) ∧
      (a ≠ 0 → {O : points_2 F K | value_2 O a = 0 ∨
        G g * (1 + H + ht (value_2 O t) + ht (value_2 O y)) < ht (value_2 O a)}.encard ≤ G g) ∧
      (D a ≠ 0 → {O : points_2 F K | G g * (1 + H + ht (value_2 O a)) < ht (value_2 O b)}.encard ≤ G g) ∧
      ∀ O : points_2 F K, t ∈ O.1 → ht (value_2 O a) ≤ G g * (1 + H + ht (value_2 O t))

def ArtinGaloisStruct280 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K)
  (g : ℕ) (H : ℝ), MatrixLinearNs232 F K → IsModel P₀ t₀ y₀ → DegreeLe P₀ g → height_2 P₀ ≤ H →
    ∃ (𝓑 : CombinatoricsGraphNs10 F K) (P : F[X][X]) (y : K), Sized2 𝓑 P y (G g) (G g * (1 + H)) ∧
      CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) t₀ ∧ CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) y₀

def CardStruct60 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), Sized2 𝓑 P y g H → ∃ (Ξ : Finset K) (S : Finset F), Ξ.card + S.card ≤ G g ∧
    (∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) u) ∧ (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G g * (1 + H)) ∧
    ∀ (O : points_2 F K) (H' : ℝ), WittSubspaceSystemNs 𝓑 y H' O → (∀ u ∈ Ξ, value_2 O u ≠ 0) → ∀ w : AbsoluteValue F ℝ,
      (∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ u ∈ Ξ, ∀ a,
        IsInfPlaceFinPlaceLePred w (G g) (value_2 O (𝓑.s a)) (ν ^ G g * w (value_2 O (𝓑.D u / u)))) ∧
      (IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ u ∈ Ξ, w (value_2 O u) = 1 ∧ ∀ a b,
        w (value_2 O (𝓑.s a)) ≤ w (value_2 O (𝓑.D u)) ∧
          w (value_2 O (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a))) ≤ w (value_2 O (𝓑.D u)) ^ 3)

def ArtinGaloisStruct440 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (D : Derivation F K K)
  (ι : Type) [Fintype ι] [DecidableEq ι] (P : MatrixLinearDefsNs2 D ι) (O : ι → points_2 F K), (∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) →
    ∃ z, ArtinGaloisStruct94 P z O

def MvpolyPolyCardStruct4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty))
  (z : CoreArithmeticNs62 P.L F), Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q → ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.WittSubspaceNs16 → AlgebraicClosure F, (∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ D, D₀ ≤ D → D ≤ G (g + D₀) →
      MvPolynomial.aeval v (absZmodDef_42 z (mvpolyPolyDef_744 P e D)) = 0) → v = 0

def CardCoeffStruct : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty))
  (z : CoreArithmeticNs62 P.L F), Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q → ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) →
    ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ D β, ht ((absZmodDef_42 z (mvpolyPolyDef_744 P e D)).coeff β) ≤ G (g + D) * (1 + H)

def CardStruct114 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty))
  (z : CoreArithmeticNs62 P.L F), Sized2 𝓑 P₀ y g H → (∀ j, WittSubspaceSystemNs 𝓑 y H (q j)) → SchemesCurvesNs390 𝓑 q → ArtinGaloisStruct94 P z (Sum.elim q Empty.elim) →
    ∃ Γ : Finset K, Γ.card ≤ G g ∧ (∀ f ∈ Γ, CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → points_2 F K) (k D L : ℕ) (S : IsSubadditiveTensorNorm F M L),
        Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D → 4 * D ≤ L → ArtinGaloisStruct170 𝓑 q x Γ S →
          ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ β : M →₀ ℕ,
            (mvpolyPolyDerivDef_50 (fun i a => value_2 (x i) (𝓑.s a)) (absZmodDef_42 z (mvpolyPolyDef_744 P e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D))

def IsArtinGaloisLePred40 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), IsMvpolyPolyCardNeZeroPred2 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t y : K) (D : Derivation F K K)
    (g g' : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M] [Fintype φ] [DecidableEq A] [DecidableEq M]
    (P : MatrixLinearDefsNs2 D (A ⊕ M)) (q : A → points_2 F K) (Φ : φ → K) (𝒰 : Finset P.L) (S : Finset F) (T : Set (points_2 F K)),
    IsModel P₀ t y → D t = 1 → DegreeLe P₀ g → height_2 P₀ ≤ H → (∀ j, ∀ f ∈ (q j).1, D f ∈ (q j).1) →
    Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, CoreArithmeticNs42 F t y g H (Φ f)) →
    (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    G g ≤ g' → Q g' (finrank ℚ F) → G (g + N g') < T.encard →
      ∃ (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F), (∀ i, x i ∈ T ∧ (∀ f, Φ f ∈ (x i).1) ∧ ∀ f ∈ (x i).1, D f ∈ (x i).1) ∧
        ArtinGaloisStruct94 P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, z.val u ≠ 0) ∧ ∀ Ξ : M → Finset P.L, CoreArithmeticNs3920 (P.pd ∘ Sum.inr) Ξ →
          (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) →
            ConvexMeasurePermNs (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ
              (G g * (1 + H + ∑ i, (ht (value_2 (x i) t) + ht (value_2 (x i) y))) / (g' + 1) +
                max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)))

def CardStruct72 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16), Sized2 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, WittSubspaceSystemNs 𝓑 y H (q b)) → SchemesCurvesNs390 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ h_step_hyp_16826 : M → Finset P.L) (B : Set (points_2 F K)),
      n + 𝒰.card + S.card ≤ G (g + k) ∧ (∀ f, CoreArithmeticNs42 F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G (g + k) * (1 + H)) ∧ CoreArithmeticNs3920 (P.pd ∘ Sum.inr) Ξ ∧ CoreArithmeticNs3920 (P.pd ∘ Sum.inr) h_step_hyp_16826 ∧
      (∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ h_step_hyp_16826 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) ∧ B.encard ≤ G g ∧
      ∀ (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F) (E : ℝ), 0 ≤ E → (∀ i, x i ∉ B ∧ WittSubspaceSystemNs 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        ArtinGaloisStruct94 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        ConvexMeasurePermNs (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E →
        ConvexMeasurePermNs (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) h_step_hyp_16826 E →
          (∀ i, ht (value_2 (x i) 𝓑.t) ≤ G g * (1 + H₀ + E + H / (k + 1)) + G (g + k)) ∧
          (Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (combinatoricsGraphDef_376 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (combinatoricsGraphDef_376 P j a₀ i) ≠ 0 ∧ z.val (MatrixLinearNs108 P j o a₀ a₁ i) ≠ 0 ∧
            (∀ a, ht (z.val (artin_galois_eq_lem_56 P j o a₀ a i)) ≤ G g * (E + H / (k + 1)) + G (g + k)) ∧
            ∀ i' ∉ insert o (Set.range j), (i ≠ i' → z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i) ≠ z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i')) ∧
              ht (z.val (MatrixLinearNs108 P j o a₀ a₁ i) / z.val (MatrixLinearNs108 P j o a₀ a₁ i')) ≤ G g * (E + H / (k + 1)) + G (g + k)

def MatrixCardStruct2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : CombinatoricsGraphNs10 F K) (y : K)
  (H B : ℝ) (q : 𝓑.WittSubspaceNs16 → points_2 F K) (M : Type) [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M))
  (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16) (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F), MatrixLinearNs232 F K → 𝓑.Smooth2 →
    o ∉ Set.range j → genus F K + 2 * matrix_linear_eq_lem_1754 (genus F K) ^ 2 + 2 ≤ Fintype.card M → (∀ i, WittSubspaceSystemNs 𝓑 y H (x i)) →
    ArtinGaloisStruct94 P z (Sum.elim q x) → (Matrix.of fun b c => value_2 (x (j c)) (𝓑.s b)).det ≠ 0 →
    (∀ a, z.val (combinatoricsGraphDef_376 P j a o) ≠ 0) →
    (∀ i ∉ insert o (Set.range j), z.val (combinatoricsGraphDef_376 P j a₀ i) ≠ 0 ∧ z.val (MatrixLinearNs108 P j o a₀ a₁ i) ≠ 0 ∧
      (∀ a, ht (z.val (artin_galois_eq_lem_56 P j o a₀ a i)) ≤ B) ∧ ∀ i' ∉ insert o (Set.range j),
        (i ≠ i' → z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i) ≠ z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i')) ∧
          ht (z.val (MatrixLinearNs108 P j o a₀ a₁ i) / z.val (MatrixLinearNs108 P j o a₀ a₁ i')) ≤ B) →
      ∃ (P' : F[X][X]) (t' y' : K), IsModel P' t' y' ∧ DegreeLe P' (matrix_linear_eq_lem_1754 (genus F K)) ∧
        height_2 P' ≤ G (genus F K) * (1 + B)

def IsDiscrFinrankLogLePred8 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), IsMvpolyPolyCardNeZeroPred2 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g g' : ℕ), MatrixLinearNs232 F K →
    2 ≤ genus F K → IsModel P t y → DegreeLe P g → G g ≤ g' → Q g' (finrank ℚ F) →
      {O : points_2 F K | G g * (1 + height_2 P + max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|))) <
        ht (value_2 O t) + ht (value_2 O y)}.encard ≤ G (g + N g')

def IsDiscrFinrankLogLePred : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), IsMvpolyPolyCardNeZeroPred2 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g k g' : ℕ) (H E : ℝ)
    (T : Set (points_2 F K)), MatrixLinearNs232 F K → 2 ≤ genus F K → IsModel P t y → DegreeLe P g → height_2 P ≤ H →
    (∀ O ∈ T, ht (value_2 O t) ≤ H) → G (g + k) ≤ g' → Q g' (finrank ℚ F) → G (g + k + N g') < T.encard →
    H / (k + 1) + G g * max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + G (g + k) ≤ E →
      (∃ (P' : F[X][X]) (t' y' : K), IsModel P' t' y' ∧ DegreeLe P' (matrix_linear_eq_lem_1754 (genus F K)) ∧ height_2 P' ≤ E) ∧
        ∃ O ∈ T, ht (value_2 O t) + ht (value_2 O y) ≤ G g * height_2 P + E

end Corollaries.Curves
