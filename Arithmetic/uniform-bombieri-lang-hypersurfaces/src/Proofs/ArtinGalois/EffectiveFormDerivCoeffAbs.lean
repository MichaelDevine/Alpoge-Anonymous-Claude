import Proofs.AbelianHeights.EffectiveFormCond2
import Proofs.PolynomialRings.SmoothHypersurfacesSuppAbsLe

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module
open Filter hiding map

namespace SmoothHypersurfaces.EffectiveForm

section CMFieldProperties
variable {ι κ L : Type} [Fintype ι] [Field L] {p c : ℕ}

def deriv_coeff_abs_mem_lem {b : ℕ} (a : (Fin b → Option ι) → ℤ) : MvPolynomial ι ℤ := ∑ w, C (a w) * ∏ j, (w j).elim 1 X

def ArtinGaloisJoinNs (b : ℕ) (P : MvPolynomial ι ℤ) : Prop := ∃ a : (Fin b → Option ι) → ℤ, (∀ w, (a w).natAbs ≤ b) ∧ P = deriv_coeff_abs_mem_lem a

def Val (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ P, ArtinGaloisJoinNs b P ∧ aeval y P = t

def IsArtinGaloisExistsPred460 (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ s, s ≠ 0 ∧ Val b y s ∧ Val b y (s * t)

def WittSubspaceNs1056 (b : ℕ) (y : ι → L) (t : L) : Prop := ∃ a : Fin b → L, a ≠ 0 ∧ (∀ k, Val b y (a k)) ∧ ∑ k, a k * t ^ (k : ℕ) = 0

def WittSubspaceNs64 (E : ℕ) (τ : ι → L) : Prop := ∀ P, ArtinGaloisJoinNs E P → aeval τ P = 0 → P = 0

def ComplexAnalyticNs2 (b : ℕ) (τ : ι → L) (u : L) (v : ι → L) : Prop := ∃ R : MvPolynomial (Option ι) ℤ, ArtinGaloisJoinNs b R ∧
  aeval (fun o : Option ι => o.elim u τ) R = 0 ∧ aeval (fun o : Option ι => o.elim u τ) (pderiv none R) ≠ 0 ∧
    ∀ a, aeval (fun o : Option ι => o.elim u τ) (pderiv (some a) R) +
      v a * aeval (fun o : Option ι => o.elim u τ) (pderiv none R) = 0

def CoreArithmeticNs1474 (b : ℕ) (y : ι → L) (h h' : Fin c → κ → L) : Prop := ∀ k : Fin c → κ, ∃ N ≤ b, 0 < N ∧ ∃ Q : Fin c → L,
  (∀ j, Val b (Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j))) (Q j)) ∧ (N : L) = ∑ j, h j (k j) * Q j

def matrix_linear_eq_lem_128 (u : Fin p → L) (v : Fin p → Fin p → L) : L := (Matrix.of fun a i => v a i / u i).det

def matrix_linear_mem_of_mvpoly_poly_lem_134 (s : L) (τ u : Fin p → L) (ξ : L) : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p) → L :=
  Sum.elim (fun i => s / i.elim 1 τ) fun o => o.elim ξ⁻¹ (Sum.elim u fun i => (u i)⁻¹)

def IsArtinGaloisExistsPred86 (E b : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ c ≤ b, ∃ m ≤ b, ∃ (u : Fin c → Fin p → L)
  (v : Fin c → Fin p → Fin p → L) (ξ : Fin c → L) (f : L), WittSubspaceNs64 E τ ∧ f ≠ 0 ∧ IsArtinGaloisExistsPred460 b y f ∧ (∀ a, τ a ≠ 0 ∧ IsArtinGaloisExistsPred460 b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ matrix_linear_eq_lem_128 (u j) (v j) ≠ 0 ∧ IsArtinGaloisExistsPred460 b y (ξ j) ∧ ∀ i, IsArtinGaloisExistsPred460 b y (u j i) ∧ ComplexAnalyticNs2 b τ (u j i) fun a => v j a i) ∧
  CoreArithmeticNs1474 b (fun _ : Unit => (0 : L)) (fun j (i : Option (Fin p)) => matrix_linear_eq_lem_128 (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  CoreArithmeticNs1474 b y (fun j => matrix_linear_mem_of_mvpoly_poly_lem_134 ((matrix_linear_eq_lem_128 (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

def IsMatrixCoeffMvpolyExistsPred {n : ℕ} (E b : ℕ) (F : MvPolynomial (Fin n) L) (y : ι → L) : Prop := ∃ p ≤ b, ∃ τ : Fin p → L,
  IsArtinGaloisExistsPred86 E b y τ ∧ ∃ g g' : Matrix (Fin n) (Fin n) L, g * g' = 1 ∧ (∀ i j, WittSubspaceNs1056 b y (g i j)) ∧
    ∀ α, WittSubspaceNs1056 b τ ((subst g F).coeff α)

end CMFieldProperties

abbrev MatrixLinearNs1568 (n d N : ℕ) : Type := (Fin d → Fin n) ⊕ (Fin n × Fin n) × (Fin N → Option (Fin n))

section
variable {n d N : ℕ} {A : Type} [CommRing A]

def mvpolyPolySumDef_66 (y : MatrixLinearNs1568 n d N → A) : MvPolynomial (Fin n) A := ∑ w : Fin d → Fin n, C (y (.inl w)) * ∏ j, X (w j)

def mvpolyPolySumDef_22 (y : MatrixLinearNs1568 n d N → A) (i j : Fin n) : MvPolynomial (Fin n) A :=
  ∑ w : Fin N → Option (Fin n), C (y (.inr ((i, j), w))) * ∏ k, (w k).elim 1 X

def ArtinGaloisNs1422 (y : MatrixLinearNs1568 n d N → A) : Prop := ∀ i, X i ^ N = ∑ j, mvpolyPolySumDef_22 y i j * pderiv j (mvpolyPolySumDef_66 y)
end

def LinearRecurrenceNatNs8 (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, P σ (c σ)

def IsComputableEqPred14 : Prop := ∀ f g : ℕ → ℕ, (Primrec f → Primrec g → (Primrec fun σ => f σ + g σ) ∧ (Primrec fun σ => f σ * g σ) ∧
    (Primrec fun σ => f σ ^ g σ) ∧ Primrec fun σ => (f σ).factorial) ∧ (Computable f → Computable g →
  (Computable fun σ => f σ + g σ) ∧ (Computable fun σ => f σ * g σ) ∧ (Computable fun σ => f σ ^ g σ) ∧
    Computable fun σ => (f σ).factorial)

def MvpolyPolyCardStruct76 : Prop := ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι ℤ) (b : ℕ),
  (P.totalDegree ≤ b → (∀ α, (P.coeff α).natAbs ≤ b) → ArtinGaloisJoinNs b P) ∧ (∀ᶠ b' in atTop, ArtinGaloisJoinNs b' P) ∧ (ArtinGaloisJoinNs b P →
    (∀ b', b ≤ b' → ArtinGaloisJoinNs b' P) ∧ P.totalDegree ≤ b ∧ ∑ α ∈ P.support, (P.coeff α).natAbs ≤ b * (Fintype.card ι + 1) ^ b)

def Sized2 : Prop := ∀ (ι L : Type) [Fintype ι] [Field L] [CharZero L] (y : ι → L) (t : L),
  (t ∈ IntermediateField.adjoin ℚ (Set.range y) → ∀ᶠ b in atTop, IsArtinGaloisExistsPred460 b y t) ∧
  (IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) t → (∀ᶠ b in atTop, WittSubspaceNs1056 b y t) ∧
    ∀ [DecidableEq ι] (D : ι → Derivation ℚ L L), (∀ a i, D a (y i) = if a = i then 1 else 0) →
      ∀ᶠ b in atTop, ComplexAnalyticNs2 b y t fun a => D a t)

def HeightTransfer : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E b p : ℕ) (y : ι → K),
  (∀ t, WittSubspaceNs1056 b (φ ∘ y) (φ t) ↔ WittSubspaceNs1056 b y t) ∧ ∀ τ' : Fin p → L, IsArtinGaloisExistsPred86 E b (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ IsArtinGaloisExistsPred86 E b y τ

def CardStruct32 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Field L] [CharZero L] (b c : ℕ) (y : ι → L) (h h' : Fin c → κ → L)
  (w : AbsoluteValue L ℝ), CoreArithmeticNs1474 b y h h' → (∀ i, w (y i) ≤ 1) →
  (IsNonarchimedean w → ∃ j, ∀ k, w (h' j k) ≤ 1 → w (b.factorial : L) ≤ w (h j k)) ∧
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → ∃ j, ∀ k, w (h' j k) ≤ 1 →
      1 ≤ (c * b * (Fintype.card ι + 2 * c + 1) ^ b + 1 : ℕ) * w (h j k))

def ValStruct66 : Prop := ∀ (ι κ L : Type) [Fintype ι] [Finite κ] [Field L] [CharZero L] (c : ℕ) (y : ι → L)
  (h h' : Fin c → κ → L), (∀ O : ValuationSubring L, Over ℚ O → (∀ i, y i ∈ O) →
    ∃ j, ∀ k, h' j k ∈ O → 1 ≤ O.valuation (h j k)) → ∀ᶠ b in atTop, CoreArithmeticNs1474 b y h h'

def ConvexMeasureNs20 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K) (f : K),
  AlgebraicIndependent ℚ τ → (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * mvpoly_poly_eq_lem τ i * ρ ^ m ∈ O) →
  ∃ (c : ℕ) (u : Fin c → Fin p → K) (ξ : Fin c → K) (D : Fin c → Fin p → Derivation ℚ K K),
    (∀ j, ξ j ≠ 0 ∧ matrix_linear_eq_lem_128 (u j) (fun a i => D j a (u j i)) ≠ 0 ∧ (∀ a i, D j a (τ i) = if a = i then 1 else 0) ∧
      ∀ i, u j i ∈ IntermediateField.adjoin ℚ (Set.range τ)) ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ j, ξ j ∈ O ∧
      (∀ i, f * mvpoly_poly_eq_lem τ i / (matrix_linear_eq_lem_128 (u j) (fun a i => D j a (u j i)) * ξ j) ^ m ∈ O) ∧
        ((∀ i, y i ∈ O) → O.valuation (ξ j) < 1 ∨ ∀ i, O.valuation (u j i) = 1)

def ValAbsStruct6 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (f : K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O →
    ∃ ρ, Frame ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * mvpoly_poly_eq_lem τ i * ρ ^ m ∈ O) →
      ∀ᶠ b in atTop, ∀ E, IsArtinGaloisExistsPred86 E b y τ

def IsMvpolyPolyInjExistsPred4 : Prop := ∀ (n d N : ℕ) (A : Type) [CommRing A], (∀ y : MatrixLinearNs1568 n d N → A, (mvpolyPolySumDef_66 y).IsHomogeneous d ∧
    (ArtinGaloisNs1422 y → IsSmoothForm (mvpolyPolySumDef_66 y)) ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B), mvpolyPolySumDef_66 (φ ∘ y) = map φ (mvpolyPolySumDef_66 y) ∧
      (ArtinGaloisNs1422 y → ArtinGaloisNs1422 (φ ∘ y)) ∧ (Function.Injective φ → ArtinGaloisNs1422 (φ ∘ y) → ArtinGaloisNs1422 y)) ∧
  ∀ (F : MvPolynomial (Fin n) A) (G : Fin n → Fin n → MvPolynomial (Fin n) A), F.IsHomogeneous d →
    (∀ i j, (G i j).totalDegree ≤ N) → ∃ y : MatrixLinearNs1568 n d N → A, mvpolyPolySumDef_66 y = F ∧ mvpolyPolySumDef_22 y = G

def CompleteVarieties : Prop := ∀ (n d N : ℕ) (y : MatrixLinearNs1568 n d N → ℂ), 3 ≤ d → ArtinGaloisNs1422 y → ∀ᶠ b in atTop, ∀ E, IsMatrixCoeffMvpolyExistsPred E b (mvpolyPolySumDef_66 y) y

def ArtinGaloisNs50 : Prop := ∀ E : ℕ → ℕ, Primrec E → LinearRecurrenceNatNs8 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ N ≤ σ, ∀ y : MatrixLinearNs1568 n d N → ℂ,
  3 ≤ d → ArtinGaloisNs1422 y → ∃ b ≤ c, IsMatrixCoeffMvpolyExistsPred (E b) b (mvpolyPolySumDef_66 y) y

def AbelianHeightsNs158 : Prop := ∀ (b : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (τ : ι → K) (u : K) (v : ι → K),
  ComplexAnalyticNs2 b τ u v → Height.logHeight₁ u ≤ b * ∑ a, Height.logHeight₁ (τ a) + finrank ℚ K * (b * (Fintype.card ι + 4))

def IsLogHeightDiscrFinrankExistsPred8 : Prop := ∃ E : ℕ → ℕ, Primrec E ∧ LinearRecurrenceNatNs8 fun σ c => ∀ (b p N : ℕ) (ι K : Type) [Fintype ι] [Field K]
  [NumberField K] (y : ι → K) (τ : Fin p → K), b ≤ σ → p ≤ b → 0 < N → IsArtinGaloisExistsPred86 (E b) b y τ →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ (2 * finrank ℚ K) ^ c * (1 + Real.log N + Real.log |(discr K : ℝ)|)

def IsMvpolyPolyIdealExistsPred150 : Prop := ∀ (n e : ℕ) (L : Type) [Field L] (P : Fin n → MvPolynomial (Fin n) L), 0 < e →
  (∀ j, (P j).IsHomogeneous e) → (∀ i, ∃ k : ℕ, X i ^ k ∈ Ideal.span (Set.range P)) →
    ∀ i, X i ^ (n * e + 1) ^ n ∈ Ideal.span (Set.range P)

def IsCoeffNormExistsPred : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∃ e : PolynomialRingsNs1714 n d, e.N ≤ c ∧ d ≤ e.N ∧
  (∀ l i j, (e.G l i j).IsHomogeneous (e.N - (d - 1))) ∧ ∀ (F : MatrixLinearNs2040 n) (H : ℝ), 1 ≤ H → (∀ α, ‖F.coeff α‖ ≤ H) →
    ∀ l, ‖val F (e.φ l)‖ ≤ c * H ^ c ∧ ∀ i j β, ‖val F ((e.G l i j).coeff β)‖ ≤ c * H ^ c

def IsDiscrFinrankCoeffExistsPred : Prop := ∀ (n d N : ℕ) (e : PolynomialRingsNs1714 n d) (K : Type) [Field K] [CharZero K] (F : MvPolynomial (Fin n) K), 0 < d →
  0 < N → (∀ l i j, (e.G l i j).totalDegree ≤ e.N) → F.IsHomogeneous d → AbsStruct18 N F → ∃ y : MatrixLinearNs1568 n d e.N → K,
    mvpolyPolySumDef_66 y = F ∧ ArtinGaloisNs1422 y ∧ ∀ O : ValuationSubring K, O.valuation ((N * d : ℕ) : K) = 1 → ∀ i, y i ∈ O

def IsMvpolyPolyCardExistsPred10 (c r : ℕ) (H : ℝ) : ℝ := (2 * H) ^ (2 * r) ^ c

def IsLogExpLePred10 : Prop := ∀ (c c' r r' k : ℕ) (H H' : ℝ), 1 ≤ r → 1 ≤ H → H ≤ IsMvpolyPolyCardExistsPred10 c r H ∧ (k : ℝ) ≤ IsMvpolyPolyCardExistsPred10 k r H ∧
  (c ≤ c' → r ≤ r' → H ≤ H' → IsMvpolyPolyCardExistsPred10 c r H ≤ IsMvpolyPolyCardExistsPred10 c' r' H') ∧ IsMvpolyPolyCardExistsPred10 c r H * IsMvpolyPolyCardExistsPred10 c' r H ≤ IsMvpolyPolyCardExistsPred10 (c + c' + 1) r H ∧
  IsMvpolyPolyCardExistsPred10 c r H ^ k ≤ IsMvpolyPolyCardExistsPred10 (c + k) r H ∧ IsMvpolyPolyCardExistsPred10 c r H ^ r ≤ IsMvpolyPolyCardExistsPred10 (c + 1) r H ∧
  (r' ≤ k * r → IsMvpolyPolyCardExistsPred10 c r' (IsMvpolyPolyCardExistsPred10 c' r H) ≤ IsMvpolyPolyCardExistsPred10 (c * (k + 1) + c' + 1) r H ∧ (r'.factorial : ℝ) ≤ IsMvpolyPolyCardExistsPred10 (2 * k + 2) r H) ∧
  Real.exp ((2 * r) ^ c * (1 + Real.log H)) ≤ IsMvpolyPolyCardExistsPred10 (c + 1) r H ∧ r * Real.log (IsMvpolyPolyCardExistsPred10 c r H) ≤ (2 * r) ^ (c + 1) * (1 + Real.log H)

def IsFinrankLePred30 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ b ≤ σ, ∀ p ≤ σ, ∀ (L : Type) [Field L] [NumberField L] (a : Fin p → L) (y : L)
  (H : ℝ), 1 ≤ H → (∀ i, PolynomialRingsNs10 H (a i)) → WittSubspaceNs1056 b a y → PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ L) H) y

def IsDiscrFinrankAbsEqZeroPred : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → AbsStruct18 N F →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin n) L), finrank ℚ L ≤ c * finrank ℚ K ∧
      ∀ α, PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val (map (algebraMap K L) F)).coeff α)

def IsMvpolyPolyFinrankExistsPred56 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 2 ≤ d → ∀ (L : Type) [Field L] [NumberField L]
  (F : MvPolynomial (Fin n) L) (H : ℝ), 1 ≤ H → F.IsHomogeneous d → IsSmoothForm F → (∀ α, PolynomialRingsNs10 H (F.coeff α)) →
    ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ L) H ∧ ∀ (L' : Type) [Field L'] [Algebra L L'],
      ArtinGaloisNs2378 d D (IsMvpolyPolyCardExistsPred10 c (finrank ℚ L) H) (map (algebraMap L L') (C ((b : L) ^ d) * F))

def IsMatrixCoeffNormLePred : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, ∀ (F : MatrixLinearNs2040 n) (H : ℝ), F.IsHomogeneous d → 1 ≤ H →
  (∀ g : GL (Fin n) ℂ, 3 ≤ d → IsCoreArithmeticExistsPred14 d H F → IsCoreArithmeticExistsPred14 d H (subst g.val F) → ∀ i j, ‖g.val i j‖ ≤ c * H ^ 2) ∧
    ∀ (g : Matrix (Fin n) (Fin n) ℂ) (B : ℝ), (∀ α, ‖F.coeff α‖ ≤ H) → 1 ≤ B → (∀ i j, ‖g i j‖ ≤ B) →
      ∀ α, ‖(subst g F).coeff α‖ ≤ c * H * B ^ d

def IsFinrankNormAbsExistsPred : Prop := ∀ (m : ℕ) (M V : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Q : M →+ V), finrank ℤ M = m → (∀ x, x ≠ 0 → 1 ≤ ‖Q x‖) →
    ∃ b : Basis (Fin m) ℤ M, ∀ x j, |(b.repr x j : ℝ)| ≤ (6 * m + 13) ^ m * ‖Q x‖

def IsGaloisFinrankValExistsPred : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ n ≤ σ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois ℚ L] (g : GL (Fin n) L) (b N : ℕ) (B : ℝ), 0 < b → 0 < N →
  (∀ (s : L ≃ₐ[K] L) i j, IsIntegral ℤ ((b : L) * ((g⁻¹).val * g.val.map s) i j) ∧
    ∀ ι : L →+* ℂ, ‖ι (((g⁻¹).val * g.val.map s) i j)‖ ≤ B) →
  (∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) →
    ∃ γ : GL (Fin n) K, ∀ i j,
      PolynomialRingsNs56 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) 1 * finrank ℚ L ^ 4 * b * N * |(discr K : ℝ)| * B)
        (((g⁻¹).val * γ.val.map (algebraMap K L)) i j)

def IsPrimeSpectrumDiscrFinrankExistsPred : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ n ≤ σ, ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → GL (Fin n) K), (∀ v ∉ S, g v = 1) →
    ∃ (γ : GL (Fin n) K) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) |(discr K : ℝ)| ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      v.valuation K (((g v)⁻¹ * γ).val i j) ≤ 1 ∧ v.valuation K ((b : K) * (γ⁻¹ * g v).val i j) ≤ 1

def IsDiscrFinrankCoeffExistsPred2 : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ n ≤ σ, ∀ d ≤ σ, 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → AbsStruct18 N F →
    ∃ g : GL (Fin n) K, ∀ α, PolynomialRingsNs56 (IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α)

def LogHeightFinrankExpStruct : Prop := ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset K, (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * B) ∧ ∀ x : K, Height.logHeight₁ x ≤ B → x ∈ T

structure PolynomialRingsStruct118 : Prop where
  C0 : IsComputableEqPred14
  C1 : MvpolyPolyCardStruct76
  ArtinGaloisNs674 : MvpolyPolyCardStruct76 → Sized2
  MatrixLinearNs1582 : HeightTransfer
  PolynomialRingsNs1868 : MvpolyPolyCardStruct76 → CardStruct32
  PolynomialRingsNs2338 : MvpolyPolyCardStruct76 → ValStruct66
  PolynomialRingsNs2174 : Sized2 → ValStruct66 → ConvexMeasureNs20 → ValAbsStruct6
  ArtinGaloisNs1898 : IsMvpolyPolyInjExistsPred4
  ArtinGaloisNs714 : IsMvpolyPolyEqPred100 → PolynomialRingsNs368 → Sized2 → HeightTransfer → ValAbsStruct6 → IsMvpolyPolyInjExistsPred4 → CompleteVarieties
  CoreArithmeticNs2540 : MvpolyPolyCardStruct76 → AbelianHeightsNs158
  CoreArithmeticNs646 : IsLogExpLePred10
  D1 : IsMvpolyPolyIdealExistsPred150
  D2 : IsComputableEqPred14 → IsMvpolyPolyIdealExistsPred150 → IsCoeffNormExistsPred
  MatrixLinearNs238 : IsMvpolyPolyEqPred100 → IsMvpolyPolyCoeffIffPred12 → IsMvpolyPolyInjExistsPred4 → IsDiscrFinrankCoeffExistsPred
  PolynomialRingsNs1000 : IsComputableEqPred14 → IsLogExpLePred10 → MvpolyPolyCardStruct76 → IsFinrankLePred30
  CoreArithmeticNs3312 : IsComputableEqPred14 → IsLogExpLePred10 → IsMvpolyPolyEqPred100 → LogHeightFinrankLogStruct → HeightTransfer → IsMvpolyPolyInjExistsPred4 → ArtinGaloisNs50 → IsLogHeightDiscrFinrankExistsPred8 → IsCoeffNormExistsPred → IsDiscrFinrankCoeffExistsPred → IsFinrankLePred30 → IsDiscrFinrankAbsEqZeroPred
  PolynomialRingsNs1746 : IsComputableEqPred14 → IsLogExpLePred10 → IsCoeffNormExistsPred → IsMvpolyPolyEqPred100 → PrimeSpectrumIdealValStruct2 → IsMvpolyPolyFinrankExistsPred56
  PolynomialRingsNs148 : IsComputableEqPred14 → IsMvpolyPolyEqPred100 → IsMatrixCoeffNormLePred
  ArtinGaloisNs1332 : IsFinrankNormAbsExistsPred
  ArtinGaloisNs1950 : IsComputableEqPred14 → IsLogExpLePred10 → PrimeSpectrumIdealValStruct2 → IsFinrankNormAbsExistsPred → WittSubspaceNs276 → NormAbsStruct2 → IsGaloisFinrankValExistsPred
  val_fld_1580 : IsComputableEqPred14 → IsLogExpLePred10 → IsPrimeSpectrumDiscrFinrankExistsPred
  PolynomialRingsNs1100 : IsComputableEqPred14 → IsLogExpLePred10 → IsMvpolyPolyEqPred100 → PrimeSpectrumIdealValStruct2 → LogHeightFinrankLogStruct → IsMvpolyPolyFinrankExistsPred56 → IsMvpolyPolyCoeffLePred22 → IsMatrixCoeffNormLePred → IsGaloisFinrankValExistsPred → IsDiscrFinrankAbsEqZeroPred → IsDiscrFinrankCoeffExistsPred2
  val_fld_6230 : IsComputableEqPred14 → IsLogExpLePred10 → IsMvpolyPolyEqPred100 → PrimeSpectrumIdealValStruct2 → LogHeightFinrankLogStruct → IsDiscrFinrankCoeffExistsPred2 → IsMvpolyPolyPrimeSpectrumExistsPred
  PolynomialRingsNs1610 : IsComputableEqPred14 → IsLogExpLePred10 → IsMvpolyPolyEqPred100 → PrimeSpectrumIdealValStruct2 → IsMvpolyPolyFinrankExistsPred56 → IsMvpolyPolyCoeffLePred22 → IsMatrixCoeffNormLePred → IsFinrankNormAbsExistsPred → IsDiscrFinrankCoeffExistsPred2 → MatrixLinearNs1456
  AbelianHeightsNs376 : IsComputableEqPred14 → IsLogExpLePred10 → IsPolynomialRingsEqPred1062 → IsMvpolyPolyEqPred100 → IsMvpolyPolyCoeffIffPred12 → PrimeSpectrumIdealValStruct2 → LogHeightFinrankLogStruct → IsPrimeSpectrumDiscrFinrankExistsPred → IsDiscrFinrankCoeffExistsPred2 → Szpiro
  CoreArithmeticNs1336 : LogHeightFinrankLogStruct → LogHeightFinrankExpStruct
  PolynomialRingsNs440 : IsComputableEqPred14 → LogHeightFinrankExpStruct → Szpiro → Count2

end SmoothHypersurfaces.EffectiveForm
