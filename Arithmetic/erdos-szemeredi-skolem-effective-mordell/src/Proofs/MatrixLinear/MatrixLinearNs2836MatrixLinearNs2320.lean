module
public import Proofs.WittSubspace.MatrixLinearNs2836WittSubspaceLaws
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.CoreArithmetic.MatrixLinearNs768CoreArithmeticStruct370

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype Matrix

def MatrixLinearNs2320 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] [Finite τ] (k : ℕ)
  (B : τ → Matrix (Fin k) (Fin k) F), (∀ t, (B t).IsSymm) → (∀ x, (∀ t, B t *ᵥ x = 0) → x = 0) →
    ∃ N ∈ Submodule.span F (Set.range B ∪ {N | ∃ t t' C, N = B t * C * B t' - B t' * C * B t}), N.det ≠ 0

def combinatorics_graph_le_lem_16 {E τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] {g : ℕ} (B : τ → Matrix (Fin g) (Fin g) F)
    (H : E → Fin g → F) (q : τ → E × E) : F := (Matrix.of fun s t => H (q t).1 ⬝ᵥ B s *ᵥ H (q t).2).det

def IsMatrixLinearNeZeroPred64 {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) : Prop :=
  IsSubmoduleMatrixDetExistsPred2 N col ≠ 0 ∧ ∀ col' : Fin (k + 1) → κ, IsSubmoduleMatrixDetExistsPred2 N col' = 0

variable (G : ℕ → ℕ)

def IsLogHeightMatrixSumNeZeroPred : Prop := ∀ (s g : ℕ) (θ E τ F : Type) [Fintype θ] [Fintype E] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (y : θ → F) (v : τ → θ → F) (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F)
  (r : θ × E × E × θ → F), card θ + card τ ≤ s → combinatorics_graph_le_lem_16 B H ≠ 0 → (∀ a e e', ∑ c, r (a, e, e', c) * y c = 0) →
  (∀ a e e' t, y a ^ 2 * (H e ⬝ᵥ B t *ᵥ H e') = ∑ c, r (a, e, e', c) * v t c) → y ≠ 0 →
    logHeight (combinatorics_graph_le_lem_16 B H) + (2 * card τ + 1) * logHeight y ≤
      logHeight (matrix_linear_dvd_of_ideal_prime_lem y v) + card τ * logHeight r + G s * finrank ℚ F

def IsLinIndepSubmoduleMatrixLePred : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [NumberField F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E) (A : ℝ),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  IsMatrixLinearNeZeroPred64 N col → IsMvpolyPolySumNeZeroPred H ((2 * card τ - 2) * k) A →
    combinatorics_graph_le_lem_16 B H ≠ 0 ∧ 2 * logHeight (IsSubmoduleMatrixDetExistsPred2 N col) + A ≤ k * logHeight (combinatorics_graph_le_lem_16 B H) + G s * finrank ℚ F

def IsMatrixLinearEqPred1438 : Prop := IsWittSubspaceLePred94 fun N d n => G (N + d + n)

def IsMatrixLinearNeZeroPred56 (p : ℕ) {α S : Type} [Field S] (O : ValuationSubring S) (x ξ : α → S) (a : α) : Prop :=
  x a ≠ 0 ∧ ∀ b, x b / x a ∈ O ∧ (x a ^ p * ξ b - x b ^ p * ξ a) / x a ^ (2 * p) ∈ O

def IsMatrixLinearPropPred64 (s ρ b : ℕ) {ι α β γ K : Type} [Field K] [CharZero K] (w : ι → K) (θ : α → ι) (u : β → ι)
    (v : γ → ι) : Prop := ∀ (p : ℕ) [Fact p.Prime], s < p → ∀ (d : ℕ) (z : Fin d → ι → PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p),
  (∀ j, Specialises w (z j)) → ∃ c : MvPolynomial ι (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p), (∀ j, aeval (z j) c ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) S] (O : ValuationSubring S) (x : ι → S) δ a,
      Specialises w x → IsMvpolyPolyPropPred126 p (ArtinGaloisNs1256.primePrimeDef w) x δ → IsMatrixLinearNeZeroPred56 p O (x ∘ θ) (fun b => δ (X (θ b))) a →
        ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))

def WittSubspaceNs190 : Prop := ∀ (E : ArtinGaloisNs758) (s ρ b : ℕ) (ι α β γ : Type) [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (v : γ → ι) (T : E.τ → α), E.ConvexMeasureNs1988 s w →
  card α + card β + card γ + ρ + b ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
  IsMatrixLinearPropPred64 s ρ b w θ u v → ∀ (F : Type) [Field F] [NumberField F] (x : ι → F), finrank ℚ F ≤ s →
    Specialises w x → Exceptional (G s) (x ∘ θ ∘ T) ∨ logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

structure ArtinGaloisNs1996 (s : ℕ) (E : ArtinGaloisNs758) [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F] (w : ι → E.K) (a₀ : ι)
    (T : E.τ → ι) (deriv_sum_eq_of_coeff_lem : E.τ → Derivation ℚ E.K E.K) (x : ι → F) (v : E.τ → ι → F) : Prop where
  lin_indep_exists_lem : E.ConvexMeasureNs1988 s w
  one : w a₀ = 1
  free : w ∘ T = E.y
  dual : ∀ t t', deriv_sum_eq_of_coeff_lem t (E.y t') = if t = t' then 1 else 0
  mvpoly_poly_eq_lem_874 : Specialises (Sum.elim w fun q : E.τ × ι => deriv_sum_eq_of_coeff_lem q.1 (w q.2)) (Sum.elim x fun q => v q.1 q.2)

def ZetaLSeriesNs38 : Prop := ∀ (s g b k : ℕ) (𝒞 : Cone) (𝓗 : WittSubspaceLawsNs2 𝒞 g) (E : ArtinGaloisNs758) [DecidableEq E.τ] [Nonempty E.τ]
  (F : Type) [Field F] [NumberField F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) a₀ (T : E.τ → 𝒞.θ) deriv_sum_eq_of_coeff_lem (x : 𝒞.θ ⊕ 𝒞.η → F) v E₀
  (col : Fin k → E.τ × 𝓗.E), 𝓗.Sized2 s → 𝓗.CoreArithmeticNs134 → b ≤ s → 𝓗.WittSubspaceNs788 b s → finrank ℚ F ≤ s →
  ArtinGaloisNs1996 s E w (.inl a₀) (.inl ∘ T) deriv_sum_eq_of_coeff_lem x v → 𝓗.IsWittSubspaceExistsPred6 w → aeval w (𝓗.D E₀) ≠ 0 → (∃ f, aeval w (𝒞.W f) ≠ 0) →
  IsMatrixLinearNeZeroPred64 (fun e q => 𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem q.1 (w l)) e q.2) col →
  let π := IsSubmoduleMatrixDetExistsPred2 (fun e (q : E.τ × 𝓗.E) => 𝓗.derivDef_2 x a₀ (v q.1) e q.2) col
  Exceptional (G s) (x ∘ .inl ∘ T) ∨ logHeight (fun E => aeval x (𝓗.D E)) +
    (g - k) * logHeight (fun f => aeval x (𝒞.W f)) ≤ logHeight π + (g - k) * (𝒞.k₁ + 1) * logHeight (x ∘ .inl) +
      (logHeight π + logHeight (x ∘ .inl) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

def IsLogHeightDiscrFinrankLePred4 : Prop := ∀ (s : ℕ) (θ : Type) [Fintype θ] (E : ArtinGaloisNs758) [DecidableEq E.τ] (L L' : Type) [Field L]
  [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (w : θ → E.K) a₀ T deriv_sum_eq_of_coeff_lem (y : θ → L) (v : E.τ → θ → L'),
  finrank ℚ L ≤ s → ArtinGaloisNs1996 s E w a₀ T deriv_sum_eq_of_coeff_lem (algebraMap L L' ∘ y) v → Exceptional (G s) (y ∘ T) ∨
    abelianHeightsDef_280 L (matrix_linear_dvd_of_ideal_prime_lem (algebraMap L L' ∘ y) v) ≤
      (card E.τ + 1 + 1 / (s + 1 : ℝ)) * logHeight y + Real.log |(discr L : ℝ)| + G s

def IsMvpolyPolyExistsPred224 : Prop := ∀ (s : ℕ) (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (a₀ : ι), card ι ≤ s → (∀ i, Bounded2 s (ρ i)) → IsMvpolyPolyPropPred238 T ρ x → x a₀ = 1 →
  Exceptional (G s) (fun t : T => x t) ∨ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K)
    (h : AlgebraicIndependent ℚ fun t : T => w t) (deriv_sum_eq_of_coeff_lem : T → Derivation ℚ K K) (v : T → ι → F),
      ArtinGaloisNs1996 (G s) (ArtinGaloisNs758.mk K T _ h) w a₀ Subtype.val deriv_sum_eq_of_coeff_lem x v

def matrix_linear_le_lem_536 (g n : ℕ) : ℕ := 100 * (g + 1) ^ 2 * (n + 1)

def ArtinGaloisStruct670 (P : ∀ (_ _ _ : ℕ) (θ η L L' : Type) [Fintype θ] [Fintype η] [Field L] [NumberField L] [Field L'],
    (θ → L) → (θ ⊕ η → L') → Prop) : Prop :=
  ∀ (s g n b : ℕ) (𝒞 : Cone) (𝓗 : WittSubspaceLawsNs2 𝒞 g) (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀, 𝓗.Sized2 s → 𝓗.CoreArithmeticNs134 → b + n ≤ s → 𝓗.WittSubspaceNs788 b s →
    𝓗.CoreArithmeticNs3170 (matrix_linear_le_lem_536 g n) s y x a₀ E₀ → P s g n 𝒞.θ 𝒞.η L L' y x

def Below (g n C : ℕ) {θ L : Type} [Field L] [NumberField L] (y : θ → L) : Prop :=
  2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C

def CoreArithmeticNs24 : Prop := ArtinGaloisStruct670 fun s g n θ η _ _ _ _ _ _ _ y x => ∀ s', s ≤ s' → ∀ (T : Finset (θ ⊕ η))
  (ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ), (∀ t ∈ T, t.isLeft) → (∀ i, Bounded2 s' (ρ i)) → IsMvpolyPolyPropPred238 T ρ x →
    Exceptional (G s') (fun t : T => x t) ∨ Below g n (G s') y

def CoreArithmeticNs3806 : Prop := ArtinGaloisStruct670 fun s g n _ _ _ _ _ _ _ _ _ y _ => Below g n (G s) y

def PolynomialRingsNs54 : Prop := ArtinGaloisNs1256.ConvexMeasureNs2232 G ∧ ArtinGaloisNs1256.PolynomialRingsNs100 G ∧ ArtinGaloisNs1256.SchemesCurvesNs112 G ∧ ArtinGaloisNs1256.IsSumExistsPred100 G ∧
  ArtinGaloisNs1256.IsSumExistsPred88 G ∧ ArtinGaloisNs1256.IsMvpolyPolyLePred6 G

def AbelianHeightsNs214 : Prop := ∀ G G', Lift G G' → IsLogHeightMatrixSumNeZeroPred G'
def PolynomialRingsNs1836 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs54 G → V.MatrixLinearNs768.IsCoreArithmeticEqPred366 G → IsLogHeightDiscrFinrankLePred4 G'
def PolynomialRingsNs2044 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs54 G → IsMvpolyPolyExistsPred224 G'
def IsWittSubspaceEqPred478 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CoreArithmeticNs24 G → CoreArithmeticNs3806 G'

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
