module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs858
def polynomialRingsDef_126 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.MatrixLinearNs768.coreArithmeticDef_2840
def mvpolyPolyDef_968 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.MatrixLinearNs768.coreArithmeticDef_2614
end Arithmetic2.PolynomialRingsNs858

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.PolynomialRingsNs264

def IsMvpolyPolyLogHeightEqPred2 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsWittSubspaceLePred192 g P T m k f → (∀ i, P.IsSumProdExistsPred2 m k (f i)) →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def PolynomialRingsNs2212 (E : ArtinGaloisNs758) (O : ValuationSubring E.K) (L : Set E.K) (g : ℕ) {ι : Type} (ξ : ι → E.K)
    (R : Subalgebra ℚ E.K) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ L, AlgOfSize g E.y s → s ∈ O → s ∈ R) ∧
    ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
      (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ L, AlgOfSize g E.y s → IsIntegral R (D s / s)

def PolynomialRingsStruct430 : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → v (d q / q) ≤ 1 → ∀ x : K, v (d x / x) ≤ 1
def PolynomialRingsStruct314 (Q : ∀ (K : Type) [Field K] [CharZero K], Subalgebra ℚ K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) (D : Derivation ℚ K K) (H x : K) (N : ℕ), Q K R → R.FG →
    (∀ r ∈ R, IsIntegral R (D r)) → H ∈ R → H ≠ 0 → IsIntegral R (D H / H) → IsAlgebraic R x →
      IsIntegral R (H ^ N * (D x / x)) → IsIntegral R (D x / x)
def IsPolynomialRingsEqPred6 (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) : Prop :=
  (⊤ : IntermediateField ℚ K).FG ∧ ∀ x : K, IsAlgebraic R x

variable (G : ℕ → ℕ)

def IsPolynomialRingsEqPred308 : Prop := IsMvpolyPolyLogHeightEqPred2 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def IsPolynomialRingsEqPred1520 : Prop := IsMvpolyPolyLogHeightEqPred2 (wittSubspaceDef_390 G) fun g m d L => m * (L / d) + G (g + d)
def IsPolynomialRingsEqPred1304 : Prop :=
  IsWittSubspacePropPred18 (fun _ P m f => ∀ i, P.IsSumProdExistsPred2 m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def IsPolynomialRingsEqPred448 : Prop :=
  IsWittSubspacePropPred18 (fun _ P m f => ∀ i, P.IsSumProdExistsPred2 m 0 (f i)) G (wittSubspaceDef_390 G) fun g d L => G g * (L / d) + G (g + d)
def IsPolynomialRingsEqPred1172 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  IsWittSubspaceLePred70 g P T → (∀ i, P.IsSumProdExistsPred2 m k (f i)) → CoreArithmeticNs2054 (G g) P m k f

def ArtinGaloisStruct396 : Prop := ∀ (E : ArtinGaloisNs758) (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ] (c : γ → E.K)
  (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.ConvexMeasureNs1988 g c → PolynomialRingsNs2212 E O (gen c) (G g) ξ R →
    ∃ R', PolynomialRingsNs2212 E O {x | IsAlgebraic (gen c) x} g ξ R'
def IsAbsExistsPred310 : Prop := ∀ (E : ArtinGaloisNs758) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ]
  (c : Option γ → E.K) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.ConvexMeasureNs1988 g c →
    Transcendental (gen (c ∘ some)) (c none) → PolynomialRingsNs2212 E O {x | IsAlgebraic (gen (c ∘ some)) x} (G g) ξ R →
      ∃ α R', IsAlgebraic (gen (c ∘ some)) α ∧ AlgOfSize (G g) E.y (c none - α) ∧
        PolynomialRingsNs2212 E O (gen c) g (fun o : Option ι => o.elim (c none - α) ξ) R'
def IsCardExistsPred66 : Prop := ∀ (E : ArtinGaloisNs758) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ),
  (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    ∃ (ι : Type) (_ : Finite ι) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), IsTranscendenceBasis ℚ ξ ∧
      (∀ j, AlgOfSize (G g) E.y (ξ j)) ∧ PolynomialRingsNs2212 E O Set.univ g ξ R
def IsCardValNeZeroPred : Prop := ∀ (E : ArtinGaloisNs758) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (A : Set E.K) (h u s s' : E.K)
  (N : ℕ) (D : Derivation ℚ E.K E.K), (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    (∀ a ∈ insert h A, AlgOfSize g E.y a ∧ a ∈ O) → h ≠ 0 → O.valuation s = 1 → O.valuation s' = 1 →
    (∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ Algebra.adjoin ℚ A) →
      IsPolynomialRingsPropPred6 E O False D Set.univ (G g) → D u / u ∈ O

def IsPolynomialRingsEqPred1374 : Prop := MatrixLinearNs2526.MvpolyPolyPrimeStruct40 → PolynomialRingsStruct430 → PolynomialRingsStruct314 IsPolynomialRingsEqPred6
def IsPolynomialRingsEqPred968 : Prop := PolynomialRingsStruct314 IsPolynomialRingsEqPred6 → PolynomialRingsStruct314 fun _ _ _ _ => True
def PolynomialRingsNs2308 : Prop := (PolynomialRingsStruct314 fun _ _ _ _ => True) → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G →
  ArtinGaloisNs2460 G → ArtinGaloisStruct396 G'
def IsPolynomialRingsEqPred462 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → IsProdExistsPred18 G → IsAbsExistsPred310 G'
def IsPolynomialRingsEqPred846 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → ArtinGaloisStruct396 G → IsAbsExistsPred310 G → IsCardExistsPred66 G'
def IsPolynomialRingsEqPred1278 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → (PolynomialRingsStruct314 fun _ _ _ _ => True) →
  ∀ G, IsCardExistsPred66 G → IsCardValNeZeroPred G
def IsPolynomialRingsEqPred1596 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  NcardAbsStruct10 G → IsAbsMemPred12 G → IsCardValNeZeroPred G → IsPolynomialRingsEqPred1172 G'
def IsPolynomialRingsLePred92 : Prop := ∀ G L G', Lift G G' → (∀ b, L b ≤ G b) → IsPolynomialRingsEqPred1172 G →
  (IsWittSubspaceEqPred666 L → IsPolynomialRingsEqPred308 G') ∧ (IsMvpolyPolyLogHeightLePred6 L → IsPolynomialRingsEqPred1520 G') ∧
    (LangVojtaWith L → IsPolynomialRingsEqPred1304 G') ∧ (IsWittSubspaceEqPred1030 L → IsPolynomialRingsEqPred448 G')

structure CoreArithmeticStruct526 : Prop where
  pole : MatrixLinearNs2526.MvpolyPolyPrimeStruct40
  dual : MatrixLinearNs2526.PolynomialRingsStruct130
  ext : MatrixLinearNs2526.PolynomialRingsStruct226
  combinatorics_graph_eq_lem_5172 : IsPolynomialRingsEqPred992
  root : PolynomialRingsNs330
  minpoly : IsPolynomialRingsEqPred382
  factor : IsPolynomialRingsEqPred638
  core_arithmetic_prop_lem_1492 : ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsPolyCoeffNatDegNeZeroPred4 G → ArtinGaloisNs2460 G → IsAbsMemPred12 G'
  prime_eq_of_computable_lem_2 : IsComputableEqPred2

structure WittSubspaceNs1034 : Prop where
  place : PolynomialRingsStruct430
  finite : IsPolynomialRingsEqPred1374
  pole : IsPolynomialRingsEqPred968
  core_arithmetic_prop_lem_1492 : PolynomialRingsNs2308
  simple : IsPolynomialRingsEqPred462
  model : IsPolynomialRingsEqPred846
  unit : IsPolynomialRingsEqPred1278
  val_fld_4574 : IsPolynomialRingsEqPred1596
  core_arithmetic_eq_lem_2052 : IsPolynomialRingsLePred92

variable {G} in
theorem core_arithmetic_prop_lem_3766 (k : CoreArithmeticStruct526) (s : WittSubspaceNs1034) (h₀ : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs3494 G PolynomialRingsNs10.CoreArithmeticNs134) :
    CoreArithmeticNs3494 (jump (jump G))^[99 ^ 1] IsPolynomialRingsEqPred1172 := by
  replace witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs3494 G^[99 ^ 0] PolynomialRingsNs10.CoreArithmeticNs134 := witt_subspace_eq_of_mvpoly_poly_lem_350
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have polynomial_rings_exists_of_coeff_lem_6 := s.pole (s.finite k.pole s.place)
  have ce := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => k.combinatorics_graph_eq_lem_5172 _ _ h
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => k.root _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have polynomial_rings_eq_lem := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => k.minpoly _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have fa := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => k.factor _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (convexMeasureDef_652.at h₀ 1)
  have al := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.core_arithmetic_prop_lem_1492 polynomial_rings_exists_of_coeff_lem_6 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (ce.at h₀ 1) (polynomial_rings_eq_lem.at h₀ 1)
  have sum_eq_lem_636 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => s.simple _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have mvpolyPolyDef_182 := h₁.core_arithmetic_eq_lem_1572 fun _ h => s.model _ _ h ((witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((sum_eq_lem_636.next h₀).at h₁ 0)
  have matrixLinearDef_184 := h₁.core_arithmetic_eq_lem_1572 fun _ h => k.core_arithmetic_prop_lem_1492 _ _ h ((witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀).at h₁ 0) ((convexMeasureDef_652.next h₀).at h₁ 0)
    ((polynomial_rings_eq_lem.next h₀).at h₁ 0)
  exact h₂.core_arithmetic_eq_lem_22326 0 fun _ h => s.val_fld_4574 k.dual k.ext _ _ h (((witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀).next h₁).at h₂ 0)
    (((ce.next h₀).next h₁).at h₂ 0) (matrixLinearDef_184.at h₂ 0) (s.unit k.dual k.ext polynomial_rings_exists_of_coeff_lem_6 _ (mvpolyPolyDef_182.at h₂ 0))

variable {G} in
theorem core_arithmetic_prop_lem_260 (k : CoreArithmeticStruct526) (s : WittSubspaceNs1034) (h₀ : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs3494 G PolynomialRingsNs10.CoreArithmeticNs134) : IsPolynomialRingsEqPred1172 (jump^[3] G) ∧
    (IsWittSubspaceEqPred666 (jump G) → IsPolynomialRingsEqPred308 (jump^[3] G)) ∧ (IsMvpolyPolyLogHeightLePred6 (jump G) → IsPolynomialRingsEqPred1520 (jump^[3] G)) ∧
    (LangVojtaWith (jump G) → IsPolynomialRingsEqPred1304 (jump^[3] G)) ∧
    (IsWittSubspaceEqPred1030 (jump G) → IsPolynomialRingsEqPred448 (jump^[3] G)) := by
  have fr := core_arithmetic_prop_lem_3766 k s h₀ witt_subspace_eq_of_mvpoly_poly_lem_350
  have three : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[3] G = f (f (f G)) := fun _ => rfl
  rw [three]
  have h₁ := h₀.jump
  have low := h₁.core_arithmetic_le_lem_3312
  have h₂ := h₁.jump
  generalize jump (jump G) = H at fr low h₂
  exact ⟨fr _ (h₂.core_arithmetic_le_lem_926 (by norm_num)),
    s.core_arithmetic_eq_lem_2052 _ _ _ (h₂.core_arithmetic_le_lem_572 1 (h₂.core_arithmetic_le_lem_926 (by norm_num)))
      (fun b => (low b).trans (h₂.discr_log_abs_le_lem_54 (i := 0) (by norm_num) b)) (fr.at h₂ 1)⟩

def ExplicitInequalities : Prop := (Computable polynomialRingsDef_126 ∧ IsPolynomialRingsEqPred1172 polynomialRingsDef_126 ∧ IsPolynomialRingsEqPred308 polynomialRingsDef_126 ∧ IsPolynomialRingsEqPred1304 polynomialRingsDef_126) ∧
  Computable mvpolyPolyDef_968 ∧ IsPolynomialRingsEqPred1520 mvpolyPolyDef_968 ∧ IsPolynomialRingsEqPred448 mvpolyPolyDef_968

theorem core_arithmetic_prop_lem_242 (k : CoreArithmeticStruct526) (s : WittSubspaceNs1034) (weak : IsWittSubspaceEqPred4) (core_arithmetic_eq_lem_20108 : PolynomialRingsNs264.MatrixLinearNs1664) (w : IsComputableEqPred30) (e : IsComputableEqPred54) :
    ExplicitInequalities := by
  have three : ∀ {H : ℕ → ℕ}, Computable H → Computable (jump^[3] H) := fun h =>
    k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ h))
  have a := core_arithmetic_prop_lem_260 k s w.1 fun _ h => (w.2.2 _ h).core_arithmetic_eq_lem_13418.1
  have b := core_arithmetic_prop_lem_260 k s e.1 fun _ h => (e.2.2 _ h).weak.core_arithmetic_eq_lem_13418.1
  unfold IsWittSubspaceEqPred4 coreArithmeticDef_2072 at weak
  unfold PolynomialRingsNs264.MatrixLinearNs1664 mvpolyPolyDef_176 at core_arithmetic_eq_lem_20108
  unfold ExplicitInequalities polynomialRingsDef_126 mvpolyPolyDef_968
  exact ⟨⟨three w.2.1, a.1, a.2.1 weak.2.1, a.2.2.2.1 weak.2.2.1⟩, three e.2.1, b.2.2.1 core_arithmetic_eq_lem_20108.2.1, b.2.2.2.2 core_arithmetic_eq_lem_20108.2.2⟩

end Arithmetic2.PolynomialRingsNs858
