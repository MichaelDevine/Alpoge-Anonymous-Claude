import Proofs.WittSubspace.MatrixLinearNs136Deriv6

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664
open Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs Arithmetic2.V.MatrixLinearNs768
open Fintype (card)

def artinGaloisDef_50 (X : ComplexAnalyticNs64) : Fin (X.m + X.s) → X.K := X.y ∘ finSumFinEquiv.symm

structure PolynomialRingsNs1428 (X : ComplexAnalyticNs64) where
  deriv_sum_eq_of_coeff_lem : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K)
  basis : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (artinGaloisDef_50 X)
  fg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG
  val_fld_2548 : (⊤ : IntermediateField ℚ X.K).FG
  dual : ∀ i j, deriv_sum_eq_of_coeff_lem i (artinGaloisDef_50 X j) = if i = j then 1 else 0
  vertical : ∀ a, deriv_sum_eq_of_coeff_lem (Fin.natAdd X.m a) = X.D a

abbrev PolynomialRingsNs1428.artin_galois_eq_lem_7100 {X : ComplexAnalyticNs64} (A : PolynomialRingsNs1428 X) : ComplexAnalyticNs64 where
  K := X.K
  κ := ⊥
  val_fld_5326 := IntermediateField.fg_bot
  fg := A.fg
  s := X.m + X.s
  T := artinGaloisDef_50 X
  basis := A.basis
  D := A.deriv_sum_eq_of_coeff_lem
  vertical i x hx := by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact (A.deriv_sum_eq_of_coeff_lem i).map_algebraMap q
  dual := A.dual
  γ := Empty
  ι := X.γ ⊕ X.ι
  c := Empty.elim
  w := Sum.elim X.c X.w
  m := 0
  j := Fin.elim0
  z := X.z
  isLocal := X.isLocal
  mem := ⟨fun k => k.elim, Sum.rec X.mem.1 X.mem.2.1, fun i => by
    unfold artinGaloisDef_50
    rcases h : finSumFinEquiv.symm i with k | a
    · simpa [h, ComplexAnalyticNs64.y] using X.mem.1 (X.j k)
    · simpa [h, ComplexAnalyticNs64.y] using X.mem.2.2 a⟩

def MatrixLinearNs2630 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ), X.PolynomialRingsNs10 g → ∃ A : PolynomialRingsNs1428 X, A.artin_galois_eq_lem_7100.PolynomialRingsNs10 (2 * g) ∧
  IsTranscendenceBasis ℚ X.y ∧ ∀ (R : Type) [CommRing R] (φ : X.K → R) (e : ℕ),
    (Exceptional e (φ ∘ A.artin_galois_eq_lem_7100.y) ↔ Exceptional e (φ ∘ X.y)) ∧
      ∀ f, AlgOfSize e (φ ∘ A.artin_galois_eq_lem_7100.y) f ↔ AlgOfSize e (φ ∘ X.y) f

def CoreArithmeticNs110 : Prop := ∀ (F : Type) [Field F] (m s : ℕ) (k : Fin m) (d : Fin m → F)
  (M : Matrix (Fin (m + s)) (Fin (m + s)) F) (c : Fin s → F),
  (∀ i ≠ k, ∀ r, M r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0) →
  (∀ b, M (Fin.castAdd s k) (Fin.natAdd m b) + ∑ a, c a * M (Fin.natAdd m a) (Fin.natAdd m b) = 0) →
    M.det = (∏ i ∈ Finset.univ.erase k, d i) * (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det *
      (M (Fin.castAdd s k) (Fin.castAdd s k) + ∑ a, c a * M (Fin.natAdd m a) (Fin.castAdd s k))

def WittSubspaceNs6 : Prop := ∀ (Φ κ τ : Type) [Fintype Φ] [Fintype κ] [Fintype τ] (E : Finset Nat.Primes) (Λ : ℝ)
  (f : Φ → ℚ) (m : Φ → τ → ℚ) (h : Φ → κ → ℚ), IsPadicNormPadicValExpExistsPred E Λ f m →
  (∀ k w, ∃ c : τ → ℚ, ∀ φ, padicNormAbsPrimeDef w (h φ k + ∑ a, c a * m φ a) ≤ bound Λ w) →
    ∃ c : κ → τ → ℚ, IsPadicNormPadicValExpExistsPred E (Λ + card τ) f fun φ => Sum.elim (fun k => h φ k + ∑ a, c k a * m φ a) (m φ)

def WittSubspaceNs44 : Prop := ∀ (F ι Φ τ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype Φ] [Fintype τ] (N : ℕ)
  (E : Finset Nat.Primes) (Λ : ℝ) (x : ι → F) (ℓ : ι → τ → F) (f : Φ → ℚ) (m : Φ → τ → ℚ) (e : Matrix τ τ ℚ), 0 < N →
  (∀ l, x l ≠ 0) → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → (IsPadicNormPadicValExpExistsPred E Λ f fun φ => e *ᵥ m φ) →
  (∀ l, ArtinGaloisNs134 N (x l) (ℓ l) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ConvexMeasurePermNs (Λ + 2 * N + card Φ) x fun a l => N * ∑ b, (e a b : F) * (x l * ℓ l b)

def ArtinGaloisNs3092 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  ∃ π : F, w π = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹

variable (G : ℕ → ℕ)

def MatrixLinearNs2456 : Prop := ∀ (X : ComplexAnalyticNs64) (A : PolynomialRingsNs1428 X) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.SchemesCurvesNs180 g (G g) J →
  X.CombinatoricsGraphNs372 g Φ → ∀ k : Fin X.m, ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
    padicNormAbsPrimeDef w (t * X.row A.deriv_sum_eq_of_coeff_lem f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w

def PolynomialRingsNs2180 : Prop := ∀ (X : ComplexAnalyticNs64) (A : PolynomialRingsNs1428 X) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  X.IsMatrixLinearPropPred40 G g J → FewOptimal g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ, e.det ≠ 0 ∧
    IsPadicNormPadicValExpExistsPred E (mass_2 E + J / (g + 1)) (fun f : Φ => X.z.val f) fun f : Φ => e *ᵥ X.row A.deriv_sum_eq_of_coeff_lem f

def PolynomialRingsEvalNs : Prop := ∀ (E : ArtinGaloisNs758) [DecidableEq E.τ] (g : ℕ) (ι F : Type) [Fintype ι] [Field F] (x : ι → E.K)
  (D : E.τ → Derivation ℚ E.K E.K) (z : CoreArithmeticNs62 E.K F), IsTranscendenceBasis ℚ E.y →
  (∀ i j, D i (E.y j) = if i = j then 1 else 0) → E.ConvexMeasureNs1988 g x → IsWittSubspaceMemPred14 (G g) E.y z →
    (∀ a l, z.val (D a (x l) / x l) = z.val (D a (x l)) / z.val (x l)) ∧
    (∀ a, IsMatrixDerivSumEqZeroPred g (z.val ∘ x) fun l => z.val (D a (x l))) ∧
      IsMvpolyPolySumExistsPred g (G g) (z.val ∘ x) fun a l => z.val (D a (x l))

def PolynomialRingsNs130 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (J : ℝ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F)
  (α : ι → Fin (finrank ℚ F + 1) → X.ι), X.IsMatrixLinearPropPred40 G g J → card ι ≤ g → finrank ℚ F ≤ g → (∀ l, x l ≠ 0) →
  (∀ l k, X.z.val (X.w (α l k)) = (minpoly ℚ (x l)).coeff k) → IsWittSubspaceExistsPred8 g (G g) (J / (g + 1)) x

def PolynomialRingsNs2258 : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
  (finrank ℚ F ≤ g → ht x ≤ g → Exceptional (G g) fun _ : Fin 1 => x) ∧
    ((Exceptional g fun _ : Fin 1 => x) → ht x ≤ G g)

def IsFinPlaceLogHeightDiscrNeZeroPred : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (a : F), finrank ℚ F ≤ g → a ≠ 0 → a ≠ 1 →
  logHeight₁ a ≤ (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), WittSubspaceNs1084.logNorm w) + Real.log |(discr F : ℝ)| +
    logHeight₁ a / (g + 1) + G g

def IsPolynomialRingsEqPred1348 : Prop := AbelianHeightsStruct214 → MatrixLinearNs2526.PolynomialRingsStruct226 → WittSubspaceNs58.SumStruct56 → MatrixLinearNs2630
def IsPolynomialRingsEqPred1086 : Prop := WittSubspaceNs912 → WittSubspaceNs44
def IsPolynomialRingsEqPred700 : Prop := CoreArithmeticNs110 → MatrixLinearNs1664.MatrixLinearNs12.WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G →
  IsPolynomialRingsNeZeroPred20 G → MatrixLinearNs2456 G'
def IsPolynomialRingsEqPred628 : Prop := IsWittSubspaceLePred140 → MatrixLinearNs768.MatrixLinearNs12.IsLogCardExistsPred6 → WittSubspaceNs6 → ∀ G G', Lift G G' →
  SchemesCurvesNs258 G → MatrixLinearNs2456 G → MatrixLinearNs768.TensorLiouvilleTellNs.ArtinGaloisValuesNs6 G → PolynomialRingsNs2180 G'
def IsPolynomialRingsEqPred1112 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  PolynomialRingsNs10.MatrixLinearNs724 G → PolynomialRingsEvalNs G'
def IsPolynomialRingsEqPred870 : Prop := IsWittSubspaceLePred140 → MatrixLinearNs2630 → WittSubspaceNs44 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G →
  MatrixLinearNs768.TensorLiouvilleTellNs.PolynomialRingsNs1948 G → HeightTransfer.IsPolynomialRingsExistsPred144 G → PolynomialRingsNs2180 G → PolynomialRingsEvalNs G → PolynomialRingsNs130 G'
def IsPolynomialRingsEqPred1650 : Prop := MatrixLinearNs768.TensorLiouvilleTellNs.FinrankCoeffStruct → ∀ G G', Lift G G' → Lang.AbelianHeightsNs158 G → PolynomialRingsNs2258 G'
def IsPolynomialRingsEqPred278 : Prop := PolynomialRingsNs14.PolynomialRingsNs404 → MatrixLinearNs768.TensorLiouvilleTellNs.FinrankCoeffStruct → ∀ G H G', CoreArithmeticNs3170 G → (∀ b, G b ≤ H b) →
  Lift H G' → IsWittSubspaceLePred G H → PolynomialRingsNs130 G → PolynomialRingsNs2258 H → IsFinrankSumNeZeroPred G'
def IsPolynomialRingsEqPred1120 : Prop := WittSubspaceNs912 → ∀ G G', Lift G G' → PolynomialRingsNs2258 G → IsFinrankSumNeZeroPred G → IsLogHeightDiscrFinrankExistsPred16 G'
def WittSubspaceNs1014 : Prop := WittSubspaceNs912 → ∀ G G', Lift G G' → IsSumLePred28 G → IsLogHeightDiscrFinrankExistsPred16 G → IsMvpolyPolyFinrankExistsPred80 G'
def IsLinearRecurrenceEqPred184 : Prop := WittSubspaceNs912 → ArtinGaloisNs3092 → ∀ G, IsFinrankSumNeZeroPred G → IsMvpolyPolyInfPlaceNeZeroPred G
def IsPolynomialRingsEqPred886 : Prop := ∀ G G', Lift G G' → IsLogHeightDiscrFinrankExistsPred16 G → IsFinPlaceLogHeightDiscrNeZeroPred G'

structure WittSubspaceNs1034 : Prop where
  absolute : IsPolynomialRingsEqPred1348
  matrix_det_eq_lem_316 : CoreArithmeticNs110
  val_fld_5716 : WittSubspaceNs6
  combinatoricsGraphDef_244 : IsPolynomialRingsEqPred1086
  artin_galois_eq_lem_5300 : ArtinGaloisNs3092
  lifts : IsPolynomialRingsEqPred700
  pole : IsPolynomialRingsEqPred628
  wittMvpolyDef_48 : IsPolynomialRingsEqPred1112
  deep : IsPolynomialRingsEqPred870
  low : IsPolynomialRingsEqPred1650
  val_fld_500 : IsPolynomialRingsEqPred278
  tautological : IsPolynomialRingsEqPred1120
  val_fld_5528 : WittSubspaceNs1014
  tensor : IsLinearRecurrenceEqPred184

theorem polynomial_rings_eq_lem_6386 {G : ℕ → ℕ} (s : WittSubspaceNs1034) (k : CoreArithmeticStruct526) (l : CoreArithmeticStruct78) (g : CoreArithmeticStruct94) (h₀ : CoreArithmeticNs3170 G)
    (core_arithmetic_eq_lem_14920 : CoreArithmeticNs3494 G CoreArithmeticStruct480) : CoreArithmeticNs3494 (jump^[4] G) fun H =>
      IsFinrankSumNeZeroPred H ∧ IsLogHeightDiscrFinrankExistsPred16 H ∧ IsMvpolyPolyFinrankExistsPred80 H ∧ IsMvpolyPolyInfPlaceNeZeroPred H := by
  have t : CoreArithmeticNs3494 G^[99 ^ 0] CoreArithmeticStruct480 := core_arithmetic_eq_lem_14920
  have h₁ := h₀.jump
  have h₃ := h₁.jump.jump
  have li := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.lifts s.matrix_det_eq_lem_316 k.card_le_lem_860 _ _ h (t.at h₀ 0).artin_galois_iff_of_mvpoly_poly_lem_72.1.1 (t.at h₀ 0).artin_galois_iff_of_mvpoly_poly_lem_72.2.1
    (t.at h₀ 0).artin_galois_iff_of_mvpoly_poly_lem_72.1.2.2.2.2.2.1
  have ta := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.wittMvpolyDef_48 k.core_arithmetic_eq_lem_14346 k.ext _ _ h (t.at h₀ 0).artin_galois_iff_of_mvpoly_poly_lem_72.1.1 (t.at h₀ 0).artin_galois_iff_of_mvpoly_poly_lem_72.1.2.1
  have lo := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => s.low g.minpoly _ _ h (t.at h₀ 0).weak.sumDef_416
  have core_arithmetic_eq_lem_16174 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.pole l.mono l.level s.val_fld_5716 _ _ h (t.at h₀ 1).artin_galois_iff_of_mvpoly_poly_lem_72.2.1 (li.at h₀ 1)
    (t.at h₀ 1).pole
  have de := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => s.deep l.mono (s.absolute k.dual k.ext k.expansion) (s.combinatoricsGraphDef_244 k.above) _ _ h
    (t.at h₀ 2).artin_galois_iff_of_mvpoly_poly_lem_72.1.1 (t.at h₀ 2).artin_galois_iff_of_mvpoly_poly_lem_72.2.1 (t.at h₀ 2).artin_galois_iff_of_mvpoly_poly_lem_72.2.2.2.2.2.2.2.2.2.2.2.2.1
    (t.at h₀ 2).artin_galois_iff_of_mvpoly_poly_lem_72.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (core_arithmetic_eq_lem_16174.at h₀ 2) (ta.at h₀ 2)
  replace lo := ((lo.next h₀).next h₁).next h₁.jump
  have t₃ := ((t.next h₀).next h₁).next h₁.jump
  have d := h₃.core_arithmetic_eq_lem_22326 0 fun _ h => s.val_fld_500 g.base g.minpoly _ _ _ h₁
    (fun b => (h₁.core_arithmetic_le_lem_3312 b).trans (h₁.jump.core_arithmetic_le_lem_3312 b)) h (((t.next h₀).at h₁ 0).adjoin h₁ _ fun _ => le_rfl)
    ((de.next h₀).at h₁ 0) (lo.at h₃ 0)
  have u := h₃.core_arithmetic_eq_lem_22326 1 fun _ h => s.tautological k.above _ _ h (lo.at h₃ 1) (d.at h₃ 1)
  have c := h₃.core_arithmetic_eq_lem_22326 2 fun _ h => s.val_fld_5528 k.above _ _ h (t₃.at h₃ 2).artin_galois_iff_of_mvpoly_poly_lem_72.1.2.2.1 (u.at h₃ 2)
  exact fun H le => ⟨(d.next h₃) H le, (u.next h₃) H le, (c.next h₃) H le,
    s.tensor k.above s.artin_galois_eq_lem_5300 _ ((d.next h₃) H le)⟩

theorem core_arithmetic_prop_lem_242 (s : WittSubspaceNs1034) (k : CoreArithmeticStruct526) (l : CoreArithmeticStruct78) (g : CoreArithmeticStruct94) (j : IsComputableEqPred2) (e : IsComputableEqPred54) :
    ExplicitInequalities :=
  have c : ∀ G : ℕ → ℕ, Computable G → Computable (jump^[4] G) := fun _ h => j _ (j _ (j _ (j _ h)))
  ⟨c _ e.2.1, polynomial_rings_eq_lem_6386 s k l g e.1 e.2.2 const fun _ => Nat.le_refl _⟩

end Arithmetic2.MatrixLinearNs136
