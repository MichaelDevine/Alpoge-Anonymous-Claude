import Proofs.PolynomialRings.ConeCoreArithmeticNs2252
import Proofs.WittSubspace.CurvesInjAbsStruct6

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic2.V.EffectiveForm PolynomialRingsNs966 MatrixLinearNs110

abbrev Place (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace Place
variable {F : Type} [Field F] [NumberField F]

def norm : Place F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def logNorm : Place F → ℝ
  | .inl _ => 0
  | .inr v => log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : Place F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

open Classical in
def IsAbelianHeightsExistsPred190 {ι : Type} (w : Place F) (u : ι → F) : ℝ := if ∃ i, w.norm (u i) ≠ 1 then w.logNorm else 0
end Place

def factorial_2 (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩

structure ArtinGaloisDefsNs6 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def ArtinGaloisDefsNs6.val {K F : Type} [Field K] [Field F] (z : ArtinGaloisDefsNs6 K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

section
variable (F : Type) {E : Type} [Field F] [Field E] [Algebra F E]

def IsFinPlaceExistsPred10 (v : E → ℝ) (T : Set E) : Prop := ∀ a ∈ IntermediateField.adjoin F T, ∃ b : F, v a = v (algebraMap F E b)

def IsFinPlaceExistsPred2 [NumberField E] (v : FinitePlace E) (c : ℝ) : Prop :=
  ∃ a ≠ (0 : F), v (algebraMap F E a) < 1 ∧ c ≤ Place.logNorm (.inr v) + log (v (algebraMap F E a))
end

namespace CoreArithmeticNs2252
variable {n : ℕ} (X : CoreArithmeticNs2252 n) {E : Type} [Field E] (z : ArtinGaloisDefsNs6 X.K E)

def ArtinGaloisNs1996 (e : ℕ) : Prop := ∀ f, AlgOfSize e X.τ f → f ∈ z.A
def IsFrame (s : ℕ) (u : Fin n → X.K) : Prop := (∀ l, AlgOfSize s X.τ (u l)) ∧ matrixLinearDef_1496 X.D u ≠ 0
def Over (F : Type) [Field F] [Algebra F E] (s : ℕ) : Prop := n ≤ s ∧ (∀ l, z.val (X.τ l) ∈ (algebraMap F E).range) ∧
  ∃ (r : ℕ) (w : Fin r → X.K), X.ConvexMeasureNs1988 s w ∧ gen w = ⊤ ∧ IntermediateField.adjoin F (Set.range (z.val ∘ w)) = ⊤

variable [NumberField E]

def height_2 : ℝ := logHeight (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E)
def artinGaloisDef_38 (w : Place E) (u : Fin n → X.K) : ℝ := log (w.norm (z.val (matrixLinearDef_1496 X.D u))) - w.IsAbelianHeightsExistsPred190 (z.val ∘ u)
def combinatoricsGraphDef_72 (w : Place E) (m : ℕ) (b : X.K) : ℝ := log⁺ (w.norm (z.val b)) + 2 * m * ∑ l, log⁺ (w.norm (z.val (X.τ l)))
def ArtinGaloisNs1958 (P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop) (val : X.K → E) (w : Place E) (s m : ℕ) (b : X.K) : Prop :=
  b ≠ 0 ∧ AlgOfSize s X.τ b ∧ ∃ (r : ℕ) (t : Fin r → X.K), X.ConvexMeasureNs1988 s t ∧ (∀ j, w.norm (val (t j)) ≤ 1) ∧ P t m b
def IsSubmoduleNeZeroPred4 (F : Type) [Field F] [Algebra F E] (v : FinitePlace E) (s m : ℕ) (b : X.K) : Prop :=
  ∃ (Y : CoreArithmeticNs2252 n) (ι : Y.K →+* X.K) (r : ℕ) (w : Fin r → Y.K) (b' : Y.K), ι ∘ Y.τ = X.τ ∧ Y.ConvexMeasureNs1988 s w ∧ gen w = ⊤ ∧
    IsFinPlaceExistsPred10 F v (Set.range (z.val ∘ ι ∘ w)) ∧ ι b' = b ∧ Y.ArtinGaloisNs1958 Y.IsValExistsPred52 (z.val ∘ ι) (.inr v) s m b'
end CoreArithmeticNs2252

def WittSubspaceNs188 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : Place F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : Place F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.logNorm ∧
    (w.bound N ≠ 1 → w.logNorm ≤ log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : Place F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : Place F, log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : Place F, log (w.bound N) = 2 * finrank ℚ F * log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : Place F, log (⨆ i, w.norm (x i))

def CoreArithmeticNs102 : Prop := ∀ (E : Type) [Field E] [NumberField E] (v : FinitePlace E),
  (∃ ϖ ≠ (0 : E), v ϖ < 1 ∧ log (v ϖ) = -Place.logNorm (.inr v) ∧ ∀ x, v x < 1 → v x ≤ v ϖ) ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F E], ∃ (w : FinitePlace F) (k : ℕ), 0 < k ∧ v ∈ InjSurjStruct E {w} ∧
    ∀ x, v (algebraMap F E x) = w x ^ k

def PolyFinPlaceDerivStruct : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (v : FinitePlace E)
  (T : Set E) (θ : E) (P : Polynomial E), IsFinPlaceExistsPred10 F v T → P.Monic →
  (∀ i, P.coeff i ∈ IntermediateField.adjoin F T ∧ v (P.coeff i) ≤ 1) → P.eval θ = 0 → v (P.derivative.eval θ) = 1 →
    IsFinPlaceExistsPred10 F v (insert θ T)

def ArtinGaloisNs1000 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (S : Set (FinitePlace F)) (N : ℕ), S.Finite → 0 < N → ∃ c : FinitePlace E → ℝ, c.support.Finite ∧
    (∀ v, (v ∈ InjSurjStruct E S ∨ v (N : E) ≠ 1 → c v = Place.logNorm (.inr v)) ∧ (IsFinPlaceExistsPred10 F v Set.univ → 0 ≤ c v) ∧
      ∀ c', IsFinPlaceExistsPred2 F v c' → c' ≤ c v) ∧
    ∑ᶠ v, c v + log |(discr E : ℝ)| ≤
      finrank F E * (primeSum S + log |(discr F : ℝ)|) + finrank ℚ E * (log N + log (finrank F E))

variable (G : ℕ → ℕ)

def IsLogHeightDiscrFinrankExistsPred34 : Prop := ∀ (s n r : ℕ) (X : CoreArithmeticNs2252 n) (x : Fin (r + 1) → X.K), x 0 = 1 → (∀ b, x b ≠ 0) → gen x = ⊤ →
  (∀ l, ∃ b, x b = X.τ l) → X.ConvexMeasureNs1988 s x → ∀ (E : Type) [Field E] [NumberField E] (z : ArtinGaloisDefsNs6 X.K E),
  X.ArtinGaloisNs1996 z (G (s + finrank ℚ E)) → Exceptional (G (s + finrank ℚ E)) (z.val ∘ X.τ) ∨ ∀ ℓ : Place E → ℝ,
    ℓ.support.Finite → (∀ w, ∃ u, X.IsFrame s u ∧ ℓ w ≤ X.artinGaloisDef_38 z w u + log (w.bound (factorial_2 s))) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ x) + (log |(discr E : ℝ)| + G (s + finrank ℚ E))

def IsArtinGaloisExistsPred240 : Prop := ∀ (s n m : ℕ) (X : CoreArithmeticNs2252 n) (b : X.K) (E : Type) [Field E] [NumberField E] (z : ArtinGaloisDefsNs6 X.K E)
  (w : Place E), CoreArithmeticNs2844 s X.τ → m ≤ s → X.ArtinGaloisNs1996 z (G s) →
  (X.ArtinGaloisNs1958 X.CoreArithmeticNs2582 z.val w s m b → ∃ u, X.IsFrame (G s) u ∧
    log (w.norm (z.val b)) ≤ m * (X.artinGaloisDef_38 z w u + w.logNorm) + log (w.bound (factorial_2 (G s)))) ∧
  (X.ArtinGaloisNs1958 X.IsValExistsPred52 z.val w s m b → ∃ u, X.IsFrame (G s) u ∧
    log (w.norm (z.val b)) ≤ m * X.artinGaloisDef_38 z w u + log (w.bound (factorial_2 (G s))) + X.combinatoricsGraphDef_72 z w m b / (s + 1))

def SchemesCurvesNs258 : Prop := ∀ (s n : ℕ) (X : CoreArithmeticNs2252 n) (E : Type) [Field E] (z : ArtinGaloisDefsNs6 X.K E), n ≤ s → X.ArtinGaloisNs1996 z (G s) →
  ¬ Exceptional s (z.val ∘ X.τ) ∧ (∀ x ≠ (0 : X.K), AlgOfSize s X.τ x → z.val x ≠ 0 ∧ z.val x⁻¹ = (z.val x)⁻¹) ∧
  ∀ (ι : Type) [Fintype ι] (w : ι → X.K), (∀ i, AlgOfSize s X.τ (w i)) →
    (∀ p : MvPolynomial ι ℤ, z.val (aeval w p) = aeval (z.val ∘ w) p ∧
      (Bounded2 s p → aeval (z.val ∘ w) p = 0 → aeval w p = 0)) ∧
    (Fintype.card ι ≤ s → ∀ x ∈ gen w, AlgOfSize s X.τ x → z.val x ∈ Subfield.closure (Set.range (z.val ∘ w)))

def MatrixLinearNs1788 : Prop := ∀ (s n : ℕ) (X : CoreArithmeticNs2252 n) (E : Type) [Field E] [NumberField E] (z : ArtinGaloisDefsNs6 X.K E), n ≤ s →
  X.ArtinGaloisNs1996 z (G s) → ∃ c : Place E → ℝ, c.support.Finite ∧ ∑ᶠ w, c w ≤ G s * (finrank ℚ E + X.height_2 z) ∧
    ∀ w, 0 ≤ c w ∧ ∀ x, AlgOfSize s X.τ x → log (w.norm (z.val x)) ≤ c w

def IsFinPlaceExistsPred8 : Prop := ∀ (s n : ℕ) (X : CoreArithmeticNs2252 n) (E : Type) [Field E] [NumberField E] (z : ArtinGaloisDefsNs6 X.K E) (v : FinitePlace E)
  (u : Fin n → X.K) (x : X.K), CoreArithmeticNs2844 s X.τ → X.ArtinGaloisNs1996 z (G s) → v ((G s).factorial : E) = 1 → X.IsFrame s u →
  (∀ l, v (z.val (u l)) = 1) → AlgOfSize s X.τ x → 1 < v (z.val x) → ∃ u' c, X.IsFrame (G s) u' ∧ c ∈ gen u ∧
    AlgOfSize (G s) X.τ c ∧ matrixLinearDef_1496 X.D u = c * matrixLinearDef_1496 X.D u' ∧ v (z.val c) < 1

def IsFinPlaceLePred6 : Prop := ∀ (s n : ℕ) (X : CoreArithmeticNs2252 n) (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E]
  (z : ArtinGaloisDefsNs6 X.K E) (v : FinitePlace E), X.Over z F s → X.ArtinGaloisNs1996 z (G s) →
  (∀ x, AlgOfSize (G s) X.τ x → v (z.val x) ≤ 1) → IsFinPlaceExistsPred10 F v Set.univ

def IsFinPlaceExistsPred4 : Prop := ∀ (s n m : ℕ) (X : CoreArithmeticNs2252 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : ArtinGaloisDefsNs6 X.K E) (v : FinitePlace E), n ≤ s → m ≤ s → X.ArtinGaloisNs1996 z (G s) →
  v ((G s).factorial : E) = 1 → X.IsSubmoduleNeZeroPred4 z F v s m b → ∃ u c, X.IsFrame (G s) u ∧
    IsFinPlaceExistsPred10 F v (Set.range (z.val ∘ u)) ∧ (c = 0 ∧ (∀ l, v (z.val (u l)) = 1) ∨ IsFinPlaceExistsPred2 F v c) ∧
      log (v (z.val b)) ≤ m * (X.artinGaloisDef_38 z (.inr v) u + c) + X.combinatoricsGraphDef_72 z (.inr v) m b / (s + 1)

def WittSubspaceNs820 : Prop := ∀ (s n m : ℕ) (X : CoreArithmeticNs2252 n) (b : X.K) (F E : Type) [Field F] [Field E] [NumberField E]
  [Algebra F E] (z : ArtinGaloisDefsNs6 X.K E) (v : FinitePlace E), X.Over z F s → m ≤ s → X.ArtinGaloisNs1996 z (G s) →
  v ((G s).factorial : E) = 1 → X.IsSubmoduleNeZeroPred4 z F v s m b → ∃ u c, X.IsFrame (G s) u ∧
    (c = 0 ∧ IsFinPlaceExistsPred10 F v Set.univ ∨ IsFinPlaceExistsPred2 F v c) ∧
      log (v (z.val b)) ≤ m * (X.artinGaloisDef_38 z (.inr v) u + c) + X.combinatoricsGraphDef_72 z (.inr v) m b / (s + 1)

def IsDiscrFinrankSuppExistsPred : Prop := ∀ (s n : ℕ) (X : CoreArithmeticNs2252 n) (E : Type) [Field E] [NumberField E] (z : ArtinGaloisDefsNs6 X.K E), CoreArithmeticNs2844 s X.τ →
  finrank ℚ E ≤ s → X.ArtinGaloisNs1996 z (G s) → ∀ ℓ : Place E → ℝ, ℓ.support.Finite →
    (∀ w, ∃ u, X.IsFrame s u ∧ ℓ w ≤ X.artinGaloisDef_38 z w u + log (w.bound (factorial_2 s))) →
      ∑ᶠ w, ℓ w ≤ X.height_2 z / (s + 1) + log |(discr E : ℝ)| + G s

def IsFinPlaceGaloisFinrankExistsPred : Prop := ∀ s : ℕ, ∃ N : ℕ, s.factorial ∣ N ∧ ∀ (n m : ℕ) (X : CoreArithmeticNs2252 n) (F E : Type) [Field F]
  [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (z : ArtinGaloisDefsNs6 X.K E) (S : Set (FinitePlace F))
  (b : Place E → X.K), X.Over z F s → 0 < m → m ≤ s → finrank ℚ E ≤ s → X.ArtinGaloisNs1996 z (G s) → S.Finite →
  {w : Place E | w.norm (z.val (b w)) ≠ 1}.Finite → (∀ v, X.ArtinGaloisNs1958 X.CoreArithmeticNs2582 z.val (.inl v) s m (b (.inl v))) →
  (∀ v : FinitePlace E, (v ∈ InjSurjStruct E S ∨ v (N : E) ≠ 1 → X.ArtinGaloisNs1958 X.CoreArithmeticNs2582 z.val (.inr v) s m (b (.inr v))) ∧
    (v ∉ InjSurjStruct E S → v (N : E) = 1 → X.IsSubmoduleNeZeroPred4 z F v s m (b (.inr v)))) →
    ∑ᶠ w : Place E, log (w.norm (z.val (b w))) ≤
      m * (finrank F E * (primeSum S + log |(discr F : ℝ)|)) + X.height_2 z + G s

def IsArtinGaloisEqPred1814 : Prop := FinPlaceInjStruct4 → FinPlaceGaloisIdealStruct2 → Curves.FinPlaceFinrankLogStruct6 → CoreArithmeticNs102 → ArtinGaloisNs1000
def IsArtinGaloisEqPred196 : Prop := CoreArithmeticNs102 → PolyFinPlaceDerivStruct
def IsCoreArithmeticEqPred1970 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G'
def IsArtinGaloisEqPred1312 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → IsMvpolyPolyLogHeightExistsPred G → SchemesCurvesNs258 G → MatrixLinearNs1788 G'
def IsArtinGaloisEqPred714 : Prop := MatrixLinearNs2156 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → IsFinPlaceExistsPred8 G'
def IsArtinGaloisEqPred1794 : Prop := PolyFinPlaceDerivStruct → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → AbelianHeightsNs20 G → SchemesCurvesNs258 G →
  IsFinPlaceLePred6 G'
def IsArtinGaloisEqPred326 : Prop := IsPolynomialRingsIffPred32 → CoreArithmeticNs102 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → IsArtinGaloisExistsPred240 G →
  IsFinPlaceExistsPred4 G'
def IsArtinGaloisEqPred624 : Prop := WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G → IsFinPlaceExistsPred8 G → IsFinPlaceLePred6 G →
  IsFinPlaceExistsPred4 G → WittSubspaceNs820 G'
def IsArtinGaloisEqPred1184 : Prop := WittSubspaceNs188 → ArtinGaloisNs2168 → ∀ G G', Lift G G' → SchemesCurvesNs258 G → MatrixLinearNs1788 G → IsLogHeightDiscrFinrankExistsPred34 G →
  IsDiscrFinrankSuppExistsPred G'
def IsArtinGaloisEqPred2236 : Prop := WittSubspaceNs188 → IsPolynomialRingsIffPred32 → ArtinGaloisNs1000 → ∀ G G', Lift G G' → MatrixLinearNs1788 G → IsArtinGaloisExistsPred240 G →
  WittSubspaceNs820 G → IsDiscrFinrankSuppExistsPred G → IsFinPlaceGaloisFinrankExistsPred G'

end Arithmetic2.MilnorWood.Cone
