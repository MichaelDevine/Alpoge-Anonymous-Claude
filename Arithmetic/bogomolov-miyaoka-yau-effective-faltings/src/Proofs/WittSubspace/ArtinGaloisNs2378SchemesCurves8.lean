import Proofs.WittSubspace.MatrixLinearDefsNsWittSubspaceStruct270
import Proofs.CoreArithmetic.SchemesCurvesNs12CoreArithmeticStruct526
import Proofs.CoreArithmetic.SmoothCurvePolyFinrankProd

noncomputable section
namespace Arithmetic2.SmoothCurve.ArtinGaloisNs2378
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField
open AbelianHeightsStateNs SchemesCurvesNs914 SmoothCurve.SchemesCurvesNs12
open Genus (CoreArithmeticEchelonNs2 ConvexMeasureNs78)
open WittSubspaceWeightsNs4 (CoreArithmeticEchelonNs MatrixLinearNs760 CoreArithmeticNs1096)
open LaurentSeries (derivative)
open scoped LaurentSeries

def schemes_curves_prop_lem_8 {K L : Type} [Field K] [Field L] [Algebra K L] {D k : ℕ} (y z : L) (q : Fin D × Fin k → K) : L :=
  ∑ i, algebraMap K L (q i) * (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))

def IsWittSubspaceExistsPred138 (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (D k : ℕ) (y z u : L) : Prop :=
  ∃ p q : Fin D × Fin k → K, (p ≠ 0 ∨ q ≠ 0) ∧ u * schemes_curves_prop_lem_8 y z q = schemes_curves_prop_lem_8 y z p

def LinIndepSumStruct (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (u : L) (n : ℕ) : Prop :=
  Transcendental K u ∧ FiniteDimensional K⟮u⟯ L ∧ finrank K⟮u⟯ L ≤ n

def CoreArithmeticNs128 : Prop := ∀ k n : ℕ, ∃ D, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (y z u : L),
  LinIndepSumStruct K y k → LinIndepSumStruct K z n → LinIndepSumStruct K u n → IsWittSubspaceExistsPred138 K D k y z u

def WittSubspaceStruct338 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (j : L →ₐ[K] K⸨X⸩) (k : ℕ) (y z : L), 0 < k →
  CoreArithmeticEchelonNs2 k (j y) → CoreArithmeticEchelonNs2 (k + 1) (j z) → (∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) → K⟮y, z⟯ = ⊤ →
    LinIndepSumStruct K y k ∧ LinIndepSumStruct K z (k + 1)

def IsWittSubspaceEqPred756 : Prop := ∀ (F K F' K' : Type) [Field F] [Field K] [Field F'] [Field K'] [Algebra F K] [Algebra F' K']
  (σ : F →+* F') (ψ : K →+* K') (u : K) (n : ℕ), ψ.comp (algebraMap F K) = (algebraMap F' K').comp σ →
  adjoin F' (Set.range ψ) = ⊤ → Algebra.Transcendental F' K' → LinIndepSumStruct F u n → LinIndepSumStruct F' (ψ u) n

def CoreArithmeticRingNs : Prop := ∀ (F K E : Type) [Field F] [Field K] [Field E] [Algebra F K] (σ : F →+* E) (Θ : K →+* E⸨X⸩)
  (τ u d : K), Θ.comp (algebraMap F K) = (algebraMap E E⸨X⸩).comp σ → D F K u = d • D F K τ →
    derivative E (Θ u) = Θ d * derivative E (Θ τ)

def IsDiffOnDiffHasSumExistsPred (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ) : Prop := (∀ f, ConvexMeasureNs78 {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ Metric.ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (Metric.ball 0 1))

theorem witt_subspace_exists_lem_14 (h : CoreArithmeticNs1096) : ∃ B ev, IsDiffOnDiffHasSumExistsPred B ev := h

def CombinatoricsGraphNs746 (k : ℕ) (y : ℂ⸨X⸩) : Prop := CoreArithmeticEchelonNs2 k y ∧ ConvexMeasureNs78 {a | ‖a‖ ≤ 1} y

def IsCoeffNormProdExistsPred (B : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (η : ℂ⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧ ∃ (y : ℂ⸨X⸩) (n e : ℕ)
  (a : Fin n → ℂ), CombinatoricsGraphNs746 k y ∧ (∀ i, ‖a i‖ ≤ 1) ∧ (∏ i, (y - algebraMap ℂ _ (a i))) ^ e * η ∈ B

def IsIdealLinIndepPrimeExistsPred : Prop := ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (M : ℕ) (Λ ρ : ℝ), Function.Injective w → 0 < ρ →
  ∃ r₀ > (0 : ℝ), ∀ Q : Finset (ι → ℂ), Q.card ≤ M → ∃ r ∈ Set.Icc r₀ ρ, ∀ q ∈ Q, q ≠ 0 →
    ∃ i, q i ≠ 0 ∧ ∀ j ≠ i, Λ * (‖q j‖ / r ^ w j) ≤ ‖q i‖ / r ^ w i

def IsDerivCardNormExistsPred : Prop := ∀ k D M : ℕ, 0 < k → ∃ c : ℝ, ∀ B ev (y z : ℂ⸨X⸩) (Q : Finset (Fin D × Fin k → ℂ)),
  IsDiffOnDiffHasSumExistsPred B ev → CombinatoricsGraphNs746 k y → CombinatoricsGraphNs746 (k + 1) z → Q.card ≤ M → ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 50), ∀ q ∈ Q, q ≠ 0 →
    ∀ a a' : B, a.1 = schemes_curves_prop_lem_8 y z q → a'.1 = derivative ℂ a.1 → ∀ s : ℂ, ‖s‖ = r →
      ev s a ≠ 0 ∧ ‖ev s a'‖ ≤ c * ‖ev s a‖

def AbelianHeightsNs12 : Prop := ∀ (k D M m N : ℕ), 0 < k → ∃ c ≥ (1 : ℝ), ∀ B ev (y z η : ℂ⸨X⸩) (L : Type) [Field L] [Countable L]
  (Θ : L →+* ℂ⸨X⸩) (Z : Finset (ℂ⸨X⸩ × L)), IsDiffOnDiffHasSumExistsPred B ev → CombinatoricsGraphNs746 k y → CombinatoricsGraphNs746 (k + 1) z →
  (∀ f, Θ f ∈ ℂ⟮y, z⟯) → IsCoeffNormProdExistsPred B k η → Z.card ≤ M →
  (∀ x ∈ Z, x.1 ≠ 0 ∧ IsWittSubspaceExistsPred138 ℂ D k y z x.1 ∧ η = Θ x.2 * (derivative ℂ x.1 / x.1) ^ m) →
  (∀ χ : L →+* ℂ, (∀ f a, Θ f = algebraMap ℂ _ a → χ f = a) → ∃ x ∈ Z, ‖χ x.2‖ ≤ N) → ‖η.coeff 0‖ ≤ c

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

variable (F) in
def IsFinrankNeZeroPred12 (τ : K) (M : ℕ) (z : K × K) : Prop := D F K z.1 = z.2 • D F K τ ∧ z.2 ≠ 0 ∧ finrank F⟮z.1⟯ K ≤ M

def ConvexMeasureAlgebraNs (σ : F →+* ℂ) (m M N : ℕ) (s τ : K) : Prop := ∃ Z : Finset (K × K), Z.card ≤ M ∧ (∀ z ∈ Z, IsFinrankNeZeroPred12 F τ M z) ∧
  ∀ χ : AbelianHeightsNs2 K σ, ∃ z ∈ Z, ‖χ.1 (s * (z.1 / z.2) ^ m)‖ ≤ N

end

def IsDerivCoeffNormExistsPred : Prop := ∀ k m M N : ℕ, 0 < k → ∃ c ≥ (1 : ℝ), SchemesCurvesStruct114 fun F K _ _ _ _ => ∀ B ev (σ : F →+* ℂ)
  (Θ : K →+* ℂ⸨X⸩) (y z : ℂ⸨X⸩) (s τ : K), IsDiffOnDiffHasSumExistsPred B ev → Θ.comp (algebraMap F K) = (algebraMap ℂ _).comp σ →
  CombinatoricsGraphNs746 k y → CombinatoricsGraphNs746 (k + 1) z → (∀ f ∈ Algebra.adjoin ℂ {y, z}, f.order ≤ 0) → adjoin ℂ (Set.range Θ) = ℂ⟮y, z⟯ →
  Transcendental F τ → IsCoeffNormProdExistsPred B k (Θ s * derivative ℂ (Θ τ) ^ m) → ConvexMeasureAlgebraNs σ m M N s τ →
    ‖(Θ s * derivative ℂ (Θ τ) ^ m).coeff 0‖ ≤ c

def IsAbelianHeightsLtPred42 : Prop := ∀ g m M N : ℕ, 0 < g → ∃ c ≥ (1 : ℝ), SchemesCurvesStruct114 fun F K _ _ _ _ => ∀ (E : Type) [Field E]
  [Algebra F E] (j : K →ₐ[F] F⸨X⸩) (n : ℕ) (χ : Fin n → regularOff j →ₐ[F] F) (σ : E →+* ℂ) (ι : regularOff j →ₐ[F] E⸨X⸩)
  (μ : E) (s τ : K), (j τ).order = 1 → CoreArithmeticEchelonNs g (regularOff j) → IsMarkedDisc g χ (InfinitePlace.mk σ).1 ι μ →
  IsPolarForm m χ (j s * derivative F (j τ) ^ m) → ConvexMeasureAlgebraNs (σ.comp (algebraMap F E)) m M N s τ →
    ‖σ (μ ^ m * algebraMap F E ((j s * derivative F (j τ) ^ m).coeff 0))‖ ≤ c

def IsPolyCoeffNormExistsPred : Prop := ∀ m M N : ℕ, ∃ c ≥ (1 : ℝ), SchemesCurvesStruct114 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (T s : K) (n e : ℕ)
  (β : Fin n → F) (p : Polynomial F) (R : ℝ), Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
  s * (∏ j, (1 - algebraMap F K (β j) * T)) ^ e = Polynomial.aeval T p → ConvexMeasureAlgebraNs σ m M N s T →
    ‖σ (p.coeff 0)‖ ≤ c * R ^ m

def IsWittSubspacePropPred26 {F : Type} [Field F] [NumberField F] {C : SmoothCurve F} (x : C.CoreArithmeticNs62) (T : Set C.X) (m M N : ℕ) (h : ℝ) :
    Prop := ∀ (t : C.field) (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field)
  (a' : FinitePlace F → F), IsAbelianHeightsEqPred1194 x t →
  (∀ v, AbelianHeightsNs520 x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → ConvexMeasureAlgebraNs σ m M N (s v) t) →
  (∀ v, AbelianHeightsNs520 x T m t (s' v) (a' v) ∧ IsLogarithmic (s' v • power_2 F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def IsFinrankExistsPred128 (g n : ℕ) : Prop := ∀ m M N : ℕ, 0 < m → ∃ c : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (σ : P.MatrixLinearNs30 E n) (h : ℝ), P.C.genus = g → P.PolyFinrankProdStruct h →
    IsWittSubspacePropPred26 σ.x (σ.p ⁻¹' P.Δ) m M N (finrank ℚ E * (m * h + c))

def IsWittSubspaceLtPred36 : Prop := ∀ g n, 0 < g → IsFinrankExistsPred128 g n

def IsWittSubspaceLePred116 : Prop := ∀ n, 2 ≤ n → IsFinrankExistsPred128 0 n

def IsWittSubspacePropPred50 {E : Type} [Field E] {C : SmoothCurve E} (x : C.CoreArithmeticNs62) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field)), IsAbelianHeightsEqPred1194 x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, AbelianHeightsNs520 x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, IsFinrankNeZeroPred12 E τ M z) ∧
    ∀ β : ℕ+ → Set E, IsAbelianHeightsPropPred28 β → ∃ y ∈ Y, (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, IsAbelianHeightsPropPred28 β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, y.1 * (z.1 / z.2) ^ m ∈ β' N

def IsValLePred10 : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve E) (x : C.CoreArithmeticNs62) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (h : ℝ), a ≠ 0 → b ≠ 0 →
  IsWittSubspacePropPred50 x T a b m k M N → IsWittSubspacePropPred26 x T m M N h → m * (logHeight a - logHeight b) ≤ k * h + c * finrank ℚ E

def IsWittSubspaceExistsPred78 : Prop := ∀ (Φ : AbelianHeightsNs544) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k : ℕ),
  IsAmple Φ.π Φ.log_eq_lem_2 → IsPresentation Φ.log_eq_lem_2 s r k → ∃ m > 0, ∃ (M : ℕ) (N : ℕ+), ∀ (E : Type) [Field E] [NumberField E]
    (φ : Φ.CoreArithmeticNs1128 E) (x : φ.C.CoreArithmeticNs62) a b, φ.i x.polynomial_rings_prop_lem_22 ∉ Set.range Φ.z → IsImage (x.1 ≫ φ.i) s a →
      IsImage (x.1 ≫ φ.i) r b → IsWittSubspacePropPred50 x (φ.i ⁻¹' Set.range Φ.z) a b m k M N

def IsWittSubspaceEqPred640 : Prop := CoreArithmeticStruct526 → CoreArithmeticNs128
def IsWittSubspaceEqPred372 : Prop := IsIdealLinIndepPrimeExistsPred → IsDerivCardNormExistsPred
def IsWittSubspaceEqPred564 : Prop := IsDerivCardNormExistsPred → AbelianHeightsNs12
def IsWittSubspaceEqPred1252 : Prop := CoreArithmeticStruct526 → CoreArithmeticNs128 → WittSubspaceStruct338 → IsWittSubspaceEqPred756 → CoreArithmeticRingNs → AbelianHeightsNs12 → IsDerivCoeffNormExistsPred
def MatrixLinearNs846 : Prop := CoreArithmeticStruct526 → MatrixLinearNs760 → CoreArithmeticNs1096 → CoreArithmeticNs2162.MatrixLinearDefsNs.IsMvpolyPolyLogHeightExistsPred → IsDerivCoeffNormExistsPred → IsAbelianHeightsLtPred42
def IsWittSubspaceEqPred1396 : Prop := CoreArithmeticStruct526 → CoreArithmeticNs1096 → IsDerivCoeffNormExistsPred → IsPolyCoeffNormExistsPred

theorem witt_subspace_prop_lem_230 (primeDef_50 : IsWittSubspaceLtPred36) (lines : IsWittSubspaceLePred116) (bound : IsValLePred10) (cells : IsWittSubspaceExistsPred78) :
    IsCoreArithmeticLePred448 := by
  intro g n hyp Φ ν ν' s r k core_arithmetic_eq_lem_17060 hk val_exists_of_deriv_coeff_lem
  obtain ⟨m, hm, M, N, hc⟩ := cells Φ ν ν' s r k core_arithmetic_eq_lem_17060 val_exists_of_deriv_coeff_lem
  obtain ⟨c, hb⟩ := bound m k M N hm
  obtain ⟨c', ht⟩ : ∃ c' : ℝ, _ := (g.eq_zero_or_pos.elim (fun e => e ▸ lines n (by omega)) (primeDef_50 g n) : IsFinrankExistsPred128 g n)
    m M N hm
  refine ⟨(c' + c / k) / m, ?_⟩
  rintro F _ _ P w gen ⟨E, _, _, _, σ, t, i, a, b, hi, hz, ha, hb', rfl⟩ h hh
  have key := hb E σ.C σ.x _ ν ν' a b _ ha.1 hb'.1
    (hc E ⟨σ.C, t, i, hi⟩ σ.x a b (fun h => P.off (σ.point ▸ hz.le h)) ha hb') (by
      have := ht F E P σ h gen hh
      rwa [← hz] at this)
  have pos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hm'
  field_simp
  ring

end Arithmetic2.SmoothCurve.ArtinGaloisNs2378
