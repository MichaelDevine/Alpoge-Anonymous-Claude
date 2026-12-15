import Proofs.WittSubspace.ParshinArtinGaloisNs846

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting
open scoped Classical

def FinPlaceStruct2 (p : ∀ (F : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462], p F

section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def val_iff_lem_8 (l : FinitePlace F) : ℝ := Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)

variable (F) in
def IsSumLtPred : ℝ := Real.log |(discr F : ℝ)|

variable (F) in
structure WittSubspaceNs14 where
  p : FinitePlace F → ℕ
  π : FinitePlace F → F
  prime : ∀ l, (p l).Prime
  lt : ∀ l : FinitePlace F, l (p l) < 1
  le : ∀ l, Real.log (p l) ≤ val_iff_lem_8 l
  size : ∀ l : FinitePlace F, l (π l) = Real.exp (-val_iff_lem_8 l)
  top : ∀ (l : FinitePlace F) (a : F), l a < 1 → l a ≤ l (π l)

def WittSubspaceNs14.matrix_linear_ne_zero_lem_412 (P : WittSubspaceNs14 F) (l : FinitePlace F) : ℝ := Real.log (l (P.π l / P.p l))

variable [Algebra F ArtinGaloisStruct462] [Algebra E ArtinGaloisStruct462]

def WittSubspaceWeightNs2 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (l : FinitePlace F) : Prop :=
  IsNonarchimedean v ∧ ∃ t : ℝ, 0 < t ∧ ∀ a : F, v (up a) = l a ^ t

structure Std (T : Ext E) : Prop where
  inf : ∀ v, ∃ σ : ArtinGaloisStruct462 →+* ℂ, ∀ a, T.inf v a = ‖σ a‖
  fin : ∀ v, IsNonarchimedean (T.fin v)

variable (F) in
structure Below (T : Ext E) where
  inf : InfinitePlace E → InfinitePlace F
  fin : FinitePlace E → FinitePlace F
  t : FinitePlace E → ℝ
  pos : ∀ v, 1 ≤ t v
  inf_eq : ∀ v (a : F), T.inf v (up a) = inf v a
  mvpoly_poly_exists_lem_152 : ∀ v (a : F), T.fin v (up a) = fin v a ^ t v
  fibre : ∀ l, {v | fin v = l}.Finite
  inf_place_fld_2 : ∀ φ : InfinitePlace F → ℝ,
    finrank ℚ F * ∑ v, v.mult * φ (inf v) = finrank ℚ E * ∑ l, l.mult * φ l
  finrank_sum_eq_of_fin_place_lem : ∀ φ : FinitePlace F → ℝ, (Function.support φ).Finite →
    finrank ℚ F * ∑ᶠ v, t v * φ (fin v) = finrank ℚ E * ∑ᶠ l, φ l

end

def IsWittSubspaceExistsPred268 : Prop := FinPlaceStruct2 fun E _ _ _ => ∃ T : Ext E, Std T
def WittSubspaceNs318 : Prop := IsWittSubspaceExistsPred268

def CoreArithmeticNs102 : Prop := FinPlaceStruct2 fun F _ _ _ => ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, IsNonarchimedean v →
  (∃ n : ℕ, n ≠ 0 ∧ v n < 1) → ∃ l : FinitePlace F, WittSubspaceWeightNs2 v l
def IsWittSubspaceEqPred878 : Prop := CoreArithmeticNs102

def ComplexAnalyticNs2 : Prop := FinPlaceStruct2 fun F _ _ _ => ∀ v (l : FinitePlace F), WittSubspaceWeightNs2 v l →
  ∃ v' : AbsoluteValue ArtinGaloisStruct462 ℝ, (∀ a : F, v' (up a) = l a) ∧ ∀ a, v' a ≤ 1 ↔ v a ≤ 1
def IsMvpolyPolyEqZeroPred44 : Prop := ComplexAnalyticNs2

def WittSubspaceSystemNs : Prop := FinPlaceStruct2 fun E _ _ _ =>
  (∀ (T : Ext E) (φ : InfinitePlace E → ℝ) (ψ : FinitePlace E → ℝ), ∃ y : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ,
    (∀ v, y (T.inf v) = φ v) ∧ ∀ v, y (T.fin v) = ψ v) ∧
  (∀ Z : Finset ArtinGaloisStruct462, ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra E' ArtinGaloisStruct462),
    ArtinGaloisNs846 E ≤ ArtinGaloisNs846 E' ∧ ∀ a ∈ Z, ArtinGaloisNs846 E' a) ∧
  (∀ a : ArtinGaloisStruct462, (∀ γ : ArtinGaloisStruct462 ≃ₐ[E] ArtinGaloisStruct462, γ a = a) → ArtinGaloisNs846 E a) ∧ 0 ≤ IsSumLtPred E ∧
  ∀ n : ℕ, n ≠ 0 → (Function.support fun v : FinitePlace E => Real.log (v n)).Finite ∧
    ∑ᶠ v : FinitePlace E, Real.log (v n) = -(finrank ℚ E * Real.log n)
def IsWittSubspaceEqPred1080 : Prop := WittSubspaceSystemNs

def InfPlaceFinrankSumStruct : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (φ : InfinitePlace F → ℝ),
    ∑ v : InfinitePlace E, v.mult * φ (v.comap (algebraMap F E)) = finrank F E * ∑ l, l.mult * φ l
def IsWittSubspaceEqPred1036 : Prop := InfPlaceFinrankSumStruct

def FinPlaceFinrankSumStruct2 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  ∃ (f : FinitePlace E → FinitePlace F) (t : FinitePlace E → ℕ), (∀ v, 0 < t v) ∧
    (∀ v (a : F), v (algebraMap F E a) = f v a ^ t v) ∧
    ∀ l, ∃ S : Finset (FinitePlace E), (∀ v, v ∈ S ↔ f v = l) ∧ ∑ v ∈ S, t v = finrank F E
def ArtinGaloisNs578 : Prop := FinPlaceFinrankSumStruct2

def IsWittSubspaceLePred208 : Prop := FinPlaceStruct2 fun F _ _ _ => FinPlaceStruct2 fun E _ _ _ => ∀ T : Ext E, ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E →
  Nonempty (Below F T)
def IsWittSubspaceEqPred1318 : Prop := InfPlaceFinrankSumStruct → FinPlaceFinrankSumStruct2 → IsWittSubspaceLePred208

def IsLogHeightFinrankEqPred : Prop := FinPlaceStruct2 fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E),
  Height.logHeight a = finrank ℚ E * height_2 fun i => up (a i)
def IsWittSubspaceEqPred492 : Prop := InfPlaceFinrankSumStruct → FinPlaceFinrankSumStruct2 → IsLogHeightFinrankEqPred

def AbelianHeightsNs154 : Prop := FinPlaceStruct2 fun E _ _ _ => ∀ (T : Ext E) (ι : Type) [Finite ι] (a : ι → ArtinGaloisStruct462),
  (∀ i, ArtinGaloisNs846 E (a i)) → (a ≠ 0 → (Function.support fun v => Real.log (⨆ i, T.fin v (a i))).Finite ∧
    T.matrix_linear_eq_lem_60 (fun v => Real.log (⨆ i, v (a i))) = finrank ℚ E * height_2 a) ∧
  (Function.support fun v => Real.log (max 1 (⨆ i, T.fin v (a i)))).Finite ∧
    T.matrix_linear_eq_lem_60 (fun v => Real.log (max 1 (⨆ i, v (a i)))) = finrank ℚ E * ht a
def IsWittSubspaceEqPred554 : Prop := IsLogHeightFinrankEqPred → AbelianHeightsNs154

def CoreArithmeticNs2396 : Prop := (∀ (ι κ : Type) [Finite ι] [Finite κ] (a : ι → ArtinGaloisStruct462) (a' : κ → ArtinGaloisStruct462),
  (∀ j, a' j = 0 ∨ a' j = 1 ∨ ∃ i, a' j = a i) → 0 ≤ ht a' ∧ ht a' ≤ ht a) ∧
  FinPlaceStruct2 fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E) (i : ι),
    Height.logHeight₁ (a i) ≤ finrank ℚ E * ht fun i => up (a i)
def IsWittSubspaceEqPred1188 : Prop := WittSubspaceSystemNs → IsLogHeightFinrankEqPred → CoreArithmeticNs2396

def WittSubspaceStruct228 : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (WittSubspaceNs14 F)
def IsWittSubspaceEqPred702 : Prop := WittSubspaceStruct228

def PolynomialRingsLocalNs : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : WittSubspaceNs14 F),
  (Function.support P.matrix_linear_ne_zero_lem_412).Finite ∧ ∑ᶠ l, P.matrix_linear_ne_zero_lem_412 l ≤ IsSumLtPred F
def IsWittSubspaceEqPred1588 : Prop := PolynomialRingsLocalNs

def IsInfPlaceFinrankExpExistsPred2 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (IsSumLtPred F + 1))
def IsWittSubspaceEqPred288 : Prop := IsInfPlaceFinrankExpExistsPred2

def ConvexMeasureNs14 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (IsSumLtPred F + 1))
def IsWittSubspaceEqPred1024 : Prop := IsInfPlaceFinrankExpExistsPred2 → ConvexMeasureNs14

def ConvexMeasureNs1584 : Prop := ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ FinPlaceStruct2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + val_iff_lem_8 l) + IsSumLtPred F + 1)
def IsSchemesCurvesEqPred40 : Prop := WittSubspaceSystemNs → IsLogHeightFinrankEqPred → WittSubspaceStruct228 → ConvexMeasureNs14 → ConvexMeasureNs1584

def Flat : Prop := FinPlaceStruct2 fun F _ _ _ => ∀ v (l : FinitePlace F), WittSubspaceWeightNs2 v l → ∀ (ι : Type) [Finite ι]
  (x : ι → ArtinGaloisStruct462), (∀ i, v (x i) ≤ 1) → ∃ (n : ℕ) (β : Fin n → ArtinGaloisStruct462) (z : Fin n → ι → F), LinearIndependent F β ∧
    (∀ j, v (β j) ≤ 1 ∧ ∀ i, l (z j i) ≤ 1) ∧ ∀ i, x i = ∑ j, β j * up (z j i)
def IsWittSubspaceEqPred1152 : Prop := Flat

structure WittSubspaceNs188 : Prop where
  ext : IsWittSubspaceExistsPred268
  restrict : CoreArithmeticNs102
  root : ComplexAnalyticNs2
  plain : WittSubspaceSystemNs
  below : IsWittSubspaceLePred208
  rel : IsLogHeightFinrankEqPred
  sum : AbelianHeightsNs154
  part : CoreArithmeticNs2396
  IsDisjointAbsPrimeEventuallyPred : WittSubspaceStruct228
  sumDef_50 : PolynomialRingsLocalNs
  patch : ConvexMeasureNs1584
  flat : Flat

end Arithmetic2.Parshin.WittSubspaceNs2
