import Proofs.Integration.IntegralIntermediateFieldNumberField2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946
open scoped Classical

def numberFieldDef_25 (p : ∀ (F : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787], p F

section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def aux_sym_225 (l : FinitePlace F) : ℝ := Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)

variable (F) in
def aux_decl_142 : ℝ := Real.log |(discr F : ℝ)|

variable (F) in
structure AuxNs72 where
  p : FinitePlace F → ℕ
  π : FinitePlace F → F
  prime : ∀ l, (p l).Prime
  lt : ∀ l : FinitePlace F, l (p l) < 1
  le : ∀ l, Real.log (p l) ≤ aux_sym_225 l
  size : ∀ l : FinitePlace F, l (π l) = Real.exp (-aux_sym_225 l)
  top : ∀ (l : FinitePlace F) (a : F), l a < 1 → l a ≤ l (π l)

def AuxNs72.aux_sym_5212 (P : AuxNs72 F) (l : FinitePlace F) : ℝ := Real.log (l (P.π l / P.p l))

variable [Algebra F aux_sym_7787] [Algebra E aux_sym_7787]

def AuxNs4698 (v : AbsoluteValue aux_sym_7787 ℝ) (l : FinitePlace F) : Prop :=
  IsNonarchimedean v ∧ ∃ t : ℝ, 0 < t ∧ ∀ a : F, v (up a) = l a ^ t

structure Std (T : Ext E) : Prop where
  inf : ∀ v, ∃ σ : aux_sym_7787 →+* ℂ, ∀ a, T.inf v a = ‖σ a‖
  fin : ∀ v, IsNonarchimedean (T.fin v)

variable (F) in
structure AuxNs1162 (T : Ext E) where
  inf : InfinitePlace E → InfinitePlace F
  fin : FinitePlace E → FinitePlace F
  t : FinitePlace E → ℝ
  pos : ∀ v, 1 ≤ t v
  inf_eq : ∀ v (a : F), T.inf v (up a) = inf v a
  aux_sym_5051 : ∀ v (a : F), T.fin v (up a) = fin v a ^ t v
  fibre : ∀ l, {v | fin v = l}.Finite
  place_fld : ∀ φ : InfinitePlace F → ℝ,
    finrank ℚ F * ∑ v, v.mult * φ (inf v) = finrank ℚ E * ∑ l, l.mult * φ l
  aux_sym_5018 : ∀ φ : FinitePlace F → ℝ, (Function.support φ).Finite →
    finrank ℚ F * ∑ᶠ v, t v * φ (fin v) = finrank ℚ E * ∑ᶠ l, φ l

end

def auxDef_12040 : Prop := numberFieldDef_25 fun E _ _ _ => ∃ T : Ext E, Std T
def AuxNs1982 : Prop := auxDef_12040

def AuxNs206 : Prop := numberFieldDef_25 fun F _ _ _ => ∀ v : AbsoluteValue aux_sym_7787 ℝ, IsNonarchimedean v →
  (∃ n : ℕ, n ≠ 0 ∧ v n < 1) → ∃ l : FinitePlace F, AuxNs4698 v l
def auxDef_7701 : Prop := AuxNs206

def AuxNs153 : Prop := numberFieldDef_25 fun F _ _ _ => ∀ v (l : FinitePlace F), AuxNs4698 v l →
  ∃ v' : AbsoluteValue aux_sym_7787 ℝ, (∀ a : F, v' (up a) = l a) ∧ ∀ a, v' a ≤ 1 ↔ v a ≤ 1
def auxDef_10650 : Prop := AuxNs153

def AuxNs5089 : Prop := numberFieldDef_25 fun E _ _ _ =>
  (∀ (T : Ext E) (φ : InfinitePlace E → ℝ) (ψ : FinitePlace E → ℝ), ∃ y : AbsoluteValue aux_sym_7787 ℝ → ℝ,
    (∀ v, y (T.inf v) = φ v) ∧ ∀ v, y (T.fin v) = ψ v) ∧
  (∀ Z : Finset aux_sym_7787, ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra E' aux_sym_7787),
    AuxStruct101 E ≤ AuxStruct101 E' ∧ ∀ a ∈ Z, AuxStruct101 E' a) ∧
  (∀ a : aux_sym_7787, (∀ γ : aux_sym_7787 ≃ₐ[E] aux_sym_7787, γ a = a) → AuxStruct101 E a) ∧ 0 ≤ aux_decl_142 E ∧
  ∀ n : ℕ, n ≠ 0 → (Function.support fun v : FinitePlace E => Real.log (v n)).Finite ∧
    ∑ᶠ v : FinitePlace E, Real.log (v n) = -(finrank ℚ E * Real.log n)
def auxDef_9548 : Prop := AuxNs5089

def numberFieldPlaceFinrankDef_54 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (φ : InfinitePlace F → ℝ),
    ∑ v : InfinitePlace E, v.mult * φ (v.comap (algebraMap F E)) = finrank F E * ∑ l, l.mult * φ l
def auxDef_9152 : Prop := numberFieldPlaceFinrankDef_54

def numberFieldPlaceFinrankDef_45 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  ∃ (f : FinitePlace E → FinitePlace F) (t : FinitePlace E → ℕ), (∀ v, 0 < t v) ∧
    (∀ v (a : F), v (algebraMap F E a) = f v a ^ t v) ∧
    ∀ l, ∃ S : Finset (FinitePlace E), (∀ v, v ∈ S ↔ f v = l) ∧ ∑ v ∈ S, t v = finrank F E
def AuxNs1437 : Prop := numberFieldPlaceFinrankDef_45

def auxDef_13961 : Prop := numberFieldDef_25 fun F _ _ _ => numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, AuxStruct101 F ≤ AuxStruct101 E →
  Nonempty (AuxNs1162 F T)
def auxDef_11718 : Prop := numberFieldPlaceFinrankDef_54 → numberFieldPlaceFinrankDef_45 → auxDef_13961

def finrankDef_8 : Prop := numberFieldDef_25 fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E),
  Height.logHeight a = finrank ℚ E * aux_decl_136 fun i => up (a i)
def auxDef_4162 : Prop := numberFieldPlaceFinrankDef_54 → numberFieldPlaceFinrankDef_45 → finrankDef_8

def AuxNs1887 : Prop := numberFieldDef_25 fun E _ _ _ => ∀ (T : Ext E) (ι : Type) [Finite ι] (a : ι → aux_sym_7787),
  (∀ i, AuxStruct101 E (a i)) → (a ≠ 0 → (Function.support fun v => Real.log (⨆ i, T.fin v (a i))).Finite ∧
    T.aux_sym_134 (fun v => Real.log (⨆ i, v (a i))) = finrank ℚ E * aux_decl_136 a) ∧
  (Function.support fun v => Real.log (max 1 (⨆ i, T.fin v (a i)))).Finite ∧
    T.aux_sym_134 (fun v => Real.log (max 1 (⨆ i, v (a i)))) = finrank ℚ E * ht a
def auxDef_4678 : Prop := finrankDef_8 → AuxNs1887

def AuxNs4077 : Prop := (∀ (ι κ : Type) [Finite ι] [Finite κ] (a : ι → aux_sym_7787) (a' : κ → aux_sym_7787),
  (∀ j, a' j = 0 ∨ a' j = 1 ∨ ∃ i, a' j = a i) → 0 ≤ ht a' ∧ ht a' ≤ ht a) ∧
  numberFieldDef_25 fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E) (i : ι),
    Height.logHeight₁ (a i) ≤ finrank ℚ E * ht fun i => up (a i)
def auxDef_10471 : Prop := AuxNs5089 → finrankDef_8 → AuxNs4077

def numberFieldDef_151 : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (AuxNs72 F)
def auxDef_6019 : Prop := numberFieldDef_151

def AuxNs390 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : AuxNs72 F),
  (Function.support P.aux_sym_5212).Finite ∧ ∑ᶠ l, P.aux_sym_5212 l ≤ aux_decl_142 F
def auxDef_14169 : Prop := AuxNs390

def numberFieldPlaceFinrankDef_9 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (aux_decl_142 F + 1))
def auxDef_2570 : Prop := numberFieldPlaceFinrankDef_9

def aux_sym_49 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (aux_decl_142 F + 1))
def auxDef_9034 : Prop := numberFieldPlaceFinrankDef_9 → aux_sym_49

def AuxNs4935 : Prop := ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + aux_sym_225 l) + aux_decl_142 F + 1)
def auxDef_1561 : Prop := AuxNs5089 → finrankDef_8 → numberFieldDef_151 → aux_sym_49 → AuxNs4935

def Flat : Prop := numberFieldDef_25 fun F _ _ _ => ∀ v (l : FinitePlace F), AuxNs4698 v l → ∀ (ι : Type) [Finite ι]
  (x : ι → aux_sym_7787), (∀ i, v (x i) ≤ 1) → ∃ (n : ℕ) (β : Fin n → aux_sym_7787) (z : Fin n → ι → F), LinearIndependent F β ∧
    (∀ j, v (β j) ≤ 1 ∧ ∀ i, l (z j i) ≤ 1) ∧ ∀ i, x i = ∑ j, β j * up (z j i)
def auxDef_10192 : Prop := Flat

structure AuxNs1230 : Prop where
  ext : auxDef_12040
  restrict : AuxNs206
  root : AuxNs153
  plain : AuxNs5089
  below : auxDef_13961
  rel : finrankDef_8
  sum : AuxNs1887
  part : AuxNs4077
  aux_sym_5528 : numberFieldDef_151
  aux_sym_654 : AuxNs390
  patch : AuxNs4935
  flat : Flat

end aux_sym_5167.AuxNs6225.AuxNs9
