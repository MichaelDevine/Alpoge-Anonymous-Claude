import Proofs.NumberField.NumberFieldPolyLaurent

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def aux_decl_196 (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def pluriformsOn_2 (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

variable {k m} in
def IsLogarithmic2 (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • aux_decl_196 k m (u⁻¹ • D k K u)

end

def AuxNs2277 {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : AuxNs2369 F)

def submoduleIInfDef_2 (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, pluriformsOn_2 F m (aux_sym_5398 y)

def aux_sym_127 (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ AuxNs2277 q.1 t T ∧ AuxNs2277 q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def auxDef_14182 (x : C.AuxStruct13) (t : C.field) : Prop := ∀ f, AuxNs4283 x.aux_decl_415 f ↔ ∃ a ∈ aux_sym_5398 x.aux_decl_415, f = t * a

def AuxNs6166 (x : C.AuxStruct13) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • aux_decl_196 F m (D F _ t) ∈ C.submoduleIInfDef_2 T m ∧ AuxNs4283 x.aux_decl_415 (s - algebraMap F _ a) ∧ a ≠ 0

def AuxNs785 [NumberField F] (x : C.AuxStruct13) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)
  (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field) (a' : FinitePlace F → F),
  auxDef_14182 x t → (∀ v, AuxNs6166 x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.aux_sym_127 σ m (s v) t ≤ 1) →
  (∀ v, AuxNs6166 x T m t (s' v) (a' v) ∧ IsLogarithmic2 (s' v • aux_decl_196 F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def schemeAlgHomDef {E : Type} [Field E] [Algebra F E] {C' : AuxNs2369 E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

def numberFieldFinrankCardDef_4 (g n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (C' : AuxNs2369 E) (p : C'.X ⟶ P.C.X) (x' : C'.AuxStruct13) S,
  finrank ℚ F ≤ r → P.C.aux_sym_2928 = g → P.Δ.card = n → P.aux_sym_327 = n → schemeAlgHomDef p → p x'.aux_decl_415 = P.x.aux_decl_415 →
  P.finsetDef_191 S → ∀ m : ℕ, 0 < m → AuxNs785 x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)

def numberFieldRingHomComplexDef_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (m : ℕ),
  (∀ x : C.AuxStruct13, ∃ t, auxDef_14182 x t ∧ Transcendental F t) ∧ ∀ t : C.field, Transcendental F t →
    (Function.Bijective fun s : C.field => s • aux_decl_196 F m (D F _ t)) ∧ ∀ (σ : F →+* ℂ) (s s' t' : C.field), 0 < m →
      s • aux_decl_196 F m (D F _ t) = s' • aux_decl_196 F m (D F _ t') → C.aux_sym_127 σ m s t = C.aux_sym_127 σ m s' t'

def algHomDef_38 : Prop := ∀ (F E : Type) [Field F] [PerfectField F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : AuxNs2369 F), (∃ (C' : AuxNs2369 E) (p : C'.X ⟶ C.X), schemeAlgHomDef p) ∧ ∀ (C' : AuxNs2369 E)
    (p : C'.X ⟶ C.X), schemeAlgHomDef p → C'.aux_sym_2928 = C.aux_sym_2928 ∧ ∃ e : C.AuxStruct13 → C'.AuxStruct13,
      (∀ x, p ⁻¹' {x.aux_decl_415} = {(e x).aux_decl_415}) ∧ ∀ x j, laurentAlgHomDef_15 x j → ∃ j', laurentAlgHomDef_15 (e x) j' ∧
        regularOff_2 j' = aux_sym_383 (regularOff_2 j) E ∧ ∀ y χ χ', AuxNs1041 j y χ → (AuxNs1041 j' (e y) χ' ↔
          ∀ (c : regularOff_2 j) (c' : regularOff_2 j'), c'.1 = c.1.map (algebraMap F E) → χ' c' = algebraMap F E (χ c))

def numberFieldAlgHomDef_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (x : C.AuxStruct13) j (n m : ℕ)
  (y : Fin n → C.AuxStruct13) (χ : Fin n → regularOff_2 j →ₐ[F] F) (h : ℝ), laurentAlgHomDef_15 x j → 0 < m →
  (∀ i, AuxNs1041 j (y i) (χ i)) → (AuxNs785 x (.range fun i => (y i).aux_decl_415) m h ↔ PolarFormsLe2 m χ h)

def auxDef_3455 : Prop := ∀ (g r : ℕ) (a b B : ℝ), (numberFieldFinrankCardDef_4 g 0 r a b B ↔ numberFieldLaurentFinrankDef_4 g r a b B) ∧
  ∀ n, numberFieldFinrankCardDef_4 g n r (1 + a) (1 + a) B ↔ numberFieldFinrankAlgHomDef_2 g n r a B

end aux_sym_5167.AuxNs2369
