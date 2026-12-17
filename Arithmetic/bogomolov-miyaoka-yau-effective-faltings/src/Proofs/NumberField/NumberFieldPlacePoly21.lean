import Proofs.NumberField.NumberFieldPolyFinrank7
import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

open NumberField Module Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_6479
open aux_sym_279

def aux_sym_104 {R : Type} [CommRing R] (n : ℕ) (u : R) : R[X] := X ^ (n + 1) + (C ((n : R) ^ n) + C u * X) ^ n

def AuxNs3372 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F), 0 < n → (aux_sym_104 n u).Monic ∧
  (aux_sym_104 n u).natDegree = n + 1 ∧ (aux_sym_104 n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 ∧
  (u ^ (n + 1) ≠ (n + 1) ^ (n + 1) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (α : Fin (n + 1) → E), Function.Injective α ∧ aux_sym_104 n (algebraMap F E u) = ∏ i, (X - C (α i)))

def AuxNs6777 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, 0 < K ∧ ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (w : FinitePlace E), w u ≤ 1 → aux_sym_104 n u = ∏ i, (X - C (α i)) → w K ≤ aux_decl_97 w.1 α

def AuxNs3598 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ B ≥ (1 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (u : E)
  (α : Fin (n + 1) → E) (t : ℝ), IsIntegral ℤ u → aux_sym_104 n u = ∏ i, (X - C (α i)) → B ≤ t →
    (∀ v : InfinitePlace E, t ≤ v u) → finrank ℚ E * (n * Real.log t - B) ≤ diffHeight_2 α

def AuxNs5635 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (u : F) (m : ℕ), 0 < n → 0 < m →
  IsIntegral ℤ u → (∀ w : FinitePlace F, w m = 1 → w (n * (u ^ (n + 1) - (n + 1) ^ (n + 1))) = 1) →
    {w | ¬ AuxNs6688 (aux_sym_104 n u) w}.Finite ∧ primeSum_2 {w | ¬ AuxNs6688 (aux_sym_104 n u) w} ≤ finrank ℚ F * Real.log m

def AuxNs2395 : Prop := ∀ d m : ℕ, 0 < d → 0 < m → ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : F), u ^ d = m ∧
  finrank ℚ F ≤ d ∧ Real.log |(NumberField.discr F : ℝ)| ≤ finrank ℚ F * ((d - 1) * (Real.log 2 + Real.log m / d))

def aux_decl_120 (e : ℕ) (t : ℂ) : ℂ[X] :=
  X * (X ^ 2 - 1) ^ e - C (t / 2) * (X + 1) ^ (2 * e) - C (1 / (2 * t)) * (X - 1) ^ (2 * e)

def AuxNs3844 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ t : ℝ, B ≤ t → ∃ w : Fin (2 * e + 1) → ℂ,
  aux_decl_120 e t = ∏ i, (X - C (w i)) ∧ t ≤ B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ∧
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 ≤ B * t

def AuxNs3293 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ (t : ℝ) (w : Fin (2 * e + 1) → ℂ), B ≤ t →
  aux_decl_120 e t = ∏ i, (X - C (w i)) → (∀ i, w i ≠ 0) ∧ ∃ i j, t ≤ B * ‖w i‖ ∧ 2 * ‖w j‖ ≤ ‖w i‖

def AuxNs5017 : Prop := ∀ e : ℕ, ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ size f ≤ B * t ∧
  (f.map (Int.castRingHom ℂ)).comp (C (√2 : ℂ) * X) = C ((√2 : ℂ) ^ (2 * e + 1)) * aux_decl_120 e t

def AuxNs2448 : Prop := ∀ e : ℕ, 0 < e → ∃ B ≥ (1 : ℝ), ∀ M : ℝ, ∃ (t : ℝ) (f : ℤ[X]), M ≤ t ∧ f.Monic ∧
  f.natDegree = 2 * e + 1 ∧ f.coeff 0 ≠ 0 ∧ size f ≤ B * t ∧ t ≤ B * |(f.discr : ℝ)| ∧ |(f.discr : ℝ)| ≤ B * t ∧
    ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, t ≤ B * ‖α‖ ∧ 2 * ‖β‖ ≤ ‖α‖

def auxDef_12354 : Prop := polyAlgHomFinsetDef → AuxNs3372

def auxDef_2705 : Prop := polyAlgHomFinsetDef → AuxNs3372 → AuxNs6777

def auxDef_885 : Prop := AuxNs6777 → AuxNs3598

def auxDef_9341 : Prop := numberFieldPlaceAlgHomDef_4 → AuxNs3372 → AuxNs5635

def auxDef_10584 : Prop := AuxNs3372 → AuxNs3598 → AuxNs5635 → AuxNs4397

def auxDef_4968 : Prop := AuxNs3372 → AuxNs3598 → AuxNs5635 → AuxNs2395 → AuxNs2458

def auxDef_11049 : Prop := polyAlgHomFinsetDef → AuxNs3844 → AuxNs3293 → AuxNs5017 → AuxNs2448

def auxDef_8674 : Prop := AuxNs2448 → polyComplexNormDef_6

def auxDef_9950 : Prop := polyAlgHomFinsetDef → AuxNs2448 → AuxNs6075

structure AuxNs5867 : Prop where
  fld_2294 : AuxNs2395
  fld_327 : AuxNs3844
  fld_2585 : AuxNs3293
  fld_1587 : AuxNs5017
  aux_sym_3269 : auxDef_12354
  aux_sym_9960 : auxDef_2705
  aux_sym_2421 : auxDef_885
  aux_sym_8839 : auxDef_9341
  aux_sym_1645 : auxDef_10584
  aux_sym_4700 : auxDef_4968
  aux_sym_10613 : auxDef_11049
  aux_sym_492 : auxDef_8674
  aux_sym_6564 : auxDef_9950

theorem AuxNs5867.top (s : AuxNs5867) (h₁ : polyAlgHomFinsetDef) (h₂ : numberFieldPlaceAlgHomDef_4) :
    AuxNs4397 ∧ AuxNs2458 ∧ polyComplexNormDef_6 ∧ AuxNs6075 := by
  have aux_sym_3269 := s.aux_sym_3269 h₁
  have aux_sym_9960 := s.aux_sym_9960 h₁ aux_sym_3269
  have aux_sym_2421 := s.aux_sym_2421 aux_sym_9960
  have aux_sym_8839 := s.aux_sym_8839 h₂ aux_sym_3269
  have aux_sym_1645 := s.aux_sym_1645 aux_sym_3269 aux_sym_2421 aux_sym_8839
  have aux_sym_4700 := s.aux_sym_4700 aux_sym_3269 aux_sym_2421 aux_sym_8839 s.fld_2294
  have aux_sym_10613 := s.aux_sym_10613 h₁ s.fld_327 s.fld_2585 s.fld_1587
  have aux_sym_492 := s.aux_sym_492 aux_sym_10613
  have aux_sym_6564 := s.aux_sym_6564 h₁ aux_sym_10613
  exact ⟨aux_sym_1645, aux_sym_4700, aux_sym_492, aux_sym_6564⟩

end aux_sym_5167.aux_sym_7962.aux_sym_6479
