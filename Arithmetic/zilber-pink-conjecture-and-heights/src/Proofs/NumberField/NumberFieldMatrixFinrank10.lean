import Proofs.Scheme.SchemeMatrixFinrank
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly26

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev aux_sym_9930 (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def aux_sym_638 {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def aux_sym_7848 (S : Matrix (Fin r) (Fin r) ℚ) (m : aux_sym_9930 r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def aux_sym_9860 (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def auxDef_11161 (𝔲 : Sub r) (X : ℝ) (T T' : aux_sym_3628 (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_2836 T T') ∧ aux_sym_1601 𝔮 N ∧
    ∀ T₀ ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T, ∀ T'' ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_2836 T₀ T'') → T'' ∈ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T') T'
def auxDef_12950 (𝔲 : Sub r) (B : ℕ) (T : aux_sym_3628 (g + r)) : Prop := ∃ 𝔫, aux_sym_2832.aux_sym_5787 𝔫 T ∧ aux_sym_2832.aux_sym_179 𝔫 T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T ∧
  ¬ aux_sym_2832.aux_sym_179 𝔫 T ⊆ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T ∧ aux_sym_1601 𝔫 B
def AuxNs104 (M : ℕ) (𝔲 : Sub r) (T : aux_sym_3628 (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : aux_sym_9930 r → ℤ) (c : Option (aux_sym_9930 r) → aux_sym_6119 g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * aux_sym_7848 S m = 0) ∧
    (∀ o c', O.valuation (aux_sym_2832.co M T (o, c')) ≤ O.valuation (aux_sym_2832.co M T (o, c o))) ∧
    O.valuation (∏ m, (aux_sym_2832.co M T (some m, c (some m)) / aux_sym_2832.co M T (none, c none)) ^ χ m) ≠ 1
def AuxStruct196 (M : ℕ) (𝔲 : Sub r) (T : aux_sym_3628 (g + r)) : Prop := ∃ (s : Finset (aux_sym_9930 r)) (c : Option (aux_sym_9930 r) → aux_sym_6119 g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => aux_sym_7848 S.1 m.1) ∧ aux_sym_2832.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, aux_sym_2832.co M T (some m, c (some m)) = aux_sym_2832.co M T (none, c none)
def complexDistDef_24 (𝔲 : Sub r) (V : Set (aux_sym_3628 (g + r))) (p : aux_sym_3628 (g + r)) : Prop := ∀ T : ℂ → aux_sym_3628 (g + r), complexDistDef_15 T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → mvpolyComplexDistDef_12 1 (aux_sym_6188 T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p
def aux_sym_7939 (M : ℕ) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) (y : aux_sym_3063 g r M × aux_sym_3063 g r M → k) : Prop :=
  T ∈ aux_sym_10858 g r ∧ aux_sym_9820 M ∈ k ∧ ∀ i, (y i : ℂ) = aux_sym_638 (aux_sym_2832.co M T) i

def auxDef_13956 : Prop := aux_sym_9184 fun g r M 𝔲 D => ∃ c : ℕ, ∀ p ∈ aux_sym_10858 g r, ∃ T ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p, AuxStruct196 M 𝔲 T ∧
  ∀ k : AuxStruct297, aux_sym_9820 M ∈ k → (∀ i, aux_sym_638 (D.θ p) i ∈ k) → F.AuxNs823 k.toSubfield c (aux_sym_2832.co M T)
def numberFieldFinrankDef_38 : Prop := aux_sym_9184 fun g r M 𝔲 D => ∀ (E : AuxStruct297) [NumberField E] V, F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 D.θ E) V →
  ∃ C : ℝ, ∀ T ∈ V, ∀ (k k₁ : AuxStruct297) [NumberField k] [NumberField k₁] y (t : ℝ), E ≤ k → aux_sym_9820 M ∈ k →
    (∀ i, aux_sym_638 (D.θ T) i ∈ k) → aux_sym_7939 M T k₁ y → AuxStruct196 M 𝔲 T → complexDistDef_24 𝔲 V T → aux_sym_7418 k (AuxNs104 M 𝔲 T) t →
      ht y ≤ C * (finrankLogDef_3 k + t + Module.finrank ℚ k)
def numberFieldComplexDef_9 (g r M : ℕ) (P : aux_sym_3628 (g + r) → aux_sym_3628 (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, ∀ (𝔲 : Sub r) (T T' : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y y', aux_sym_9860 𝔲 →
    aux_sym_7939 M T k y → aux_sym_7939 M T' k y' →
    (aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ auxDef_11161 𝔲 (A ^ c) T T') ∧
    (aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧ P T T' O ∧
      (T' ∉ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T) ∨ AuxNs104 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ auxDef_12950 𝔲 B T')
def auxDef_3423 : Prop := ∀ g, AuxNs1460 fun M => ∀ r, numberFieldComplexDef_9 g r M fun _ _ _ => True
def numberFieldFinrankDef_8 : Prop := ∀ g, AuxNs1460 fun M => ∀ r, ∃ c : ℕ, ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, aux_sym_7939 M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), aux_sym_2832.aux_sym_7570 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ aux_sym_2832.aux_decl_364 T) ∧ aux_sym_1601 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def aux_sym_3215 : Prop := aux_sym_9184 fun g r M _ D => ∀ (E : Subfield ℂ) V σ p p', ex (1 / (2 * M ^ 2)) ∈ E →
  F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 D.θ E) V → (∀ y ∈ E, σ y = y) → F.AuxNs39 (aux_sym_10858 g r) D.θ σ p p' →
    D.AuxNs156 V p' → D.AuxNs156 V p
def auxDef_5876 : Prop :=
  auxDef_7294 → auxDef_5661 → auxDef_2911 → schemeFinrankDef → complexDistDef_19 → finsetCardDef_18 → aux_sym_3215 → auxDef_13956 → auxDef_11107 → numberFieldFinrankDef_38 → auxDef_3423 → numberFieldFinrankDef_8 → aux_sym_2832.finrankComplexDef_4 AuxNs366

def complexDef_463 (M : ℕ) (T : aux_sym_3628 (g + r)) (O : ValuationSubring ℂ) : Prop := ∀ a : aux_sym_6975 g → ℤ, ∃ c : aux_sym_6119 g M,
  (∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i) ∧
    ∀ c', O.valuation (aux_sym_2832.co M T (none, c')) ≤ O.valuation (aux_sym_2832.co M T (none, c))
def auxDef_13753 : Prop := ∀ g, AuxNs1460 fun M => ∀ r, numberFieldComplexDef_9 g r M fun _ T' O => complexDef_463 M T' O ∧ ¬ AuxNs104 M ⊥ T' O
def auxDef_11590 : Prop := ∀ g, AuxNs1460 fun M => ∀ r, numberFieldComplexDef_9 g r M fun _ T' O => complexDef_463 M T' O

end aux_sym_2832.aux_sym_7288
