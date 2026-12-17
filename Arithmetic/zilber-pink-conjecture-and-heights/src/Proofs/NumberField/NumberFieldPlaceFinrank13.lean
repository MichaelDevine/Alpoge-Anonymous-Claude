module
public import Proofs.WittVector.WittNumberFieldPlace2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
open aux_sym_5167.V.aux_sym_309 NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

def AuxNs1216 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def AuxNs4252 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

def AuxNs2162 : Prop := ∀ (F φ : Type) [Field F] [NumberField F] [Finite φ] (I : Ideal (𝓞 F)) (x : φ → 𝓞 F),
  (∀ f, x f ∈ I ∧ x f ≠ 0) → ∀ b : FinitePlace F → φ,
    Real.log (Ideal.absNorm I) ≤ -∑ᶠ w : FinitePlace F, Real.log (w (x (b w) : F))

def AuxNs901 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)) (u : 𝓞 F), u ∈ I → u ≠ 0 →
  ∀ S : Set (FinitePlace F), (∀ w ∈ S, ∃ x ∈ I, w (x : F) = 1) →
    -∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) ≤
      aux_sym_17 (Algebra.norm ℤ u) - Real.log (Ideal.absNorm I)

def numberFieldPlaceFinrankDef_72 : Prop := ∀ (F ζ : Type) [Field F] [NumberField F] [Fintype ζ] (z : ζ → F),
  ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ (∀ x ∈ I, ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i) ∧
    Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
    ∀ w : FinitePlace F, (∀ i, w (z i) ≤ 1) → ∃ x ∈ I, w (x : F) = 1

def numberFieldPlaceFinrankDef_27 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
    K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
      ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * aux_sym_7133 F

def numberFieldPlaceFinrankDef_53 : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), aux_sym_7133 F ≤ H → (∀ i, ht (z i) ≤ H) →
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧ aux_sym_2211 n ≤ K * H ∧
      -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤ K * aux_sym_7133 F

def numberFieldFinrankIdealDef_13 : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (H : ℝ), L₀ ≠ 0 → aux_sym_7133 F ≤ H → aux_sym_2211 L₀ ≤ H →
    ∃ U M x : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ aux_sym_2211 U ≤ K * H ∧ aux_sym_2211 M ≤ K * aux_sym_7133 F ∧
      x ∈ Ideal.span (insert L₀ (Set.range L)) ∧ M * L₀ = U * x ∧
      aux_sym_17 (Algebra.norm ℤ L₀) - Real.log (Ideal.absNorm (Ideal.span (insert L₀ (Set.range L)))) ≤
        aux_sym_17 (Algebra.norm ℤ U) + K * aux_sym_7133 F

def numberFieldFinrankIdealDef_42 : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (x : 𝓞 F) (H : ℝ), L₀ ≠ 0 → aux_sym_7133 F ≤ H → aux_sym_2211 L₀ ≤ H →
    (∀ f, aux_sym_2211 (L f) ≤ H) → aux_sym_2211 x ≤ H → x ∈ Ideal.span (insert L₀ (Set.range L)) →
    ∃ (g : φ → 𝓞 F) (μ : 𝓞 F), x = ∑ f, g f * L f + μ * L₀ ∧ (∀ f, aux_sym_2211 (g f) ≤ K * H) ∧ aux_sym_2211 μ ≤ K * H

def numberFieldPlaceFinrankDef_86 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J T : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ), aux_sym_7133 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) → 0 ≤ T → T ≤ C * J →
    ∃ (n : φ → 𝓞 F) (w : φ → ζ → 𝓞 F) (y : φ → 𝓞 F) (ν ν' : ℝ),
      (∀ f, n f ≠ 0 ∧ aux_sym_2211 (n f) ≤ ν ∧ ∀ i, (w f i : F) = n f * z f i ∧ aux_sym_2211 (w f i) ≤ ν) ∧
      (∀ f, aux_sym_2211 (y f) ≤ ν') ∧ T ≤ ν ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ ∑ f, (y f : F) * n f ^ A / β f ≠ 0 ∧
      d * (ν' + A * ν) ≤
        ∑ v : InfinitePlace F, v.mult * (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) +
          N * aux_sym_7133 F

def AuxNs6860 : Prop := auxDef_6669 → numberFieldPlaceFinrankDef_72
def AuxNs5732 : Prop := AuxNs770 → numberFieldPlaceFinrankDef_72 → numberFieldPlaceFinrankDef_27
def AuxNs3542 : Prop := numberFieldPlaceDef_4 → AuxNs770 → numberFieldPlaceFinrankDef_72 → AuxNs901 → numberFieldPlaceFinrankDef_53
def auxDef_7077 : Prop := numberFieldPlaceDef_4 → AuxNs770 → numberFieldFinrankIdealDef_13
def AuxNs3901 : Prop := numberFieldPlaceDef_4 → numberFieldFinrankDef_29 → numberFieldFinrankIdealDef_42
def AuxNs5167 : Prop := numberFieldPlaceDef_4 → AuxNs770 → AuxNs4252 → numberFieldPlaceFinrankDef_27 → numberFieldPlaceFinrankDef_86
def AuxNs3768 : Prop := numberFieldPlaceDef_4 → auxDef_6669 → AuxNs4252 → AuxNs1216 → AuxNs2162 →
  numberFieldPlaceFinrankDef_53 → numberFieldFinrankIdealDef_13 → numberFieldFinrankIdealDef_42 → numberFieldPlaceFinrankDef_86 → AuxNs278

theorem aux_lem_2328 (product : AuxNs1216) (absNorm : AuxNs2162) (aux_sym_7742 : AuxNs901)
    (aux_sym_6661 : AuxNs4252) (ideal : AuxNs6860) (sized : AuxNs5732)
    (coprime : AuxNs3542) (quotient : auxDef_7077) (reduce : AuxNs3901)
    (infinite : AuxNs5167) (parts : AuxNs3768) : auxDef_11852 := fun aux_sym_8186 aux_sym_4647 residue denominator =>
  parts aux_sym_8186 denominator aux_sym_6661 product absNorm (coprime aux_sym_8186 aux_sym_4647 (ideal denominator) aux_sym_7742)
    (quotient aux_sym_8186 aux_sym_4647) (reduce aux_sym_8186 residue)
    (infinite aux_sym_8186 aux_sym_4647 aux_sym_6661 (sized aux_sym_4647 (ideal denominator)))

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
