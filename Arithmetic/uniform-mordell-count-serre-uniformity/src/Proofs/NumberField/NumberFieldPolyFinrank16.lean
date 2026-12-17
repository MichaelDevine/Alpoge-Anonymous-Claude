module
public import Proofs.MvPolynomial.MvpolyPolyIdeal38

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open NumberField Module Polynomial AuxNs3019.AuxNs6255

def numberFieldPolyFinrankDef_57 (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ) (I : Ideal (mvpolyDef_291 n)) (f : mvpolyDef_291 n) : Prop :=
  ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], AuxNs699 F K → AuxNs3019.AuxNs6255.aux_sym_2928 F K = g →
      ∀ (G : F[X][X]) (t y : K), AuxNs6188 G t y → auxDef_682 G n → mvpolyIdealAevalDef_12 I f (coeffDef_3 n G) →
        ∀ J : ℝ, aux_decl_136 G ≤ J →
          (N : ℕ∞) < {O ∈ aux_decl_252 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
            aux_sym_4157.ht a ≤ A * J}.encard →
          ∃ (G' : F[X][X]) (t' y' : K), AuxNs6188 G' t' y' ∧ auxDef_682 G' n₀ ∧
            aux_decl_136 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def numberFieldPolyFinrankDef_44 (𝒟 : Set ℕ) (g n N : ℕ) (A : ℝ) (I : Ideal (mvpolyDef_291 n)) (f : mvpolyDef_291 n) : Prop :=
  ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], AuxNs699 F K → AuxNs3019.AuxNs6255.aux_sym_2928 F K = g →
      ∀ (G : F[X][X]) (t y : K), AuxNs6188 G t y → auxDef_682 G n → mvpolyIdealAevalDef_12 I f (coeffDef_3 n G) →
        {O ∈ aux_decl_252 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          aux_sym_4157.ht a ≤ A * (aux_decl_136 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def idealDef_50 : Prop := ∀ (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ),
  (∀ ℘ : Ideal (mvpolyDef_291 n), ℘.IsPrime → ∃ f ∉ ℘, numberFieldPolyFinrankDef_57 𝒟 g n₀ n A η ℘ f) → numberFieldPolyFinrankDef_57 𝒟 g n₀ n A η ⊥ 1

def idealDef_47 : Prop := ∀ (𝒟 : Set ℕ) (g n : ℕ),
  (∀ ℘ : Ideal (mvpolyDef_291 n), ℘.IsPrime → ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ numberFieldPolyFinrankDef_44 𝒟 g n N A ℘ f) →
    ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ numberFieldPolyFinrankDef_44 𝒟 g n N A ⊥ 1

def idealDef_70 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (mvpolyDef_291 n), ℘.IsPrime → ∃ f ∉ ℘, numberFieldPolyFinrankDef_57 𝒟 g n₀ n A η ℘ f

def AuxNs6683 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (mvpolyDef_291 n), ℘.IsPrime →
  ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ numberFieldPolyFinrankDef_44 𝒟 g n N A ℘ f

def numberFieldPolyIdealDef_2 : Prop := ∀ g n : ℕ, ∀ ℘ : Ideal (mvpolyDef_291 n), ∀ [℘.IsPrime],
  (∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
    AuxNs699 F K → AuxNs3019.AuxNs6255.aux_sym_2928 F K = g → AuxNs6188 G t y → auxDef_682 G n → ¬ mvpolyIdealAevalDef_12 ℘ f (coeffDef_3 n G)) ∨
  ∃ (K : Type) (_ : Field K) (_ : Algebra (auxDef_4370 ℘) K) (t y : K), AuxNs699 (auxDef_4370 ℘) K ∧
    AuxNs3019.AuxNs6255.aux_sym_2928 (auxDef_4370 ℘) K = g ∧ AuxNs6188 (mvpolyIdealAlgHomDef ℘) t y

def idealDef_26 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (mvpolyDef_291 n), ∀ [℘.IsPrime], ∀ (K : Type) [Field K] [Algebra (auxDef_4370 ℘) K] (t y : K),
    AuxNs699 (auxDef_4370 ℘) K → AuxNs3019.AuxNs6255.aux_sym_2928 (auxDef_4370 ℘) K = g → AuxNs6188 (mvpolyIdealAlgHomDef ℘) t y →
      ∃ f ∉ ℘, numberFieldPolyFinrankDef_57 𝒟 g n₀ n A η ℘ f

def idealDef_33 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (mvpolyDef_291 n), ∀ [℘.IsPrime],
  ∀ (K : Type) [Field K] [Algebra (auxDef_4370 ℘) K] (t y : K),
    AuxNs699 (auxDef_4370 ℘) K → AuxNs3019.AuxNs6255.aux_sym_2928 (auxDef_4370 ℘) K = g → AuxNs6188 (mvpolyIdealAlgHomDef ℘) t y →
      ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ numberFieldPolyFinrankDef_44 𝒟 g n N A ℘ f

def auxDef_1385 : Prop := ∀ 𝒟 : Set ℕ, numberFieldPolyIdealDef_2 → idealDef_26 𝒟 → idealDef_70 𝒟

def auxDef_3117 : Prop := ∀ 𝒟 : Set ℕ, numberFieldPolyIdealDef_2 → idealDef_33 𝒟 → AuxNs6683 𝒟

end aux_sym_5167.aux_sym_9420
