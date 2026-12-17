module
public import Proofs.NumberField.NumberFieldPolyFinrank16

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial AuxNs3019.AuxNs6255

def AuxNs2835 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (mvpolyDef_291 n), ∀ [℘.IsPrime],
  (¬ ∃ (K : Type) (_ : Field K) (_ : Algebra (auxDef_4370 ℘) K) (t y : K), AuxNs6188 (mvpolyIdealAlgHomDef ℘) t y) →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
      AuxNs6188 G t y → auxDef_682 G n → ¬ mvpolyIdealAevalDef_12 ℘ f (coeffDef_3 n G)

def AuxNs980 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (mvpolyDef_291 n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (auxDef_4370 ℘) K] (t y : K), AuxNs6188 (mvpolyIdealAlgHomDef ℘) t y → ¬ AuxNs699 (auxDef_4370 ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      AuxNs699 F K' → AuxNs6188 G t' y' → auxDef_682 G n → ¬ mvpolyIdealAevalDef_12 ℘ f (coeffDef_3 n G)

def numberFieldPolyIdealDef_4 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (mvpolyDef_291 n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (auxDef_4370 ℘) K] (t y : K), AuxNs6188 (mvpolyIdealAlgHomDef ℘) t y → AuxNs699 (auxDef_4370 ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      AuxNs699 F K' → AuxNs6188 G t' y' → auxDef_682 G n → mvpolyIdealAevalDef_12 ℘ f (coeffDef_3 n G) →
        aux_sym_2928 F K' = aux_sym_2928 (auxDef_4370 ℘) K

def auxDef_5449 : Prop := AuxNs2835 → AuxNs980 → numberFieldPolyIdealDef_4 → numberFieldPolyIdealDef_2

end aux_sym_5167.aux_sym_9420
