import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceNe2

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem galois_number_field_le_lem_3 {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : aux_sym_851 K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ AuxNs3766.idealDef_114 K L p ∧ c.toFun p = ψ (AuxNs3766.aux_decl_111 K L p) := by
  obtain ⟨L, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, hab, ψ, a, ha, -, h⟩ :=
    AuxNs288.AuxNs3937.AuxNs1215.galois_number_field_le_of_finset_lem hn hζ c hc ∅ (by simp)
  exact ⟨L, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, hab, ψ, a, ha, h⟩

end

end AuxNs288.AuxNs3937
