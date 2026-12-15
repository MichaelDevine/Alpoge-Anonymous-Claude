module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_eq_lem_48 (p : CoreArithmeticNs226 L) (h : ∀ a : 𝓞 L, p.1.ι a = p.1.ι a ^ (p.1.P : ℕ)) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) := by
  classical
  obtain ⟨⟨P, ι⟩, _⟩ := p
  dsimp only at h ⊢
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [Nat.card_congr (RingHom.quotientKerEquivRange ι).toEquiv]
  set f : Polynomial (PrimeZmodPrimeStruct P) := Polynomial.X ^ (P : ℕ) - Polynomial.X with hf
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (PrimeZmodPrimeStruct P) P.2.one_lt
  have hsub : (ι.range : Set (PrimeZmodPrimeStruct P)) ⊆ (f.roots.toFinset : Set (PrimeZmodPrimeStruct P)) := by
    rintro _ ⟨a, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots core_arithmetic_eq_zero_lem_46, Polynomial.IsRoot.def, hf]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact (h a).symm
  have hfin : (ι.range : Set (PrimeZmodPrimeStruct P)).Finite := (Finset.finite_toSet _).subset hsub
  apply le_antisymm
  · calc Nat.card ι.range = Nat.card (ι.range : Set (PrimeZmodPrimeStruct P)) := rfl
      _ ≤ Nat.card (f.roots.toFinset : Set (PrimeZmodPrimeStruct P)) := Nat.card_mono (Finset.finite_toSet _) hsub
      _ = f.roots.toFinset.card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = P := FiniteField.X_pow_card_sub_X_natDegree_eq (PrimeZmodPrimeStruct P) P.2.one_lt
  · have hinj : Function.Injective (ZMod.castHom (dvd_refl (P : ℕ)) (PrimeZmodPrimeStruct P)) :=
      (ZMod.castHom _ _).injective
    have hrange : Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (PrimeZmodPrimeStruct P)) ⊆ (ι.range : Set (PrimeZmodPrimeStruct P)) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨((n.val : ℕ) : 𝓞 L), ?_⟩
      rw [map_natCast, ZMod.castHom_apply, ZMod.natCast_val]
    calc (P : ℕ) = Nat.card (ZMod (P : ℕ)) := (Nat.card_zmod _).symm
      _ = Nat.card (Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (PrimeZmodPrimeStruct P))) :=
        (Nat.card_range_of_injective hinj).symm
      _ ≤ Nat.card (ι.range : Set (PrimeZmodPrimeStruct P)) := Nat.card_mono hfin hrange

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1740
