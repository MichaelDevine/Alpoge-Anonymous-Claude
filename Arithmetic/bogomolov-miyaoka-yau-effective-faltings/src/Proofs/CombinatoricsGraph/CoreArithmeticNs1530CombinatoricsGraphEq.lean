import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
open ArtinGaloisNs1868.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
  {Q : Fin m → CoreArithmeticNs226 K L}

theorem combinatorics_graph_eq_lem_2722 (V : Comp2 L W) (s : Set (CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14)) :
    Set.InjOn (fun P : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14 => (⟨V, P⟩ : MatrixLinearNs118 L W)) s := fun _ _ _ _ h => by simpa using h

def spec (ν : ArtinGaloisNs3152 W f Q) (V : Comp2 L W) : Finset (CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14) :=
  (ν.N ∪ Finset.univ.image ν.core_arithmetic_eq_lem_14220).preimage (fun P => (⟨V, P⟩ : MatrixLinearNs118 L W)) (combinatorics_graph_eq_lem_2722 V _)

theorem combinatorics_graph_iff_lem_154 (ν : ArtinGaloisNs3152 W f Q) {V : Comp2 L W} {P : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14} :
    P ∈ spec ν V ↔ ⟨V, P⟩ ∈ ν.N ∨ ⟨V, P⟩ ∈ Set.range ν.core_arithmetic_eq_lem_14220 := by
  rw [spec, Finset.mem_preimage]
  simp

theorem card_le_lem_662 (ν : ArtinGaloisNs3152 W f Q) (V : Comp2 L W) : ((spec ν V).card : ℤ) ≤ ν.mvpolyPolyDef_276 V := by
  have h1 : (spec ν V).card ≤ ((ν.N ∪ Finset.univ.image ν.core_arithmetic_eq_lem_14220).filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => ⟨V, P⟩) (fun P hP => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨Finset.mem_preimage.1 (Finset.mem_coe.1 hP), trivial⟩) (combinatorics_graph_eq_lem_2722 V _)
  have h2 : ((ν.N ∪ Finset.univ.image ν.core_arithmetic_eq_lem_14220).filter fun b => b.1 = V).card ≤
      (ν.N.filter fun b => b.1 = V).card + (Finset.univ.filter fun j => (ν.core_arithmetic_eq_lem_14220 j).1 = V).card := by
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [Finset.filter_image]
    exact Finset.card_image_le
  simp only [ArtinGaloisNs3152.mvpolyPolyDef_276, ArtinGaloisNs3152.convexMeasureDef_14]
  omega

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
