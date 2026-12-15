module
public import Proofs.ArtinGalois.PolynomialRingsNs14Subst

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field

namespace PolynomialRingsNs404

abbrev ArtinGaloisStruct12 : IntermediateField ℚ ℚ := IntermediateField.adjoin ℚ (Set.range fun e : Empty => e.elim)

theorem polynomial_rings_mem_lem_26 (s : Set ℚ) (x : ℚ) : x ∈ IntermediateField.adjoin ℚ s := by
  simpa using (IntermediateField.adjoin ℚ s).algebraMap_mem x

theorem polynomial_rings_eq_lem_5776 : IsTranscendenceBasis ArtinGaloisStruct12 (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun x => ?_⟩⟩
  have h := Subalgebra.algebraMap_mem (Algebra.adjoin ArtinGaloisStruct12 (Set.range (Fin.elim0 : Fin 0 → ℚ)))
    (⟨x, polynomial_rings_mem_lem_26 _ x⟩ : ArtinGaloisStruct12)
  exact isAlgebraic_algebraMap (⟨x, h⟩ : Algebra.adjoin ArtinGaloisStruct12 (Set.range (Fin.elim0 : Fin 0 → ℚ)))

theorem polynomial_rings_eq_lem_6000 : (⊤ : IntermediateField ArtinGaloisStruct12 ℚ).FG := by
  refine ⟨∅, ?_⟩
  rw [Finset.coe_empty, IntermediateField.adjoin_empty, eq_comm, eq_bot_iff]
  intro x _
  exact (⊥ : IntermediateField ArtinGaloisStruct12 ℚ).algebraMap_mem ⟨x, polynomial_rings_mem_lem_26 _ x⟩

abbrev polynomialRingsDef_506 : PolynomialRingsNs44 where
  K := ℚ
  κ := ArtinGaloisStruct12
  val_fld_5326 := ⟨∅, by
    show _ = IntermediateField.adjoin ℚ _
    rw [Finset.coe_empty, Set.range_eq_empty, IntermediateField.adjoin_empty]⟩
  fg := polynomial_rings_eq_lem_6000
  s := 0
  T := Fin.elim0
  basis := polynomial_rings_eq_lem_5776
  D := Fin.elim0
  vertical := fun i => i.elim0
  dual := fun i => i.elim0

abbrev artin_galois_eq_lem_7100 : ComplexAnalyticNs64 where
  toPolynomialRingsNs44 := polynomialRingsDef_506
  γ := Empty
  ι := Empty
  c := fun e => e.elim
  w := fun e => e.elim
  m := 0
  j := Fin.elim0
  z := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  isLocal := fun f _ _ => Subring.mem_top f⁻¹
  mem := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem matrix_linear_eq_zero_of_nat_deg_lem_8 {σ R : Type} [CommRing R] [Algebra R ℚ] [IsEmpty σ] (H : MvPolynomial σ R)
    (t : σ → ℚ) (hR : Function.Injective (algebraMap R ℚ)) (h : aeval t H = 0) : H = 0 := by
  rw [MvPolynomial.eq_C_of_isEmpty H] at h ⊢
  rw [aeval_C] at h
  rw [hR (h.trans (map_zero _).symm), map_zero]

theorem size (g : ℕ) : artin_galois_eq_lem_7100.PolynomialRingsNs10 g where
  indep := algebraicIndependent_empty_type
  base := rfl
  top := by
    rw [eq_top_iff]
    intro x _
    exact polynomial_rings_mem_lem_26 _ x
  card_le := by simp
  size := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem abs_eq_lem_464 (e : ℕ) (r : ℝ) : ¬ artin_galois_eq_lem_7100.ArtinGaloisNs346 e r := by
  rintro (⟨H, hH, -, h⟩ | ⟨H, hH, -, -, h⟩)
  · exact hH (matrix_linear_eq_zero_of_nat_deg_lem_8 (σ := Fin 0 ⊕ Fin 0) H _ (algebraMap ℤ ℚ).injective_int h)
  · exact hH (matrix_linear_eq_zero_of_nat_deg_lem_8 (σ := Fin 0) H _ (algebraMap ℚ ℚ).injective h)

end PolynomialRingsNs404

open PolynomialRingsNs404 in
theorem polynomial_rings_eq_lem_6236 : PolynomialRingsNs404 :=
  ⟨artin_galois_eq_lem_7100, fun _ g _ matrix_eq_zero_lem_168 => ⟨size g, ⟨fun e => e.elim, fun i => i.elim0⟩, g, le_rfl, ⟨matrix_eq_zero_lem_168, fun e => e.elim⟩,
    abs_eq_lem_464 _ _⟩⟩

end Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
