module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ} {s : ArtinGaloisDefsNs6} {v : Valuation F ℝ≥0}

private theorem matrix_det_abs_le_lem_12 {a : Matrix (Fin g) (Fin g) F} (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine v.map_sum_le fun σ _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_one' ?_ (Finset.prod_le_one' fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

private theorem artin_galois_le_lem_1482 (hB : MatrixLinearRelationsNs) {T f : Fin g → F} {ψ φ : F} (hT : IsFrame v T) (hf : ∀ i, v (f i) ≤ 1)
    (e : sum_eq_lem_32 ArtinGaloisStruct462 ψ T = sum_eq_lem_32 ArtinGaloisStruct462 φ f) : v ψ ≤ v φ := by
  choose a ha hd using fun i => hT.span (f i) (hf i)
  obtain ⟨h₁, -, h₃⟩ := hB ArtinGaloisStruct462 F g T
  rw [h₁ φ f (Matrix.of a) hd] at e
  rw [((h₃ hT.basis).1 _).unique rfl e, map_mul]
  exact mul_le_of_le_one_right' (matrix_det_abs_le_lem_12 ha)

public theorem artin_galois_exists_lem_818 : IsCoreArithmeticEqPred2824 := by
  intro hB hC hG hE hF hS hX F _ _ s v g
  have artin_galois_eq_lem_7100 (T : Fin g → F) (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1794 s v) (hT : LinearRecurrenceNs4 ArtinGaloisStruct462 T) (hg : ArtinGaloisNs1820 s.v v T) :
      ∃ T' : Fin g → F, ArtinGaloisStruct134 s v T' := by
    obtain ⟨T', b, g', sep⟩ := hS F s v g T hT hg
    obtain ⟨y, hy⟩ := hX F s v g T' core_arithmetic_eq_lem_15176 b sep
    let E := adjoin ArtinGaloisStruct462 (Set.range T')
    let t : Fin g → E := fun i => ⟨T' i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have top : adjoin ArtinGaloisStruct462 (Set.range t) = ⊤ := by
      apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    have matrix_linear_dvd_of_ideal_prime_lem : ArtinGaloisNs1820 s.v (v.comap (algebraMap E F)) t := fun P => by
      rw [← g' P, Valuation.comap_apply]
      exact congrArg v (MvPolynomial.aeval_algebraMap_apply F t P).symm
    exact ⟨T', core_arithmetic_eq_lem_15176, hE.1 E F s v y g t (hG ArtinGaloisStruct462 E g t s s.v _ (hC s).1 top matrix_linear_dvd_of_ideal_prime_lem).1 hy (hE.2 E s _ g t top matrix_linear_dvd_of_ideal_prime_lem), g',
      sep, y, hy⟩
  refine ⟨artin_galois_eq_lem_7100, ?_⟩
  rintro _ _ ⟨core_arithmetic_eq_lem_15176, T, ψ, hT, rfl, rfl⟩
  refine ⟨?_, fun f φ hf e => artin_galois_le_lem_1482 hB hT hf e⟩
  obtain ⟨T', h⟩ := artin_galois_eq_lem_7100 T core_arithmetic_eq_lem_15176 hT.basis (hF F s v g T core_arithmetic_eq_lem_15176 hT)
  obtain ⟨ψ', e, -⟩ := ((hB ArtinGaloisStruct462 F g T').2.2 h.frame.basis).1 (sum_eq_lem_32 ArtinGaloisStruct462 ψ T)
  exact ⟨T', ψ', h, e, le_antisymm (artin_galois_le_lem_1482 hB h.frame hT.mem e.symm) (artin_galois_le_lem_1482 hB hT h.frame.mem e)⟩

end Arithmetic2.AbelianHeights.Dual
