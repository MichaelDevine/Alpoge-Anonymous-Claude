import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting
open scoped Classical

namespace MatrixLinearNs308

variable {F : Type} [Field F] [NumberField F]

abbrev CoreArithmeticNs16 (l : FinitePlace F) : Subalgebra (𝓞 F) F :=
  Localization.subalgebra.ofField F l.maximalIdeal.asIdeal.primeCompl
    l.maximalIdeal.asIdeal.primeCompl_le_nonZeroDivisors

theorem matrix_linear_le_lem_42 (l : FinitePlace F) (a : CoreArithmeticNs16 l) : l (a : F) ≤ 1 := by
  obtain ⟨b, s, hs, h⟩ := a.2
  rw [h, map_mul, map_inv₀, ← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    (FinitePlace.norm_eq_one_iff_notMem F _ s).2 hs, inv_one, mul_one]
  exact FinitePlace.norm_le_one F _ b

instance val_exists_of_mvpoly_poly_lem (l : FinitePlace F) : IsDiscreteValuationRing (CoreArithmeticNs16 l) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F)
    l.maximalIdeal.ne_bot (CoreArithmeticNs16 l)

end MatrixLinearNs308

theorem MatrixLinearNs308 : IsWittSubspaceEqPred1152 := by
  intro F _ _ _ v l hA ι _ x hx
  obtain ⟨hna, t, ht, core_arithmetic_eq_lem_15176⟩ := hA
  have hO : ∀ a : MatrixLinearNs308.CoreArithmeticNs16 l, v (up (a : F)) ≤ 1 := fun a => by
    rw [core_arithmetic_eq_lem_15176]; exact Real.rpow_le_one (by positivity) (MatrixLinearNs308.matrix_linear_le_lem_42 l a) ht.le
  have : Module.IsTorsionFree (MatrixLinearNs308.CoreArithmeticNs16 l) ArtinGaloisStruct462 := .trans_faithfulSMul (MatrixLinearNs308.CoreArithmeticNs16 l) F ArtinGaloisStruct462
  let M : Submodule (MatrixLinearNs308.CoreArithmeticNs16 l) ArtinGaloisStruct462 := Submodule.span (MatrixLinearNs308.CoreArithmeticNs16 l) (Set.range x)
  have : Module.Finite (MatrixLinearNs308.CoreArithmeticNs16 l) M := Module.Finite.span_of_finite _ (Set.finite_range x)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := MatrixLinearNs308.CoreArithmeticNs16 l) (M := M)
  have supp_deg_mem_lem : ∀ (a : MatrixLinearNs308.CoreArithmeticNs16 l) (y : ArtinGaloisStruct462), a • y = up (a : F) * y := fun a y => by
    rw [Algebra.smul_def]; rfl
  have hM : ∀ y ∈ M, v y ≤ 1 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
    | zero => simp
    | add a b _ _ ha hb => exact (hna a b).trans (max_le ha hb)
    | smul a y _ hy =>
      rw [supp_deg_mem_lem, map_mul]
      exact (mul_le_mul (hO a) hy (by positivity) zero_le_one).trans_eq (one_mul 1)
  refine ⟨n, fun j => (b j : ArtinGaloisStruct462),
    fun j i => (b.repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ j : F), ?_, ?_, ?_⟩
  · have h1 : LinearIndependent (MatrixLinearNs308.CoreArithmeticNs16 l) (fun j => (b j : ArtinGaloisStruct462)) :=
      b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact (LinearIndependent.iff_fractionRing (MatrixLinearNs308.CoreArithmeticNs16 l) F).1 h1
  · exact fun j => ⟨hM _ (b j).2, fun i => MatrixLinearNs308.matrix_linear_le_lem_42 l _⟩
  · intro i
    have h := congrArg (fun y : M => (y : ArtinGaloisStruct462))
      (b.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [supp_deg_mem_lem, mul_comm]

end Arithmetic2.Parshin.WittSubspaceNs2
