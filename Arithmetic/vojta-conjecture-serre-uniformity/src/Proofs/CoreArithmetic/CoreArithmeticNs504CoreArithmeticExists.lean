module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs504
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

theorem core_arithmetic_exists_lem_534 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (hP : ∃ i, P.pt ∈ (𝒜.U i).1) (w : Place F) :
    ∃ i, 𝒜.IsCoprimeLePred18 P w i := by
  classical
  obtain ⟨i, hi, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1)
    (fun i => Finset.univ.fold max 1 fun j => w.norm (P.value_2 (𝒜.t i j)))
    (by obtain ⟨i, h⟩ := hP; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB hb j => ?_⟩
  have h1 : w.norm (P.value_2 (𝒜.t i j)) ≤ Finset.univ.fold max 1 fun j => w.norm (P.value_2 (𝒜.t i j)) :=
    (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
  have h2 := artin_galois_exists_of_submodule_matrix_lem i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
  have h3 : (Finset.univ.fold max 1 fun j => w.norm (P.value_2 (𝒜.t i' j))) ≤ B :=
    (Finset.fold_max_le _).2 ⟨hB, fun j _ => hb j⟩
  linarith

end Arithmetic2.CompleteVarieties.CoreArithmeticNs504
