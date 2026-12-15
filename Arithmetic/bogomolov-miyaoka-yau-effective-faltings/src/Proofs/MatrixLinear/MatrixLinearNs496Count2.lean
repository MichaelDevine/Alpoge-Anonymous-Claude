import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs496
open Module IsLocalRing
open scoped Classical

theorem count_2 {k M V : Type} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (e : M →ₗ[k] V) (C : Submodule k V)
    (hC : LinearMap.range e ⊔ C = ⊤) :
    finrank k (C.comap e) + finrank k V = finrank k M + finrank k C := by
  have hr : LinearMap.range (C.mkQ ∘ₗ e) = ⊤ := by
    have := congrArg (Submodule.map C.mkQ) hC
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq, Submodule.map_top, Submodule.range_mkQ] at this
    rw [LinearMap.range_comp, this]
  have hk : LinearMap.ker (C.mkQ ∘ₗ e) = C.comap e := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h1 := LinearMap.finrank_range_add_finrank_ker (C.mkQ ∘ₗ e)
  rw [hr, hk, finrank_top] at h1
  have h2 := Submodule.finrank_quotient_add_finrank C
  omega

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

variable (f : L) in
def ConvexMeasureGenNs (N : Finset (MatrixLinearNs118 L W)) : Submodule (ResidueField W) (↥N → ResidueField W) where
  carrier := {v | ∀ b b' : ↥N, b.1.core_arithmetic_eq_lem_236 f = b'.1.core_arithmetic_eq_lem_236 f → v b = v b'}
  add_mem' := by
    intro v w core_arithmetic_eq_lem_15176 hw b b' e
    simp [core_arithmetic_eq_lem_15176 b b' e, hw b b' e]
  zero_mem' := by
    intro b b' e
    rfl
  smul_mem' := by
    intro a v core_arithmetic_eq_lem_15176 b b' e
    simp [core_arithmetic_eq_lem_15176 b b' e]

theorem finrank_card_le_lem_28 (f : L) (N : Finset (MatrixLinearNs118 L W)) :
    finrank (ResidueField W) (ConvexMeasureGenNs f N) ≤ (N.image fun b => b.core_arithmetic_eq_lem_236 f).card := by
  let P : ((↥(N.image fun b => b.core_arithmetic_eq_lem_236 f)) → ResidueField W) →ₗ[ResidueField W] (↥N → ResidueField W) :=
    LinearMap.funLeft _ _ (fun b : ↥N => ⟨b.1.core_arithmetic_eq_lem_236 f, Finset.mem_image_of_mem _ b.2⟩)
  have hle : ConvexMeasureGenNs f N ≤ LinearMap.range P := by
    intro v core_arithmetic_eq_lem_15176
    refine ⟨fun O => v ⟨(Finset.mem_image.1 O.2).choose, (Finset.mem_image.1 O.2).choose_spec.1⟩,
      funext fun b => ?_⟩
    exact core_arithmetic_eq_lem_15176 _ _ (Finset.mem_image.1 (Finset.mem_image_of_mem (fun b => b.core_arithmetic_eq_lem_236 f) b.2)).choose_spec.2
  calc finrank (ResidueField W) (ConvexMeasureGenNs f N) ≤ finrank (ResidueField W) (LinearMap.range P) :=
        Submodule.finrank_mono hle
    _ ≤ finrank (ResidueField W) ((↥(N.image fun b => b.core_arithmetic_eq_lem_236 f)) → ResidueField W) :=
        LinearMap.finrank_range_le P
    _ = _ := by simp

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs496
