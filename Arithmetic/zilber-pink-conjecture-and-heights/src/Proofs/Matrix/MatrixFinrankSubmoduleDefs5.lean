module

public import Proofs.General.AuxModule46
import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6515
open aux_sym_3844 AuxStruct26 Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure AuxNs564 (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K)
    (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  aux_sym_6158 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem aux_exists_lem_370 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K)
      (s : Matrix (Fin (Module.finrank K b)) ι K), AuxNs564 b t s := by
  classical
  let T := b.subtype ∘ₗ (Module.finBasis K b).equivFun.symm.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.injective_subtype.comp (LinearEquiv.injective _)))
  refine ⟨T.toMatrix', S.toMatrix', ⟨?_, fun j => ?_, fun v aux_sym_6589 => ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · simp only [LinearMap.toMatrix'_apply]
    exact ((Module.finBasis K b).equivFun.symm _).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v :=
      ⟨(Module.finBasis K b).equivFun ⟨v, aux_sym_6589⟩, by simp [T]⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS]
    rfl

section AuxStruct247
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem aux_eq_lem_9421 (t : Matrix κ ι K) (v : ι → K) (w : W) :
    aux_sym_47 W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k; simp [aux_sym_9294, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem eq_of_matrix_lem_83 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (aux_sym_47 W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k; simp [aux_sym_9294, mulVec, dotProduct]
end AuxStruct247

variable {M : aux_sym_3844.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K}
  {s : Matrix (Fin r) ι K}

abbrev submoduleDef_15 (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toAuxStruct26.W) :=
  Submodule.span K
    {x | ∃ v ∈ b, ∃ w : M.toAuxStruct26.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem AuxNs564.aux_eq_lem_4996 (h : AuxNs564 b t s) (U : M.Sub Unit) :
    ((U.pow (Fin r)).map t).1 = submoduleDef_15 b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [show aux_sym_47 _ t y = ∑ j, fun i => t i j • y j by funext; simp [aux_sym_9294]]
    exact sum_mem fun j _ =>
      Submodule.subset_span ⟨_, h.aux_sym_6158 j, y j, Sub.aux_lem_614.1 hy j, rfl⟩
  · rintro _ ⟨v, aux_sym_6589, w, hw, rfl⟩
    exact ⟨fun j => (s *ᵥ v) j • w, Sub.aux_lem_614.2 fun j => U.1.smul_mem _ hw,
      by rw [aux_eq_lem_9421, h.fix v aux_sym_6589]⟩

theorem AuxNs564.aux_eq_lem_7132 (h : AuxNs564 b t s) (U : M.Sub Unit) :
    aux_sym_6360 ((U.pow (Fin r)).map t : M.Sub ι) = r * aux_sym_6360 U := by
  have hk : AuxStruct26.Sub.aux_sym_254 t (⊥ : M.Sub ι) = ⊥ := bot_unique fun x hx => by
    rw [Sub.aux_eq_lem_65, Submodule.mem_bot, ← aux_sym_324 (R := K) x, ← h.left_inv, aux_sym_10662,
      (Submodule.mem_bot K).1 hx, map_zero]
  have e := eq_of_matrix_lem_354 t (U.pow (Fin r))
  rw [hk, inf_bot_eq, aux_eq_zero_lem_1398, add_zero, aux_lem_27474, Fintype.card_fin] at e
  exact e.symm

theorem aux_iff_lem_1765 {U : M.Sub Unit} {x : ι → M.toAuxStruct26.W} :
    x ∈ submoduleDef_15 b U ↔
      x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toAuxStruct26.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := aux_exists_lem_370 b
  rw [← h.aux_eq_lem_4996 U]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.le_of_matrix_lem_94 t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    rw [eq_of_matrix_lem_83, show t *ᵥ _ = ∑ j, (l (y j)) • fun i => t i j by
      funext; simp [mulVec, dotProduct, mul_comm]]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.aux_sym_6158 j)
  · rintro ⟨hx, hl⟩
    refine ⟨aux_sym_47 _ s x, Sub.le_of_matrix_lem_94 s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := congrFun (eq_of_matrix_lem_83 l t (aux_sym_47 _ s x)) i
    simp only [Module.Dual.eval_apply] at e ⊢
    rw [e, eq_of_matrix_lem_83, h.fix _ (hl l)]

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6515
