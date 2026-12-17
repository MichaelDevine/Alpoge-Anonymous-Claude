module

public import Proofs.General.AuxModule46
import Proofs.Matrix.MatrixLinearMapRingHom11

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6515
open aux_sym_3844 AuxStruct26 Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure AuxNs564 (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  aux_sym_6158 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem aux_exists_lem_370 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), AuxNs564 b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v aux_sym_6589 => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, aux_sym_6589⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section AuxStruct247
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem aux_eq_lem_9421 (t : Matrix κ ι K) (v : ι → K) (w : W) : aux_sym_47 W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [aux_sym_9294, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem sum_eq_of_matrix_lem_45 (t : Matrix κ ι K) (y : ι → W) : aux_sym_47 W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [aux_sym_9294]

theorem eq_of_matrix_lem_83 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (aux_sym_47 W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [aux_sym_9294, mulVec, dotProduct]
end AuxStruct247

variable {M : aux_sym_3844.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev submoduleDef_15 (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toAuxStruct26.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toAuxStruct26.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem aux_mem_lem_2556 {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toAuxStruct26.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.aux_lem_614.2 fun i => U.1.smul_mem (v i) hw

theorem AuxNs564.aux_eq_lem_4996 (h : AuxNs564 b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = submoduleDef_15 b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [sum_eq_of_matrix_lem_45]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.aux_sym_6158 j, y j, Sub.aux_lem_614.1 hy j, rfl⟩
  · rintro _ ⟨v, aux_sym_6589, w, hw, rfl⟩
    exact ⟨_, aux_mem_lem_2556 (s *ᵥ v) hw, by rw [aux_eq_lem_9421, h.fix v aux_sym_6589]⟩

theorem AuxNs564.aux_eq_lem_7132 (h : AuxNs564 b t s) (U : M.Sub Unit) : aux_sym_6360 ((U.pow (Fin r)).map t : M.Sub ι) = r * aux_sym_6360 U := by
  have ker : (Sub.aux_sym_254 t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : aux_sym_47 M.toAuxStruct26.W t y = 0 := hy
    have := congrArg (aux_sym_47 M.toAuxStruct26.W s) e
    rwa [aux_sym_2966, h.left_inv, aux_sym_324, map_zero] at this
  have := eq_of_matrix_lem_354 t (U.pow (Fin r))
  rw [ker, inf_bot_eq, aux_eq_zero_lem_1398, add_zero, aux_lem_27474, Fintype.card_fin] at this
  exact this.symm

theorem aux_iff_lem_1765 {U : M.Sub Unit} {x : ι → M.toAuxStruct26.W} :
    x ∈ submoduleDef_15 b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toAuxStruct26.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := aux_exists_lem_370 b
  rw [← h.aux_eq_lem_4996]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.le_of_matrix_lem_94 t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [eq_of_matrix_lem_83, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.aux_sym_6158 j)
  · rintro ⟨hx, hl⟩
    refine ⟨aux_sym_47 _ s x, Sub.le_of_matrix_lem_94 s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := eq_of_matrix_lem_83 l t (aux_sym_47 _ s x)
    rw [eq_of_matrix_lem_83 l s, h.fix _ (hl l)] at e
    exact congrFun e i

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6515
