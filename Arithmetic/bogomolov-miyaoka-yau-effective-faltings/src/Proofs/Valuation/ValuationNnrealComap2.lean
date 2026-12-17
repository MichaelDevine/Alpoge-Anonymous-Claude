import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_5476 : auxDef_3031 := by
  intro hC L Ω F _ _ _ _ _ _ t hB X b S M hM F' _ _ _ j hj
  have hV := hM.toAuxStruct159
  have aux_sym_9748 := fun x f => (hC.fld_2163 _ _ _ j x f).1
  have aux_sym_10448 : ∀ (c : Ω) (a : F'), j.σ (c • a) = j.τ c • j.σ a := fun c a => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, j.comm]
  have ge : ∀ (x : aux_sym_9762 Ω F') a, (x.aux_sym_166 j).aux_decl_218 0 (j.σ a) ↔ x.aux_decl_218 0 a := fun x a => by
    rw [aux_sym_9762.aux_decl_218, aux_sym_9762.aux_decl_218, aux_sym_9748, map_eq_zero]
  have hO : ∀ β a, a ∈ (M.move j).AuxStruct4 β ↔ j.σ a ∈ M.AuxStruct4 β := fun β a => and_congr_left'
    ⟨fun h => (aux_sym_9762.aux_bijective_lem_27 j).2.forall.mpr fun x hx => (ge x a).mpr (h x hx),
      fun h x hx => (ge x a).mp (h _ hx)⟩
  refine ⟨⟨fun i c => (congrArg _ (j.comm c)).trans (hV.ext i _), fun i i' h => hV.inj (Valuation.ext fun f => ?_),
    fun i f f' h h' => (congrArg _ (map_add j.σ f f')).trans (hV.aux_sym_3771 i _ _ h h'),
    fun i f f' h h' => (congrArg _ (map_mul j.σ f f')).trans (hV.aux_sym_6601 i _ _ h h'),
    fun i c => (congrArg _ ((j.comm _).trans (congrArg _ (hj c)))).trans (hV.aux_sym_4371 i c),
    fun i f => hV.aux_sym_2057 i _, fun i y => j.σ.surjective.exists.mp (hV.fld_1338 i y), fun i => ?_⟩,
    fun β a c c' h h' => ?_, fun β => ?_, fun w hw => ?_⟩
  · obtain ⟨g, rfl⟩ := j.σ.surjective f
    exact DFunLike.congr_fun h g
  · change M.v i (j.σ (j.σ.symm _)) ≤ 1 ∧ M.red i (j.σ (j.σ.symm _)) = _
    rw [j.σ.apply_symm_apply]
    exact hV.frame i
  · have := hM.slope β (j.σ a) (j.τ c) (j.τ c') (aux_sym_10448 c a ▸ h) (aux_sym_10448 c' a ▸ h')
    rw [← aux_sym_10448, ← aux_sym_10448, ← finsum_comp _ (aux_sym_9762.aux_bijective_lem_27 j)] at this
    simp only [aux_sym_9748] at this
    exact this
  · obtain ⟨h1, h2, h3⟩ := hM.par β
    rw [← j.σ.apply_symm_apply (M.par β)] at h1 h2
    refine ⟨(hO β _).mpr h1, h2, fun hβ => ?_⟩
    obtain ⟨c, c0, c1, e⟩ := j.τ.surjective.exists.mp (h3 hβ)
    refine ⟨c, fun h => c0 (by rw [h, map_zero]), c1, j.σ.injective ?_⟩
    rw [j.comm, ← e, map_mul]
    exact congrArg₂ _ (j.σ.apply_symm_apply _) (j.σ.apply_symm_apply _)
  · obtain ⟨β, h⟩ := hM.centre (w.comap j.σ.symm.toRingHom) (j.τ.surjective.forall.mpr fun c => by
      rw [← j.comm]
      exact (congrArg w (j.σ.symm_apply_apply _)).trans (hw c))
    exact ⟨β, fun a ha => (congrArg w (j.σ.symm_apply_apply a)).ge.trans (h _ ((hO β a).mp ha))⟩

end aux_sym_5167.AuxNs6291.aux_sym_141
