import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap2
import Proofs.MvPolynomial.MvpolyCardCoeff2
set_option autoImplicit false

namespace AuxNs6005.M
end AuxNs6005.M
namespace AuxNs3345.M
open AuxNs6005 AuxNs6005.M
variable [AuxNs51]
open MvPolynomial aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 AuxNs3482.B.Z
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem aux_sym_4230 (a b k : ℕ) : T a (T b k) ≤ T (a + b + 1) k := aux_decl_769 (a + 1) b (Le.T a (j := 0) (.aux_decl_256 le_rfl))
theorem AuxNs414.map {ι K F K' F' : Type} [Field K] [Field F] [Field K'] [Field F'] {g : ℕ} {β : ι → K} {b : ι → F} (h : AuxNs414 g β b)
    (φ : K →+* K') (ψ : F →+* F') : AuxNs414 g (φ ∘ β) (ψ ∘ b) := by
  refine ⟨fun R => ?_, fun R r => ?_⟩ <;> rw [← aux_sym_5461, ← aux_sym_5461, map_eq_zero φ, map_eq_zero ψ]
  exacts [h.1 R, h.2 R r]
theorem aux_lem_33407 : auxDef_6182 := fun sc aux_sym_10990 aux_sym_4921 aux_sym_7063 aux_sym_5826 aux_sym_3431 aux_sym_8060 M κ δ D k G ok hG U G₀ u1 lo aux_sym_1403 aux_sym_6713 => by
  obtain ⟨σ, b, l, lb, aux_sym_3262⟩ := aux_sym_10990 M κ δ D k G ok hG U u1 lo
  obtain ⟨hy, hm, aux_sym_2072⟩ := aux_sym_4921 M κ δ D σ _ aux_sym_3262
  have id : ∀ x, x ≤ G₀ x := fun x => (aux_le_lem_4708 60 x).trans (aux_sym_6713 x)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ T 30 k := l
  have t1 : 2 * T 30 k + 2 ≤ T 40 k := aux_decl_769 2 30 (.add (.mul (j := 0) .aux_sym_373 (.aux_decl_256 le_rfl)) .aux_sym_373)
  obtain ⟨k', S, aux_sym_5336, aux_sym_5555, ne, al⟩ := sc G₀^[2] (aux_sym_1403.iterate 2) (fun x => (id x).trans (id _)) auxDef_177 _ b (T 40 k) (by omega)
  have up : ∀ a ≤ 60, T a k' ≤ G₀ k' := fun a h => (aux_le_lem_5015 h le_rfl).trans (aux_sym_6713 k')
  rw [Fintype.card_fin] at aux_sym_5555
  obtain ⟨Ω, _, _, β, top, aux_sym_425, ty⟩ := aux_sym_7063 _ b S k' (T 20 k') (by rw [Fintype.card_fin]; omega) (aux_le_lem_5015 (by omega) le_rfl) al
    fun h => ne (aux_sym_10828 h (((aux_sym_4230 10 20 k').trans (up _ (by omega))).trans (id _)))
  have aux_sym_1303 : σ.Ab β := fun L _ _ _ =>
    have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
    aux_sym_5826 M κ δ σ L aux_sym_7787 k' _ _ (l'.trans (by omega)) (ty.map _ (algebraMap auxDef_177 aux_sym_7787)) hy
  obtain ⟨I, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537⟩ := aux_sym_3431 M κ δ σ Ω β aux_sym_1303
  let ε := S.equivFin.symm
  let S' : Fin S.card ↪ Fin σ.s := ε.toEmbedding.trans (.subtype _)
  have aux_sym_4243 : ∀ j, T 2 k' ≤ j → B.AuxStruct302 j (β ∘ S') β := fun j h => ⟨aux_sym_425.1.comp ε ε.injective, by
    have := aux_sym_425.2.1
    rw [Fintype.card_coe] at this
    rw [Fintype.card_fin]; omega, fun i => aux_sym_3986 (f := Option.map ε.symm) (Option.map_injective ε.symm.injective) (by
      refine Eq.mpr (congrArg (aux_sym_6190 _) (funext ?_)) (aux_sym_425.2.2 i)
      rintro (_ | o)
      exacts [rfl, congrArg (fun t : S => β t) (ε.apply_symm_apply o)]) h⟩
  have aux_sym_3657 := aux_le_lem_4708 2 k'
  refine ⟨T 30 k', aux_sym_5336.trans (aux_le_lem_4708 _ _), ?_, ⟨⟨σ.s, σ.t, _, by omega, b, lb, S', fun h => ne (aux_sym_3986 (t := fun t : S => b t) ε.injective h
    (aux_sym_1403 (up _ (by omega)))), Ω, β, top, aux_sym_4243 _ (aux_le_lem_5015 (by omega) le_rfl), I, aux_sym_7635.1, aux_sym_4725, aux_sym_5959, σ.f, σ.c, aux_sym_6145, aux_sym_8537, aux_sym_3262.sp, σ.e, aux_sym_3262.par.ind, _,
    ⟨aux_sym_3262.par.off, _, by omega, hm⟩, fun m => ?_⟩⟩⟩
  · refine ((up _ (by omega)).trans (aux_sym_1403 (aux_sym_5555.trans ((aux_sym_1403.iterate 2).iterate _ ((aux_le_lem_5015 (by omega) le_rfl).trans (aux_sym_6713 k)))))).trans ?_
    rw [← Function.iterate_mul, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' G₀]
    exact Function.monotone_iterate_of_id_le id (le_trans (by omega) (aux_le_lem_5015 (j := 40) (by omega) le_rfl)) k
  obtain ⟨L, _, _, _, _, x, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_8060 M κ δ σ Ω β aux_sym_1303 I aux_sym_7635 _ S' (T 2 k') m (l'.trans (by omega)) (aux_sym_4243 _ le_rfl)
  exact ⟨L, _, ‹_›, ‹_›, _, x, a1, a2, a3, fun i l => aux_sym_10828 (aux_sym_6438 i l) ((aux_sym_4230 25 2 k').trans (aux_le_lem_5015 (by omega) le_rfl)), fun z h =>
    aux_sym_6135 _ z (ty.map (RingHom.id Ω) (algebraMap auxDef_177 aux_sym_7787)).1 fun i => aux_sym_2072 _ (h i).1 (h i).2.1 (h i).2.2⟩

end AuxNs3345.M
