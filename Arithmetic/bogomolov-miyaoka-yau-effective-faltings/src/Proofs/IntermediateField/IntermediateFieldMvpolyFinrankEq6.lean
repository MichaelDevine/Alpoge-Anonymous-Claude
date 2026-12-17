import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem AuxNs781.aux_eq_lem_2785 (hC : AuxNs2638) (hL : AuxNs3908) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] {u : F}
    (hu : u ≠ 0) (P : aux_sym_9762 Ω F) : aux_sym_3308 Ω {1, u} P = max 0 (-P.aux_sym_61 u) := by
  obtain ⟨h1, -, h2⟩ := (hL Ω F).1 {1, u} (finset_lem_56 u)
  have a1 := (P.aux_iff_lem_967 one_ne_zero).1 ((hC.aux_sym_3971 Ω F _ _).1 (h1 1 (by simp)) P)
  have a2 := (P.aux_iff_lem_967 hu).1 ((hC.aux_sym_3971 Ω F _ _).1 (h1 u (by simp)) P)
  have a3 := P.aux_lem_603 hC.aux_sym_7194
  obtain ⟨-, s, hs, -, e⟩ := h2 P
  rcases Finset.mem_insert.1 hs with rfl | hs
  · omega
  · rw [Finset.mem_singleton.1 hs] at e
    omega

theorem aux_decl_791 : auxDef_9797 := by
  intro ⟨hC, _⟩ hV hL L Ω K _ _ _ _ _ t x ht hx B hB
  have := hx.closed
  have aux_sym_5928 : ∀ S : Finset K, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
      (_ : AuxNs699 Ω F) (y : F), algebraMap F K y = x ∧ ∀ s : S, ∃ a, algebraMap F K a = s := fun S =>
    let ⟨F, hF, h, hS⟩ := hV L Ω K t x ht hx S
    ⟨F, _, _, _, inferInstance, hF, ⟨x, h⟩, rfl, fun s => ⟨⟨s, hS s s.2⟩, rfl⟩⟩
  obtain ⟨F, _, _, _, _, _, y, h, -⟩ := aux_sym_5928 ∅
  have key : ∀ S : Finset F, aux_sym_6166 S → finrank Ω⟮y⟯ F * B (aux_sym_347 K t) (aux_decl_224 K S) = (aux_sym_3308 Ω S).aux_sym_377 := fun S hS =>
    (hB.aux_sym_5632 F y h S _ hS.aux_sym_82).fibre
  have d0 := (zero_lt_one.trans_le (aux_lem_386 hC hx h)).ne'
  have s1 : aux_sym_7859 L Ω (aux_sym_347 K t) (aux_decl_224 K ({1, algebraMap Ω F t} : Finset F)) := fun V _ => by
    rw [alg_hom_lem_127, alg_hom_eq_lem_222, ← IsScalarTower.algebraMap_apply]
  have t0 : t ≠ 0 := fun e => ht.trans (e ▸ isAlgebraic_zero)
  refine ⟨mul_left_cancel₀ d0 ?_, fun D => ?_, mul_left_cancel₀ d0 ?_, s1.aux_sym_378.aux_sym_2994 (of_finset_lem_227 (finset_lem_56 _)), fun D hD => ?_⟩
  · have : aux_sym_3308 Ω ({1, algebraMap Ω F t} : Finset F) = 0 := Finsupp.ext fun P => by
      rw [AuxNs781.aux_eq_lem_2785 hC hL (by simpa using t0), hC.fld_124 Ω F P t t0]
      simp
    rw [s1.aux_sym_378.right hB, key _ (finset_lem_56 _), this]
    simp [AuxNs84.aux_sym_377]
  · induction D using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add D D' h h' =>
      obtain ⟨q, h⟩ := h
      obtain ⟨q', h'⟩ := h'
      exact ⟨q + q', by simp [h, h']⟩
    | single S q =>
      obtain ⟨F, _, _, _, _, _, y, h, hS⟩ := aux_sym_5928 S.1
      choose a ha using hS
      have d0 := (zero_lt_one.trans_le (aux_lem_386 hC hx h)).ne'
      obtain ⟨s, hs, s0⟩ := S.2
      have a0 : algebraMap F K ∘ a ≠ 0 := Function.ne_iff.2 ⟨⟨s, hs⟩, by simpa [ha] using s0⟩
      have s2 : aux_sym_7859 L Ω (Finsupp.single S 1) (aux_sym_205 (algebraMap F K ∘ a)) := fun V _ => by
        simp only [finsupp_eq_lem_6, finset_eq_lem_95 a0, Function.comp, ha]
        exact (Finset.sup_attach _ _).symm
      refine ⟨q * ((aux_sym_6598 Ω a).aux_sym_377 / finrank Ω⟮y⟯ F), ?_⟩
      rw [← Finsupp.smul_single_one, map_smul, s2.aux_sym_378.right hB, Rat.smul_def]
      push_cast
      rw [← (hB.aux_sym_5632 F y h _ a fun e => a0 (by simp [e])).fibre, mul_div_cancel_left₀ _ d0]
  · have s2 : aux_sym_7859 L Ω (aux_decl_224 K ({1, x} : Finset K)) (aux_decl_224 K ({1, y} : Finset F)) := fun V _ => by
      rw [alg_hom_eq_lem_222, alg_hom_eq_lem_222, h]
      rfl
    have mv := of_alg_hom_lem_141 hx h _ (List.mem_singleton_self _)
    have aux_sym_3129 : y ≠ 0 := by simpa only [map_zero] using mv 0
    have : aux_sym_3308 Ω ({1, y} : Finset F) = (aux_decl_448 Ω y).mapRange (fun n => max 0 (-n)) (by simp) :=
      Finsupp.ext fun P => by rw [AuxNs781.aux_eq_lem_2785 hC hL aux_sym_3129, Finsupp.mapRange_apply, aux_sym_171 hC.fld_2726 aux_sym_3129]
    rw [s2.aux_sym_378.right hB, key _ (finset_lem_56 _), this, AuxNs84.aux_sym_377, Finsupp.sum_mapRange_index fun _ => rfl, mul_one]
    exact_mod_cast (hC.aux_sym_5160 Ω F _ mv).2
  · rw [s1.aux_sym_378.both hB aux_sym_9993.rfl]
    exact le_of_finset_lem_93 hB (finset_lem_56 _) hD

end aux_sym_5167.AuxNs6225.AuxNs4727
