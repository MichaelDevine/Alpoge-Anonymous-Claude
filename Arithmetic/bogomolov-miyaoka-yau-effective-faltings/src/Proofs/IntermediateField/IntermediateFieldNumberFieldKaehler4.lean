import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



namespace AuxNs3103
open aux_sym_7962 KaehlerDifferential IntermediateField
open scoped LaurentSeries

theorem aux_lem_15770 {F : Type} [Field F] (C : AuxNs2369 F) (hc : algHomDef_46)
    (j : C.field →ₐ[F] F⸨X⸩) (t : C.field) (ht : (j t).order = 1) : Transcendental F t := by
  intro halg
  obtain ⟨c, hc'⟩ := hc F C t halg
  have hC : algebraMap F F⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [← hc', AlgHom.commutes, hC, HahnSeries.order_C] at ht
  exact zero_ne_one ht

theorem aux_sym_4098 {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) (g : AuxStruct184)
    (t : C.field) (ht : Transcendental F t) : auxDef_12956 F t := by
  have hw := (g.words' F C).1.1
  have : FiniteDimensional F⟮t⟯ C.field := (g.aux_sym_6575 F C.field hw).1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  exact ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩

theorem aux_decl_21 (g : AuxStruct184) (aux_sym_9701 : ringHomComplexDef_60) (mp : numberFieldRingHomComplexDef_9) (aux_sym_9569 : auxDef_2810)
    (aux_sym_6886 : algHomCoeffDef_3) : numberFieldRingHomComplexDef_8 := by
  intro F _ _ C m
  have hw := (g.words' F C).1
  refine ⟨fun x => ?_, fun t ht => ?_⟩
  · obtain ⟨j, hj⟩ := (g.aux_sym_6148 F C).1 x
    obtain ⟨t, ht⟩ := hj.1
    exact ⟨t, ((aux_sym_6886 F C x j hj).1 t).2 ht, aux_lem_15770 C g.aux_sym_1334 j t ht⟩
  have hsep := aux_sym_4098 C g t ht
  have hp := aux_sym_9569 F C.field hw.1 t m hsep
  refine ⟨hp.1, fun σ s s' t' hm he => ?_⟩
  obtain ⟨d, hd⟩ := ((g.aux_sym_6575 F C.field hw.1).2.2 t hsep).2 (D F C.field t')
  have aux_sym_5406 : aux_decl_196 F m (D F C.field t') = d ^ m • aux_decl_196 F m (D F C.field t) := by
    have h2 := hp.2 fun _ => d
    rw [Fin.prod_const] at h2
    rw [← h2, ← hd]
    rfl
  rw [aux_sym_5406, smul_smul] at he
  have hs : s = s' * d ^ m := hp.1.1 he
  rw [mp F C σ m s t, mp F C σ m s' t', hs, aux_sym_9701 F C.field hw σ m t t' s' d hm ht hd.symm]

end AuxNs3103

theorem AuxNs3103 : auxDef_7981 := AuxNs3103.aux_decl_21

end aux_sym_5167.AuxNs2369
