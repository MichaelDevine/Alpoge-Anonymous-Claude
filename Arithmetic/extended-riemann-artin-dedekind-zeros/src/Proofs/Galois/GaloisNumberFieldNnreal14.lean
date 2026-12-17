module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldDist3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3715

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
  (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

theorem aux_lem_3080 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) : Loc fun o => ((fun k => X k o), fun b => aux_sym_7894 b o) := h.1

theorem aux_lem_7990 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) : Loc fun o => fun k => R.auxDef_7638 X aux_sym_7894 k o :=
  (R.aux_lem_3080 h).comp fun v k => auxDef_3892 (AuxStruct101.w.aux_decl_33 1) (v.1 k) (-aux_sym_1850 (AuxStruct101.w.aux_decl_33 1) (v.2 (R.auxDef_8728 k)))

theorem aux_lem_4513 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) :
    Loc fun o => ((fun b => zmodDef_268 (AuxStruct101.w.aux_decl_33 1) (Q ^ R.r') (AuxStruct101.w.algHomDef_175 1 (aux_sym_7894 b) o)), fun k => R.auxDef_7638 X aux_sym_7894 k o) :=
  (R.aux_lem_3080 h).comp fun v => ((fun b => zmodDef_268 (AuxStruct101.w.aux_decl_33 1) (Q ^ R.r') (aux_sym_1850 (AuxStruct101.w.aux_decl_33 1) (v.2 b))),
    fun k => auxDef_3892 (AuxStruct101.w.aux_decl_33 1) (v.1 k) (-aux_sym_1850 (AuxStruct101.w.aux_decl_33 1) (v.2 (R.auxDef_8728 k))))

theorem aux_eq_zero_lem_1838 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) : (R.aux_sym_4146 X aux_sym_7894).aux_sym_181 = 0 :=
  AuxNs3846.aux_sym_181 (aux_lem_13361 (R.aux_lem_7990 h))

theorem aux_eq_zero_lem_1629 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) : (R.aux_sym_4354 X aux_sym_7894).aux_sym_181 = 0 :=
  AuxNs3846.aux_sym_181 (aux_lem_13361 (R.aux_lem_4513 h))

end aux_sym_10207.AuxNs3715

namespace aux_sym_10207.AuxNs3715

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
  (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

theorem of_finset_lem_55 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {ι : Type} (s : Finset ι) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, AuxNs3846 (y i)) : AuxNs3846 (aux_sym_4518 s y) := by
  show AuxNs3846 ((s.toList.map y).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, AuxNs3846 (y i)) → AuxNs3846 ((l.map y).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      have := w.aux_lem_6289
      exact aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_sym_610
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.aux_lem_1820 w.toAuxStruct6.toExt).2.1 _ _ (hl i List.mem_cons_self)
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem aux_lem_7411 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    [NeZero AuxStruct101.q] (h : R.auxDef_12946 X aux_sym_7894) (k : R.AuxStruct203) : AuxNs2909 (X k) := by
  have h1 : AuxNs2909 (aux_sym_352 (fun o k => X k o) (fun o b => aux_sym_7894 b o)) := h
  exact (aux_iff_lem_1763.1 (aux_sym_1069.aux_sym_9113 h1)).1 k

theorem aux_eq_zero_lem_333 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) (hT : ∀ k, AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)))
    (hA : aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 AuxStruct101.q) : (R.auxDef_9476 X).aux_sym_181 = 0 := by
  have := AuxStruct101.fld_337
  apply AuxNs3846.aux_sym_181
  exact of_finset_lem_55 AuxStruct101.w _ _ fun k _ => R.ℛ.aux_sym_3123 (X k) (hT k) hA (R.aux_lem_7411 h k)

end aux_sym_10207.AuxNs3715

namespace aux_sym_10207.AuxNs3715

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
  (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

theorem aux_lem_6234 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    [NeZero AuxStruct101.q] (h : R.auxDef_12946 X aux_sym_7894) (b : Fin AuxStruct101.I) : AuxNs2909 (aux_sym_7894 b) := by
  have h1 : AuxNs2909 (aux_sym_352 (fun o k => X k o) (fun o b => aux_sym_7894 b o)) := h
  exact (aux_iff_lem_1763.1 (aux_sym_1069.aux_sym_10511 h1)).1 b

theorem aux_eq_zero_lem_1595 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) (h1 : 1 ≤ AuxStruct101.aux_sym_3042) (h2 : AuxStruct101.aux_sym_3042 ≤ R.sc'.n) (hA : aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 R.q')
    (p : R.supp) (v : Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L)
    (aux_sym_6589 : ∀ b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v b)) : (R.auxDef_2135 p.1 p.2 v X aux_sym_7894).aux_sym_181 = 0 := by
  have := AuxStruct101.fld_337
  apply AuxNs3846.aux_sym_181
  refine (Ext.aux_lem_1820 AuxStruct101.w.toAuxStruct6.toExt).2.1 _ _ ?_ ((aux_lem_13361 (R.aux_lem_7990 h)).smul _)
  refine of_finset_lem_55 AuxStruct101.w _ _ fun b _ => ?_
  have hT : AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v b)) :=
    ⟨h1, h2, (R.L' p).g, (R.L' p).aux_sym_7415, (R.L' p).fld_2971, (aux_sym_6589 b).2.2.2.1⟩
  exact (R.ℛ.aux_sym_3123 (aux_sym_7894 b) hT hA (R.aux_lem_6234 h b)).smul _

end aux_sym_10207.AuxNs3715
