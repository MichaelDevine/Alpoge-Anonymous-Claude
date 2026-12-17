module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Metric.SubgroupDistNnrealLe
public import Proofs.Measure.MeasureFilterDist22
public import Proofs.Metric.DistNnrealFinsetEq10
public import Proofs.ZMod.ZmodPrimeNnreal25
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureFilterNs19

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem dist_le_of_nnreal_finset_lem_2 {w : aux_sym_9833.AuxNs1686} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : AuxStruct302 w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (AuxStruct302.aux_sym_8746 θ) y δ) {I : Finset aux_sym_247} (E : aux_sym_1797 → Γ)
    (hE : AuxNs2909 E) (h_step_36807 : (aux_sym_788.aux_decl_51 I).Is E) :
    dist (y.Y E ⊞₂ θ • finsetDef_215 w.A.toAuxStruct53 I)
      (aux_decl_921 E (y.Y E ⊞₂ θ • finsetDef_215 w.A.toAuxStruct53 I)) ≤ 4 * δ := by
  obtain ⟨A, J, hIJ, hA, h_step_37372⟩ := aux_lem_31689 G I
  have h_step_42383 : DependsOn E (I : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 h_step_36807
  have h_step_42493 : DependsOn A (J : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 h_step_37372
  have h_step_7257 : AuxNs2909 (aux_sym_352 E A) := aux_sym_3104.2 ⟨hE, hA, of_finset_lem_76 h_step_42383 h_step_42493 hIJ⟩
  let f : Γ × G → Γ × G := fun p => (p.1, p.2 + ι p.1)
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ⟨(q.1, q.2 - ι q.1), by simp [f]⟩⟩
    simp only [f, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  have h_step_25987 : AuxNs2909 (f ∘ aux_sym_352 E A) := AuxNs2796.aux_lem_29502 h_step_7257 hf
  have h_step_32633 : DependsOn (aux_sym_352 E A) ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) := by
    intro x x' hxx
    have h1 : E x = E x' := h_step_42383 fun i hi => hxx i (by simp [hi])
    have h2 : A x = A x' := h_step_42493 fun i hi => hxx i (by simp [hi])
    simp [aux_sym_352, h1, h2]
  have h_step_4003 : DependsOn (f ∘ aux_sym_352 E A) ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) := by
    intro x x' hxx
    simp only [Function.comp_apply]
    rw [h_step_32633 hxx]
  obtain ⟨ς, h_step_43546, h_step_39844⟩ := conj h_step_32633 h_step_4003 (aux_sym_1069.aux_lem_22646 h_step_7257 h_step_25987)
  have h_step_47242 : aux_decl_574 ς E = E := by
    funext ω
    exact congrArg Prod.fst (congrFun h_step_39844 ω)
  have h_step_42955 : aux_decl_574 ς A = fun ω => A ω + ι (E ω) := by
    funext ω
    exact congrArg Prod.snd (congrFun h_step_39844 ω)
  have h_step_6701 : AuxNs2909 (fun o => (A o, E o)) :=
    aux_sym_3104.2 ⟨hA, hE, of_finset_lem_76 h_step_42493 h_step_42383 hIJ.symm⟩
  have h_step_36575 := h.2 A E h_step_6701
  have aux_sym_6589 : ς • ((AuxStruct302.aux_sym_8746 θ).Y A ⊞₂ y.Y E) =
      (AuxStruct302.aux_sym_8746 θ).Y (fun o => A o + ι (E o)) ⊞₂ y.Y E := by
    rw [aux_sym_5795, (AuxStruct302.aux_sym_8746 θ).eqv ς A hA, y.eqv ς E hE, h_step_47242, h_step_42955]
  have hdist : dist (ς • ((AuxStruct302.aux_sym_8746 θ).Y A ⊞₂ y.Y E)) ((AuxStruct302.aux_sym_8746 θ).Y A ⊞₂ y.Y E) ≤ δ := by
    rw [aux_sym_6589, dist_comm]
    exact h_step_36575
  have h_step_18365 : AuxNs6681 I (y.Y E) := aux_sym_34.aux_sym_7447 (y.fix E hE) h_step_42383
  have h_step_10659 : aux_sym_34 A (aux_sym_9505 w.A.toAuxStruct53 A) := by
    have := (AuxStruct302.aux_sym_8746 (w := w) (Γ := G) 1).fix A hA
    simpa [AuxStruct302.aux_sym_8746] using this
  have h_step_2625 : (aux_sym_788.aux_decl_51 (I ∪ J)).aux_sym_7508 (y.Y E) := by
    show AuxNs6681 (I ∪ J) ((1 : auxDef_4947)⁻¹ • y.Y E)
    rw [inv_one, one_smul]
    exact h_step_18365.mono Finset.subset_union_left
  have h_step_7525 : (aux_sym_788.aux_decl_51 (I ∪ J)).aux_sym_7508 (aux_sym_9505 w.A.toAuxStruct53 A) := by
    show AuxNs6681 (I ∪ J) ((1 : auxDef_4947)⁻¹ • aux_sym_9505 w.A.toAuxStruct53 A)
    rw [inv_one, one_smul]
    exact (aux_sym_34.aux_sym_7447 h_step_10659 h_step_42493).mono Finset.subset_union_right
  have hneg : finsetDef_215 w.A.toAuxStruct53 I = aux_sym_9505 w.A.toAuxStruct53 A ⊞₂ finsetDef_215 w.A.toAuxStruct53 (I ∪ J) :=
    AuxNs2796.AuxStruct27.aux_eq_lem_14088 ⟨hA, h_step_37372⟩ hIJ
  have hu0 : y.Y E ⊞₂ θ • finsetDef_215 w.A.toAuxStruct53 I =
      ((AuxStruct302.aux_sym_8746 θ).Y A ⊞₂ y.Y E) ⊞₂ θ • finsetDef_215 w.A.toAuxStruct53 (I ∪ J) := by
    have key := AuxNs2796.eq_of_nnreal_lem_64 h_step_2625 h_step_7525 θ
    simp only [aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51, one_smul] at key
    rw [hneg, key, aux_sym_7494 (y.Y E)]
    rfl
  have aux_sym_4717 : dist (ς • (y.Y E ⊞₂ θ • finsetDef_215 w.A.toAuxStruct53 I)) (y.Y E ⊞₂ θ • finsetDef_215 w.A.toAuxStruct53 I) ≤ δ := by
    rw [hu0, aux_sym_5795, smul_comm ς θ, DistNnrealNs3.aux_eq_lem_5839 h_step_43546]
    calc _ ≤ dist (ς • ((AuxStruct302.aux_sym_8746 θ).Y A ⊞₂ y.Y E)) ((AuxStruct302.aux_sym_8746 θ).Y A ⊞₂ y.Y E) +
          dist (θ • finsetDef_215 w.A.toAuxStruct53 (I ∪ J)) (θ • finsetDef_215 w.A.toAuxStruct53 (I ∪ J)) := dist_lem_19 _ _ _ _
      _ ≤ δ := by rw [dist_self, add_zero]; exact hdist
  have h_step_21010 : AuxNs6681 I (y.Y E ⊞₂ θ • finsetDef_215 w.A.toAuxStruct53 I) :=
    (of_finset_lem_31 I).1.box _ h_step_18365 _ ((of_finset_lem_31 I).1.smul θ _ (DistNnrealNs3.of_finset_lem_296 I))
  exact AuxNs207.dist_le_of_finset_lem_6 hIJ h_step_36807 hA h_step_42493 hι h_step_43546 h_step_47242 h_step_42955 h_step_21010 aux_sym_4717

theorem dist_le_of_nnreal_lem_74 {w : aux_sym_9833.AuxNs1686} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : AuxStruct302 w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (AuxStruct302.aux_sym_8746 θ) y δ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    ∃ B : aux_sym_788, B.Is X ∧
      dist (y.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53) (aux_decl_921 X (y.Y X ⊞₂ θ • B.aux_sym_191 w.A.toAuxStruct53)) ≤ 4 * δ := by
  have : Nonempty Γ := ⟨X (fun _ => 0)⟩
  obtain ⟨B₀, hB₀⟩ := aux_sym_4366.aux_exists_lem_448 hX
  obtain ⟨E, I, -, hE, h_step_36807⟩ := aux_lem_31689 Γ (∅ : Finset aux_sym_247)
  obtain ⟨g, h_step_40088, -⟩ := aux_sym_1069.aux_eq_lem_1624 hB₀ h_step_36807 hX hE
  subst h_step_40088
  refine ⟨aux_sym_788.move g (aux_sym_788.aux_decl_51 I), aux_sym_1069.aux_lem_25213 h_step_36807 g, ?_⟩
  have hneg : (aux_sym_788.move g (aux_sym_788.aux_decl_51 I)).aux_sym_191 w.A.toAuxStruct53 = g • finsetDef_215 w.A.toAuxStruct53 I := by
    simp [aux_sym_788.aux_sym_191, aux_sym_788.move, aux_sym_788.aux_decl_51]
  rw [hneg, ← y.eqv g E hE, ← smul_comm g θ, ← aux_sym_5795, ← aux_eq_lem_10587, _root_.dist_smul]
  exact dist_le_of_nnreal_finset_lem_2 hι h E hE h_step_36807

end aux_sym_10207.Filter.MeasureFilterNs19
