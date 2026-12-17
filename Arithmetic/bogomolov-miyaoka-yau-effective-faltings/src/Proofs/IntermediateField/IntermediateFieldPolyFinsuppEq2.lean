module
public import Proofs.IntermediateField.IntermediateFieldPolyNeZero
import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

variable {sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288}

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
theorem aux_eq_lem_97 (sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288) (D : aux_sym_4569 k L) : (D.mapDomain sp).degree = D.degree :=
  Finsupp.degree_mapDomain sp D

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
theorem aux_le_lem_8860 (sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288) {D : aux_sym_4569 k L} (hD : 0 ≤ D) (P : aux_sym_360 k L) :
    0 ≤ D.mapDomain sp ∧ D P ≤ D.mapDomain sp (sp P) := by
  classical
  refine ⟨Finsupp.mapDomain_nonneg hD, ?_⟩
  have h_step_12352 : 0 ≤ D - Finsupp.single P (D P) := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · simp
    · simpa [Finsupp.single_apply, hQ.symm] using hD Q
  have hsplit : D = Finsupp.single P (D P) + (D - Finsupp.single P (D P)) := by abel
  have e := congrArg (fun E => E.mapDomain sp (sp P)) hsplit
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
    Finsupp.single_eq_same] at e
  have := Finsupp.mapDomain_nonneg (f := sp) h_step_12352 (sp P)
  rw [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem AuxNs2483.aux_eq_lem_5477 (aux_sym_2720 : R.AuxNs2483 sp) {f : L} (hf : R.valuationDef f = 1) :
    aux_sym_3308 aux_sym_1352 (R.aux_sym_269 f) = (aux_sym_3308 k f).mapDomain sp := by
  have hfb : R.aux_sym_269 f ≠ 0 := aux_iff_lem_649.2 hf
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hfb aux_eq_zero_lem_1071
  have hmem : f ∈ aux_sym_2217 (-aux_sym_3308 k f) := (aux_iff_lem_1617 aux_sym_706).2 (by simp)
  have hle := (aux_iff_lem_1617 hfb).1 (aux_sym_2720 _ f hmem)
  have hn : Finsupp.mapDomain sp (-aux_sym_3308 k f) = -Finsupp.mapDomain sp (aux_sym_3308 k f) :=
    map_neg (Finsupp.mapDomain.addMonoidHom sp) _
  rw [hn] at hle
  have e := aux_eq_lem_13734 (D := -aux_sym_3308 aux_sym_1352 (R.aux_sym_269 f)) (E := -(aux_sym_3308 k f).mapDomain sp)
    (by rw [← sub_nonneg, sub_neg_eq_add]; simpa [add_comm] using hle)
    (by rw [map_neg, map_neg, aux_eq_lem_97, aux_lem_19154, aux_lem_19154])
  exact neg_inj.1 e

theorem AuxNs2483.aux_eq_lem_12925 (aux_sym_2720 : R.AuxNs2483 sp) {t : L} (ht : R.AuxNs4300 t) :
    (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 t))⁻ = (aux_sym_3308 k t)⁻.mapDomain sp := by
  have aux_sym_8993 : R.aux_sym_269 t ≠ 0 := fun e => ht.transcendental (e ▸ isAlgebraic_zero)
  have hle := (aux_iff_lem_1617 aux_sym_8993).1 (aux_sym_2720 _ t (aux_mem_lem_1182 t))
  refine aux_eq_lem_13734 ?_ (by rw [aux_eq_lem_97, ht.aux_eq_lem_14262])
  rw [negPart_def]
  refine sup_le ?_ (Finsupp.mapDomain_nonneg (negPart_nonneg _))
  rw [← sub_nonneg, sub_neg_eq_add]
  simpa [add_comm] using hle

theorem AuxNs168.aux_eq_lem_15696 (h : R.AuxNs168) {D : aux_sym_4569 k L}
    (hD : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤ D.degree) : aux_sym_284 (D.mapDomain sp) = aux_sym_284 D := by
  have e₁ := aux_eq_lem_11697 hD
  have e₂ := aux_eq_lem_11697 (k := aux_sym_1352) (L := aux_sym_1288) (D := D.mapDomain sp)
    (by rw [aux_eq_lem_97, ← h.aux_sym_9579]; exact hD)
  rw [aux_eq_lem_97, ← h.aux_sym_9579] at e₂
  omega

theorem AuxNs2483.aux_eq_lem_6212 (aux_sym_2720 : R.AuxNs2483 sp) (h : R.AuxNs168) {D : aux_sym_4569 k L}
    (hD : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤ D.degree) : R.submoduleDef_56 (aux_sym_2217 D) = aux_sym_2217 (D.mapDomain sp) := by
  obtain ⟨t, ht⟩ := h.fld_1539
  exact ht.eq_of_finrank_submodule_lem (fun f hf => aux_sym_2720 D f hf) (h.aux_eq_lem_15696 hD).le

theorem AuxNs2483.aux_eq_lem_5848 (aux_sym_2720 : R.AuxNs2483 sp) {D : aux_sym_4569 k L} {s : L}
    (hs : s ∈ aux_sym_2217 D) (h0 : R.aux_sym_269 s ≠ 0) {P : aux_sym_360 k L}
    (hP : (sp P).aux_sym_61 (R.aux_sym_269 s) = -D.mapDomain sp (sp P)) : P.aux_sym_61 s = -D P := by
  have aux_sym_6589 : R.valuationDef s = 1 := aux_iff_lem_649.1 h0
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0 aux_eq_zero_lem_1071
  have hE : 0 ≤ aux_sym_3308 k s + D := (aux_iff_lem_1617 hs0).1 hs
  have key := (aux_le_lem_8860 sp hE P).2
  rw [Finsupp.mapDomain_add, ← aux_sym_2720.aux_eq_lem_5477 aux_sym_6589, Finsupp.add_apply, Finsupp.add_apply, aux_eq_lem_1001,
    aux_eq_lem_1001, hP] at key
  have lo := (aux_iff_lem_1910 hs0).1 hs P
  omega

theorem aux_lem_22961 {x : L} (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) {D : aux_sym_4569 k L} (hD : 0 ≤ D)
    (hm : x ∈ aux_sym_2217 D) (hd : D.degree ≤ (aux_sym_3308 aux_sym_1352 (R.aux_sym_269 x))⁻.degree) : R.AuxNs4300 x := by
  have aux_sym_6589 := aux_eq_lem_1877 hx
  have hxk : Transcendental k x := aux_lem_4948 hx
  have hx0 : x ≠ 0 := fun e => hxk (e ▸ isAlgebraic_zero)
  refine ⟨aux_iff_lem_1694.2 aux_sym_6589.le, hx, le_antisymm (finrank_le_lem_9 hx) ?_⟩
  have hle : (aux_sym_3308 k x)⁻ ≤ D := by
    rw [negPart_def]
    refine sup_le ?_ hD
    rw [← sub_nonneg, sub_neg_eq_add]
    simpa [add_comm] using (aux_iff_lem_1617 hx0).1 hm
  have aux_sym_8921 : (aux_sym_3308 k x)⁻.degree ≤ D.degree := by
    have := IntermediateFieldValuationNs10.aux_le_lem_931 (sub_nonneg.2 hle)
    rw [map_sub] at this
    omega
  have a := finrank_eq_lem_58 hxk
  have b := finrank_eq_lem_58 hx
  omega

end AuxNs353

end aux_sym_5167.aux_sym_3096
