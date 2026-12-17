module
public import Proofs.Measure.MeasureIntegralMatrix4
public import Proofs.Measure.MeasureMatrixTendsto16
import Proofs.Measure.MeasurableMeasureIntegrableIff
import Proofs.Measure.MeasureFilterEnnrealEq10
import Proofs.Topology.TendstoEventuallyNhdsLe11
import Proofs.General.AuxModule21

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure AuxStruct26.aux_sym_223 {M : AuxStruct26.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.aux_sym_254 t ∈ 𝒲 ι
theorem AuxStruct26.aux_lem_6871 {M : AuxStruct26.{u} R} (𝒰 : Set (M.Sub Unit)) :
    AuxStruct26.aux_sym_223 fun ι _ => {S | AuxStruct26.AuxNs457 𝒰 ι S} :=
  ⟨fun ι _ => AuxStruct26.AuxNs457.bot ι, fun _ a _ b => AuxStruct26.AuxNs457.inf a b, fun _ a _ b => AuxStruct26.AuxNs457.sup a b,
    fun t _ a => AuxStruct26.AuxNs457.map t a, fun t _ b => AuxStruct26.AuxNs457.comap t b⟩
theorem aux_sym_3844.aux_lem_20972 {M : aux_sym_3844.{u} R} (𝒰 : Set (M.Sub Unit)) : AuxStruct26.aux_sym_223 fun ι _ => M.aux_sym_995 𝒰 ι := by
  have r : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.aux_sym_995 𝒰 ι ↔ ∃ B, (M.auxDef_11972 𝒰).app ι B = A :=
    (M.aux_iff_lem_470 𝒰).symm
  refine ⟨fun ι _ => r.2 ⟨⊥, (M.auxDef_11972 𝒰).aux_sym_7875⟩, fun _ a _ b => ?_, fun _ a _ b => ?_,
    fun t _ a => ?_, fun t _ b => ?_⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.auxDef_11972 𝒰).aux_eq_lem_2067 A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.auxDef_11972 𝒰).aux_sym_1511 A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    exact r.2 ⟨_, (M.auxDef_11972 𝒰).aux_sym_2216 t A⟩
  · obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.auxDef_11972 𝒰).matrix_fld_24 t B⟩

namespace AuxStruct26.aux_sym_223
variable {M : AuxStruct26.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : AuxStruct26.aux_sym_223 𝒲)
include c
private theorem aux_mem_lem_842 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
private theorem aux_mem_lem_961 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}
    (h : ∀ j, A j ∈ 𝒲 ι) :
    AuxStruct26.Sub.aux_decl_151 A ∈ 𝒲 (ι × J) := by
  rw [AuxStruct26.Sub.aux_eq_lem_78]
  exact Finset.inf_induction (p := (· ∈ 𝒲 (ι × J))) (aux_mem_lem_842 c _) (fun _ a _ b => c.inf _ a _ b)
    fun j _ => c.comap _ _ (h j)
private def aux_decl_422 : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end AuxStruct26.aux_sym_223

namespace AuxStruct26.Sub
variable {M : AuxStruct26.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
open Classical in
private theorem aux_eq_lem_15949 {α β : Type} :
    (fun (p : β × α) (q : α × β) => if p = q.swap then (1 : R) else 0) = aux_sym_10991 R Prod.swap :=
  funext fun p => funext fun q => by
    by_cases e : q = p.swap
    · subst e
      simp [aux_sym_10991]
    · simp [aux_sym_10991, e, show ¬p = q.swap from fun h => e (by rw [h, Prod.swap_swap])]
open Classical in
private theorem aux_eq_lem_600 :
    (fun (i : ι) (p : ι × Unit) => if i = p.1 then (1 : R) else 0) = aux_sym_10991 R fun i => (i, ()) :=
  funext fun i => funext fun p => by
    by_cases e : p = (i, ())
    · subst e
      simp [aux_sym_10991]
    · simp [aux_sym_10991, e, show ¬i = p.1 from fun h => e (Prod.ext h.symm rfl)]
private theorem aux_iff_lem_1798 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.aux_decl_828 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  have e : S.aux_decl_828 T = aux_decl_151 (fun _ : κ => S) ⊓ (aux_decl_151 fun _ : ι => T).aux_sym_254 (aux_sym_10991 R Prod.swap) := by
    rw [aux_decl_828, aux_eq_lem_15949]
  exact (Iff.of_eq (congrArg (fun A : M.Sub (ι × κ) => x ∈ A.1) e)).trans
    (Submodule.mem_inf.trans (and_congr aux_sym_46 (aux_iff_lem_777.trans aux_sym_46)))
private theorem aux_eq_lem_15728 (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (aux_decl_151 fun i => V i ⊓ U) = aux_decl_151 V ⊓ U.pow (Unit × κ) := by
  rw [aux_eq_lem_2226 V fun _ => U]
  congr 1
  refine Sub.ext fun x => (aux_sym_46.trans ?_).trans aux_lem_614.symm
  exact ⟨fun h p => h p.2, fun h j => h ((), j)⟩
open Classical in
theorem aux_eq_lem_16494 (S : M.Sub ι) (T : M.Sub κ) :
    T.aux_decl_828 S = (S.aux_decl_828 T).aux_sym_254 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 := by
  rw [aux_eq_lem_15949]
  exact Sub.ext fun x =>
    aux_iff_lem_1798.trans (and_comm.trans ((aux_iff_lem_777 (f := Prod.swap)).trans aux_iff_lem_1798).symm)
open Classical in
theorem aux_eq_lem_10928 (S : M.Sub ι) (U : M.Sub Unit) :
    S.aux_decl_828 U = (S ⊓ U.pow ι).aux_sym_254 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 := by
  rw [aux_eq_lem_600]
  refine Sub.ext fun x => aux_iff_lem_1798.trans (Iff.trans ?_
    (aux_iff_lem_777.trans (Submodule.mem_inf.trans (and_congr Iff.rfl aux_lem_614))).symm)
  exact ⟨fun h => ⟨h.1 (), fun i => h.2 i⟩, fun h => ⟨fun _ => h.1, fun i => h.2 i⟩⟩

end AuxStruct26.Sub

namespace aux_sym_3844
variable {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem aux_eq_lem_16290 (e : κ ≃ ι) (X : M.Sub κ) :
    aux_sym_6360 (M := M) (X.aux_sym_254 (aux_sym_10991 R e)) = aux_sym_6360 X := by
  classical
  have a : aux_sym_10991 R e.symm * aux_sym_10991 R e = 1 := by rw [aux_eq_lem_16193, e.self_comp_symm, aux_eq_lem_6557]
  have b : aux_sym_10991 R e * aux_sym_10991 R e.symm = 1 := by rw [aux_eq_lem_16193, e.symm_comp_self, aux_eq_lem_6557]
  rw [← AuxStruct26.Sub.eq_of_matrix_lem_882 a b]
  refine le_antisymm (le_of_matrix_lem_64 _ X) ?_
  calc aux_sym_6360 X = aux_sym_6360 ((X.map (aux_sym_10991 R e.symm)).map (aux_sym_10991 R e)) := by rw [AuxStruct26.Sub.aux_eq_lem_195, b, AuxStruct26.Sub.aux_lem_78]
    _ ≤ _ := le_of_matrix_lem_64 _ _
private theorem aux_eq_lem_13407 (S : M.Sub ι) (T : M.Sub κ) :
    aux_sym_6360 (M := M) (T.aux_decl_828 S) = aux_sym_6360 (M := M) (S.aux_decl_828 T) := by
  rw [AuxStruct26.Sub.aux_eq_lem_16494, AuxStruct26.Sub.aux_eq_lem_15949]
  exact aux_eq_lem_16290 (Equiv.prodComm ι κ) _
private theorem aux_eq_lem_824 (S : M.Sub ι) (U : M.Sub Unit) :
    aux_sym_6360 (M := M) (S.aux_decl_828 U) = aux_sym_6360 (M := M) (S ⊓ U.pow ι) := by
  rw [AuxStruct26.Sub.aux_eq_lem_10928, AuxStruct26.Sub.aux_eq_lem_600]
  exact aux_eq_lem_16290 (Equiv.prodPUnit ι).symm _
end aux_sym_3844

def aux_sym_3844.Indep (M : aux_sym_3844.{u} R) (𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ h_step_34459 κ,
    aux_sym_3844.aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T

namespace aux_sym_3844.Indep
variable {M : aux_sym_3844.{u} R} {𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 h_step_34459) : M.Indep h_step_34459 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← aux_eq_lem_13407, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲) (c' : AuxStruct26.aux_sym_223 h_step_34459)
include h c c'
theorem aux_eq_lem_4434 {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_34459 Unit) :
    aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ U.pow ι) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 U := by
  rw [← aux_eq_lem_824]
  exact h S hS U hU
private theorem eq_of_matrix_lem_610 {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U : M.Sub Unit}
    (hU : U ∈ h_step_34459 Unit) (t : Matrix ι μ R) : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  have le : (A ⊓ U.pow μ).map t ≤ A.map t ⊓ U.pow ι := by
    refine le_inf (AuxStruct26.Sub.aux_lem_91 t inf_le_left) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
    have hx' := AuxStruct26.Sub.aux_lem_614.1 (Submodule.mem_inf.1 hx).2
    refine AuxStruct26.Sub.aux_lem_614.2 fun j => ?_
    have := U.1.sum_mem (t := Finset.univ) (f := fun m => t j m • fun _ : Unit => x m)
      fun m _ => U.1.smul_mem _ (hx' m)
    convert this using 1
    funext
    simp [aux_sym_9294, Finset.sum_apply]
  refine aux_eq_lem_8229 le (le_of_eq ?_)
  have e1 := eq_of_matrix_lem_354 t (A ⊓ U.pow μ)
  have e2 := eq_of_matrix_lem_354 t A
  rw [inf_right_comm, aux_eq_lem_4434 h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    aux_eq_lem_4434 h c c' hA hU] at e1
  rw [aux_eq_lem_4434 h c c' (c.map t A hA) hU]
  linear_combination e1 - aux_sym_3844.aux_sym_6360 U * e2
private theorem aux_lem_2253 : AuxNs2505 (AuxStruct26.aux_sym_223.aux_decl_422 c) (AuxStruct26.aux_sym_223.aux_decl_422 c') := by
  refine ⟨c.bot Unit, AuxStruct26.aux_sym_223.aux_mem_lem_842 c Unit, c'.bot Unit, AuxStruct26.aux_sym_223.aux_mem_lem_842 c' Unit,
    fun U hU V hV => ?_⟩
  have e : V.pow Unit = V :=
    AuxStruct26.Sub.ext fun x => AuxStruct26.Sub.aux_lem_614.trans ⟨fun hx => hx (), fun hx _ => hx⟩
  simpa only [e, aux_sym_3844.aux_eq_lem_4150] using aux_eq_lem_4434 h c c' hU hV
theorem eq_of_matrix_lem_683 (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ h_step_34459 Unit) : AuxStruct26.Sub.aux_decl_369 v (fun i => V i ⊓ U) = AuxStruct26.Sub.aux_decl_369 v V ⊓ U.pow ι := by
  rw [AuxStruct26.Sub.eq_of_matrix_lem_548, AuxStruct26.Sub.eq_of_matrix_lem_548, AuxStruct26.Sub.aux_eq_lem_15728]
  exact eq_of_matrix_lem_610 h c c' (AuxStruct26.aux_sym_223.aux_mem_lem_961 c hV) hU _
variable {y y' z z' : M.F} (hm : M.aux_sym_127 = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ h_step_34459 Unit)
include hm hy hz
theorem aux_eq_lem_11724 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_step_34459 Unit) :
    aux_sym_6440.aux_decl_825 (y ⊞₂ z) (y' ⊞₂ z') = ((aux_sym_6440.aux_decl_825 y y').prod (aux_sym_6440.aux_decl_825 z z')).map fun p => p.1 + p.2 :=
  (aux_lem_2253 h c c').aux_eq_lem_11724 hy hz hy' hz'
theorem dist_eq_lem_39 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_step_34459 Unit)
    (h0 : y.aux_sym_181 = y'.aux_sym_181) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (aux_lem_2253 h c c').dist_eq_lem_39 hy hz hy' hz' hm h0
end aux_sym_3844.Indep

theorem AuxNs2568.aux_lem_150 {N : Type} [AuxClass N] [DecidableEq N] {K : Type} [Field K]
    {M : aux_sym_3844.{u} K} {Q : aux_sym_1917 N → Prop} {F : aux_sym_1917 N → M.F} (h : AuxNs2568 Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | AuxStruct26.AuxNs457 (finsetDef_67 Q F I) ι S})
      fun ι _ => {S | AuxStruct26.AuxNs457 (finsetDef_67 Q F I') ι S} := by
  intro ι κ _ _ S hS T hT
  exact h I I' hd S T hS hT

end aux_sym_4249
