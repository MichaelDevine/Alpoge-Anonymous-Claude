module

public import Proofs.Measure.MeasureIntegralMatrix4
public import Proofs.Measure.MeasureMatrixTendsto8
import Proofs.Measure.MeasurableMeasureIntegralLe4
import Proofs.Measure.MeasureFilterEnnrealEq5
import Proofs.Topology.TendstoEventuallyNhdsLe4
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
theorem AuxStruct26.aux_lem_6871 {M : AuxStruct26.{u} R} (𝒰 : Set (M.Sub Unit)) : AuxStruct26.aux_sym_223 fun ι _ => {S | AuxStruct26.AuxNs457 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem aux_sym_3844.aux_lem_20972 {M : aux_sym_3844.{u} R} (𝒰 : Set (M.Sub Unit)) : AuxStruct26.aux_sym_223 fun ι _ => M.aux_sym_995 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.aux_sym_995 𝒰 ι ↔ ∃ B, (M.auxDef_11972 𝒰).app ι B = A :=
    (M.aux_iff_lem_470 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, AuxStruct26.Hom.aux_sym_7875 _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, AuxStruct26.Hom.aux_eq_lem_2067 _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, AuxStruct26.Hom.aux_sym_1511 _ A B⟩
  · exact lift.2 ⟨_, AuxStruct26.Hom.aux_sym_2216 _ t A⟩
  · exact lift.2 ⟨_, AuxStruct26.Hom.matrix_fld_24 _ t A⟩

namespace AuxStruct26.aux_sym_223
variable {M : AuxStruct26.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : AuxStruct26.aux_sym_223 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem aux_decl_151 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    AuxStruct26.Sub.aux_decl_151 A ∈ 𝒲 (ι × J) := by
  rw [AuxStruct26.Sub.aux_eq_lem_78]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def aux_decl_422 : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end AuxStruct26.aux_sym_223

namespace AuxStruct26.Sub
variable {M : AuxStruct26.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem aux_iff_lem_1798 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.aux_decl_828 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr aux_sym_46 (iff_of_matrix_lem.trans ?_)
  rw [eq_of_matrix_lem_220 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact aux_sym_46
open Classical in
theorem aux_eq_lem_16494 (S : M.Sub ι) (T : M.Sub κ) :
    T.aux_decl_828 S = (S.aux_decl_828 T).aux_sym_254 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  aux_eq_lem_16641 fun x => by
    refine Iff.trans ?_ iff_of_matrix_lem.symm
    rw [eq_of_matrix_lem_220 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact aux_iff_lem_1798.trans (and_comm.trans (aux_iff_lem_1798 (x := fun k => x k.swap)).symm)
open Classical in
theorem aux_eq_lem_10928 (S : M.Sub ι) (U : M.Sub Unit) :
    S.aux_decl_828 U = (S ⊓ U.pow ι).aux_sym_254 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  aux_eq_lem_16641 fun x => by
    refine Iff.trans ?_ iff_of_matrix_lem.symm
    rw [eq_of_matrix_lem_220 (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact aux_iff_lem_1798.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (aux_lem_614 (x := fun i => x (i, ()))).symm)

private theorem aux_eq_lem_15728 (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (aux_decl_151 fun i => V i ⊓ U) = aux_decl_151 V ⊓ U.pow (Unit × κ) :=
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_49, aux_sym_46, aux_lem_614, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end AuxStruct26.Sub

namespace aux_sym_3844
variable {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem aux_eq_lem_7229 (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : aux_sym_6360 (M := M) (X.aux_sym_254 t) = aux_sym_6360 X := by
  have aux_sym_1139 : (X.aux_sym_254 t).map t = X := AuxStruct26.Sub.aux_eq_lem_16641 fun y => by
    simp only [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.iff_of_matrix_lem, eq_of_matrix_lem_220 e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.aux_sym_254 t ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ = ⊥ := bot_unique fun x hx => AuxStruct26.Sub.aux_sym_334.2 <| by
    have := AuxStruct26.Sub.aux_sym_334.1 (AuxStruct26.Sub.iff_of_matrix_lem.1 hx.2)
    rw [eq_of_matrix_lem_220 e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [eq_of_matrix_lem_354 t, aux_sym_1139, ker, aux_eq_zero_lem_1398, add_zero]
open Classical in
private theorem aux_eq_lem_13407 (S : M.Sub ι) (T : M.Sub κ) : aux_sym_6360 (M := M) (T.aux_decl_828 S) = aux_sym_6360 (M := M) (S.aux_decl_828 T) := by
  rw [AuxStruct26.Sub.aux_eq_lem_16494]
  exact aux_eq_lem_7229 (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem aux_eq_lem_824 (S : M.Sub ι) (U : M.Sub Unit) :
    aux_sym_6360 (M := M) (S.aux_decl_828 U) = aux_sym_6360 (M := M) (S ⊓ U.pow ι) := by
  rw [AuxStruct26.Sub.aux_eq_lem_10928]
  exact aux_eq_lem_7229 (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end aux_sym_3844

def aux_sym_3844.Indep (M : aux_sym_3844.{u} R) (𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ h_step_34459 κ,
    aux_sym_3844.aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T

namespace aux_sym_3844.Indep
variable {M : aux_sym_3844.{u} R} {𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 h_step_34459) : M.Indep h_step_34459 𝒲 := fun T hT S hS => by
  rw [aux_eq_lem_13407, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲) (c' : AuxStruct26.aux_sym_223 h_step_34459)
include h c c'
theorem aux_eq_lem_4434 {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ h_step_34459 Unit) :
    aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ U.pow ι) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 U := by
  rw [← aux_eq_lem_824, h S hS U hU]
theorem eq_of_matrix_lem_683 (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ h_step_34459 Unit) : AuxStruct26.Sub.aux_decl_369 v (fun i => V i ⊓ U) = AuxStruct26.Sub.aux_decl_369 v V ⊓ U.pow ι := by
  rw [AuxStruct26.Sub.eq_of_matrix_lem_548, AuxStruct26.Sub.eq_of_matrix_lem_548, AuxStruct26.Sub.aux_eq_lem_15728]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.aux_decl_151 hV
  refine aux_eq_lem_8229 (le_inf (AuxStruct26.Sub.aux_lem_91 t inf_le_left)
    ((AuxStruct26.Sub.aux_lem_91 t inf_le_right).trans (AuxStruct26.Sub.le_of_matrix_lem_94 t U))) ?_
  have h₁ := eq_of_matrix_lem_354 (M := M) t (AuxStruct26.Sub.aux_decl_151 V ⊓ U.pow _)
  rw [inf_right_comm, h.aux_eq_lem_4434 c c' hS hU, h.aux_eq_lem_4434 c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    eq_of_matrix_lem_354 t (AuxStruct26.Sub.aux_decl_151 V)] at h₁
  rw [h.aux_eq_lem_4434 c c' (c.map t _ hS) hU]
  linarith
private theorem aux_lem_2253 : AuxNs2505 (L := M.Sub Unit) c.aux_decl_422 c'.aux_decl_422 :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [AuxStruct26.Sub.aux_eq_lem_16223, aux_eq_lem_4150] using h.aux_eq_lem_4434 c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.aux_sym_127 = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ h_step_34459 Unit)
include hm hy hz
theorem aux_eq_lem_11724 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_step_34459 Unit) :
    aux_sym_6440.aux_decl_825 (y ⊞₂ z) (y' ⊞₂ z') = ((aux_sym_6440.aux_decl_825 y y').prod (aux_sym_6440.aux_decl_825 z z')).map fun p => p.1 + p.2 :=
  (h.aux_lem_2253 c c').aux_eq_lem_11724 hy hz hy' hz'
theorem dist_eq_lem_39 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ h_step_34459 Unit)
    (h0 : y.aux_sym_181 = y'.aux_sym_181) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.aux_lem_2253 c c').dist_eq_lem_39 hy hz hy' hz' hm h0
end aux_sym_3844.Indep

theorem AuxNs2568.aux_lem_150 {N : Type} [AuxClass N] [DecidableEq N] {K : Type} [Field K] {M : aux_sym_3844.{u} K}
    {Q : aux_sym_1917 N → Prop} {F : aux_sym_1917 N → M.F} (h : AuxNs2568 Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | AuxStruct26.AuxNs457 (finsetDef_67 Q F I) ι S}) fun ι _ => {S | AuxStruct26.AuxNs457 (finsetDef_67 Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end aux_sym_4249
