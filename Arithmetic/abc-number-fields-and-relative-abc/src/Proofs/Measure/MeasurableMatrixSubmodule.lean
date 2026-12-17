module

public import Proofs.Measure.MeasureEventuallyFilterLe18
public import Proofs.Measure.MeasurableMeasureLinearMapEq
import Proofs.Measure.MeasureFilterEnnrealLe2
import Proofs.LinearMap.LinearMapTendstoEventuallyIff
import Proofs.Matrix.MatrixEnnrealNnrealEq2
import Proofs.General.NnrealEq2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5888
open aux_sym_10020 aux_sym_3844 AuxStruct26 AuxStruct26.Sub
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def auxDef_8186 (a b : M.F) (e : M.toAuxStruct26.subalgebraDef_25) : Prop := e * e = e ∧ ∀ U, aux_sym_6440.AuxNs6352 a b U → U.linearMapDef_4 e ≤ U

def AuxNs435 (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, auxDef_8186 a b e → S.linearMapDef_4 e ≤ S

theorem aux_lem_9494 : AuxNs435 a b (⊥ : M.Sub ι) := fun e _ => (aux_eq_lem_4588 e).le

theorem AuxNs435.aux_decl_213 {S T : M.Sub ι} (hS : AuxNs435 a b S) (hT : AuxNs435 a b T) : AuxNs435 a b (S ⊔ T) := fun e he =>
  (aux_eq_lem_12968 e S T).trans_le (sup_le_sup (hS e he) (hT e he))

theorem aux_lem_30057 (v : ι → K) {U : M.Sub Unit} (hU : aux_sym_6440.AuxNs6352 a b U) : AuxNs435 a b (U.aux_sym_139 v) := fun e he =>
  (eq_of_matrix_lem_313 e _ U).trans_le (aux_lem_91 _ (he.2 U hU))

theorem aux_eq_lem_10554 (h : aux_sym_6440.aux_sym_9799 a b) (t : ℝ) : ∃ e, auxDef_8186 a b e ∧ linearMapDef_4 e ⊤ = a.step t := by
  have comm : aux_sym_6440.AuxNs3561 (fun _ : Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.aux_sym_5519, h.aux_lem_6816⟩⟩
  obtain ⟨C, cell, aux_sym_10934⟩ := comm.aux_lem_32137
  obtain ⟨e, -, inter, -, image, aux_sym_940⟩ := measurable_iff_lem C
  have aux_sym_8596 : MeasurableSet {p : Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (aux_sym_940 U).1 (aux_sym_10934 U fun _ => hU) _ aux_sym_8596⟩, (image _ aux_sym_8596).trans (cell () t).1⟩
  rw [← inter _ _ aux_sym_8596 aux_sym_8596, Set.inter_self]

theorem aux_eq_lem_14576 {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.toAuxStruct26.subalgebraDef_25} (he : e * e = e)
    (image : linearMapDef_4 e ⊤ = c') {S T : M.Sub ι} (hS : S.linearMapDef_4 e ≤ S) (hT : T.linearMapDef_4 e ≤ T) :
    auxDef_14174 h ι S ⊓ auxDef_14174 h ι T = auxDef_14174 h ι (S ⊓ T) := by
  have mem : ∀ {x : ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [aux_lem_614, ← image, aux_iff_lem_651 he, forall_const]
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have aux_sym_1710 : auxDef_14174 h ι T ≤ auxDef_14174 h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (aux_iff_lem_315 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ aux_sym_1710).trans ?_) ((auxDef_14174 h ι).mono.map_inf_le S T)
  rw [← aux_eq_lem_16121 h le_sup_right, aux_iff_lem_315]
  rintro x ⟨⟨hxS, h_step_14262⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 h_step_14262
  have low : (fun i => e.1 ((t + β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have aux_sym_1626 : (t + β - fun i => e.1 ((t + β) i)) = t - fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (aux_iff_lem_1027.1 hS _ hxS), ?_⟩,
    sub_mem hxc (aux_lem_22845 h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [aux_sym_1626]
  exact sub_mem ht (aux_iff_lem_1027.1 hT _ ht)

theorem aux_lem_26924 (h : aux_sym_6440.aux_sym_9799 a b) (C : M.AuxNs3039) (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : AuxNs435 a b S) (hT : AuxNs435 a b T) : aux_sym_6360 (C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι T) = aux_sym_6360 (S ⊓ T) := by
  have h_step_7285 : ∀ j, ∃ e, auxDef_8186 a b e ∧ linearMapDef_4 e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (aux_eq_lem_13938 U).le⟩, aux_eq_lem_13938 ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (aux_sym_7480 U).trans_le bot_le⟩, aux_sym_7480 ⊤⟩
    · exact aux_eq_lem_10554 h t
  rw [← C.aux_sym_10573.aux_sym_6370 ι (S ⊓ T), ← inf_idem (C.aux_sym_10573.aux_sym_8744 ι (S ⊓ T))]
  refine (C.aux_lem_26924 S T).trans (Eq.trans ?_ (C.aux_lem_26924 _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := h_step_7285 j.succ
  rw [inf_idem, aux_eq_lem_14576 _ he.1 image (hS e he) (hT e he)]

theorem aux_eq_lem_2209 (a : M.F) : ∃ (N : aux_sym_3844.{0} K) (d : AuxStruct334 M N) (a' : N.F), AuxNs2751 d a a' ∧
    ∀ b, aux_sym_6440.aux_sym_9799 a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), AuxNs435 a b S → AuxNs435 a b T →
      d.aux_sym_8744 ι (S ⊔ T) = d.aux_sym_8744 ι S ⊔ d.aux_sym_8744 ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, aux_sym_8744, -⟩ := filter_le_lem_3 M a (AuxStruct247.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', aux_sym_8744, fun b h ι _ S T hS hT => ?_⟩
  set d := U.aux_sym_10573 fun i => (C i).aux_sym_10573
  have meet : aux_sym_6360 (d.aux_sym_8744 ι S ⊓ d.aux_sym_8744 ι T) = aux_sym_6360 (S ⊓ T) := by
    rw [U.aux_eq_lem_4615, U.aux_eq_lem_4615, ← U.aux_sym_4040, U.aux_sym_3656]
    exact (congrArg _ (funext fun i => aux_lem_26924 h (C i) (hC i) hS hT)).trans (aux_eq_lem_10922 _)
  refine (AuxStruct315.aux_eq_lem_1841 ((d.aux_sym_8744 ι).mono.le_map_sup S T) ?_).symm
  have := aux_eq_lem_14465 (d.aux_sym_8744 ι S) (d.aux_sym_8744 ι T)
  rw [aux_eq_lem_4150, aux_eq_lem_4150, d.aux_sym_6370]
  rw [meet, d.aux_sym_6370, d.aux_sym_6370] at this
  linarith [aux_eq_lem_14465 S T]

theorem aux_eq_lem_12498 {v : ι → K} (aux_sym_6589 : v ≠ 0) (U : M.Sub Unit) : aux_sym_6360 (M := M) (U.aux_sym_139 v) = aux_sym_6360 U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 aux_sym_6589
  refine eq_of_matrix_lem_640 (eq_of_matrix_lem_11 (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]

theorem aux_lem_23537 (d : AuxStruct334 M N) (v : ι → K) (U : M.Sub Unit) : d.aux_sym_8744 ι (U.aux_sym_139 v) = (d.aux_sym_8744 Unit U).aux_sym_139 v := by
  refine (AuxStruct315.aux_eq_lem_1841 (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | aux_sym_6589
  · rw [show (Matrix.of fun i (_ : Unit) => (0 : ι → K) i) = 0 from rfl, matrix_eq_lem_244, matrix_eq_lem_244, d.aux_eq_lem_2362]
  · exact ((d.aux_sym_6370 ι _).trans ((aux_eq_lem_12498 aux_sym_6589 U).trans ((d.aux_sym_6370 Unit U).symm.trans (aux_eq_lem_12498 aux_sym_6589 _).symm))).le

section Sum
variable {d : AuxStruct334 M N} (sup : ∀ S T : M.Sub ι, AuxNs435 a b S → AuxNs435 a b T → d.aux_sym_8744 ι (S ⊔ T) = d.aux_sym_8744 ι S ⊔ d.aux_sym_8744 ι T)
include sup

theorem i_sup_eq_lem_66 {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit} (hU : ∀ i, aux_sym_6440.AuxNs6352 a b (U i)) :
    AuxNs435 a b (⨆ i, (U i).aux_sym_139 (v i) : M.Sub ι) ∧
      d.aux_sym_8744 ι (⨆ i, (U i).aux_sym_139 (v i)) = ⨆ i, ((d.aux_sym_8744 Unit (U i)).aux_sym_139 (v i) : N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨aux_lem_9494, d.aux_eq_lem_2362⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(aux_lem_30057 _ (hU i)).aux_decl_213 ih.1, by rw [sup _ _ (aux_lem_30057 _ (hU i)) ih.1, ih.2, aux_lem_23537]⟩
end Sum

section AuxStruct114
variable {d : AuxStruct334 M N} {a' : N.F} (aux_sym_8744 : AuxNs2751 d a a') (h : aux_sym_6440.aux_sym_9799 a b)
include aux_sym_8744 h

theorem aux_eq_lem_16230 : d.aux_sym_4638 b = a' := by
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 a) (d.aux_sym_4638 b) :=
    d.of_dist_lem_17 h (aux_sym_6440.dist_eq_lem_48 _ _ _ ((aux_sym_876 _ _).trans ((aux_sym_8744.aux_sym_4277 b).trans (aux_sym_876 _ _))))
  exact aux_sym_8744.aux_sym_2786.aux_lem_114 (aux_sym_8744.aux_sym_10934 b) aux_sym_8744.aux_sym_2786.aux_lem_6816 (Eq.trans aux_sym_2786.symm (Eq.symm aux_sym_8744.aux_sym_2786.symm))

theorem aux_eq_lem_12862 {y : M.F} (hy : aux_sym_6440.AuxNs5301 a b y) : d.aux_sym_4638 (y ⊞₂ b) = d.aux_sym_4638 y ⊞₂ a' := by
  rw [d.aux_eq_lem_15705, aux_eq_lem_16230 aux_sym_8744 h]
  rw [aux_eq_lem_16230 aux_sym_8744 h, aux_sym_8744.aux_sym_2786.aux_eq_lem_14407 (aux_sym_8744.aux_sym_10934 y), aux_sym_8744.aux_sym_4277, h.aux_eq_lem_14407 hy]
end AuxStruct114

theorem i_sup_lem_12 {a b b' : M.F} (h : aux_sym_6440.aux_sym_9799 a b) (h' : aux_sym_6440.aux_sym_9799 a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, aux_sym_6440.AuxNs5301 a b (x i) ∧ aux_sym_6440.AuxNs5301 a b' (x i))
    (hy : ∀ k, aux_sym_6440.AuxNs5301 a b (y k) ∧ aux_sym_6440.AuxNs5301 a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    aux_sym_6360 (M := M) ((⨆ i, aux_sym_139 (v i) ((x i).step (α i))) ⊔ (⨆ k, aux_sym_139 (v' k) ((y k ⊞₂ b).step (β k)))) =
    aux_sym_6360 (M := M) ((⨆ i, aux_sym_139 (v i) ((x i).step (α i))) ⊔ (⨆ k, aux_sym_139 (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', aux_sym_8744, sup⟩ := aux_eq_lem_2209 a
  have read : ∀ c, aux_sym_6440.aux_sym_9799 a c → (∀ i, aux_sym_6440.AuxNs5301 a c (x i)) → (∀ k, aux_sym_6440.AuxNs5301 a c (y k)) →
      aux_sym_6360 (M := M) ((⨆ i, aux_sym_139 (v i) ((x i).step (α i))) ⊔ (⨆ k, aux_sym_139 (v' k) ((y k ⊞₂ c).step (β k)))) =
      aux_sym_6360 (M := N) ((⨆ i, aux_sym_139 (v i) ((d.aux_sym_4638 (x i)).step (α i))) ⊔
        (⨆ k, aux_sym_139 (v' k) ((d.aux_sym_4638 (y k) ⊞₂ a').step (β k)))) := fun c hc aux_sym_4128 aux_sym_10871 => by
    obtain ⟨h_step_39785, e₁⟩ := i_sup_eq_lem_66 (sup c hc ρ) v fun i => aux_sym_4128 i (α i)
    obtain ⟨h_step_29345, e₂⟩ := i_sup_eq_lem_66 (sup c hc ρ) v' fun k => hc.aux_lem_29127 (aux_sym_10871 k) hc.aux_lem_6816 (β k)
    rw [← d.aux_sym_6370, sup c hc ρ _ _ h_step_39785 h_step_29345, e₁, e₂]
    simp only [← d.aux_sym_1662, aux_eq_lem_12862 aux_sym_8744 hc (aux_sym_10871 _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]

end aux_sym_4249.aux_sym_1256.AuxNs5888
