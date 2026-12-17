module

public import Proofs.Measure.MeasurePrimeFilterNeZero2
public import Proofs.Measure.MeasureIntegrableIntegral28
public import Proofs.Measure.MeasureMatrixSubmoduleLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (e : aux_sym_10033.AuxNs66 M) {S T : M.Sub Unit}

def aux_sym_4391 (e : aux_sym_10033.AuxNs66 M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem le_of_finset_lem_66 (u : M.toAuxStruct26.subalgebraDef_25) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).linearMapDef_4 u ≤ T) : AuxStruct26.Sub.linearMapDef_4 u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => S.linearMapDef_4 u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)

private theorem aux_lem_20990 : ∃ π : ℤ → M.toAuxStruct26.subalgebraDef_25,
    (∀ m (S : M.Sub Unit), S ⊓ aux_sym_2433 e m ≤ S.linearMapDef_4 (π m)) ∧
    (∀ m (S : M.Sub Unit), S.linearMapDef_4 (π m) ≤ aux_sym_2433 e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ aux_sym_2433 e m → S.linearMapDef_4 (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ aux_sym_2433 e m' → S.linearMapDef_4 (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (aux_sym_4391 e).sup fun m => S.linearMapDef_4 (π m)) ∧
    ∀ S : M.Sub Unit, aux_sym_6440.AuxNs6352 e.z e.z' S ↔ ∀ m, S.linearMapDef_4 (π m) ≤ S := by
  obtain ⟨π, idem, aux_sym_8686, sum, im, -, -, aux_sym_10934⟩ := e.aux_lem_251
  have fix : ∀ m, ∀ x ∈ (aux_sym_2433 e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [aux_sym_2433, ← im] at hx
    obtain ⟨y, -, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, aux_sym_10934⟩
  · rw [aux_sym_2433, ← im]
    exact AuxStruct26.Sub.aux_le_lem_3456 _ le_top
  · obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (aux_sym_8686 m m' ne)) (x i)
  · have : x = ∑ m ∈ aux_sym_4391 e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [aux_sym_4391] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.linearMapDef_4 (π m)) hm :) ⟨x, hx, rfl⟩

variable {e}
theorem aux_eq_lem_902 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) : S = (aux_sym_4391 e).sup fun m => S ⊓ aux_sym_2433 e m := by
  obtain ⟨π, -, im, -, -, sum, aux_sym_10934⟩ := aux_lem_20990 e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((aux_sym_10934 S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left

section AuxNs5072
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ aux_sym_2433 e m)
include hA
theorem aux_eq_lem_2310 (m : ℤ) : s.sup A ⊓ aux_sym_2433 e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, aux_sym_8686, -, -⟩ := aux_lem_20990 e
  refine le_antisymm ((le m _).trans (le_of_finset_lem_66 _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (aux_sym_8686 m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem aux_lem_18915 (m : ℤ) : aux_sym_6440.AuxNs6352 e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, aux_sym_8686, -, aux_sym_10934⟩ := aux_lem_20990 e
  refine (aux_sym_10934 _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (aux_sym_8686 m' m _ ne (hA m)).trans bot_le]

theorem aux_lem_22162 : aux_sym_6440.AuxNs6352 e.z e.z' (s.sup A) :=
  e.aux_sym_2786.of_finset_lem_170 s fun m _ => aux_lem_18915 hA m

theorem sum_eq_lem_848 : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact aux_sym_7861.val_bot
  | insert m s hm ih =>
    have h := AuxStruct315.aux_sym_4634 (A m) (s.sup A)
    have aux_sym_2866 : A m ⊓ s.sup A = ⊥ := by
      have := aux_eq_lem_2310 s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [aux_sym_2866, aux_sym_7861.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end AuxNs5072

theorem aux_eq_lem_3066 (e : aux_sym_10033.AuxNs66 M) : (aux_sym_4391 e).sup (aux_sym_2433 e) = ⊤ := by
  simpa using (aux_eq_lem_902 e.aux_sym_2786.aux_lem_32204).symm

theorem aux_eq_lem_10744 {m : ℤ} (hm : m ∉ aux_sym_4391 e) : aux_sym_2433 e m = ⊥ := by
  have := aux_eq_lem_2310 (aux_sym_4391 e) (fun _ => le_rfl : ∀ m, aux_sym_2433 e m ≤ aux_sym_2433 e m) m
  rwa [aux_eq_lem_3066, top_inf_eq, ite_eq_right hm] at this

theorem sum_eq_lem_690 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) : val S = ∑ m ∈ aux_sym_4391 e, val (S ⊓ aux_sym_2433 e m) := by
  rw [← sum_eq_lem_848 _ fun m => inf_le_right, ← aux_eq_lem_902 hS]

theorem aux_eq_lem_5934 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) (hT : aux_sym_6440.AuxNs6352 e.z e.z' T)
    (h : ∀ m ∈ aux_sym_4391 e, S ⊓ aux_sym_2433 e m = T ⊓ aux_sym_2433 e m) : S = T := by
  rw [aux_eq_lem_902 hS, aux_eq_lem_902 hT]
  exact Finset.sup_congr rfl h

def aux_sym_5108 (e : aux_sym_10033.AuxNs66 M) (m : ℤ) : M.Sub Unit := ((aux_sym_4391 e).erase m).sup (aux_sym_2433 e)

theorem aux_eq_lem_12229 (e : aux_sym_10033.AuxNs66 M) (m : ℤ) : aux_sym_2433 e m ⊓ aux_sym_5108 e m = ⊥ := by
  rw [inf_comm, aux_sym_5108, aux_eq_lem_2310 _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]

theorem aux_eq_lem_9082 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) (m : ℤ) : S = (S ⊓ aux_sym_2433 e m) ⊔ (S ⊓ aux_sym_5108 e m) := by
  refine le_antisymm ((aux_eq_lem_902 hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))

theorem aux_lem_18733 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_6440.AuxNs5301 n n' e.z) (hz' : aux_sym_6440.AuxNs5301 n n' e.z') (m : ℤ) :
    aux_sym_6440.AuxNs6352 n n' (aux_sym_2433 e m) := (h.aux_lem_31950 (hz _) (hz' _)).2

theorem aux_lem_5769 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_6440.AuxNs5301 n n' e.z) (hz' : aux_sym_6440.AuxNs5301 n n' e.z') (m : ℤ) :
    aux_sym_6440.AuxNs6352 n n' (aux_sym_5108 e m) := h.of_finset_lem_170 _ fun m' _ => aux_lem_18733 h hz hz' m'

theorem sum_eq_lem_112 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) {x : M.F} (hx : aux_sym_6440.AuxNs5301 e.z e.z' x) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) x = ∑ m ∈ aux_sym_4391 e, aux_sym_6129 (aux_sym_6440.aux_sym_294 (S ⊓ aux_sym_2433 e m)) x := by
  simp only [aux_sym_6440.integral_le_lem_47]
  rw [← integral_finsetSum _ fun m _ => aux_sym_6440.integrable_le_lem_2 _ x]
  congr 1
  ext a
  rw [sum_eq_lem_690 (e.aux_sym_2786.aux_lem_31950 hS (hx a)).2, sum_eq_lem_690 hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp

theorem aux_eq_lem_15523 {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) : aux_sym_6129 (aux_sym_6440.aux_sym_294 S) x = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) y := by
  simp only [aux_sym_6440.integral_le_lem_47, inf_comm S, h]

end aux_sym_4249.aux_sym_1256
