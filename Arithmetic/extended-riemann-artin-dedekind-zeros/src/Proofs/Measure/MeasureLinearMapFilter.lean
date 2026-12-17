module

public import Proofs.Measure.MeasurePrimeFilterNeZero4
public import Proofs.Measure.MeasureIntegrableIntegralEq60
public import Proofs.Measure.MeasureMatrixSubmoduleLe3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (e : aux_sym_10033.AuxNs66 M) {S T : M.Sub Unit}

def aux_sym_4391 (e : aux_sym_10033.AuxNs66 M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem le_of_finset_lem_66 (u : M.toAuxStruct26.subalgebraDef_25) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).linearMapDef_4 u ≤ T) : AuxStruct26.Sub.linearMapDef_4 u (s.sup A) ≤ T :=
  (AuxStruct26.Sub.aux_lem_23800 u).l_le (Finset.sup_le fun m hm => (AuxStruct26.Sub.aux_lem_23800 u).le_u (h m hm))

private theorem aux_sym_35 {f : M.toAuxStruct26.subalgebraDef_25} (hf : f * f = f) {x : Unit → M.W}
    (hx : x ∈ (AuxStruct26.Sub.linearMapDef_4 f (⊤ : M.Sub Unit)).1) : (fun i => f.1 (x i)) = x := by
  obtain ⟨y, -, rfl⟩ := hx
  exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val hf) (y i)

private theorem aux_lem_20990 : ∃ π : ℤ → M.toAuxStruct26.subalgebraDef_25,
    (∀ m (S : M.Sub Unit), S ⊓ aux_sym_2433 e m ≤ S.linearMapDef_4 (π m)) ∧
    (∀ m (S : M.Sub Unit), S.linearMapDef_4 (π m) ≤ aux_sym_2433 e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ aux_sym_2433 e m → S.linearMapDef_4 (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ aux_sym_2433 e m' → S.linearMapDef_4 (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (aux_sym_4391 e).sup fun m => S.linearMapDef_4 (π m)) ∧
    ∀ S : M.Sub Unit, aux_sym_6440.AuxNs6352 e.z e.z' S ↔ ∀ m, S.linearMapDef_4 (π m) ≤ S := by
  obtain ⟨π, idem, aux_sym_8686, sum, aux_sym_4418, -, -, aux_sym_10934⟩ := e.aux_lem_251
  have h_step_28768 : ∀ m, AuxStruct26.Sub.linearMapDef_4 (π m) ⊤ = aux_sym_2433 e m := aux_sym_4418
  have mem : ∀ m x, x ∈ (aux_sym_2433 e m).1 → x ∈ (AuxStruct26.Sub.linearMapDef_4 (π m) (⊤ : M.Sub Unit)).1 :=
    fun m x hx => by rwa [h_step_28768]
  refine ⟨π, fun m S x hx => ⟨x, hx.1, aux_sym_35 (idem m) (mem m x hx.2)⟩,
    fun m S => (AuxStruct26.Sub.aux_le_lem_3456 _ le_top).trans (h_step_28768 m).le, fun m S hS => ?_,
    fun m m' S hmm hS => ?_, fun S => ?_, aux_sym_10934⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (fun i => (π m).1 (x i)) ∈ S.1
    rwa [aux_sym_35 (idem m) (mem m x (hS hx))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := mem m' x (hS hx)
    refine AuxStruct26.Sub.aux_sym_334.2 (funext fun i => ?_)
    exact LinearMap.congr_fun (congrArg Subtype.val (aux_sym_8686 m m' hmm)) (y i)
  · have key (s : Finset ℤ) : S.linearMapDef_4 (∑ m ∈ s, π m) ≤ s.sup fun m => S.linearMapDef_4 (π m) := by
      induction s using Finset.induction_on with
      | empty => simp [AuxStruct26.Sub.aux_sym_7480]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (AuxStruct26.Sub.aux_le_lem_6401 _ _ S).trans (sup_le_sup_left ih _)
    simpa only [show ∑ m ∈ aux_sym_4391 e, π m = 1 from sum, AuxStruct26.Sub.aux_eq_lem_13938] using key (aux_sym_4391 e)

variable {e}
theorem aux_eq_lem_902 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) :
    S = (aux_sym_4391 e).sup fun m => S ⊓ aux_sym_2433 e m := by
  obtain ⟨π, -, aux_sym_4418, -, -, cover, aux_sym_10934⟩ := aux_lem_20990 e
  exact le_antisymm ((cover S).trans (Finset.sup_mono_fun fun m _ => le_inf ((aux_sym_10934 S).1 hS m)
    (aux_sym_4418 m S))) (Finset.sup_le fun m _ => inf_le_left)

section AuxNs5072
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ aux_sym_2433 e m)
include hA
theorem aux_eq_lem_2310 (m : ℤ) : s.sup A ⊓ aux_sym_2433 e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, sub, -, self, aux_sym_8686, -, -⟩ := aux_lem_20990 e
  refine le_antisymm ((sub m _).trans (le_of_finset_lem_66 _ s fun k hk => ?_)) ?_
  · by_cases aux_sym_9143 : k = m
    · subst aux_sym_9143; simpa only [hk, ↓reduceIte] using self k _ (hA k)
    · exact (aux_sym_8686 m k _ (Ne.symm aux_sym_9143) (hA k)).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem aux_lem_18915 (m : ℤ) : aux_sym_6440.AuxNs6352 e.z e.z' (A m) := by
  obtain ⟨π, -, -, self, aux_sym_8686, -, aux_sym_10934⟩ := aux_lem_20990 e
  refine (aux_sym_10934 _).2 fun k => ?_
  by_cases aux_sym_9143 : k = m
  · exact aux_sym_9143 ▸ self k _ (hA k)
  · exact (aux_sym_8686 k m _ aux_sym_9143 (hA m)).trans bot_le

theorem aux_lem_22162 : aux_sym_6440.AuxNs6352 e.z e.z' (s.sup A) :=
  e.aux_sym_2786.of_finset_lem_170 s fun m _ => aux_lem_18915 hA m

theorem sum_eq_lem_848 : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_7861.val_bot]
  | insert a s ha ih =>
    have meet : A a ⊓ s.sup A = ⊥ := le_bot_iff.1 <| (le_inf inf_le_right
      (inf_le_left.trans (hA a))).trans_eq (by simpa [ha] using aux_eq_lem_2310 s hA a)
    have := AuxStruct315.aux_sym_4634 (A a) (s.sup A)
    rw [meet, aux_sym_7861.val_bot] at this
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    linarith

end AuxNs5072

theorem aux_eq_lem_3066 (e : aux_sym_10033.AuxNs66 M) : (aux_sym_4391 e).sup (aux_sym_2433 e) = ⊤ := by
  simpa using (aux_eq_lem_902 e.aux_sym_2786.aux_lem_32204).symm

theorem aux_eq_lem_10744 {m : ℤ} (hm : m ∉ aux_sym_4391 e) : aux_sym_2433 e m = ⊥ := by
  simpa [aux_eq_lem_3066, hm] using aux_eq_lem_2310 (aux_sym_4391 e) (fun k => le_refl (aux_sym_2433 e k)) m

theorem sum_eq_lem_690 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) :
    val S = ∑ m ∈ aux_sym_4391 e, val (S ⊓ aux_sym_2433 e m) :=
  (congrArg val (aux_eq_lem_902 hS)).trans (sum_eq_lem_848 _ fun m => inf_le_right)

theorem aux_eq_lem_5934 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) (hT : aux_sym_6440.AuxNs6352 e.z e.z' T)
    (h : ∀ m ∈ aux_sym_4391 e, S ⊓ aux_sym_2433 e m = T ⊓ aux_sym_2433 e m) : S = T :=
  (aux_eq_lem_902 hS).trans ((Finset.sup_congr rfl h).trans (aux_eq_lem_902 hT).symm)

def aux_sym_5108 (e : aux_sym_10033.AuxNs66 M) (m : ℤ) : M.Sub Unit := ((aux_sym_4391 e).erase m).sup (aux_sym_2433 e)

theorem aux_eq_lem_12229 (e : aux_sym_10033.AuxNs66 M) (m : ℤ) : aux_sym_2433 e m ⊓ aux_sym_5108 e m = ⊥ := by
  simpa [aux_sym_5108, inf_comm] using aux_eq_lem_2310 ((aux_sym_4391 e).erase m) (fun k => le_refl (aux_sym_2433 e k)) m

theorem aux_eq_lem_9082 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) (m : ℤ) :
    S = (S ⊓ aux_sym_2433 e m) ⊔ (S ⊓ aux_sym_5108 e m) := by
  refine le_antisymm ((aux_eq_lem_902 hS).le.trans (Finset.sup_le fun k hk => ?_))
    (sup_le inf_le_left inf_le_left)
  by_cases aux_sym_9143 : k = m
  · exact aux_sym_9143 ▸ le_sup_left
  · exact (inf_le_inf_left S (Finset.le_sup (f := aux_sym_2433 e) (Finset.mem_erase.2 ⟨aux_sym_9143, hk⟩))).trans
      le_sup_right

theorem aux_lem_18733 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_6440.AuxNs5301 n n' e.z)
    (hz' : aux_sym_6440.AuxNs5301 n n' e.z') (m : ℤ) : aux_sym_6440.AuxNs6352 n n' (aux_sym_2433 e m) :=
  (h.aux_lem_31950 (hz _) (hz' _)).2

theorem aux_lem_5769 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hz : aux_sym_6440.AuxNs5301 n n' e.z)
    (hz' : aux_sym_6440.AuxNs5301 n n' e.z') (m : ℤ) : aux_sym_6440.AuxNs6352 n n' (aux_sym_5108 e m) :=
  h.of_finset_lem_170 _ fun k _ => aux_lem_18733 h hz hz' k

theorem sum_eq_lem_112 (hS : aux_sym_6440.AuxNs6352 e.z e.z' S) {x : M.F} (hx : aux_sym_6440.AuxNs5301 e.z e.z' x) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) x = ∑ m ∈ aux_sym_4391 e, aux_sym_6129 (aux_sym_6440.aux_sym_294 (S ⊓ aux_sym_2433 e m)) x := by
  simp only [aux_sym_6440.integral_le_lem_47]
  rw [← integral_finsetSum _ fun m _ => aux_sym_6440.integrable_le_lem_2 _ _]
  congr 1 with a
  rw [Finset.sum_sub_distrib, sum_eq_lem_690 (e.aux_sym_2786.aux_lem_31950 hS (hx a)).2]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by rw [inf_right_comm]
  · split_ifs
    exacts [sum_eq_lem_690 hS, Finset.sum_const_zero.symm]

theorem aux_eq_lem_15523 {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) x = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) y := by
  simp only [aux_sym_6440.integral_le_lem_47, inf_comm S, h]

end aux_sym_4249.aux_sym_1256
