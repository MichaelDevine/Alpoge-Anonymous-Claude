module

public import Proofs.Measure.MeasurePolyMatrix8
public import Proofs.Measure.MeasureMatrixSubmoduleLe
public import Proofs.Matrix.MatrixSubmoduleFinsetEq2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {I : Type} [Fintype I]

def aux_sym_241 (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem aux_iff_lem_2040 {S : M.Sub Unit} {w : M.W} : w ∈ aux_sym_241 S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem aux_le_lem_9455 {S T : M.Sub Unit} (h : ∀ w ∈ aux_sym_241 S, w ∈ aux_sym_241 T) : S ≤ T := fun x hx => h (x ()) hx
theorem aux_lem_11169 {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ aux_sym_241 S) : w ∈ aux_sym_241 T := h hw
theorem aux_mem_lem_1218 (w : M.W) : w ∈ aux_sym_241 (⊤ : M.Sub Unit) := trivial
theorem aux_sym_7702 {w : M.W} : w ∈ aux_sym_241 (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (AuxStruct26.Sub.aux_sym_334.1 h) (), fun h => AuxStruct26.Sub.aux_sym_334.2 (funext fun _ => h)⟩
theorem aux_iff_lem_830 {S T : M.Sub Unit} {w : M.W} : w ∈ aux_sym_241 (S ⊓ T) ↔ w ∈ aux_sym_241 S ∧ w ∈ aux_sym_241 T := Iff.rfl
theorem aux_iff_lem_143 {S T : M.Sub Unit} {w : M.W} : w ∈ aux_sym_241 (S ⊔ T) ↔ ∃ u ∈ aux_sym_241 S, ∃ v ∈ aux_sym_241 T, u + v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, aux_sym_6589, e⟩ => AuxStruct26.Sub.aux_iff_lem_4.2 ⟨_, hu, _, aux_sym_6589, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, aux_sym_6589, e⟩ := AuxStruct26.Sub.aux_iff_lem_4.1 h
  exact ⟨u (), hu, v (), aux_sym_6589, congrFun e ()⟩
theorem le_of_submodule_finset_lem_2 {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, aux_sym_241 (A j) ≤ T) : aux_sym_241 (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => aux_sym_241 S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [aux_sym_7702.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := aux_iff_lem_143.1 hw
    exact T.add_mem (hS hu) (hS' aux_sym_6589)
theorem aux_eq_lem_13057 (S : M.Sub Unit) : aux_sym_3244 (fun _ : Unit => S) = S :=
  AuxStruct26.Sub.ext fun x => (aux_iff_lem_857 _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem aux_iff_lem_1696 {u : M.toAuxStruct26.subalgebraDef_25} (hu : u * u = u) {w : M.W} :
    w ∈ aux_sym_241 (AuxStruct26.Sub.linearMapDef_4 u ⊤) ↔ u.1 w = w := by
  have idem : ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]

macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
  Set.mem_univ, Pi.neg_apply, true_and] at *; omega))

structure AuxStruct177 (M : aux_sym_3844.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toAuxStruct26.subalgebraDef_25
  idem : ∀ k, pr k * pr k = pr k
  aux_sym_8686 : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace AuxStruct177
variable (F : AuxStruct177 M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.toAuxStruct26.subalgebraDef_25 := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := AuxStruct26.Sub.linearMapDef_4 (F.P A) ⊤

theorem aux_lem_17651 (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.aux_sym_8686 k l hl.symm]) (by simp)]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, F.idem]
theorem aux_eq_lem_5567 : F.P Set.univ = 1 := by simp [P, F.sum]
theorem aux_eq_zero_lem_531 : F.P ∅ = 0 := by simp [P]
theorem aux_eq_lem_7733 (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]
theorem sum_eq_of_finset_lem_42 {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> simp [hA]

theorem aux_eq_lem_9013 (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.aux_lem_17651 A B)) w
theorem aux_eq_lem_8544 (w : M.W) : F.p Set.univ w = w := by rw [p, aux_eq_lem_5567]; rfl
theorem aux_eq_zero_lem_1987 (w : M.W) : F.p ∅ w = 0 := by rw [p, aux_eq_zero_lem_531]; rfl
theorem aux_eq_lem_7469 (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.aux_eq_lem_7733 A B)) w
theorem finset_sum_eq_lem_147 {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.sum_eq_of_finset_lem_42 h (Finset.univ.image h) A)) w
  simpa [p] using this
theorem aux_iff_lem_468 : w ∈ aux_sym_241 (F.E A) ↔ F.p A w = w := aux_iff_lem_1696 (by rw [aux_lem_17651, Set.inter_self])
theorem aux_sym_8811 (A : Set I) (w : M.W) : F.p A w ∈ aux_sym_241 (F.E A) := by rw [aux_iff_lem_468, aux_eq_lem_9013, Set.inter_self]
variable {F}
theorem aux_eq_lem_11623 (hw : w ∈ aux_sym_241 (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') : F.p B w = F.p B' w := by
  rw [← F.aux_iff_lem_468.1 hw, aux_eq_lem_9013, aux_eq_lem_9013]
  congr 2
  ext k
  exact and_congr_left (h k)
theorem aux_eq_zero_lem_915 (hw : w ∈ aux_sym_241 (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 :=
  (aux_eq_lem_11623 hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.aux_eq_zero_lem_1987 w)
theorem aux_eq_lem_16113 (hw : w ∈ aux_sym_241 (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w :=
  (aux_eq_lem_11623 hw fun k hk => iff_of_true (h k hk) hk).trans (F.aux_iff_lem_468.1 hw)
theorem aux_le_lem_7464 (h : A ⊆ B) : F.E A ≤ F.E B := aux_le_lem_9455 fun _ hw => F.aux_iff_lem_468.2 (aux_eq_lem_16113 hw h)
theorem aux_mem_lem_596 (hw : w ∈ aux_sym_241 (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) : F.p B w ∈ aux_sym_241 (F.E C) := by
  rw [← F.aux_iff_lem_468.1 hw, aux_eq_lem_9013]
  exact aux_lem_11169 (aux_le_lem_7464 fun _ hl => h _ hl.2 hl.1) (F.aux_sym_8811 _ w)
theorem aux_mem_lem_480 (hw : w ∈ aux_sym_241 (F.E A)) (h0 : F.p B w = 0) {C : Set I} (h : ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ aux_sym_241 (F.E C) := by
  have e := F.aux_eq_lem_7469 Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, aux_eq_lem_8544] at e
  exact e ▸ aux_mem_lem_596 hw h
variable (F)
theorem aux_eq_lem_6793 : F.E Set.univ = ⊤ := top_unique (aux_le_lem_9455 fun w _ => F.aux_iff_lem_468.2 (F.aux_eq_lem_8544 w))
theorem aux_eq_lem_7019 : F.E ∅ = ⊥ := bot_unique (aux_le_lem_9455 fun w hw => aux_sym_7702.2 ((F.aux_iff_lem_468.1 hw).symm.trans (F.aux_eq_zero_lem_1987 w)))
theorem aux_eq_lem_12482 (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (aux_le_lem_7464 Set.inter_subset_left) (aux_le_lem_7464 Set.inter_subset_right))
    (aux_le_lem_9455 fun w hw => by rw [aux_iff_lem_468, ← aux_eq_lem_9013, F.aux_iff_lem_468.1 hw.2, F.aux_iff_lem_468.1 hw.1])
theorem aux_eq_lem_4833 (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (aux_le_lem_9455 fun w hw => ?_)
    (sup_le (aux_le_lem_7464 Set.subset_union_left) (aux_le_lem_7464 Set.subset_union_right))
  refine aux_iff_lem_143.2 ⟨_, aux_mem_lem_596 hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, aux_mem_lem_596 hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [aux_eq_lem_7469, aux_eq_lem_8544]
theorem aux_eq_lem_3206 (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, aux_eq_lem_6793]
theorem aux_eq_lem_15353 (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, aux_eq_lem_7019]
theorem aux_lem_16586 (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← aux_eq_lem_12482, Set.inter_compl_self, aux_eq_lem_7019]),
    codisjoint_iff.2 (by rw [← aux_eq_lem_4833, Set.union_compl_self, aux_eq_lem_6793])⟩
theorem aux_lem_12286 (A B : Set I) : AuxNs55 (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [AuxNs55, ← aux_eq_lem_12482, ← aux_eq_lem_12482, ← aux_eq_lem_4833, Set.inter_union_compl]
theorem aux_le_lem_7577 (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [aux_eq_lem_4833]
  linarith [AuxStruct315.aux_sym_4634 (F.E A) (F.E B), aux_sym_7861.aux_sym_10201 (F.E A ⊓ F.E B)]
theorem aux_eq_lem_4862 (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have := AuxStruct315.aux_sym_4634 (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← aux_eq_lem_4833, ← aux_eq_lem_12482, F.aux_eq_lem_15353 (A := _ ∩ B) (fun k hk => hk.1.2 hk.2), aux_sym_7861.val_bot,
    show A ∩ Bᶜ ∪ B = A by ext k; have := @h k; simp; tauto] at this
  linarith
theorem aux_sym_5133 {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine aux_le_lem_9455 fun w hw => ?_
  rw [← F.aux_iff_lem_468.1 hw, ← F.finset_sum_eq_lem_147 id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k ∈ A
  · exact aux_lem_11169 ((aux_le_lem_7464 fun l hl => hl.2).trans (h k hk)) (F.aux_sym_8811 _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), aux_eq_zero_lem_1987]
    exact Submodule.zero_mem _

def aux_sym_96 (c : aux_sym_10033.AuxNs66 M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}

theorem aux_lem_26945 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : AuxNs639 fun a : ℝ => F.E {k | a ≤ f k} := by
  refine AuxNs639.aux_lem_250 (fun a b h => aux_le_lem_7464 fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.aux_eq_lem_3206 fun k => ?_⟩
    ⟨R + 1, F.aux_eq_lem_15353 fun k hk => ?_⟩
  · refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem aux_lem_9386 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : AuxNs2652 (F.aux_lem_26945 hf).aux_sym_4638 R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.aux_eq_lem_3206 fun k => ?_, F.aux_eq_lem_15353 fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem aux_lem_93 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ∃ c : aux_sym_10033.AuxNs66 M, c.R = R ∧ F.aux_sym_96 c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.aux_lem_26945 hf').aux_sym_4638, R, ?_, F.aux_lem_9386 hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [((F.aux_lem_9386 hf).box (F.aux_lem_9386 hf')).1, (F.aux_lem_9386 hf).aux_lem_27740 (F.aux_lem_9386 hf'),
    aux_sym_6440.aux_sym_8603]
  simp only [AuxNs639.aux_sym_1662, ← aux_eq_lem_12482]
  split_ifs with ha
  · refine top_unique (F.aux_eq_lem_6793 ▸ F.aux_sym_5133 fun k _ => le_iSup_of_le (f k) (aux_le_lem_7464 ?_))
    rintro l rfl
    have : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.aux_eq_lem_15353 fun k hk => ?_).le)
    have : 0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
theorem aux_sym_385 (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
theorem aux_exists_lem_489 (f : I → ℤ) : ∃ c : aux_sym_10033.AuxNs66 M, F.aux_sym_96 c f :=
  (aux_sym_385 f).elim fun _ h => (F.aux_lem_93 h).imp fun _ => And.right
end AuxStruct177
end aux_sym_4249.aux_sym_1256.AuxNs304
