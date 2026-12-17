module

public import Proofs.Measure.MeasurePolyMatrix16
public import Proofs.Measure.MeasureMatrixSubmoduleLe3
public import Proofs.Matrix.MatrixSubmoduleFinsetEq4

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
theorem aux_mem_lem_1218 (w : M.W) : w ∈ aux_sym_241 (⊤ : M.Sub Unit) := Submodule.mem_top
theorem aux_sym_7702 {w : M.W} : w ∈ aux_sym_241 (⊥ : M.Sub Unit) ↔ w = 0 :=
  (Submodule.mem_bot K).trans ⟨fun h => congrFun h (), fun h => h ▸ rfl⟩
theorem aux_iff_lem_830 {S T : M.Sub Unit} {w : M.W} : w ∈ aux_sym_241 (S ⊓ T) ↔ w ∈ aux_sym_241 S ∧ w ∈ aux_sym_241 T := Iff.rfl
theorem aux_iff_lem_143 {S T : M.Sub Unit} {w : M.W} :
    w ∈ aux_sym_241 (S ⊔ T) ↔ ∃ u ∈ aux_sym_241 S, ∃ v ∈ aux_sym_241 T, u + v = w := by
  refine ⟨fun hw => ?_, fun ⟨u, hu, v, aux_sym_6589, e⟩ => Submodule.mem_sup.2 ⟨_, hu, _, aux_sym_6589, e ▸ rfl⟩⟩
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hw
  exact ⟨y (), hy, z (), hz, congrFun e ()⟩
theorem le_of_submodule_finset_lem_2 {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, aux_sym_241 (A j) ≤ T) : aux_sym_241 (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => aux_sym_241 S ≤ T) ?_ ?_ h
  · intro w hw; rw [aux_sym_7702.1 hw]; exact T.zero_mem
  · intro S hS S' hS' w hw
    obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := aux_iff_lem_143.1 hw; exact T.add_mem (hS hu) (hS' aux_sym_6589)
theorem aux_eq_lem_13057 (S : M.Sub Unit) : aux_sym_3244 (fun _ : Unit => S) = S :=
  AuxStruct26.Sub.ext fun x => (aux_iff_lem_857 _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem aux_iff_lem_1696 {u : M.toAuxStruct26.subalgebraDef_25} (hu : u * u = u) {w : M.W} :
    w ∈ aux_sym_241 (AuxStruct26.Sub.linearMapDef_4 u ⊤) ↔ u.1 w = w := by
  refine ⟨fun ⟨x, _, e⟩ => ?_, fun h => ⟨fun _ => w, Submodule.mem_top, funext fun _ => h⟩⟩
  obtain rfl : u.1 (x ()) = w := congrFun e ()
  exact LinearMap.congr_fun (congrArg Subtype.val hu) _
macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
  Set.mem_compl_iff, Set.mem_univ, Pi.neg_apply, true_and] at *; omega))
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
  simp only [P, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.aux_sym_8686, hl]) (by simp)]
  split_ifs <;> simp_all [F.idem]
theorem aux_eq_lem_5567 : F.P Set.univ = 1 := by simp [P, F.sum]
theorem aux_eq_zero_lem_531 : F.P ∅ = 0 := by simp [P]
theorem aux_eq_lem_7733 (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  classical
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp_all
theorem sum_eq_of_finset_lem_42 {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A <;> simp [hk, Finset.sum_ite_eq]
theorem aux_eq_lem_9013 (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w := by
  rw [p, p, p, ← aux_lem_17651]; rfl
theorem aux_eq_lem_8544 (w : M.W) : F.p Set.univ w = w := by rw [p, aux_eq_lem_5567]; rfl
theorem aux_eq_zero_lem_1987 (w : M.W) : F.p ∅ w = 0 := by rw [p, aux_eq_zero_lem_531]; rfl
theorem aux_eq_lem_7469 (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w := by
  rw [p, p, p, ← F.aux_eq_lem_7733 A B]; rfl
theorem finset_sum_eq_lem_147 {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have e := F.sum_eq_of_finset_lem_42 h (Finset.univ.image h) A
  rw [show A ∩ {k | h k ∈ Finset.univ.image h} = A by ext; simp] at e
  simp only [p, ← e, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
theorem aux_iff_lem_468 : w ∈ aux_sym_241 (F.E A) ↔ F.p A w = w :=
  aux_iff_lem_1696 (by rw [aux_lem_17651, Set.inter_self])
theorem aux_sym_8811 (A : Set I) (w : M.W) : F.p A w ∈ aux_sym_241 (F.E A) :=
  F.aux_iff_lem_468.2 (by rw [aux_eq_lem_9013, Set.inter_self])
variable {F}
private theorem aux_eq_lem_10167 (hw : w ∈ aux_sym_241 (F.E A)) : F.p B w = F.p (B ∩ A) w := by
  rw [← F.aux_eq_lem_9013, F.aux_iff_lem_468.1 hw]
theorem aux_eq_lem_11623 (hw : w ∈ aux_sym_241 (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') :
    F.p B w = F.p B' w := by
  rw [aux_eq_lem_10167 hw, aux_eq_lem_10167 (B := B') hw, show B ∩ A = B' ∩ A from Set.ext fun k =>
    ⟨fun ⟨h1, h2⟩ => ⟨(h k h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h k h2).2 h1, h2⟩⟩]
theorem aux_eq_zero_lem_915 (hw : w ∈ aux_sym_241 (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 := by
  rw [aux_eq_lem_11623 hw (B' := ∅) fun k hk => iff_false_intro (h k hk), F.aux_eq_zero_lem_1987]
theorem aux_eq_lem_16113 (hw : w ∈ aux_sym_241 (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w := by
  rw [aux_eq_lem_11623 hw (B' := Set.univ) fun k hk => iff_true_intro (h k hk), F.aux_eq_lem_8544]
theorem aux_le_lem_7464 (h : A ⊆ B) : F.E A ≤ F.E B :=
  aux_le_lem_9455 fun _ hw => F.aux_iff_lem_468.2 (aux_eq_lem_16113 hw fun _ hk => h hk)
theorem aux_mem_lem_596 (hw : w ∈ aux_sym_241 (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) :
    F.p B w ∈ aux_sym_241 (F.E C) := by
  rw [F.aux_iff_lem_468, F.aux_eq_lem_9013, aux_eq_lem_10167 hw, aux_eq_lem_10167 (B := B) hw, show C ∩ B ∩ A = B ∩ A from Set.ext fun k =>
    ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h k h2 h1, h1⟩, h2⟩⟩]
theorem aux_mem_lem_480 (hw : w ∈ aux_sym_241 (F.E A)) (h0 : F.p B w = 0) {C : Set I}
    (h : ∀ k ∈ A, k ∉ B → k ∈ C) : w ∈ aux_sym_241 (F.E C) := by
  have e : F.p Bᶜ w = w := by
    have := F.aux_eq_lem_7469 Set.univ B w
    rwa [Set.univ_inter, Set.univ_inter, h0, zero_add, F.aux_eq_lem_8544] at this
  rw [F.aux_iff_lem_468, ← e, F.aux_eq_lem_9013]
  exact aux_eq_lem_11623 hw fun k hk => ⟨fun h' => h'.2, fun h' => ⟨h k hk h', h'⟩⟩
variable (F)
theorem aux_eq_lem_6793 : F.E Set.univ = ⊤ := by rw [E, aux_eq_lem_5567, AuxStruct26.Sub.aux_eq_lem_13938]
theorem aux_eq_lem_7019 : F.E ∅ = ⊥ := by rw [E, aux_eq_zero_lem_531, AuxStruct26.Sub.aux_sym_7480]
theorem aux_eq_lem_12482 (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B := by
  refine le_antisymm (le_inf (aux_le_lem_7464 Set.inter_subset_left) (aux_le_lem_7464 Set.inter_subset_right)) ?_
  refine aux_le_lem_9455 fun w hw => F.aux_iff_lem_468.2 ?_
  rw [← F.aux_eq_lem_9013, F.aux_iff_lem_468.1 (aux_iff_lem_830.1 hw).2, F.aux_iff_lem_468.1 (aux_iff_lem_830.1 hw).1]
theorem aux_eq_lem_4833 (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (aux_le_lem_9455 fun w hw => aux_iff_lem_143.2 ⟨_, aux_mem_lem_596 hw fun k _ h => h.2, _,
    aux_mem_lem_596 hw fun k hk h => hk.resolve_left h.2, (F.aux_eq_lem_7469 _ A w).trans (F.aux_iff_lem_468.1 hw)⟩)
    (sup_le (aux_le_lem_7464 Set.subset_union_left) (aux_le_lem_7464 Set.subset_union_right))
theorem aux_eq_lem_3206 (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, aux_eq_lem_6793]
theorem aux_eq_lem_15353 (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, aux_eq_lem_7019]
theorem aux_lem_16586 (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← aux_eq_lem_12482, Set.inter_compl_self, aux_eq_lem_7019]),
    codisjoint_iff.2 (by rw [← aux_eq_lem_4833, Set.union_compl_self, aux_eq_lem_6793])⟩
theorem aux_lem_12286 (A B : Set I) : AuxNs55 (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [AuxNs55, ← aux_eq_lem_12482, ← aux_eq_lem_12482, ← aux_eq_lem_4833, Set.inter_union_compl]
theorem aux_le_lem_7577 (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [aux_eq_lem_4833, ← AuxStruct315.aux_sym_4634]; linarith [aux_sym_7861.aux_sym_10201 (F.E A ⊓ F.E B)]
theorem aux_eq_lem_4862 (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have e := AuxStruct315.aux_sym_4634 (F.E B) (F.E (A ∩ Bᶜ))
  have u : B ∪ A ∩ Bᶜ = A := Set.union_diff_cancel h
  rw [← aux_eq_lem_4833, ← aux_eq_lem_12482, F.aux_eq_lem_15353 (A := B ∩ (A ∩ Bᶜ)) fun k hk => hk.2.2 hk.1,
    aux_sym_7861.val_bot, u] at e
  linarith
theorem aux_sym_5133 {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine aux_le_lem_9455 fun w hw => ?_
  rw [← F.aux_iff_lem_468.1 hw, ← F.finset_sum_eq_lem_147 id A w]
  refine Submodule.sum_mem _ fun m _ => aux_lem_11169 ?_ (F.aux_sym_8811 _ w)
  by_cases hm : m ∈ A
  · exact (aux_le_lem_7464 fun k hk => hk.2).trans (h m hm)
  · exact (F.aux_eq_lem_15353 (A := A ∩ {k | id k = m}) fun k ⟨h1, h2⟩ => hm (h2 ▸ h1)).trans_le bot_le
private theorem finset_i_sup_eq_lem_2 (A : Set I) : F.E A = ⨆ k ∈ Finset.univ, ⨆ _ : k ∈ A, F.E {k} :=
  le_antisymm (F.aux_sym_5133 fun k hk => le_iSup₂_of_le k (Finset.mem_univ k) (le_iSup_of_le hk le_rfl))
    (iSup₂_le fun _ _ => iSup_le fun hk => aux_le_lem_7464 (Set.singleton_subset_iff.2 hk))

def aux_sym_96 (c : aux_sym_10033.AuxNs66 M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}
theorem aux_lem_26945 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    AuxNs639 fun a : ℝ => F.E {k | a ≤ f k} := by
  rw [show (fun a : ℝ => F.E {k | a ≤ f k}) = _ from funext fun a => F.finset_i_sup_eq_lem_2 _]
  exact aux_sym_6440.aux_lem_26730 _ _ _ (by simpa [aux_eq_lem_6793] using (F.finset_i_sup_eq_lem_2 Set.univ).symm)
theorem aux_lem_9386 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    AuxNs2652 (F.aux_lem_26945 hf).aux_sym_4638 R := by
  refine ⟨fun a => ?_, F.aux_eq_lem_3206 fun k => ?_, F.aux_eq_lem_15353 fun k => ?_⟩
  · simp only [AuxNs639.aux_sym_1662, Int.cast_le, Int.ceil_le]
  · simp only [Set.mem_ofPred_eq]; exact_mod_cast (abs_le.1 (hf k)).1
  · simp only [Set.mem_ofPred_eq, not_le]
    exact_mod_cast Int.lt_add_one_of_le (abs_le.1 (hf k)).2
theorem aux_lem_93 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ∃ c : aux_sym_10033.AuxNs66 M, c.R = R ∧ F.aux_sym_96 c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => (abs_neg (f k)).trans_le (hf k)
  refine ⟨⟨(F.aux_lem_26945 hf).aux_sym_4638, (F.aux_lem_26945 hf').aux_sym_4638, R, ?_, F.aux_lem_9386 hf⟩, rfl,
    fun a => ⟨rfl, by simp⟩⟩
  refine aux_sym_6440.aux_lem_25392 ((Set.countable_range (Int.cast : ℤ → ℝ)).dense_compl ℝ) fun a ha => ?_
  have e : {k | -a ≤ ((-f) k : ℝ)} = {k | a ≤ (f k : ℝ)}ᶜ := Set.ext fun k => by
    simp only [Pi.neg_apply, Int.cast_neg, neg_le_neg_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      not_le]
    exact (le_iff_lt_or_eq).trans (or_iff_left fun e => ha ⟨f k, e⟩)
  show IsCompl (F.E {k | a ≤ (f k : ℝ)}) (F.E {k | -a ≤ ((-f) k : ℝ)})
  rw [e]; exact F.aux_lem_16586 _
theorem aux_sym_385 (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  refine ⟨∑ k, (f k).natAbs, fun k => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.single_le_sum (f := fun k => (f k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)
theorem aux_exists_lem_489 (f : I → ℤ) : ∃ c : aux_sym_10033.AuxNs66 M, F.aux_sym_96 c f := by
  obtain ⟨R, hR⟩ := aux_sym_385 f
  exact (F.aux_lem_93 hR).imp fun _ h => h.2
end AuxStruct177
end aux_sym_4249.aux_sym_1256.AuxNs304
