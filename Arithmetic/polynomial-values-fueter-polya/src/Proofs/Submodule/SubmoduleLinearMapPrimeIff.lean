module

public import Proofs.Matrix.MatrixDetSubmodule20
public import Proofs.Measure.MeasurePrimeFilterEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem aux_lem_17461 {S : M.Sub Unit} {u : Module.End K M.W} : S.AuxNs99 u ↔ ∀ w ∈ aux_sym_241 S, u w ∈ aux_sym_241 S :=
  ⟨fun h _ hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem aux_iff_lem_403 {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toAuxStruct26.subalgebraDef_25} : S.AuxNs99 u.1 ↔ S.linearMapDef_4 u ≤ S :=
  ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩
theorem aux_iff_lem_66 {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ aux_sym_241 P ↔ q w = w)
    (hq : ∀ w, q w ∈ aux_sym_241 P) (h : IsCompl P N) (hN : N.AuxNs99 q) (w : M.W) : w ∈ aux_sym_241 N ↔ q w = 0 := by
  have zero : ∀ w ∈ aux_sym_241 N, q w = 0 := fun w hw => aux_sym_7702.1 (h.inf_eq_bot ▸ ⟨hq w, aux_lem_17461.1 hN w hw⟩)
  refine ⟨zero w, fun h0 => ?_⟩
  obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := aux_iff_lem_143.1 (h.sup_eq_top ▸ aux_mem_lem_1218 w)
  rw [map_add, zero v aux_sym_6589, (hP u).1 hu, add_zero] at h0
  rwa [h0, zero_add]
theorem aux_lem_9244 {P N : M.Sub Unit} {q u : M.toAuxStruct26.subalgebraDef_25} (hq : q * q = q)
    (hP : ∀ w, w ∈ aux_sym_241 P ↔ q.1 w = w) (hN : ∀ w, w ∈ aux_sym_241 N ↔ q.1 w = 0) (h : P.AuxNs99 u.1) (h' : N.AuxNs99 u.1) :
    Commute u q := by
  have idem : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h₁ := (hP _).1 (aux_lem_17461.1 h _ ((hP _).2 (idem w)))
  have h₂ := (hN _).1 (aux_lem_17461.1 h' (w - q.1 w) ((hN _).2 (by rw [map_sub, idem, sub_self])))
  rw [map_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
theorem aux_lem_12063 (c : aux_sym_10033.AuxNs66 M) (n : ℤ) : IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  have box := c.int.aux_lem_27740 c.aux_sym_3811
  rw [c.aux_sym_2786] at box
  constructor
  · have := box 1
    rw [aux_sym_6440.aux_sym_8603, ite_eq_right (by norm_num)] at this
    refine disjoint_iff.2 (bot_unique (this ▸ le_iSup_of_le (n + 1) (le_of_eq ?_)))
    congr 3; ring
  · have := box 0
    rw [aux_sym_6440.aux_sym_8603, ite_eq_left (by norm_num)] at this
    refine codisjoint_iff.2 (top_unique (this ▸ iSup_le fun a => ?_))
    rcases le_or_gt (n + 1) a with h | h
    · exact inf_le_left.trans ((c.z.anti (Int.cast_le.2 h)).trans le_sup_left)
    · exact inf_le_right.trans ((c.z'.anti (Int.cast_le.2 (by omega))).trans le_sup_right)

namespace AuxStruct177
theorem aux_lem_24979 (F : AuxStruct177 M I) {c : aux_sym_10033.AuxNs66 M} {f : I → ℤ} (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).AuxNs99 (F.p A)) : F.aux_sym_96 c f := fun a => by
  constructor
  · rw [c.int.1, hz]; simp only [Int.ceil_le]
  · rw [c.aux_sym_3811.1]
    have h := aux_lem_12063 c (-⌈a⌉)
    rw [hz, neg_neg] at h
    have e := aux_iff_lem_66 (fun _ => F.aux_iff_lem_468) (F.aux_sym_8811 _) h (hz' _ _)
    have le : ∀ k, a ≤ -f k ↔ ⌈a⌉ ≤ -f k := fun k => by rw [Int.ceil_le, Int.cast_neg]
    simp only [le]
    exact le_antisymm (aux_le_lem_9455 fun w hw => aux_mem_lem_480 (F.aux_iff_lem_468.2 (F.aux_eq_lem_8544 w)) ((e w).1 hw) (by tiles))
      (aux_le_lem_9455 fun w hw => (e w).2 (aux_eq_zero_lem_915 hw (by tiles)))
theorem aux_eq_lem_15842 (F : AuxStruct177 M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.aux_sym_5188 m S) {A : ℤ → Set I}
    (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) : S = F.E {k | k ∈ A (m k)} := by
  refine le_antisymm (aux_le_lem_9455 fun w hw => ?_) (F.aux_sym_5133 fun k hk => le_trans ?_ ((h k).ge.trans inf_le_left))
  · rw [← F.aux_eq_lem_8544 w, ← F.finset_sum_eq_lem_147 m]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
    rw [Set.univ_inter]
    have : F.p {l | m l = m k} w ∈ aux_sym_241 (S ⊓ F.E {l | m l = m k}) := ⟨hS _ w hw, F.aux_sym_8811 _ w⟩
    rw [h, ← aux_eq_lem_12482] at this
    exact aux_lem_11169 (aux_le_lem_7464 fun l hl => by rw [Set.mem_ofPred_eq, show m l = m k from hl.2]; exact hl.1) this
  · exact le_inf (aux_le_lem_7464 (Set.singleton_subset_iff.2 hk)) (aux_le_lem_7464 (Set.singleton_subset_iff.2 rfl))
theorem aux_lem_16376 (F : AuxStruct177 M I) {S : M.Sub Unit} (h : ∀ k, S.AuxNs99 (F.pr k).1) (A : Set I) : S.AuxNs99 (F.p A) := by
  refine aux_lem_17461.2 fun w hw => ?_
  simp only [p, P, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  exacts [aux_lem_17461.1 (h k) w hw, Submodule.zero_mem _]
theorem aux_eq_lem_972 (F : AuxStruct177 M I) (k : I) : F.P {k} = F.pr k := by
  rw [P, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), ite_eq_left (Set.mem_singleton k)]

def aux_decl_100 (F : AuxStruct177 M I) (G : AuxStruct177 M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) : AuxStruct177 M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  aux_sym_8686 q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.aux_sym_8686 _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.aux_sym_8686 _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem aux_eq_lem_5552 (F : AuxStruct177 M I) (G : AuxStruct177 M J) (h) (A : Set I) : (F.aux_decl_100 G h).P {q | q.1 ∈ A} = F.P A := by
  simp only [P, aux_decl_100, Fintype.sum_prod_type, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.mul_sum, G.sum]
theorem aux_eq_lem_3415 (F : AuxStruct177 M I) (G : AuxStruct177 M J) (h) (B : Set J) : (F.aux_decl_100 G h).P {q | q.2 ∈ B} = G.P B := by
  simp only [P, aux_decl_100, Fintype.sum_prod_type_right, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.sum_mul, F.sum]

def finsetSumDef_46 (Q : ℕ → M.toAuxStruct26.subalgebraDef_25) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0) (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    AuxStruct177 M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  aux_sym_8686 i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn, sub_zero]
theorem aux_le_lem_9472 (Q : ℕ → M.toAuxStruct26.subalgebraDef_25) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (finsetSumDef_46 Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  simp only [P, finsetSumDef_46, Set.mem_ofPred_eq, Fin.le_def]
  have := Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i then Q i - Q (i + 1) else 0) n
  rw [← Finset.sum_filter (s := Finset.range n),
    show (Finset.range n).filter ((k : ℕ) ≤ ·) = Finset.Ico (k : ℕ) n by ext; simp [and_comm],
    Finset.sum_Ico_eq_sub _ k.2.le, Finset.sum_range_sub', Finset.sum_range_sub', hn] at this
  convert this using 1
  abel
end AuxStruct177

theorem aux_lem_28127 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') (t : ℝ) :
    ∃ (q : M.toAuxStruct26.subalgebraDef_25) (y : M.F), q * q = q ∧ (∀ w, w ∈ aux_sym_241 (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ aux_sym_241 (y.step 0) ↔ q.1 w = 0) ∧ aux_sym_6440.AuxNs5301 α α' y ∧
      (∀ u u', aux_sym_6440.aux_sym_9799 u u' → aux_sym_6440.AuxNs5301 u u' α → aux_sym_6440.AuxNs5301 u u' α' → aux_sym_6440.AuxNs5301 u u' y) ∧
      ∀ x, aux_sym_6440.AuxNs5301 α α' x → ∀ b, (x.step b).AuxNs99 q.1 := by
  let c := auxDef_3599 p h 0 (1 - t) 1
  obtain ⟨π, idem, -, -, im, -, -, keep⟩ := c.aux_lem_251
  have st : ∀ x, aux_sym_6440.AuxNs5301 α α' x → ∀ b, (x.step b).AuxNs99 (π 1).1 := fun x hx b =>
    aux_iff_lem_403.2 ((keep _).1 (aux_lem_16353 h 0 (1 - t) 1 hx b) 1)
  have hR : c.R = 1 := (aux_lem_32137 h (nnreal_ne_zero_lem_2 p 0) (1 - t) (1 * p ^ 0)).choose_spec.1.trans (by simp)
  have z₁ : c.z.step (0 + 1 : ℤ) = α.step t := by
    rw [nnreal_eq_lem_67, aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp
  have low := c.aux_sym_3811.2.1
  have hP : ∀ w, w ∈ aux_sym_241 (α.step t) ↔ (π 1).1 w = w := fun w => by
    rw [← aux_iff_lem_1696 (idem 1), im, ← z₁, show c.z'.step (-(1 : ℤ)) = ⊤ by simpa [hR] using low]
    simp
  have compl := aux_lem_12063 c 0
  rw [z₁, neg_zero, Int.cast_zero] at compl
  exact ⟨π 1, c.z', idem 1, hP, aux_iff_lem_66 hP (fun w => (hP _).2 (LinearMap.congr_fun
    (congrArg Subtype.val (idem 1)) w)) compl (st _ (aux_lem_24413 h 0 (1 - t) 1).2 0), (aux_lem_24413 h 0 (1 - t) 1).2,
    fun u u' hu h₁ h₂ => (aux_lem_14803 h 0 (1 - t) 1 hu h₁ h₂).2, st⟩

structure AuxStruct121 (e : aux_sym_10033.AuxNs66 M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I] extends AuxStruct177 M I where
  m : I → ℤ
  a : I → ℝ
  aux_sym_2600 : ∀ k, |m k| ≤ e.R
  aux_sym_2764 : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  aux_sym_9942 : ∀ k, toAuxStruct177.E {l | m l = m k} = aux_sym_2433 e (m k)
  aux_sym_10934 : ∀ n S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.linearMapDef_4 (toAuxStruct177.P {l | m l = n}) ≤ S
  le : ∀ s, toAuxStruct177.E {k | s ≤ a k} ≤ (α.aux_decl_133 ϱ).step s
  good : ∀ t ∈ Γ, toAuxStruct177.E {k | t ≤ a k} = (α.aux_decl_133 ϱ).step t
  aux_sym_940 : ∀ x : M.F, aux_sym_6440.AuxNs5301 e.z e.z' x → aux_sym_6440.AuxNs5301 α α' x → ∀ t A, (x.step t).AuxNs99 (toAuxStruct177.p A)

theorem finset_eq_lem_80 (e : aux_sym_10033.AuxNs66 M) : ∃ F : AuxStruct177 M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = aux_sym_2433 e k) ∧ ∀ k S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.AuxNs99 (F.pr k).1 := by
  obtain ⟨π, idem, aux_sym_8686, sum, im, -, -, keep⟩ := e.aux_lem_251
  refine ⟨⟨fun k => π k, fun k => idem k, fun k l h => aux_sym_8686 k l fun e => h (Subtype.ext e), ?_⟩, fun k => ?_,
    fun k S hS => aux_iff_lem_403.2 ((keep S).1 hS k)⟩
  · rw [Finset.sum_coe_sort _ π, sum]
  · rw [AuxStruct177.E, AuxStruct177.aux_eq_lem_972]; exact im k

theorem aux_le_lem_8238 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toAuxStruct26.subalgebraDef_25, (∀ t, AuxStruct26.Sub.linearMapDef_4 (q t) ⊤ = (α.aux_decl_133 ϱ).step t) ∧ (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧ (∀ x, aux_sym_6440.AuxNs5301 α α' x → ∀ t b, (x.step b).AuxNs99 (q t).1) ∧
      ∀ (e : aux_sym_10033.AuxNs66 M) (u : M.toAuxStruct26.subalgebraDef_25), aux_sym_6440.AuxNs5301 e.z e.z' α → aux_sym_6440.AuxNs5301 e.z e.z' α' →
        (∀ S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.AuxNs99 u.1) → ∀ t, Commute u (q t) := by
  choose q y idem im ker hy hy' st using aux_lem_28127 p h
  have self : aux_sym_6440.AuxNs5301 α α' α := (h.aux_sym_6701 α).2 (aux_lem_7677 h)
  have comm : ∀ s t, Commute (q s) (q t) := fun s t =>
    aux_lem_9244 (idem t) (im t) (ker t) (st s α self t) (st s _ (hy t) 0)
  have mul : ∀ s t, s ≤ t → q s * q t = q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (im s _).1 (aux_lem_11169 (α.anti hst) ((im t _).2 (LinearMap.congr_fun (congrArg Subtype.val (idem t)) w))))
  let q' : ℝ → M.toAuxStruct26.subalgebraDef_25 := fun t => if t ≤ -ϱ then 1 else if t ≤ ϱ then q t else 0
  have cases : ∀ t, q' t = 1 ∨ q' t = q t ∨ q' t = 0 := fun t => by simp only [q']; split_ifs <;> simp
  have mul' : ∀ s t, s ≤ t → q' s * q' t = q' t ∧ q' t * q' s = q' t := fun s t hst => by
    simp only [q']
    split_ifs <;> first | (exfalso; linarith) | simp [mul s t hst, (comm t s).eq]
  refine ⟨q', fun t => ?_, fun t ht => ite_eq_left ht, fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩
  · have aux_sym_6623 := (mul' t t le_rfl).1
    refine AuxStruct26.Sub.ext fun x => (aux_iff_lem_1696 aux_sym_6623 (w := x ())).trans ?_
    simp only [q', aux_sym_6440.aux_sym_7525, NNReal.coe_natCast]
    split_ifs
    · exact iff_of_true rfl trivial
    · exact (im t _).symm
    · exact eq_comm.trans aux_sym_7702.symm
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst, (mul' s t hst).1]
    · rw [max_eq_left hst, (mul' t s hst).2]
  · rcases cases t with e | e | e <;> rw [e]
    exacts [fun _ hw => hw, st t x hx b, fun _ _ => Submodule.zero_mem _]
  · rcases cases t with e' | e' | e' <;> rw [e']
    exacts [Commute.one_right u, aux_lem_9244 (idem t) (im t) (ker t) (hu _ (h₁ t))
      (hu _ (hy' t _ _ e.aux_sym_2786 h₁ h₂ 0)), Commute.zero_right u]

theorem aux_le_lem_4765 {q : ℝ → M.toAuxStruct26.subalgebraDef_25} {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : AuxStruct177 M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin T.card ↪o ℝ, Set.range t = T := ⟨_, T.range_orderEmbOfFin rfl⟩
  have mem : ∀ i, t i ∈ Set.Icc (-ϱ) ϱ := fun i => by
    have : t i ∈ insert (-ϱ) hΓ.toFinset := hT ▸ Finset.mem_coe.1 (ht ▸ Set.mem_range_self i)
    rcases Finset.mem_insert.1 this with e | e
    · rw [e]; exact Set.left_mem_Icc.2 (neg_le_self h_step_2350)
    · exact (hΓ.mem_toFinset.1 e).2
  have surj : ∀ s ∈ insert (-ϱ) hΓ.toFinset, ∃ i, t i = s := fun s hs =>
    show s ∈ Set.range t from ht ▸ Finset.mem_coe.2 (hT ▸ hs)
  obtain ⟨i₀, hi₀⟩ := surj _ (Finset.mem_insert_self _ _)
  let Q : ℕ → M.toAuxStruct26.subalgebraDef_25 := fun i => if h : i < T.card then q (t ⟨i, h⟩) else 0
  have h_step_19179 : ∀ i : Fin T.card, Q i = q (t i) := fun i => dite_eq_left i.2
  have h_step_21595 : ∀ i, ¬i < T.card → Q i = 0 := fun i hi => dite_eq_right hi
  have aux_sym_9284 : Q 0 = 1 := (h_step_19179 ⟨0, i₀.pos⟩).trans (one _ (hi₀ ▸ t.monotone (Nat.zero_le _)))
  have h_step_31394 : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    by_cases hi : i < T.card
    · by_cases hj : j < T.card
      · rw [h_step_19179 ⟨i, hi⟩, h_step_19179 ⟨j, hj⟩, mul, ← t.monotone.map_max]; exact (h_step_19179 _).symm
      · rw [h_step_21595 j hj, h_step_21595 (max i j) (by omega), mul_zero]
    · rw [h_step_21595 i hi, h_step_21595 (max i j) (by omega), zero_mul]
  refine ⟨_, AuxStruct177.finsetSumDef_46 Q T.card aux_sym_9284 (h_step_21595 _ (lt_irrefl _)) h_step_31394, t, mem,
    fun s hs => surj s (Finset.mem_insert_of_mem (hΓ.mem_toFinset.2 hs)), fun i => ?_, fun i => ?_⟩
  · simp only [t.le_iff_le]
    rw [AuxStruct177.aux_le_lem_9472, h_step_19179]
  · by_cases hi : (i : ℕ) + 1 < T.card
    · exact ⟨_, _, .inl (congrArg₂ (· - ·) (h_step_19179 i) (h_step_19179 ⟨_, hi⟩))⟩
    · exact ⟨_, 0, .inr ((congrArg₂ (· - ·) (h_step_19179 i) (h_step_21595 _ hi)).trans (sub_zero _))⟩

theorem aux_lem_7012 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') (ϱ : ℕ) (e : aux_sym_10033.AuxNs66 M)
    (h₁ : aux_sym_6440.AuxNs5301 e.z e.z' α) (h₂ : aux_sym_6440.AuxNs5301 e.z e.z' α') {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (AuxStruct121 e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hF'⟩ := finset_eq_lem_80 e
  obtain ⟨q, im, one, mul, st, comm⟩ := aux_le_lem_8238 p h ϱ
  obtain ⟨n, G, t, mem, surj, hG, hG'⟩ := aux_le_lem_4765 ϱ.cast_nonneg one mul hΓ
  have h_step_2273 : ∀ k i, Commute (F.pr k) (G.pr i) := fun k i => by
    have c := comm e _ h₁ h₂ (hF' k)
    obtain ⟨s, s', e' | e'⟩ := hG' i <;> rw [e']
    exacts [(c s).sub_right (c s'), c s]
  have left := F.aux_eq_lem_5552 G h_step_2273
  have right := F.aux_eq_lem_3415 G h_step_2273
  have pr : ∀ k, (F.aux_decl_100 G h_step_2273).pr k = F.pr k.1 * G.pr k.2 := fun _ => rfl
  generalize F.aux_decl_100 G h_step_2273 = H at left right pr
  have cut : ∀ i, H.E {k | t i ≤ t k.2} = (α.aux_decl_133 ϱ).step (t i) := fun i => by
    rw [← im, ← hG, ← right]; rfl
  refine ⟨_, _, ⟨⟨H, fun k => k.1, fun k => t k.2, fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2), fun k => mem _,
    fun k => ?_, fun n S hS => ?_, fun s => ?_, fun s hs => ?_, fun x hx hx' b => H.aux_lem_16376 fun k => ?_⟩⟩⟩
  · rw [← hF, AuxStruct177.E, AuxStruct177.E, ← left]
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  · have := F.aux_lem_16376 (fun k => hF' k S hS) {l | (l : ℤ) = n}
    rw [AuxStruct177.p, ← left] at this
    exact aux_iff_lem_403.1 this
  · refine H.aux_sym_5133 fun k hk => le_trans (AuxStruct177.aux_le_lem_7464 ?_) ((cut k.2).le.trans ((α.aux_decl_133 ϱ).anti hk))
    rintro l rfl
    exact le_refl (t l.2)
  · by_cases hs' : s ∈ Set.Icc (-ϱ : ℝ) ϱ
    · obtain ⟨i, rfl⟩ := surj s ⟨hs, hs'⟩
      exact cut i
    · rw [aux_sym_6440.aux_sym_7525, NNReal.coe_natCast]
      rcases not_and_or.1 hs' with h' | h'
      · rw [ite_eq_left (not_le.1 h').le]
        exact H.aux_eq_lem_3206 fun k => (not_le.1 h').le.trans (mem _).1
      · rw [ite_eq_right fun h'' => h' (h''.trans (neg_le_self ϱ.cast_nonneg)), ite_eq_right h']
        exact H.aux_eq_lem_15353 fun k hk => h' (le_trans hk (mem _).2)
  · have sq : ∀ s, ∀ w ∈ aux_sym_241 (x.step b), (q s).1 w ∈ aux_sym_241 (x.step b) := fun s => aux_lem_17461.1 (st x hx' s b)
    refine aux_lem_17461.2 fun w hw => pr k ▸ aux_lem_17461.1 (hF' k.1 _ (hx b)) _ ?_
    obtain ⟨s, s', e' | e'⟩ := hG' k.2 <;> rw [e']
    exacts [Submodule.sub_mem _ (sq s w hw) (sq s' w hw), sq s w hw]
end aux_sym_4249.aux_sym_1256.AuxNs304
