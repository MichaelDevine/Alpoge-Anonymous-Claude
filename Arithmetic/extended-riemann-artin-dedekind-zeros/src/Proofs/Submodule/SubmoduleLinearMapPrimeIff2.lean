module

public import Proofs.Matrix.MatrixDetSubmodule33
public import Proofs.Measure.MeasurePrimeFilterEq9

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem aux_lem_17461 {S : M.Sub Unit} {u : Module.End K M.W} :
    S.AuxNs99 u ↔ ∀ w ∈ aux_sym_241 S, u w ∈ aux_sym_241 S :=
  ⟨fun h w hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem aux_iff_lem_403 {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toAuxStruct26.subalgebraDef_25} :
    S.AuxNs99 u.1 ↔ S.linearMapDef_4 u ≤ S := by
  refine ⟨fun h y hy => ?_, fun h x hx => h (AuxStruct26.Sub.aux_iff_lem_152.2 ⟨x, hx, rfl⟩)⟩
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hy
  exact h x hx
theorem aux_iff_lem_66 {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ aux_sym_241 P ↔ q w = w)
    (hq : ∀ w, q w ∈ aux_sym_241 P) (h : IsCompl P N) (hN : N.AuxNs99 q) (w : M.W) :
    w ∈ aux_sym_241 N ↔ q w = 0 := by
  have hN' := aux_lem_17461.1 hN
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have := aux_iff_lem_830.2 ⟨hq w, hN' w hw⟩
    rw [h.inf_eq_bot] at this
    exact aux_sym_7702.1 this
  · obtain ⟨a, ha, b, hb, rfl⟩ := aux_iff_lem_143.1 (h.sup_eq_top ▸ aux_mem_lem_1218 w)
    rw [map_add, (hP a).1 ha] at hw
    rw [eq_neg_of_add_eq_zero_left hw]
    exact (aux_sym_241 N).add_mem ((aux_sym_241 N).neg_mem (hN' b hb)) hb
theorem aux_lem_9244 {P N : M.Sub Unit} {q u : M.toAuxStruct26.subalgebraDef_25} (hq : q * q = q)
    (hP : ∀ w, w ∈ aux_sym_241 P ↔ q.1 w = w) (hN : ∀ w, w ∈ aux_sym_241 N ↔ q.1 w = 0) (h : P.AuxNs99 u.1)
    (h' : N.AuxNs99 u.1) :
    Commute u q := by
  have qq : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h1 : q.1 (u.1 (q.1 w)) = u.1 (q.1 w) := (hP _).1 (aux_lem_17461.1 h _ ((hP _).2 (qq w)))
  have h2 : q.1 (u.1 (w - q.1 w)) = 0 :=
    (hN _).1 (aux_lem_17461.1 h' _ ((hN _).2 (by rw [map_sub, qq, sub_self])))
  rw [map_sub, map_sub, h1, sub_eq_zero] at h2
  exact h2.symm
private theorem aux_lem_23655 {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.AuxNs99 f)
    (hg : S.AuxNs99 g) : S.AuxNs99 (f * g) := fun x hx => hf _ (hg x hx)
private theorem aux_lem_12933 {S : M.Sub Unit} {f g : Module.End K M.W} (hf : S.AuxNs99 f)
    (hg : S.AuxNs99 g) : S.AuxNs99 (f - g) := fun x hx => S.1.sub_mem (hf x hx) (hg x hx)
private theorem AuxStruct177.aux_eq_lem_8277 (F : AuxStruct177 M I) (k : I) : F.P {k} = F.pr k := by
  classical
  exact (Finset.sum_eq_single k (fun l _ hl => if_neg hl)
    (fun h => absurd (Finset.mem_univ k) h)).trans (if_pos (Set.mem_singleton k))
private theorem AuxStruct177.aux_iff_lem_592 (F : AuxStruct177 M I) (A : Set I) (w : M.W) :
    w ∈ aux_sym_241 (F.E Aᶜ) ↔ F.p A w = 0 :=
  ⟨fun hw => AuxStruct177.aux_eq_zero_lem_915 hw fun k hk hk' => hk hk', fun h0 =>
    AuxStruct177.aux_mem_lem_480 (A := Set.univ) (F.aux_eq_lem_6793 ▸ aux_mem_lem_1218 w) h0 fun k _ hk => hk⟩
private theorem aux_eq_lem_10580 {u : M.toAuxStruct26.subalgebraDef_25} (hu : u * u = u) {S : M.Sub Unit}
    (h : ∀ w, w ∈ aux_sym_241 S ↔ u.1 w = w) : AuxStruct26.Sub.linearMapDef_4 u ⊤ = S :=
  le_antisymm (aux_le_lem_9455 fun w hw => (h w).2 ((aux_iff_lem_1696 hu).1 hw))
    (aux_le_lem_9455 fun w hw => (aux_iff_lem_1696 hu).2 ((h w).1 hw))
private theorem finset_le_lem_8 (c : aux_sym_10033.AuxNs66 M) : ∃ F : AuxStruct177 M (Finset.Icc (-c.R : ℤ) c.R),
    (∀ m : ℤ, c.z.step m = F.E {k | m ≤ (k : ℤ)}) ∧
    (∀ m : ℤ, c.z'.step (-m) = F.E {k | (k : ℤ) ≤ m}) ∧ (∀ k, F.E {k} = aux_sym_2433 c k) ∧
    ∀ S : M.Sub Unit, aux_sym_6440.AuxNs6352 c.z c.z' S → ∀ k, S.AuxNs99 (F.pr k).1 := by
  obtain ⟨π, idem, aux_sym_8686, sum, aux_sym_4418, hz, hz', aux_sym_10934⟩ := c.aux_lem_251
  have zero : ∀ m ∉ Finset.Icc (-c.R : ℤ) c.R, π m = 0 := fun m hm => by
    rw [← mul_one (π m), ← sum, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i hi => aux_sym_8686 m i fun e => hm (e ▸ hi)
  let F : AuxStruct177 M (Finset.Icc (-c.R : ℤ) c.R) :=
    ⟨fun k => π k, fun k => idem k, fun k l h => aux_sym_8686 k l fun e => h (Subtype.ext e),
      (Finset.sum_coe_sort (Finset.Icc _ _) π).trans sum⟩
  have one : ∀ k, F.E {k} = AuxStruct26.Sub.linearMapDef_4 (π k) ⊤ := fun k =>
    congrArg (AuxStruct26.Sub.linearMapDef_4 · ⊤) (AuxStruct177.aux_eq_lem_8277 F k)
  have sup : ∀ r : ℤ → Prop, ⨆ i, ⨆ (_ : r i), AuxStruct26.Sub.linearMapDef_4 (π i) ⊤ = F.E {k | r k} := by
    refine fun r => le_antisymm (iSup₂_le fun i hi => ?_) (F.aux_sym_5133 fun k hk => ?_)
    · by_cases hm : i ∈ Finset.Icc (-c.R : ℤ) c.R
      · rw [← one ⟨i, hm⟩]
        exact AuxStruct177.aux_le_lem_7464 fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hi
      · rw [zero i hm]
        refine AuxStruct26.Sub.aux_iff_lem_969.2 fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hx
        exact (F.E _).1.zero_mem
    · rw [one k]
      exact le_iSup₂_of_le (k : ℤ) hk le_rfl
  exact ⟨F, fun m => (hz m).trans (sup fun i => m ≤ i), fun m => (hz' m).trans (sup fun i => i ≤ m),
    fun k => (one k).trans (aux_sym_4418 k), fun S hS k => aux_iff_lem_403.2 ((aux_sym_10934 S).1 hS k)⟩
theorem aux_lem_12063 (c : aux_sym_10033.AuxNs66 M) (n : ℤ) :
    IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  obtain ⟨F, hz, hz', -, -⟩ := finset_le_lem_8 c
  rw [hz, Int.cast_neg, hz']
  have : {k : Finset.Icc (-c.R : ℤ) c.R | (k : ℤ) ≤ n} =
      {k : Finset.Icc (-c.R : ℤ) c.R | n + 1 ≤ (k : ℤ)}ᶜ := by
    ext k
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
  rw [this]
  exact F.aux_lem_16586 _
namespace AuxStruct177
private theorem aux_eq_lem_3503 (F : AuxStruct177 M I) {B : Set I} {S : M.Sub Unit} (h : IsCompl (F.E B) S)
    (hS : ∀ A, S.AuxNs99 (F.p A)) : S = F.E Bᶜ := by
  refine le_antisymm (aux_le_lem_9455 fun w hw => (aux_iff_lem_592 F B w).2 ?_) (aux_le_lem_9455 fun w hw => ?_)
  · have := aux_iff_lem_830.2 ⟨F.aux_sym_8811 B w, aux_lem_17461.1 (hS B) w hw⟩
    rw [h.inf_eq_bot] at this
    exact aux_sym_7702.1 this
  · obtain ⟨b, hb, s, hs, rfl⟩ := aux_iff_lem_143.1 (h.sup_eq_top ▸ aux_mem_lem_1218 w)
    rw [← F.aux_iff_lem_468.1 hw, map_add, aux_eq_zero_lem_915 (B := Bᶜ) hb fun k hk hk' => hk' hk, zero_add]
    exact aux_lem_17461.1 (hS _) s hs
theorem aux_lem_24979 (F : AuxStruct177 M I) {c : aux_sym_10033.AuxNs66 M} {f : I → ℤ}
    (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).AuxNs99 (F.p A)) : F.aux_sym_96 c f := by
  intro a
  refine ⟨by rw [c.int.1 a, hz]; congr 1; ext k; simp only [Set.mem_setOf_eq, Int.ceil_le], ?_⟩
  have hc := aux_lem_12063 c (-⌈a⌉)
  rw [neg_neg, hz] at hc
  rw [c.aux_sym_3811.1 a, aux_eq_lem_3503 F hc (hz' _)]
  congr 1
  ext k
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, ← Int.cast_neg, ← Int.ceil_le]
  omega
theorem aux_eq_lem_15842 (F : AuxStruct177 M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.aux_sym_5188 m S)
    {A : ℤ → Set I} (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) :
    S = F.E {k | k ∈ A (m k)} := by
  classical
  have e := fun w => F.finset_sum_eq_lem_147 m Set.univ w
  simp only [Set.univ_inter, aux_eq_lem_8544] at e
  refine le_antisymm (aux_le_lem_9455 fun w hw => ?_) (aux_le_lem_9455 fun w hw => ?_) <;> rw [← e w] <;>
    refine Submodule.sum_mem _ fun n hn => ?_ <;> obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
  · have h1 := aux_iff_lem_830.2 ⟨hS (m k) w hw, F.aux_sym_8811 _ w⟩
    rw [h k, ← aux_eq_lem_12482] at h1
    exact aux_lem_11169 (aux_le_lem_7464 fun l hl => by
      rw [Set.mem_setOf_eq, (show m l = m k from hl.2)]; exact hl.1) h1
  · have h1 := aux_mem_lem_596 (B := {l | m l = m k}) (C := A (m k) ∩ {l | m l = m k}) hw
      fun l hl hl' => ⟨(show m l = m k from hl') ▸ hl, hl'⟩
    rw [aux_eq_lem_12482, ← h k] at h1
    exact (aux_iff_lem_830.1 h1).1
theorem aux_lem_16376 (F : AuxStruct177 M I) {S : M.Sub Unit} (h : ∀ k, S.AuxNs99 (F.pr k).1) (A : Set I) :
    S.AuxNs99 (F.p A) := by
  show S.AuxNs99 (F.P A).1
  refine Finset.sum_induction _ (fun u : M.toAuxStruct26.subalgebraDef_25 => S.AuxNs99 u.1)
    (fun u v hu aux_sym_6589 x hx => S.1.add_mem (hu x hx) (aux_sym_6589 x hx)) (fun x _ => S.1.zero_mem) fun k _ => ?_
  split_ifs
  exacts [h k, fun x _ => S.1.zero_mem]
theorem aux_eq_lem_972 (F : AuxStruct177 M I) (k : I) : F.P {k} = F.pr k := aux_eq_lem_8277 F k
def aux_decl_100 (F : AuxStruct177 M I) (G : AuxStruct177 M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) :
    AuxStruct177 M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  aux_sym_8686 q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.aux_sym_8686 _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.aux_sym_8686 _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem aux_eq_lem_5552 (F : AuxStruct177 M I) (G : AuxStruct177 M J) (h) (A : Set I) :
    (F.aux_decl_100 G h).P {q | q.1 ∈ A} = F.P A := by
  classical
  simp only [AuxStruct177.P, AuxStruct177.aux_decl_100, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · exact (Finset.sum_congr rfl fun l _ => if_pos hk).trans
      (by rw [← Finset.mul_sum, G.sum, mul_one])
  · exact Finset.sum_eq_zero fun l _ => if_neg hk
theorem aux_eq_lem_3415 (F : AuxStruct177 M I) (G : AuxStruct177 M J) (h) (B : Set J) :
    (F.aux_decl_100 G h).P {q | q.2 ∈ B} = G.P B := by
  classical
  simp only [AuxStruct177.P, AuxStruct177.aux_decl_100, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · exact (Finset.sum_congr rfl fun k _ => if_pos hl).trans
      (by rw [← Finset.sum_mul, F.sum, one_mul])
  · exact Finset.sum_eq_zero fun k _ => if_neg hl
private theorem aux_eq_lem_11332 (F : AuxStruct177 M I) (G : AuxStruct177 M J) (h) (A : Set I) :
    (F.aux_decl_100 G h).E {q | q.1 ∈ A} = F.E A :=
  congrArg (AuxStruct26.Sub.linearMapDef_4 · ⊤) (F.aux_eq_lem_5552 G h A)
private theorem aux_eq_lem_13547 (F : AuxStruct177 M I) (G : AuxStruct177 M J) (h) (B : Set J) :
    (F.aux_decl_100 G h).E {q | q.2 ∈ B} = G.E B :=
  congrArg (AuxStruct26.Sub.linearMapDef_4 · ⊤) (F.aux_eq_lem_3415 G h B)
def finsetSumDef_46 (Q : ℕ → M.toAuxStruct26.subalgebraDef_25) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0)
    (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    AuxStruct177 M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  aux_sym_8686 i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by
    rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn,
      sub_zero]
theorem aux_le_lem_9472 (Q : ℕ → M.toAuxStruct26.subalgebraDef_25) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (finsetSumDef_46 Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  calc (finsetSumDef_46 Q n h₀ hn mul).P {i | k ≤ i}
      = ∑ i : Fin n, (Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))) :=
        Finset.sum_congr rfl fun i _ => by
          split_ifs with hi
          · have hi' : (k : ℕ) ≤ i := hi
            rw [max_eq_right hi', max_eq_right (by omega)]
            rfl
          · have hi' : ¬(k : ℕ) ≤ i := hi
            rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
    _ = Q k := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Q (max (k : ℕ) i) - Q (max (k : ℕ) (i + 1))),
          Finset.sum_range_sub', max_eq_left (Nat.zero_le _), max_eq_right k.2.le, hn, sub_zero]
end AuxStruct177

theorem aux_lem_28127 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') (t : ℝ) :
    ∃ (q : M.toAuxStruct26.subalgebraDef_25) (y : M.F), q * q = q ∧ (∀ w, w ∈ aux_sym_241 (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ aux_sym_241 (y.step 0) ↔ q.1 w = 0) ∧ aux_sym_6440.AuxNs5301 α α' y ∧
      (∀ u u', aux_sym_6440.aux_sym_9799 u u' → aux_sym_6440.AuxNs5301 u u' α → aux_sym_6440.AuxNs5301 u u' α' → aux_sym_6440.AuxNs5301 u u' y) ∧
      ∀ x, aux_sym_6440.AuxNs5301 α α' x → ∀ b, (x.step b).AuxNs99 q.1 := by
  obtain ⟨F, hz, hz', -, hS⟩ := finset_le_lem_8 (auxDef_3599 p h 0 (-t) 1)
  refine ⟨F.P {k | 0 ≤ (k : ℤ)}, (auxDef_3599 p h 0 (-t) 1).z'.aux_sym_366 (-1),
    by rw [F.aux_lem_17651, Set.inter_self], fun w => ?_, fun w => ?_,
    fun a => (aux_lem_24413 h 0 (-t) 1).2 _,
    fun u u' hu h₁ h₂ a => (aux_lem_14803 h 0 (-t) 1 hu h₁ h₂).2 _,
    fun x hx b => AuxStruct177.aux_lem_16376 F (hS _ (aux_lem_16353 h 0 (-t) 1 hx b)) _⟩
  · rw [show α.step t = (auxDef_3599 p h 0 (-t) 1).z.step ((0 : ℤ) : ℝ) by rw [nnreal_eq_lem_67]; norm_num [aux_decl_664,
      aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_15952], hz]
    exact F.aux_iff_lem_468
  · rw [aux_sym_6440.aux_sym_3903, show (0 : ℝ) - -1 = -((-1 : ℤ) : ℝ) by norm_num, hz']
    refine (Iff.of_eq (congrArg (w ∈ aux_sym_241 ·) (congrArg F.E (Set.ext fun k => ?_)))).trans
      (AuxStruct177.aux_iff_lem_592 F _ w)
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
    omega
structure AuxStruct121 (e : aux_sym_10033.AuxNs66 M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I]
    extends AuxStruct177 M I where
  m : I → ℤ
  a : I → ℝ
  aux_sym_2600 : ∀ k, |m k| ≤ e.R
  aux_sym_2764 : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  aux_sym_9942 : ∀ k, toAuxStruct177.E {l | m l = m k} = aux_sym_2433 e (m k)
  aux_sym_10934 : ∀ n S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.linearMapDef_4 (toAuxStruct177.P {l | m l = n}) ≤ S
  le : ∀ s, toAuxStruct177.E {k | s ≤ a k} ≤ (α.aux_decl_133 ϱ).step s
  good : ∀ t ∈ Γ, toAuxStruct177.E {k | t ≤ a k} = (α.aux_decl_133 ϱ).step t
  aux_sym_940 : ∀ x : M.F, aux_sym_6440.AuxNs5301 e.z e.z' x → aux_sym_6440.AuxNs5301 α α' x → ∀ t A,
    (x.step t).AuxNs99 (toAuxStruct177.p A)

theorem finset_eq_lem_80 (e : aux_sym_10033.AuxNs66 M) : ∃ F : AuxStruct177 M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = aux_sym_2433 e k) ∧ ∀ k S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.AuxNs99 (F.pr k).1 := by
  obtain ⟨F, -, -, h, hS⟩ := finset_le_lem_8 e
  exact ⟨F, h, fun k S hk => hS S hk k⟩
theorem aux_le_lem_8238 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toAuxStruct26.subalgebraDef_25, (∀ t, AuxStruct26.Sub.linearMapDef_4 (q t) ⊤ = (α.aux_decl_133 ϱ).step t) ∧
      (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧
      (∀ x, aux_sym_6440.AuxNs5301 α α' x → ∀ t b, (x.step b).AuxNs99 (q t).1) ∧
      ∀ (e : aux_sym_10033.AuxNs66 M) (u : M.toAuxStruct26.subalgebraDef_25), aux_sym_6440.AuxNs5301 e.z e.z' α → aux_sym_6440.AuxNs5301 e.z e.z' α' →
        (∀ S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.AuxNs99 u.1) → ∀ t, Commute u (q t) := by
  choose Q y h_step_2166 hP hN hy h_step_17688 hQx using fun t => aux_lem_28127 p h t
  have aux_sym_1126 : ∀ s t, Commute (Q s) (Q t) := fun s t =>
    aux_lem_9244 (h_step_2166 t) (hP t) (hN t) (hQx s α h.aux_sym_5519 t) (hQx s _ (hy t) 0)
  have L : ∀ s t, s ≤ t → Q s * Q t = Q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (hP s _).1 (aux_lem_11169 (α.anti hst) ((hP t _).2
      (LinearMap.congr_fun (congrArg Subtype.val (h_step_2166 t)) w))))
  refine ⟨fun t => if t ≤ -(ϱ : ℝ) then 1 else if t ≤ ϱ then Q t else 0, fun t => ?_,
    fun t ht => if_pos ht,
    fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩ <;> dsimp only
  · rw [aux_sym_6440.aux_sym_7525, NNReal.coe_natCast]
    split_ifs
    · exact aux_eq_lem_10580 (mul_one 1) fun w => ⟨fun _ => rfl, fun _ => aux_mem_lem_1218 w⟩
    · exact aux_eq_lem_10580 (h_step_2166 t) (hP t)
    · refine aux_eq_lem_10580 (mul_zero 0) fun w => ?_
      rw [aux_sym_7702]
      exact ⟨fun e => by subst e; exact map_zero _, fun e => e.symm⟩
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst]
      split_ifs <;> first | exact one_mul _ | exact mul_zero _ | exact L s t hst | skip
      all_goals (exfalso; linarith)
    · rw [max_eq_left hst]
      split_ifs <;> first | exact mul_one _ | exact zero_mul _ | skip
      all_goals first | exact (aux_sym_1126 s t).eq.trans (L t s hst) | skip
      all_goals (exfalso; linarith)
  · split_ifs
    exacts [fun z hz => hz, hQx t x hx b, fun z _ => (x.step b).1.zero_mem]
  · split_ifs
    exacts [Commute.one_right u, aux_lem_9244 (h_step_2166 t) (hP t) (hN t) (hu _ (h₁ t))
      (hu _ (h_step_17688 t e.z e.z' e.aux_sym_2786 h₁ h₂ 0)), Commute.zero_right u]
theorem aux_le_lem_4765 {q : ℝ → M.toAuxStruct26.subalgebraDef_25} {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : AuxStruct177 M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  have mem : ∀ s, s ∈ T ↔ s = -ϱ ∨ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ := by simp [hT]
  let f := T.orderEmbOfFin rfl
  obtain ⟨i₀, hi₀⟩ := (Finset.range_orderEmbOfFin T rfl).ge ((mem _).2 (.inl rfl))
  let Q : ℕ → M.toAuxStruct26.subalgebraDef_25 := fun k => if hk : k < T.card then q (f ⟨k, hk⟩) else 0
  have aux_sym_2325 : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    rcases le_total i j with hij | hij
    · rw [max_eq_right hij]
      by_cases hj : j < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hj), dif_pos hj, mul,
          max_eq_right (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hj, mul_zero]
    · rw [max_eq_left hij]
      by_cases hi : i < T.card
      · simp only [Q, dif_pos (lt_of_le_of_lt hij hi), dif_pos hi, mul,
          max_eq_left (f.monotone (Fin.mk_le_mk.2 hij))]
      · simp only [Q, dif_neg hi, zero_mul]
  refine ⟨T.card, AuxStruct177.finsetSumDef_46 Q T.card ?_ (by simp [Q]) aux_sym_2325, f, fun i => ?_,
    fun s hs => (Finset.range_orderEmbOfFin T rfl).ge ((mem s).2 (.inr hs)), fun i => ?_,
    fun i => ?_⟩
  · simp only [Q, dif_pos i₀.pos]
    exact one _ (by rw [← hi₀]; exact f.monotone (Nat.zero_le _))
  · rcases (mem _).1 (Finset.orderEmbOfFin_mem T rfl i) with h | h
    · rw [h]; exact ⟨le_rfl, by linarith⟩
    · exact h.2
  · rw [show {j | f i ≤ f j} = {j | i ≤ j} from Set.ext fun j => f.le_iff_le, AuxStruct177.aux_le_lem_9472]
    simp [Q]
  · by_cases hi : (i : ℕ) + 1 < T.card
    exacts [⟨f i, f ⟨i + 1, hi⟩, .inl (by simp [Q, hi, AuxStruct177.finsetSumDef_46])⟩,
      ⟨f i, f i, .inr (by simp [Q, hi, AuxStruct177.finsetSumDef_46])⟩]
theorem aux_lem_7012 (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') (ϱ : ℕ) (e : aux_sym_10033.AuxNs66 M)
    (h₁ : aux_sym_6440.AuxNs5301 e.z e.z' α) (h₂ : aux_sym_6440.AuxNs5301 e.z e.z' α') {Γ : Set ℝ}
    (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (AuxStruct121 e α α' ϱ Γ I) := by
  obtain ⟨F, hF, h_step_49295⟩ := finset_eq_lem_80 e
  obtain ⟨q, hq, one, mul, aux_sym_472, comm⟩ := aux_le_lem_8238 p h ϱ
  obtain ⟨N, G, t, h_step_36703, h_step_14847, aux_sym_8983, h_step_14408⟩ :=
    aux_le_lem_4765 (ϱ := (ϱ : ℝ)) (Nat.cast_nonneg _) one mul hΓ
  have hc : ∀ k l, Commute (F.pr k) (G.pr l) := fun k l => by
    have hu := comm e _ h₁ h₂ (h_step_49295 k)
    obtain ⟨s, s', hl | hl⟩ := h_step_14408 l <;> rw [hl]
    exacts [(hu s).sub_right (hu s'), hu s]
  have hG : ∀ x, aux_sym_6440.AuxNs5301 α α' x → ∀ s l, (x.step s).AuxNs99 (G.pr l).1 := fun x hx s l => by
    obtain ⟨r, r', hl | hl⟩ := h_step_14408 l <;> rw [hl]
    exacts [aux_lem_12933 (aux_sym_472 x hx r s) (aux_sym_472 x hx r' s), aux_sym_472 x hx r s]
  have hle : ∀ s, (F.aux_decl_100 G hc).E {k | s ≤ t k.2} ≤ (α.aux_decl_133 ϱ).step s := fun s =>
    (AuxStruct177.aux_eq_lem_13547 F G hc {i | s ≤ t i}).trans_le (G.aux_sym_5133 fun i hi =>
      ((AuxStruct177.aux_le_lem_7464 (F := G) (B := {j | t i ≤ t j}) fun j hj => by
        rw [Set.mem_singleton_iff.1 hj]; exact le_refl (t i)).trans_eq
        ((congrArg (AuxStruct26.Sub.linearMapDef_4 · ⊤) (aux_sym_8983 i)).trans (hq _))).trans ((α.aux_decl_133 ϱ).anti hi))
  refine ⟨Finset.Icc (-e.R : ℤ) e.R × Fin N, inferInstance, ⟨{
    toAuxStruct177 := F.aux_decl_100 G hc
    m := fun k => k.1
    a := fun k => t k.2
    aux_sym_2600 := fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2)
    aux_sym_2764 := fun k => h_step_36703 k.2
    aux_sym_9942 := fun k => (AuxStruct177.aux_eq_lem_11332 F G hc {x | (x : ℤ) = k.1}).trans
      ((congrArg F.E (Set.ext fun x => Subtype.ext_iff.symm)).trans (hF k.1))
    aux_sym_10934 := fun n S hS =>
      (congrArg (S.linearMapDef_4 · ≤ S) (AuxStruct177.aux_eq_lem_5552 F G hc {x | (x : ℤ) = n})).mpr
      (aux_iff_lem_403.1 (AuxStruct177.aux_lem_16376 F (h_step_49295 · S hS) _))
    le := hle
    good := fun s hs => (hle s).antisymm (by
      show _ ≤ (F.aux_decl_100 G hc).E {q | q.2 ∈ {i | s ≤ t i}}
      rw [AuxStruct177.aux_eq_lem_13547, aux_sym_6440.aux_sym_7525, NNReal.coe_natCast]
      split_ifs with h₃ h₄
      · exact (G.aux_eq_lem_3206 (A := {i | s ≤ t i}) fun i => h₃.trans (h_step_36703 i).1).ge
      · obtain ⟨i, rfl⟩ := h_step_14847 s ⟨hs, (not_le.1 h₃).le, h₄⟩
        rw [AuxStruct177.E, aux_sym_8983, hq, aux_sym_6440.aux_sym_7525, NNReal.coe_natCast, if_neg h₃, if_pos h₄]
      · exact bot_le)
    aux_sym_940 := fun x hx hx' s A =>
      AuxStruct177.aux_lem_16376 _ (fun k => aux_lem_23655 (h_step_49295 k.1 _ (hx s)) (hG x hx' s k.2)) A }⟩⟩
end aux_sym_4249.aux_sym_1256.AuxNs304
