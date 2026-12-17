import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank11
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open aux_sym_10583.D aux_sym_10583.aux_sym_9015 Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω]
theorem aux_subset_lem_99 (dom : AuxNs3028) [IsAlgClosed Ω] {f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N} {j n : ℕ} {a : Fin N → Ω} (h : AuxNs149 f j n a) :
    range a ⊆ aux_decl_224 (range (aux_sym_1032 f j a n)) := by
  rintro _ ⟨l, rfl⟩; exact aux_sym_6566.2 (h.aux_sym_333.2 ▸ dom N _ Ω a h.aux_sym_333.1 l)
theorem aux_subset_lem_47 {ξ η aux_sym_444 η' : Fin N → Ω} (a : range ξ ⊆ aux_decl_224 (range aux_sym_444)) (b : range η ⊆ aux_decl_224 (range η')) :
    range (Sum.elim ξ η) ⊆ aux_decl_224 (range (Sum.elim aux_sym_444 η')) := by
  rw [Sum.elim_range, Sum.elim_range]
  exact union_subset (a.trans (aux_lem_29683 subset_union_left)) (b.trans (aux_lem_29683 subset_union_right))
theorem mem_of_intermediate_field_lem_6 (fix : auxDef_10392) [IsAlgClosed Ω] (F : IntermediateField aux_sym_7787 Ω) {g : AuxNs.aux_sym_328 aux_sym_7787 N} {x y : Fin N → Ω}
    (H : ∀ y', y' ≠ y → aux_sym_407 aux_sym_7787 (Sum.elim x y') = aux_sym_407 aux_sym_7787 (Sum.elim x y) → aux_sym_47 g y' ≠ aux_sym_47 g y) (m1 : ∀ l, x l ∈ F)
    (aux_sym_1112 : ∀ l, aux_sym_47 g y l ∈ F) {l} (al : IsAlgebraic F (y l)) : y l ∈ F := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 F).injective
  obtain ⟨u, hu⟩ := fix F Ω _ al fun τ => by_contra fun n => by
    obtain ⟨φ, hφ⟩ : ∃ φ : Ω →ₐ[aux_sym_7787] Ω, ∀ a, φ a = τ a := ⟨(τ.restrictScalars aux_sym_7787).toAlgHom, fun _ => rfl⟩
    have e : ∀ a ∈ F, φ a = a := fun a ha => (hφ a).trans (τ.commutes ⟨a, ha⟩)
    refine H (φ ∘ y) (fun k => n ((hφ _).symm.trans (congrFun k l))) ?_ (funext fun s => .trans ?_ (e _ (aux_sym_1112 s)))
    · rw [← aux_lem_29514 φ (Sum.elim x y), Sum.comp_elim, show φ ∘ x = x from funext fun s => e _ (m1 s)]
    · simp only [aux_sym_47, den, ← aux_eq_lem_1660, aeval_eq_of_mvpoly_lem_4, map_div₀]
  exact hu ▸ u.2
theorem aux_le_lem_341 (deg : auxDef_13858) (dom : AuxNs3028) (fix : auxDef_10392) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (f f' : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N)
    (j a : ℕ) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), 2 ≤ T → AuxNs6552 S T → AuxNs149 f j a ξ →
    AuxNs149 f' j a η → Top S (Sum.elim (aux_sym_1032 f j ξ a) (aux_sym_1032 f' j η a)) → N < aux_sym_332 aux_sym_7787 (Sum.elim (aux_sym_1032 f j ξ a) (aux_sym_1032 f' j η a)) →
    T ^ c < (aux_sym_333 f' j a).d → ∃ i < a, ∃ η' : Fin N → Ω, η' ≠ aux_sym_1032 f' j η i ∧
      aux_sym_407 aux_sym_7787 (Sum.elim (aux_sym_1032 f j ξ i) η') = aux_sym_407 aux_sym_7787 (Sum.elim (aux_sym_1032 f j ξ i) (aux_sym_1032 f' j η i)) ∧
      aux_sym_47 (f' (j + i)) η' = aux_sym_47 (f' (j + i)) (aux_sym_1032 f' j η i) := (deg N).imp fun c deg T S f f' j a Ω _ _ _ ξ η h d o o' t r lt => by
  by_contra! H
  have aux_sym_4537 : ∀ {x : Fin N → Ω} l, x l ∈ IntermediateField.adjoin aux_sym_7787 (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inr ⟨l, rfl⟩)
  have h_step_54966 : ∀ {x : Fin N → Ω} l, ξ l ∈ IntermediateField.adjoin aux_sym_7787 (range ξ ∪ range x) := fun l =>
    IntermediateField.subset_adjoin _ _ (.inl ⟨l, rfl⟩)
  have step : ∀ i < a, ∀ l, aux_sym_1032 f' j η i l ∈ IntermediateField.adjoin aux_sym_7787 (range ξ ∪ range (aux_sym_1032 f' j η (i + 1))) := by
    exact fun i hi l => mem_of_intermediate_field_lem_6 fix _ (H i hi) (aux_mem_lem_492 h_step_54966 f j i) aux_sym_4537 (IntermediateField.isAlgebraic_adjoin_iff.2
      (aux_sym_6566.1 (aux_lem_29683 subset_union_right (aux_sym_6566.2 (dom N _ Ω _ (o' i hi) l)))))
  have all : ∀ t ≤ a, ∀ l, η l ∈ IntermediateField.adjoin aux_sym_7787 (range ξ ∪ range (aux_sym_1032 f' j η t)) := fun t => by
    induction t with
    | zero => exact fun _ => aux_sym_4537
    | succ t ih => exact fun ht l => IntermediateField.adjoin_le_iff.2 (union_subset (range_subset_iff.2 h_step_54966)
        (range_subset_iff.2 (step t ht))) (ih (by omega) l)
  refine lt.not_ge (deg T S _ Ω (aux_sym_1032 f j ξ a) η (IntermediateField.adjoin aux_sym_7787 (range ξ)) h d o'.aux_sym_333.1 (o'.aux_sym_333.2 ▸ t)
    (aux_mem_lem_492 (fun l => IntermediateField.subset_adjoin _ _ (mem_range_self l)) f j a)
    (fun x hx => aux_sym_6566.1 (aux_subset_lem_82 (aux_subset_lem_99 dom o) (aux_lem_12645 hx))) ?_ ?_)
  · rw [o'.aux_sym_333.2, ← IntermediateField.adjoin_union]; exact all a le_rfl
  · rw [o'.aux_sym_333.2]
    by_contra! k
    refine r.not_ge ((aux_le_lem_6629 (z' := aux_sym_1032 f j ξ a) ?_).trans (by simpa using card_lem_15 (aux_sym_1032 f j ξ a)))
    rw [Sum.elim_range]
    exact union_subset (aux_lem_17425 _) (range_subset_iff.2 fun l => aux_sym_6566.2 (k l))
def rel (g : AuxNs.aux_sym_328 aux_sym_7787 N) (l : Fin N) : MvPolynomial ((Fin N ⊕ Fin N) ⊕ Fin N) aux_sym_7787 :=
  rename (Sum.inl ∘ Sum.inr) (aux_sym_1602 g l.succ) * rename Sum.inr (aux_sym_1602 g 0) -
    rename (Sum.inl ∘ Sum.inr) (aux_sym_1602 g 0) * rename Sum.inr (aux_sym_1602 g l.succ)
theorem aux_iff_lem_575 {g : AuxNs.aux_sym_328 aux_sym_7787 N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (a : den g (z ∘ Sum.inl ∘ Sum.inr) ≠ 0)
    (b : den g (z ∘ Sum.inr) ≠ 0) : (∀ l, aeval z (rel g l) = 0) ↔ aux_sym_47 g (z ∘ Sum.inl ∘ Sum.inr) = aux_sym_47 g (z ∘ Sum.inr) := by
  simp only [rel, map_sub, map_mul, aeval_rename, aux_eq_lem_1660, funext_iff, aux_sym_47, div_eq_div_iff a b, sub_eq_zero]
  exact forall_congr' fun l => Eq.congr_right (mul_comm _ _)
theorem aux_ne_zero_lem_344 {ι Ω' : Type} [Field Ω'] [Algebra aux_sym_7787 Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : aux_sym_407 aux_sym_7787 z' ≤ aux_sym_407 aux_sym_7787 z)
    (e : Fin N → ι) {g : AuxNs.aux_sym_328 aux_sym_7787 N} (k : den g (z ∘ e) ≠ 0) : den g (z' ∘ e) ≠ 0 := by
  rw [den, ← aux_eq_lem_1660, ← aeval_rename] at k ⊢
  exact fun n => k (h n)
theorem aux_lem_3807 {ι κ Ω' : Type} [Field Ω'] [Algebra aux_sym_7787 Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : aux_sym_407 aux_sym_7787 z' ≤ aux_sym_407 aux_sym_7787 z)
    (e : κ → ι) : aux_sym_407 aux_sym_7787 (z' ∘ e) ≤ aux_sym_407 aux_sym_7787 (z ∘ e) := fun q hq =>
  (aeval_rename e z q).symm.trans (h ((aeval_rename e z' q).trans hq))
theorem aux_subset_lem_129 (dom : AuxNs3028) [IsAlgClosed Ω] {g : AuxNs.aux_sym_328 aux_sym_7787 N} {z : (Fin N ⊕ Fin N) ⊕ Fin N → Ω} (b : den g (z ∘ Sum.inr) ≠ 0)
    (e : aux_sym_47 g (z ∘ Sum.inl ∘ Sum.inr) = aux_sym_47 g (z ∘ Sum.inr)) : range z ⊆ aux_decl_224 (range (z ∘ Sum.inl)) := by
  rintro _ ⟨i | l, rfl⟩
  · exact aux_lem_17425 _ ⟨i, rfl⟩
  · exact aux_subset_lem_82 (range_subset_iff.2 fun s => aux_lem_12645 (e ▸ aux_mem_lem_492 (a := z ∘ Sum.inl ∘ Sum.inr)
      (fun s => IntermediateField.subset_adjoin _ _ (mem_range_self (f := z ∘ Sum.inl) (.inr s))) (fun _ => g) 0 1 s)) (aux_sym_6566.2 (dom N g Ω _ b l))
theorem aux_lem_235 (int : mvpolyAevalEvalDef_3) (dom : AuxNs3028) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (g : AuxNs.aux_sym_328 aux_sym_7787 N) (Ω : Type)
    [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] (ξ η η' : Fin N → Ω) (q : aux_sym_3199 N), 2 ≤ T → AuxNs6552 S T →
    q.totalDegree + 2 * g.d ≤ T → Top S (Sum.elim ξ η) → den g η ≠ 0 → η' ≠ η →
    aux_sym_407 aux_sym_7787 (Sum.elim ξ η') = aux_sym_407 aux_sym_7787 (Sum.elim ξ η) → aux_sym_47 g η' = aux_sym_47 g η → aeval (Sum.elim ξ η) q ≠ 0 → ∃ ρ : aux_sym_3199 N,
      ρ.totalDegree ≤ T ^ c ∧ aeval (Sum.elim ξ η) ρ ≠ 0 ∧ ∀ a b, aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b) →
        eval (Sum.elim a b) ρ ≠ 0 → den g b ≠ 0 → ∃ b', b' ≠ b ∧ aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b') ∧
          eval (Sum.elim a b') q ≠ 0 ∧ den g b' ≠ 0 ∧ aux_sym_47 g b = aux_sym_47 g b' :=
  (int ((Fin N ⊕ Fin N) ⊕ Fin N) (Fin N ⊕ Fin N)).imp fun c int T S g Ω _ _ _ ξ η η' q h d dq t y ne i e n => by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  have y' : den g η' ≠ 0 := aux_ne_zero_lem_344 i.le Sum.inr y
  have ev : ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] (x y y' : Fin N → K), aeval (Sum.elim (Sum.elim x y) y')
      (rename (Sum.map Sum.inl id) q * rename Sum.inr (aux_sym_1602 g 0) * (X (.inr l) - X (.inl (.inr l)))) =
        aeval (Sum.elim x y') q * den g y' * (y' l - y l) := fun K _ _ x y y' => by
    simp [aeval_rename, Sum.elim_comp_map, aux_eq_lem_1660, den]
  have aux_sym_6612 := (aux_iff_lem_575 (z := Sum.elim (Sum.elim ξ η) η') y y').2 e.symm
  obtain ⟨ρ, r1, r2, aux_sym_1252⟩ := int T (rename Sum.inl '' S ∪ range (rel g)) Ω (Sum.elim (Sum.elim ξ η) η') Sum.inl _ h (by
      rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩)
      · exact (totalDegree_rename_le _ _).trans (d p hp)
      · exact (totalDegree_sub _ _).trans ((max_le (mvpoly_le_lem_37 (mvpoly_le_lem_146 _ _) (mvpoly_le_lem_146 _ _) _ _)
          (mvpoly_le_lem_37 (mvpoly_le_lem_146 _ _) (mvpoly_le_lem_146 _ _) _ _)).trans (by omega)))
    ⟨by rintro _ (⟨p, hp, rfl⟩ | ⟨s, rfl⟩); exacts [(aeval_rename _ _ _).trans (t.1 p hp), aux_sym_6612 s], fun Ω' _ _ _ z o k =>
      (aux_le_lem_6629 (aux_subset_lem_129 dom (aux_ne_zero_lem_344 k Sum.inr y') ((aux_iff_lem_575 (aux_ne_zero_lem_344 k (Sum.inl ∘ Sum.inr) y) (aux_ne_zero_lem_344 k Sum.inr y')).1
        fun s => o _ (.inr ⟨s, rfl⟩)))).trans ((t.2 Ω' _ (fun p hp => (aeval_rename _ _ _).symm.trans
          (o _ (.inl ⟨p, hp, rfl⟩))) (aux_lem_3807 k Sum.inl)).trans (aux_le_lem_6629 ((range_comp_subset_range Sum.inl (Sum.elim (Sum.elim ξ η) η')).trans (aux_lem_17425 _))))⟩
    (aux_subset_lem_129 dom (z := Sum.elim (Sum.elim ξ η) η') y' e.symm) (le_trans ((totalDegree_mul _ _).trans (add_le_add
      ((totalDegree_mul _ _).trans (add_le_add (totalDegree_rename_le _ q) ((totalDegree_rename_le _ _).trans (mvpoly_le_lem_146 g 0))))
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)))) (by have := g.d_pos; omega))
    ((ev Ω ξ η η').trans_ne (mul_ne_zero (mul_ne_zero (fun k => n (i.le k)) y') (sub_ne_zero.2 hl)))
  refine ⟨ρ, r1, r2, fun a b j k aux_sym_3338 => ?_⟩
  obtain ⟨O, r, P, m, e'⟩ := aux_lem_13450 j
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := aux_sym_1252 O r P m (by rwa [← e'] at k)
  have aux_sym_2634 := P.aux_sym_407 aux_sym_7014
  have aux_sym_10896 : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  rw [Sum.comp_elim, e'] at aux_sym_619 aux_sym_2634
  have aux_sym_6603 := (ev aux_sym_7787 a b (r ∘ η')).symm.trans_ne aux_sym_619
  have h_step_14060 := right_ne_zero_of_mul (left_ne_zero_of_mul aux_sym_6603)
  exact ⟨r ∘ η', fun k => right_ne_zero_of_mul aux_sym_6603 (by rw [k, sub_self]), i ▸ aux_sym_10896 ▸ P.aux_le_lem_2025 (fun s => m (.inl s)) fun s => aux_sym_7014 (.inr s),
    left_ne_zero_of_mul (left_ne_zero_of_mul aux_sym_6603), h_step_14060, (aux_iff_lem_575 (z := Sum.elim (Sum.elim a b) (r ∘ η')) aux_sym_3338 h_step_14060).1 fun s => aux_sym_2634 (aux_sym_6612 s)⟩

end aux_sym_10004.K
