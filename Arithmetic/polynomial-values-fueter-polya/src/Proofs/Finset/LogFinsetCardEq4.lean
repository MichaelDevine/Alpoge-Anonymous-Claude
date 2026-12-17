module

public import Proofs.Finset.FinsetOption2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4664
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]

theorem aux_eq_lem_5067 {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    AuxNs451 S fun z : W → Y × M => if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := AuxNs451.sum_lem_62 (X := fun _ : W => Y) q (fun _ _ => 1) fun (t : M) x => if j x = t then S x else 0
  convert h using 2 with z z
  · simp
  · rfl

theorem aux_ne_lem_139 {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p) (z : W → M) :
    finset_aux (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  have key : (∀ a ∈ univ.erase p, ∀ b ∈ univ.erase p, z a = z b) ↔ ∀ a, a ≠ p → z a = z u := by
    refine ⟨fun h a ha => h a (by simpa) u (by simpa), fun h a ha b hb => ?_⟩
    rw [h a (ne_of_mem_erase ha), h b (ne_of_mem_erase hb)]
  simp only [finset_aux, key]

variable (F : AuxStruct18 P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem log_card_le_of_finset_lem_24 (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => optionDef_27 q p y v) = Set.range (optionDef_142 b y)) :
    F.val (aux_sym_2072 (aux_sym_6806 (aux_sym_105 T u c) (finset_aux (A := J) (univ.erase o))) (optionDef_27 q p y)) ≤
      F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 q p y)) + F.g (optionDef_142 b y) * Real.log (Fintype.card J) := by
  refine (F.aux_sym_351 ..).trans (le_of_eq ?_)
  rw [F.log_card_eq_of_finset_lem_3, F.aux_eq_lem_2826 h]

theorem log_card_le_lem_7 :
    F.val (aux_sym_2072 (aux_decl_96 w T u c) (optionDef_27 q p y)) ≤
      F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 q p y)) + F.g (optionDef_142 q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.aux_sym_81 ((aux_eq_lem_5067 _ (fun z => (z (some (some u))).2) none).trans ?_) _)
    (log_card_le_of_finset_lem_24 F T u c y q p (some none) ?_)
  · refine AuxNs451.sub' (fun o a => o.elim ((a.1.1.1, (w a.2)⁻¹ • a.1.1.2), a.2) fun _ => a.1) fun z => ?_
    simp only [aux_sym_6806, aux_decl_96, aux_sym_105, aux_ne_lem_139 (u := some (some u)) (p := some none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, Option.some.injEq, eq_inv_smul_iff]
    by_cases h : (z (some (some u))).1.2 = (z none).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

theorem log_card_le_lem_113 (hG : AuxNs3684 G T u c) :
    F.val (aux_sym_2072 (aux_decl_96 w T u c) (optionDef_27 q p y)) ≤
      F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 q p y)) + F.g (optionDef_142 p y) * Real.log (Fintype.card J) := by
  choose r hT hc using hG
  refine le_trans (F.aux_sym_81 ((aux_eq_lem_5067 _ (fun z => (z (some (some u))).2) (some none)).trans ?_) _)
    (log_card_le_of_finset_lem_24 F T u c y q p none ?_)
  · refine AuxNs451.sub' (fun o a => o.elim a.1 fun o' => o'.elim ((a.1.1.1, w a.2 • a.1.1.2), a.2)
      fun v => ((r (w a.1.2) v a.1.1.1, a.1.1.2), a.1.2)) fun z => ?_
    simp only [aux_sym_6806, aux_decl_96, aux_sym_105, aux_ne_lem_139 (u := some (some u)) (p := none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, hc]
    by_cases h : (z (some (some u))).1.2 = (z (some none)).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, hT, smul_left_cancel_iff, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

end aux_sym_4249.AuxNs65.AuxNs4664
