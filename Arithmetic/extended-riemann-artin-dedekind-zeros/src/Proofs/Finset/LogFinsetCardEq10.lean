module

public import Proofs.Finset.FinsetOption4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4664
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]

theorem aux_eq_lem_5067 {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    AuxNs451 S fun z : W → Y × M =>
      if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := AuxNs451.sum_lem_62 (X := fun _ : W => Y) q (fun _ (_ : M) => (1 : ℚ))
    fun m x => if j x = m then S x else 0
  simp only [one_mul, sum_ite_eq, mem_univ, ite_true] at h
  exact h

theorem aux_ne_lem_139 {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p)
    (z : W → M) :
    finset_aux (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  simp only [finset_aux, mem_erase, mem_univ, and_true]
  congr 1
  exact propext ⟨fun h a ha => h a ha u hu, fun h a ha b hb => (h a ha).trans (h b hb).symm⟩

variable (F : AuxStruct18 P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem log_card_le_of_finset_lem_24 (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => optionDef_27 q p y v) = Set.range (optionDef_142 b y)) :
    F.val (aux_sym_2072 (aux_sym_6806 (aux_sym_105 T u c) (finset_aux (A := J) (univ.erase o))) (optionDef_27 q p y)) ≤
      F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 q p y)) + F.g (optionDef_142 b y) * Real.log (Fintype.card J) := by
  exact (F.aux_sym_351 _ _ _).trans (by rw [F.log_card_eq_of_finset_lem_3, F.aux_eq_lem_2826 h])

theorem log_card_le_lem_7 :
    F.val (aux_sym_2072 (aux_decl_96 w T u c) (optionDef_27 q p y)) ≤
      F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 q p y)) + F.g (optionDef_142 q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.aux_sym_81 (aux_eq_lem_5067 _ (fun z => (z (some (some u))).2) none) _) <| le_trans
    (F.aux_sym_81 (AuxNs451.sub' (fun a z => a.elim ((z.1.1.1, (w z.2)⁻¹ • z.1.1.2), z.2) fun _ => z.1) ?_) _)
    (log_card_le_of_finset_lem_24 F T u c y q p (some none) ?_)
  · intro z
    simp only [aux_decl_96, aux_sym_105, aux_sym_6806, aux_ne_lem_139 (u := some (some u)) (p := some none) (by simp),
      Option.forall, Option.elim, eq_inv_smul_iff, mul_ite, mul_one, mul_zero, ← ite_and]
    congr 1
    grind
  · ext; simp [Option.exists]

theorem log_card_le_lem_113 (hG : AuxNs3684 G T u c) :
    F.val (aux_sym_2072 (aux_decl_96 w T u c) (optionDef_27 q p y)) ≤
      F.val (aux_sym_2072 (aux_sym_105 T u c) (optionDef_27 q p y)) + F.g (optionDef_142 p y) * Real.log (Fintype.card J) := by
  choose r hr hc using hG
  refine le_trans (F.aux_sym_81 (aux_eq_lem_5067 _ (fun z => (z (some (some u))).2) (some none)) _) <| le_trans
    (F.aux_sym_81 (AuxNs451.sub' (fun a z => a.elim z.1 fun b => b.elim ((z.1.1.1, w z.2 • z.1.1.2), z.2)
      fun v => ((r (w z.1.2) v z.1.1.1, z.1.1.2), z.1.2)) ?_) _)
    (log_card_le_of_finset_lem_24 F T u c y q p none ?_)
  · intro z
    simp only [aux_decl_96, aux_sym_105, aux_sym_6806, aux_ne_lem_139 (u := some (some u)) (p := none) (by simp),
      Option.forall, Option.elim, hc, mul_ite, mul_one, mul_zero, ← ite_and]
    split_ifs with h1 h2 h2
    · exact (hr (w (z (some (some u))).1.2) _).symm.trans
        (congrArg T (funext fun v => by rw [h1.2.1 v]))
    all_goals grind [smul_left_cancel_iff]
  · ext; simp [Option.exists]

end aux_sym_4249.AuxNs65.AuxNs4664
