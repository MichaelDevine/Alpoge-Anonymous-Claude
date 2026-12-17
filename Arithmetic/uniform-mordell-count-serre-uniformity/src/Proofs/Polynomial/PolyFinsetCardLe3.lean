module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler7

@[expose] public section

namespace AuxNs3019.AuxNs4487

open Polynomial

section Counting

variable {α β : Type*}

private theorem aux_le_lem_1272 (f : α → β) {s : Set α} {A : Set β} {a b : ℕ}
    (hs : ∀ z ∈ s, f z ∈ A) (hA : A.encard ≤ a) (hb : ∀ c ∈ A, {z ∈ s | f z = c}.encard ≤ b) :
    s.encard ≤ (a * b : ℕ) := by
  have hfin : A.Finite := Set.finite_of_encard_le_coe hA
  have hcard : (hfin.toFinset.card : ℕ∞) ≤ a := hfin.encard_eq_coe_toFinset_card ▸ hA
  calc s.encard ≤ (⋃ c ∈ hfin.toFinset, {z ∈ s | f z = c}).encard := by
        exact Set.encard_le_encard fun z hz =>
          Set.mem_iUnion₂.mpr ⟨f z, hfin.mem_toFinset.mpr (hs z hz), hz, rfl⟩
    _ ≤ ∑ c ∈ hfin.toFinset, {z ∈ s | f z = c}.encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ _c ∈ hfin.toFinset, (b : ℕ∞) :=
        Finset.sum_le_sum fun c hc => hb c (by simpa using hc)
    _ ≤ (a * b : ℕ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
        gcongr

end Counting

variable {F : Type} [Field F]

private def polyDef_79 (G : F[X][X]) : Set (F × F) :=
  {z | G.evalEval z.1 z.2 = 0 ∧ ¬ polyDef_162 G z.1}

private def polyDef_211 (G : F[X][X]) (p : F × F) : Set (F × F) :=
  {z | G.evalEval z.1 z.2 = 0 ∧ (G.evalEval z.1 p.2 = 0 ∨ G.evalEval p.1 z.2 = 0)}

variable {G : F[X][X]} {n : ℕ}

private theorem aux_le_lem_5158 (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (s : Set (F × F)) (hs : ∀ z ∈ s, G.evalEval z.1 z.2 = 0) (c : F) :
    {z ∈ s | z.1 = c}.encard ≤ n := by
  refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le (fun y => (c, y)) _).trans (hx c))
  rintro ⟨x, y⟩ ⟨hz, rfl⟩
  exact ⟨y, hs _ hz, rfl⟩

private theorem aux_le_lem_9897 (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n)
    (s : Set (F × F)) (hs : ∀ z ∈ s, G.evalEval z.1 z.2 = 0) (c : F) :
    {z ∈ s | z.2 = c}.encard ≤ n := by
  refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le (fun x => (x, c)) _).trans (hy c))
  rintro ⟨x, y⟩ ⟨hz, rfl⟩
  exact ⟨x, hs _ hz, rfl⟩

private theorem aux_le_lem_1273
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (h_step_21078 : {x : F | ¬ polyDef_162 G x}.encard ≤ (3 * n ^ 2 : ℕ)) :
    (polyDef_79 G).encard ≤ (3 * n ^ 3 : ℕ) := by
  have := aux_le_lem_1272 Prod.fst (fun z hz => hz.2) h_step_21078 fun c _ =>
    aux_le_lem_5158 hx (polyDef_79 G) (fun z hz => hz.1) c
  rwa [show 3 * n ^ 2 * n = 3 * n ^ 3 by ring] at this

private theorem aux_le_lem_4878
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n) (p : F × F) :
    (polyDef_211 G p).encard ≤ (2 * n ^ 2 : ℕ) := by
  let s₁ : Set (F × F) := {z | G.evalEval z.1 z.2 = 0 ∧ G.evalEval z.1 p.2 = 0}
  let s₂ : Set (F × F) := {z | G.evalEval z.1 z.2 = 0 ∧ G.evalEval p.1 z.2 = 0}
  have h₁ : s₁.encard ≤ (n * n : ℕ) :=
    aux_le_lem_1272 Prod.fst (A := {x | G.evalEval x p.2 = 0}) (fun z hz => hz.2)
      (hy p.2) fun c _ => aux_le_lem_5158 hx s₁ (fun z hz => hz.1) c
  have h₂ : s₂.encard ≤ (n * n : ℕ) :=
    aux_le_lem_1272 Prod.snd (A := {y | G.evalEval p.1 y = 0}) (fun z hz => hz.2)
      (hx p.1) fun c _ => aux_le_lem_9897 hy s₂ (fun z hz => hz.1) c
  calc (polyDef_211 G p).encard = (s₁ ∪ s₂).encard := by
        congr 1
        ext z
        simp only [polyDef_211, s₁, s₂, Set.mem_union, Set.mem_ofPred_eq, and_or_left]
    _ ≤ s₁.encard + s₂.encard := Set.encard_union_le _ _
    _ ≤ (n * n : ℕ) + (n * n : ℕ) := add_le_add h₁ h₂
    _ = (2 * n ^ 2 : ℕ) := by push_cast; ring

private theorem i_union_le_lem_4
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n)
    (h_step_21078 : {x : F | ¬ polyDef_162 G x}.encard ≤ (3 * n ^ 2 : ℕ)) {j : ℕ} (p : Fin j → F × F) :
    (polyDef_79 G ∪ ⋃ i, polyDef_211 G (p i)).encard ≤ (3 * n ^ 3 + j * (2 * n ^ 2) : ℕ) := by
  calc _ ≤ (polyDef_79 G).encard + (⋃ i, polyDef_211 G (p i)).encard :=
        Set.encard_union_le _ _
    _ ≤ (3 * n ^ 3 : ℕ) + ∑ _i : Fin j, ((2 * n ^ 2 : ℕ) : ℕ∞) :=
        add_le_add (aux_le_lem_1273 hx h_step_21078) <| (Set.encard_iUnion_le_of_fintype _).trans
          (Finset.sum_le_sum fun i _ => aux_le_lem_4878 hx hy (p i))
    _ = (3 * n ^ 3 + j * (2 * n ^ 2) : ℕ) := by simp

private theorem of_i_union_lem_2 {j : ℕ} {p : Fin j → F × F} (hp : AuxNs3128 G p) {z : F × F}
    (hz : G.evalEval z.1 z.2 = 0) (h_step_27280 : z ∉ polyDef_79 G ∪ ⋃ i, polyDef_211 G (p i)) :
    AuxNs3128 G (Fin.snoc (α := fun _ => F × F) p z) := by
  simp only [Set.mem_union, Set.mem_iUnion, polyDef_79, polyDef_211, Set.mem_ofPred_eq,
    not_or, not_exists, hz, true_and, not_not] at h_step_27280
  obtain ⟨h_step_32982, h_step_54397⟩ := h_step_27280
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using ⟨hz, h_step_32982⟩
    | cast i => simpa using hp.1 i
  · induction i using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl hik
      | cast k => simpa using (h_step_54397 k).1
    | cast i =>
      induction k using Fin.lastCases with
      | last => simpa using (h_step_54397 i).2
      | cast k => simpa using hp.2 i k fun h => hik (by rw [h])

private theorem aux_le_lem_4295 {T : Set (F × F)} {m : ℕ}
    (hx : ∀ x : F, {y : F | G.evalEval x y = 0}.encard ≤ n)
    (hy : ∀ y : F, {x : F | G.evalEval x y = 0}.encard ≤ n)
    (h_step_21078 : {x : F | ¬ polyDef_162 G x}.encard ≤ (3 * n ^ 2 : ℕ))
    (hT : ∀ p ∈ T, G.evalEval p.1 p.2 = 0)
    (hcard : ((3 * n ^ 3 + m * (2 * n ^ 2) : ℕ) : ℕ∞) < T.encard) :
    ∀ j ≤ m, ∃ p : Fin j → F × F, (∀ i, p i ∈ T) ∧ AuxNs3128 G p := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ j ih =>
    intro hj
    obtain ⟨p, hpT, hp⟩ := ih (by omega)
    have hlt : (polyDef_79 G ∪ ⋃ i, polyDef_211 G (p i)).encard < T.encard := by
      refine (i_union_le_lem_4 hx hy h_step_21078 p).trans_lt (lt_of_le_of_lt ?_ hcard)
      gcongr
      omega
    obtain ⟨z, h_step_36618, h_step_27280⟩ := Set.not_subset.mp fun h => (Set.encard_le_encard h).not_gt hlt
    refine ⟨Fin.snoc (α := fun _ => F × F) p z, fun i => ?_, of_i_union_lem_2 hp (hT z h_step_36618) h_step_27280⟩
    induction i using Fin.lastCases with
    | last => simpa using h_step_36618
    | cast i => simpa using hpT i

theorem aux_lem_6532 : auxDef_4176 := by
  intro h_step_43326 n d U hU F _ _ G T hd hG h2 hn hT hsq
  obtain ⟨hx, hy, h_step_21078⟩ := h_step_43326 F G n hG h2 hn
  by_cases hcard : T.encard ≤ (3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) : ℕ)
  · exact hcard.trans (by unfold auxDef_11596; exact_mod_cast Nat.le_add_right _ U)
  obtain ⟨p, hpT, hp⟩ := aux_le_lem_4295 hx hy h_step_21078 hT (not_le.mp hcard) _ le_rfl
  set R := polyDef_79 G ∪ ⋃ i, polyDef_211 G (p i)
  have hS : T \ R ⊆ {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
      ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2} := by
    rintro z ⟨h_step_36618, h_step_27280⟩
    have hz := hT z h_step_36618
    simp only [R, Set.mem_union, Set.mem_iUnion, polyDef_79, polyDef_211, Set.mem_ofPred_eq,
      not_or, not_exists, hz, true_and, not_not] at h_step_27280
    obtain ⟨h_step_32982, h_step_54397⟩ := h_step_27280
    refine ⟨hz, ?_, ?_⟩
    · have := h_step_32982.2.aeval_derivative_ne_zero (x := z.2)
        (by rwa [coe_aeval_eq_eval, map_evalRingHom_eval])
      rwa [coe_aeval_eq_eval, derivative_map, map_evalRingHom_eval] at this
    · obtain ⟨q, hq⟩ := Finset.isSquare_prod (s := Finset.univ) _ fun i _ => hsq z h_step_36618 (p i) (hpT i)
      have aux_sym_8036 : ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (sub_ne_zero.mpr ?_)
          (sub_ne_zero.mpr ?_)
        · rintro h
          exact (h_step_54397 i).2 (h ▸ hz)
        · rintro h
          exact (h_step_54397 i).1 (h ▸ hz)
      refine ⟨q, fun h0 => aux_sym_8036 (by rw [hq, h0, mul_zero]), by rw [hq, sq]⟩
  calc T.encard ≤ (R ∪ T \ R).encard := Set.encard_le_encard (by simp)
    _ ≤ R.encard + (T \ R).encard := Set.encard_union_le _ _
    _ ≤ (3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) : ℕ) + U :=
        add_le_add (i_union_le_lem_4 hx hy h_step_21078 p)
          ((Set.encard_le_encard hS).trans (hU F G p hd hG h2 hn hp))
    _ = auxDef_11596 n U := by unfold auxDef_11596; push_cast; ring

end AuxNs3019.AuxNs4487
