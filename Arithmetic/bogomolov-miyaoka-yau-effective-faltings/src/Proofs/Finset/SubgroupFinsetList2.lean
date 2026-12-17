import Proofs.General.AuxLemmas866
import Proofs.Finset.FinsetListEq

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open aux_sym_5167.aux_sym_7962.Order Equiv FinsetListNs2

variable {d : ℕ} {V : Type} [DecidableEq V]

section Cut
variable [Fintype V] {a b : Fin (d + 2)}

private def listDef_24 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2))) (w : V) (t : Order.aux_sym_348 (d + 2)) :
    List (Fin (d + 2)) :=
  aux_sym_1319 (aux_sym_310 E w (ψ t))

private def listDef_17 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2))) :
    List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2)) → List (Fin (d + 2))
  | [] => []
  | (w, t, x) :: s => listDef_17 E ψ s ++ listDef_24 E ψ w t ++ [x]

private def listDef_42 (ε : Fin (d + 2) → Sym2 V) (v : V) : V → List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2)) → Prop
  | w, [] => w = v
  | w, (w₀, t₀, x) :: s => w = aux_sym_159 (ε x) (auxDef_106 ε w₀ t₀) ∧ listDef_42 ε v w₀ s

private def AuxNs435 (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.aux_sym_348 (d + 2))
    (s : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))) (w : V) (t : Order.aux_sym_348 (d + 2)) : Prop :=
  t ∈ aux_sym_60 {a, b} ∧ (∀ e ∈ s, e.2.1 ∈ aux_sym_60 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) ∧ listDef_42 ε v w s ∧
    auxDef_106 ε v g = auxDef_106 ε w t

private def listDef_77 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2))) (v : V) (g : Order.aux_sym_348 (d + 2))
    (s : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))) (w : V) (t : Order.aux_sym_348 (d + 2)) : Prop :=
  aux_sym_310 E v (ψ g) = aux_sym_133 (listDef_17 E ψ s ++ listDef_24 E ψ w t) ∧ aux_sym_22 (listDef_17 E ψ s ++ listDef_24 E ψ w t)

private def listDef_91 (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) : V → List (Fin (d + 2)) → ℤ
  | _, [] => 0
  | v, i :: l => (if i = a ∨ i = b then u (aux_sym_159 (ε i) v) - u v else 0) + listDef_91 a b ε u (aux_sym_159 (ε i) v) l

private def auxDef_2174 (a b : Fin (d + 2)) (ε E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2))) : Prop :=
  (∀ w g, auxDef_106 E w (ψ g) = auxDef_106 ε w g) ∧ (∀ t ∈ aux_sym_60 {a, b}, ψ t ∈ aux_sym_60 {a, b}) ∧
    (∀ x, x ≠ a → x ≠ b → ψ (gen x) = gen x ∧ E x = ε x) ∧
    ∀ w, ∀ t ∈ aux_sym_60 {a, b}, (aux_sym_310 E w (ψ t) = 1 ↔ aux_sym_310 ε w t = 1)

private def optionDef_57 (a b : Fin (d + 2)) (o : Option (Fin (d + 2))) : Prop := ∀ x, o = some x → x ≠ a ∧ x ≠ b

private def optionDef_60 (a b : Fin (d + 2)) (o o' : Option (Fin (d + 2))) : Prop :=
  (o = o' ∧ optionDef_57 a b o) ∨ ∃ p q, o = some p ∧ o' = some q ∧ (p = a ∨ p = b) ∧ (q = a ∨ q = b)

omit [Fintype V] in
private lemma aux_lem_16263 (ε : Fin (d + 2) → Sym2 V) : auxDef_2174 a b ε ε 1 :=
  ⟨fun _ _ => rfl, fun _ ht => ht, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩

omit [Fintype V] in
private lemma eq_of_list_lem_137 (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2)))
    (s : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))) : (listDef_17 E ψ s).getLast? = s.head?.map fun e => e.2.2 := by
  cases s with
  | nil => rfl
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [listDef_17]

omit [Fintype V] in
private lemma iff_of_list_lem (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2)))
    (s : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))) : listDef_17 E ψ s = [] ↔ s = [] := by
  cases s with
  | nil => simp [listDef_17]
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [listDef_17]

omit [Fintype V] in
private lemma aux_eq_lem_12324 (hN : AuxNs40) (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2))) (w : V)
    (t : Order.aux_sym_348 (d + 2)) : aux_sym_133 (listDef_24 E ψ w t) = aux_sym_310 E w (ψ t) :=
  (aux_eq_lem_12661 hN _).2

private lemma aux_sym_7345 (hw : cardDef_3) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.aux_sym_348 (d + 2))}
    (hc : auxDef_2174 a b ε E ψ) {w : V} {t : Order.aux_sym_348 (d + 2)} (ht : t ∈ aux_sym_60 {a, b}) :
    ∀ x ∈ listDef_24 E ψ w t, x = a ∨ x = b := by
  intro x hx
  have := (mem_of_finset_lem_7 hw E (v := w) (hc.2.1 t ht)).2 x hx
  simpa using this

omit [Fintype V] in
private lemma aux_iff_lem_1715 (hN : AuxNs40) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.aux_sym_348 (d + 2))}
    (hc : auxDef_2174 a b ε E ψ) {w : V} {t : Order.aux_sym_348 (d + 2)} (ht : t ∈ aux_sym_60 {a, b}) :
    listDef_24 E ψ w t = [] ↔ aux_sym_310 ε w t = 1 := by
  rw [← hc.2.2.2 w t ht]
  constructor
  · intro h
    rw [← aux_eq_lem_12324 hN E ψ w t, h]
    simp [aux_sym_133]
  · intro h
    simp only [listDef_24, h, aux_eq_lem_7467 hN]

private lemma finset_mem_lem_9 {i : Fin (d + 2)} (hi : i = a ∨ i = b) : gen i ∈ aux_sym_60 ({a, b} : Finset (Fin (d + 2))) :=
  Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

omit [Fintype V] in
private lemma ne_of_list_lem_2 {E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.aux_sym_348 (d + 2))}
    {s : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))}
    (hs : ∀ e ∈ s, e.2.1 ∈ aux_sym_60 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) :
    ∀ x ∈ (listDef_17 E ψ s).getLast?, x ≠ a ∧ x ≠ b := by
  intro x hx
  rw [eq_of_list_lem_137] at hx
  cases s with
  | nil => simp at hx
  | cons e s =>
    simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (hs e (by simp)).2

private lemma of_list_lem_29 {P R : List (Fin (d + 2))} (h : aux_sym_22 (P ++ R)) : aux_sym_22 P :=
  (List.isChain_append.mp h).1

private lemma of_list_lem_14 {P R : List (Fin (d + 2))} (hP : aux_sym_22 P)
    (h_step_24241 : ∀ x ∈ P.getLast?, x ≠ a ∧ x ≠ b) (hR : aux_sym_22 R) (h_step_35006 : ∀ y ∈ R, y = a ∨ y = b) : aux_sym_22 (P ++ R) := by
  refine List.isChain_append.mpr ⟨hP, hR, fun x hx y hy => ?_⟩
  have h1 := h_step_24241 x hx
  have h2 := h_step_35006 y (List.mem_of_mem_head? hy)
  rcases h2 with rfl | rfl
  · exact h1.1
  · exact h1.2

section AuxNs1675
variable (hN : AuxNs40) (hw : cardDef_3) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.aux_sym_348 (d + 2))}
  (hc : auxDef_2174 a b ε E ψ) {v : V} {g : Order.aux_sym_348 (d + 2)} {s : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))}
  {w : V} {t : Order.aux_sym_348 (d + 2)} (hB : AuxNs435 a b ε v g s w t) (hG : listDef_77 E ψ v g s w t) {i : Fin (d + 2)}
include hN hw hc hB hG

private lemma aux_lem_10793 (hi : i = a ∨ i = b) : listDef_77 E ψ v (g * gen i) s w (t * gen i) := by
  have hd : auxDef_106 E v (ψ g) = auxDef_106 E w (ψ t) := by rw [hc.1, hc.1, hB.2.2.2]
  have ht' : t * gen i ∈ aux_sym_60 {a, b} := mul_mem hB.1 (finset_mem_lem_9 hi)
  refine ⟨?_, ?_⟩
  · rw [eq_of_list_lem_117, aux_eq_lem_12324 hN, map_mul, map_mul, aux_sym_754 hw, aux_sym_754 hw, hG.1, eq_of_list_lem_117, aux_eq_lem_12324 hN, hd,
      mul_assoc]
  · exact of_list_lem_14 (of_list_lem_29 hG.2) (ne_of_list_lem_2 hB.2.1) (aux_eq_lem_12661 hN _).1 (aux_sym_7345 hw hc ht')

omit hN in
private lemma aux_lem_12038 (hia : i ≠ a) (hib : i ≠ b) (hy : auxDef_106 ε w t ∉ ε i) : listDef_77 E ψ v (g * gen i) s w t := by
  have hψ := hc.2.2.1 i hia hib
  refine ⟨?_, hG.2⟩
  rw [map_mul, aux_sym_754 hw, hψ.1, aux_eq_lem_13453 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_right_of_eq_false _ _ (eq_false hy), mul_one, hG.1]

private lemma aux_lem_28380 (hia : i ≠ a) (hib : i ≠ b) (hy : auxDef_106 ε w t ∈ ε i)
    (hn : ¬(aux_sym_310 ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i)) :
    listDef_77 E ψ v (g * gen i) ((w, t, i) :: s) (aux_sym_159 (ε i) (auxDef_106 ε w t)) 1 := by
  have hψ := hc.2.2.1 i hia hib
  have h_step_51918 : listDef_24 E ψ (aux_sym_159 (ε i) (auxDef_106 ε w t)) 1 = [] := by
    simp only [listDef_24, map_one, aux_sym_2978 hw, aux_eq_lem_7467 hN]
  have hL : listDef_17 E ψ ((w, t, i) :: s) ++ listDef_24 E ψ (aux_sym_159 (ε i) (auxDef_106 ε w t)) 1 =
      (listDef_17 E ψ s ++ listDef_24 E ψ w t) ++ [i] := by
    rw [h_step_51918, List.append_nil]
    rfl
  unfold listDef_77
  rw [hL]
  refine ⟨?_, ?_⟩
  · rw [map_mul, aux_sym_754 hw, hψ.1, aux_eq_lem_13453 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), hG.1, eq_of_list_lem_117 (_ ++ _)]
    simp [aux_sym_133]
  · refine List.isChain_append.mpr ⟨hG.2, List.isChain_singleton _, fun x hx y hy' => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy'
    subst hy'
    by_cases hr : listDef_24 E ψ w t = []
    · have h1 : aux_sym_310 ε w t = 1 := (aux_iff_lem_1715 hN hc hB.1).mp hr
      rw [hr, List.append_nil, eq_of_list_lem_137] at hx
      intro hxi
      subst hxi
      exact hn ⟨h1, hx⟩
    · rw [List.getLast?_append_of_ne_nil _ hr] at hx
      rcases aux_sym_7345 hw hc hB.1 x (List.mem_of_getLast? hx) with rfl | rfl
      · exact fun h => hia h.symm
      · exact fun h => hib h.symm

private lemma of_list_lem_44 (hia : i ≠ a) (hib : i ≠ b) (hy : auxDef_106 ε w t ∈ ε i) (h1 : aux_sym_310 ε w t = 1) {w₀ : V}
    {t₀ : Order.aux_sym_348 (d + 2)} {s₀ : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    listDef_77 E ψ v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  have hψ := hc.2.2.1 i hia hib
  have hr : listDef_24 E ψ w t = [] := (aux_iff_lem_1715 hN hc hB.1).mpr h1
  have aux_sym_4939 := hG.1
  have aux_sym_7803 := hG.2
  simp only [listDef_17, hr, List.append_nil] at aux_sym_4939 aux_sym_7803
  refine ⟨?_, of_list_lem_29 aux_sym_7803⟩
  rw [map_mul, aux_sym_754 hw, hψ.1, aux_eq_lem_13453 hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), aux_sym_4939, eq_of_list_lem_117 (_ ++ _)]
  simp [aux_sym_133, mul_assoc, aux_sym_2502]

end AuxNs1675

section h_step_34202
variable (hw : cardDef_3) {ε : Fin (d + 2) → Sym2 V} {v : V} {g : Order.aux_sym_348 (d + 2)}
  {s : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))} {w : V} {t : Order.aux_sym_348 (d + 2)} (hB : AuxNs435 a b ε v g s w t)
  {i : Fin (d + 2)}
include hw hB

private lemma aux_lem_28812 (hi : i = a ∨ i = b) : AuxNs435 a b ε v (g * gen i) s w (t * gen i) := by
  refine ⟨mul_mem hB.1 (finset_mem_lem_9 hi), hB.2.1, hB.2.2.1, ?_⟩
  rw [aux_sym_8793 hw, aux_sym_8793 hw, hB.2.2.2]

private lemma aux_lem_17672 (hy : auxDef_106 ε w t ∉ ε i) : AuxNs435 a b ε v (g * gen i) s w t := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
  rw [aux_sym_8793 hw, aux_eq_lem_13235 hw, hB.2.2.2, aux_eq_lem_7667 hy]

private lemma aux_lem_9086 (hia : i ≠ a) (hib : i ≠ b) :
    AuxNs435 a b ε v (g * gen i) ((w, t, i) :: s) (aux_sym_159 (ε i) (auxDef_106 ε w t)) 1 := by
  refine ⟨one_mem _, ?_, ⟨rfl, hB.2.2.1⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hB.1, hia, hib⟩
    · exact hB.2.1 e he
  · rw [aux_sym_8793 hw, aux_eq_lem_13235 hw, hB.2.2.2, aux_sym_4883 hw]

private lemma of_list_lem_60 (h1 : aux_sym_310 ε w t = 1) {w₀ : V} {t₀ : Order.aux_sym_348 (d + 2)}
    {s₀ : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    AuxNs435 a b ε v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  obtain ⟨hw0, hch⟩ := hB.2.2.1
  have he := hB.2.1 (w₀, t₀, i) (by simp)
  refine ⟨he.1, fun e aux_sym_7719 => hB.2.1 e (List.mem_cons_of_mem _ aux_sym_7719), hch, ?_⟩
  rw [aux_sym_8793 hw, aux_eq_lem_13235 hw, hB.2.2.2, aux_eq_lem_7855 hw ε h1, hw0, FinsetListNs2.aux_eq_lem_236]

end h_step_34202

private lemma aux_eq_lem_2348 {m n : ℤ} (h : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0)) :
    Int.sign m = Int.sign n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]
  · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]

private lemma eq_of_option_lem_86 (hab : (b : ℕ) = a + 1) {o o' r : Option (Fin (d + 2))} (h : optionDef_60 a b o o')
    (hr : optionDef_57 a b r) : aux_sym_302 o r = aux_sym_302 o' r := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases r with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := hr x rfl
    have h_step_18079 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have h_step_16346 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((x : ℕ) : ℤ) - (p : ℕ)) = Int.sign (((x : ℕ) : ℤ) - (q : ℕ))
    apply aux_eq_lem_2348
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma eq_of_option_lem_60 (hab : (b : ℕ) = a + 1) {o r r' : Option (Fin (d + 2))} (ho : optionDef_57 a b o)
    (h : optionDef_60 a b r r') : aux_sym_302 o r = aux_sym_302 o r' := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := ho x rfl
    have h_step_18079 : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have h_step_16346 : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((p : ℕ) : ℤ) - (x : ℕ)) = Int.sign (((q : ℕ) : ℤ) - (x : ℕ))
    apply aux_eq_lem_2348
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma eq_of_list_lem_72 (h_step_46061 : AuxNs364) (L : List (Fin (d + 2))) (i : Fin (d + 2)) :
    aux_sym_7863 (L ++ [i]) = aux_sym_7863 L + aux_sym_302 L.getLast? (some i) := by
  rw [(h_step_46061 (d + 2)).2.1 L [i]]
  rw [List.head?_cons, show aux_sym_7863 [i] = 0 from rfl, add_zero]

private lemma aux_lem_28345 (hN : AuxNs40) (hw : cardDef_3) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.aux_sym_348 (d + 2))} (hc : auxDef_2174 a b ε E ψ) {w : V} {t : Order.aux_sym_348 (d + 2)}
    (ht : t ∈ aux_sym_60 {a, b}) : optionDef_60 a b (listDef_24 ε 1 w t).head? (listDef_24 E ψ w t).head? := by
  by_cases h : aux_sym_310 ε w t = 1
  · rw [(aux_iff_lem_1715 hN (aux_lem_16263 ε) ht).mpr h, (aux_iff_lem_1715 hN hc ht).mpr h]
    exact Or.inl ⟨rfl, fun x hx => by cases hx⟩
  · rcases hr : listDef_24 ε 1 w t with _ | ⟨p, L⟩
    · exact absurd ((aux_iff_lem_1715 hN (aux_lem_16263 ε) ht).mp hr) h
    rcases hr' : listDef_24 E ψ w t with _ | ⟨q, L'⟩
    · exact absurd ((aux_iff_lem_1715 hN hc ht).mp hr') h
    refine Or.inr ⟨p, q, rfl, rfl, aux_sym_7345 hw (aux_lem_16263 ε) ht p (by rw [hr]; simp),
      aux_sym_7345 hw hc ht q (by rw [hr']; simp)⟩

private lemma of_list_lem_34 (hN : AuxNs40) (hw : cardDef_3) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.aux_sym_348 (d + 2))} (hc : auxDef_2174 a b ε E ψ) {v : V} {g : Order.aux_sym_348 (d + 2)}
    {s : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))} {w : V} {t : Order.aux_sym_348 (d + 2)} (hB : AuxNs435 a b ε v g s w t) :
    optionDef_60 a b (listDef_17 ε 1 s ++ listDef_24 ε 1 w t).getLast? (listDef_17 E ψ s ++ listDef_24 E ψ w t).getLast? := by
  have ht := hB.1
  by_cases h : aux_sym_310 ε w t = 1
  · rw [(aux_iff_lem_1715 hN (aux_lem_16263 ε) ht).mpr h, (aux_iff_lem_1715 hN hc ht).mpr h, List.append_nil,
      List.append_nil, eq_of_list_lem_137, eq_of_list_lem_137]
    refine Or.inl ⟨rfl, fun x hx => ?_⟩
    cases s with
    | nil => cases hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  · have h1 : listDef_24 ε 1 w t ≠ [] := fun h' => h ((aux_iff_lem_1715 hN (aux_lem_16263 ε) ht).mp h')
    have h2 : listDef_24 E ψ w t ≠ [] := fun h' => h ((aux_iff_lem_1715 hN hc ht).mp h')
    rw [List.getLast?_append_of_ne_nil _ h1, List.getLast?_append_of_ne_nil _ h2,
      List.getLast?_eq_some_getLast h1, List.getLast?_eq_some_getLast h2]
    exact Or.inr ⟨_, _, rfl, rfl, aux_sym_7345 hw (aux_lem_16263 ε) ht _ (List.getLast_mem h1),
      aux_sym_7345 hw hc ht _ (List.getLast_mem h2)⟩

private lemma eq_of_list_lem_127 (hw : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) (l m : List (Fin (d + 2))) (v : V) :
    listDef_91 a b ε u v (l ++ m) = listDef_91 a b ε u v l + listDef_91 a b ε u (auxDef_106 ε v (aux_sym_133 l)) m := by
  induction l generalizing v with
  | nil => simp [listDef_91, aux_sym_133, aux_sym_4883 hw]
  | cons i l ih =>
    rw [List.cons_append]
    simp only [listDef_91]
    rw [ih, aux_lem_4608, aux_sym_8793 hw, aux_eq_lem_13235 hw]
    ring

end Cut

section Main
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.aux_sym_348 (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

private lemma eq_of_list_lem_56 (h_step_46061 : AuxNs364) (hab : (b : ℕ) = a + 1) {L L' : List (Fin (d + 2))} {i : Fin (d + 2)}
    (h : optionDef_60 a b L.getLast? L'.getLast?) (hia : i ≠ a) (hib : i ≠ b) :
    aux_sym_7863 (L' ++ [i]) - aux_sym_7863 (L ++ [i]) = aux_sym_7863 L' - aux_sym_7863 L := by
  rw [eq_of_list_lem_72 h_step_46061, eq_of_list_lem_72 h_step_46061,
    eq_of_option_lem_86 hab h (fun x hx => by cases hx; exact ⟨hia, hib⟩)]
  ring

private lemma of_list_lem_7 (hN : AuxNs40) (hw : cardDef_3) (h_step_46061 : AuxNs364) (hab : (b : ℕ) = a + 1)
    (hc : auxDef_2174 a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ aux_sym_60 {a, b}, aux_decl_501 (aux_sym_310 ε' w (φ t)) = aux_decl_501 (aux_sym_310 ε w t) + u (auxDef_106 ε w t) - u w)
    {v : V} {g : Order.aux_sym_348 (d + 2)} {s : List (V × Order.aux_sym_348 (d + 2) × Fin (d + 2))} {w : V}
    {t : Order.aux_sym_348 (d + 2)} (hB : AuxNs435 a b ε v g s w t) {i : Fin (d + 2)} (hi : i = a ∨ i = b) :
    aux_sym_7863 (listDef_17 ε' φ s ++ listDef_24 ε' φ w (t * gen i)) - aux_sym_7863 (listDef_17 ε 1 s ++ listDef_24 ε 1 w (t * gen i)) =
      aux_sym_7863 (listDef_17 ε' φ s ++ listDef_24 ε' φ w t) - aux_sym_7863 (listDef_17 ε 1 s ++ listDef_24 ε 1 w t) +
        (u (aux_sym_159 (ε i) (auxDef_106 ε w t)) - u (auxDef_106 ε w t)) := by
  have hout : optionDef_57 a b (listDef_17 ε 1 s).getLast? := by
    rw [eq_of_list_lem_137]
    intro x hx
    cases s with
    | nil => simp at hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  have hti : t * gen i ∈ aux_sym_60 {a, b} :=
    mul_mem hB.1 (Subgroup.subset_closure ⟨i, by rcases hi with rfl | rfl <;> simp, rfl⟩)
  have hl : (listDef_17 ε' φ s).getLast? = (listDef_17 ε 1 s).getLast? := by rw [eq_of_list_lem_137, eq_of_list_lem_137]
  have aux_sym_799 : ∀ t', aux_sym_7863 (listDef_24 ε 1 w t') = aux_decl_501 (aux_sym_310 ε w t') := fun t' => rfl
  have aux_sym_4050 : ∀ t', aux_sym_7863 (listDef_24 ε' φ w t') = aux_decl_501 (aux_sym_310 ε' w (φ t')) := fun t' => rfl
  have hsplit : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2))) (t' : Order.aux_sym_348 (d + 2)),
      aux_sym_7863 (listDef_17 E ψ s ++ listDef_24 E ψ w t') = aux_sym_7863 (listDef_17 E ψ s) + aux_sym_302 (listDef_17 E ψ s).getLast? (listDef_24 E ψ w t').head? +
        aux_sym_7863 (listDef_24 E ψ w t') := fun E ψ t' => (h_step_46061 (d + 2)).2.1 _ _
  rw [hsplit, hsplit, hsplit, hsplit, hl,
    ← eq_of_option_lem_60 hab hout (aux_lem_28345 hN hw hc hti), ← eq_of_option_lem_60 hab hout (aux_lem_28345 hN hw hc hB.1),
    aux_sym_799, aux_sym_799, aux_sym_4050, aux_sym_4050, hu w _ hti, hu w _ hB.1, aux_sym_8793 hw, aux_eq_lem_13235 hw]
  ring

private lemma aux_lem_28127 (hN : AuxNs40) (hw : cardDef_3) (h_step_46061 : AuxNs364) (hab : (b : ℕ) = a + 1)
    (hc : auxDef_2174 a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ aux_sym_60 {a, b}, aux_decl_501 (aux_sym_310 ε' w (φ t)) = aux_decl_501 (aux_sym_310 ε w t) + u (auxDef_106 ε w t) - u w)
    (v : V) (l : List (Fin (d + 2))) : ∃ s w t, AuxNs435 a b ε v (aux_sym_133 l) s w t ∧ listDef_77 ε 1 v (aux_sym_133 l) s w t ∧
      listDef_77 ε' φ v (aux_sym_133 l) s w t ∧
      aux_sym_7863 (listDef_17 ε' φ s ++ listDef_24 ε' φ w t) - aux_sym_7863 (listDef_17 ε 1 s ++ listDef_24 ε 1 w t) = listDef_91 a b ε u v l := by
  induction l using List.reverseRecOn with
  | nil =>
    have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2))), listDef_24 E ψ v 1 = [] := by
      intro E ψ
      simp [listDef_24, aux_sym_2978 hw, aux_eq_lem_7467 hN]
    refine ⟨[], v, 1, ⟨one_mem _, by simp, rfl, by simp [aux_sym_133]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [listDef_17, hr, aux_sym_133, aux_sym_2978 hw]
    · simp [listDef_17, hr, aux_sym_22]
    · simp [listDef_17, hr, aux_sym_133, aux_sym_2978 hw]
    · simp [listDef_17, hr, aux_sym_22]
    · simp [listDef_17, hr, listDef_91, aux_sym_7863]
  | append_singleton l i ih =>
    obtain ⟨s, w, t, hB, aux_sym_4939, aux_sym_7803, hT⟩ := ih
    have h_step_33896 : aux_sym_133 (l ++ [i]) = aux_sym_133 l * gen i := by rw [eq_of_list_lem_117]; simp [aux_sym_133]
    have h_step_21322 : listDef_91 a b ε u v (l ++ [i]) = listDef_91 a b ε u v l +
        (if i = a ∨ i = b then u (aux_sym_159 (ε i) (auxDef_106 ε w t)) - u (auxDef_106 ε w t) else 0) := by
      rw [eq_of_list_lem_127 hw, hB.2.2.2]
      simp [listDef_91]
    rw [h_step_33896, h_step_21322]
    by_cases hi : i = a ∨ i = b
    · refine ⟨s, w, t * gen i, aux_lem_28812 hw hB hi, aux_lem_10793 hN hw (aux_lem_16263 ε) hB aux_sym_4939 hi,
        aux_lem_10793 hN hw hc hB aux_sym_7803 hi, ?_⟩
      rw [of_list_lem_7 hN hw h_step_46061 hab hc u hu hB hi, hT]
      simp only [hi, ↓reduceIte]
    simp only [hi, ↓reduceIte, add_zero]
    have hia : i ≠ a := fun h => hi (Or.inl h)
    have hib : i ≠ b := fun h => hi (Or.inr h)
    by_cases hy : auxDef_106 ε w t ∈ ε i
    · by_cases hp : aux_sym_310 ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i
      · obtain ⟨h1, hs⟩ := hp
        cases s with
        | nil => simp at hs
        | cons e s₀ =>
          obtain ⟨w₀, t₀, x⟩ := e
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hs
          subst hs
          have hB' := of_list_lem_60 hw hB h1 rfl
          refine ⟨s₀, w₀, t₀, hB', of_list_lem_44 hN hw (aux_lem_16263 ε) hB aux_sym_4939 hia hib hy h1 rfl,
            of_list_lem_44 hN hw hc hB aux_sym_7803 hia hib hy h1 rfl, ?_⟩
          rw [← hT, listDef_17, listDef_17, (aux_iff_lem_1715 hN (aux_lem_16263 ε) hB.1).2 h1, (aux_iff_lem_1715 hN hc hB.1).2 h1,
            List.append_nil, List.append_nil, eq_of_list_lem_56 h_step_46061 hab (of_list_lem_34 hN hw hc hB') hia hib]
      · refine ⟨(w, t, i) :: s, aux_sym_159 (ε i) (auxDef_106 ε w t), 1, aux_lem_9086 hw hB hia hib,
          aux_lem_28380 hN hw (aux_lem_16263 ε) hB aux_sym_4939 hia hib hy hp, aux_lem_28380 hN hw hc hB aux_sym_7803 hia hib hy hp, ?_⟩
        have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2))) (w' : V), listDef_24 E ψ w' 1 = [] := by
          intro E ψ w'
          simp [listDef_24, aux_sym_2978 hw, aux_eq_lem_7467 hN]
        rw [← hT, listDef_17, listDef_17, hr, hr, List.append_nil, List.append_nil,
          eq_of_list_lem_56 h_step_46061 hab (of_list_lem_34 hN hw hc hB) hia hib]
    · exact ⟨s, w, t, aux_lem_17672 hw hB hy, aux_lem_12038 hw (aux_lem_16263 ε) hB aux_sym_4939 hia hib hy,
        aux_lem_12038 hw hc hB aux_sym_7803 hia hib hy, hT⟩

end Main

theorem aux_lem_21863 : auxDef_8838 := by
  intro hN h_step_46061 hS hw hSB d V _ _ ε a b φ ε' hφ hb ha ho
  obtain ⟨u, hu⟩ := hSB d V ε a b φ ε' hφ hb ha
  have hab : (b : ℕ) = a + 1 := hφ.1
  have h_step_29316 := aux_eq_lem_2576 hN hw hφ hb ha ho
  have hle : aux_sym_60 {a, b} ≤ (aux_sym_60 {a, b}).comap φ.toMonoidHom := by
    rw [aux_sym_60, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hga : gen a ∈ aux_sym_60 {a, b} := Subgroup.subset_closure ⟨a, by simp, rfl⟩
    have hgb : gen b ∈ aux_sym_60 {a, b} := Subgroup.subset_closure ⟨b, by simp, rfl⟩
    rcases hx with rfl | rfl
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.1]
      exact hgb
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.2.1]
      exact mul_mem (mul_mem hgb hga) hgb
  have hc : auxDef_2174 a b ε ε' φ :=
    ⟨h_step_29316, fun t ht => hle ht, fun x h1 h2 => ⟨hφ.2.2.2 x h1 h2, ho x h1 h2⟩, fun w t ht => (hu w t ht).2.1⟩
  have h_step_11964 : ∀ w, ∀ t ∈ aux_sym_60 {a, b}, aux_decl_501 (aux_sym_310 ε' w (φ t)) = aux_decl_501 (aux_sym_310 ε w t) + u (auxDef_106 ε w t) - u w :=
    fun w t ht => (hu w t ht).2.2
  have hD : ∀ v l, aux_decl_501 (aux_sym_310 ε' v (φ (aux_sym_133 l))) - aux_decl_501 (aux_sym_310 ε v (aux_sym_133 l)) = listDef_91 a b ε u v l := by
    intro v l
    obtain ⟨s, w, t, -, aux_sym_4939, aux_sym_7803, hT⟩ := aux_lem_28127 hN hw h_step_46061 hab hc u h_step_11964 v l
    have h1 := aux_sym_4939.1
    simp only [MulAut.one_apply] at h1
    rw [aux_sym_7803.1, h1, eq_of_list_lem_92 hN aux_sym_7803.2, eq_of_list_lem_92 hN aux_sym_4939.2, hT]
  have aux_sym_3753 : ∀ v g, (aux_sym_310 ε' v (φ g) = 1 ↔ aux_sym_310 ε v g = 1) := by
    intro v g
    obtain ⟨s, w, t, hB, aux_sym_4939, aux_sym_7803, -⟩ := aux_lem_28127 hN hw h_step_46061 hab hc u h_step_11964 v (aux_sym_1319 g)
    rw [(aux_eq_lem_12661 hN g).2] at hB aux_sym_4939 aux_sym_7803
    have key : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.aux_sym_348 (d + 2))), auxDef_2174 a b ε E ψ →
        listDef_77 E ψ v g s w t → (aux_sym_310 E v (ψ g) = 1 ↔ s = [] ∧ aux_sym_310 ε w t = 1) := by
      intro E ψ hc' hG
      rw [hG.1, ← iff_of_list_lem E ψ s, ← aux_iff_lem_1715 hN hc' hB.1, ← List.append_eq_nil_iff]
      exact ⟨eq_of_list_lem_6 hN hG.2, fun h => by rw [h]; simp [aux_sym_133]⟩
    have aux_sym_5336 := key ε 1 (aux_lem_16263 ε) aux_sym_4939
    simp only [MulAut.one_apply] at aux_sym_5336
    rw [key ε' φ hc aux_sym_7803, aux_sym_5336]
  refine ⟨?_, fun v g => ⟨h_step_29316 v g, aux_sym_3753 v g, fun h => ?_⟩⟩
  · rw [((hS (d + 2) a b).2 φ hφ).1 Finset.univ (fun _ => Finset.mem_univ _), Finset.map_univ_equiv]
  · have e1 : aux_sym_310 ε v h = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) (g⁻¹ * h) := by
      rw [← aux_sym_754 hw, mul_inv_cancel_left]
    have e2 : aux_sym_310 ε' v (φ h) = aux_sym_310 ε' v (φ g) * aux_sym_310 ε' (auxDef_106 ε v g) (φ (g⁻¹ * h)) := by
      rw [← h_step_29316 v g, ← aux_sym_754 hw, ← map_mul, mul_inv_cancel_left]
    have m1 : (aux_sym_310 ε v g)⁻¹ * aux_sym_310 ε v h = aux_sym_310 ε (auxDef_106 ε v g) (g⁻¹ * h) := by
      rw [e1, inv_mul_cancel_left]
    have aux_sym_1112 : (aux_sym_310 ε' v (φ g))⁻¹ * aux_sym_310 ε' v (φ h) = aux_sym_310 ε' (auxDef_106 ε v g) (φ (g⁻¹ * h)) := by
      rw [e2, inv_mul_cancel_left]
    unfold aux_decl_989
    rw [m1, aux_sym_1112]
    have Dg := hD v (aux_sym_1319 g)
    have aux_sym_9604 := hD (auxDef_106 ε v g) (aux_sym_1319 (g⁻¹ * h))
    have aux_sym_5554 := hD v (aux_sym_1319 g ++ aux_sym_1319 (g⁻¹ * h))
    rw [(aux_eq_lem_12661 hN g).2] at Dg
    rw [(aux_eq_lem_12661 hN (g⁻¹ * h)).2] at aux_sym_9604
    rw [eq_of_list_lem_127 hw, eq_of_list_lem_117, (aux_eq_lem_12661 hN g).2, (aux_eq_lem_12661 hN (g⁻¹ * h)).2, mul_inv_cancel_left] at aux_sym_5554
    linarith

end aux_sym_5167.aux_sym_7962.AuxNs102
