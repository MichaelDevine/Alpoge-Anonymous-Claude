import Proofs.Finset.FinsetListOption

noncomputable section
namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem aux_iff_lem_1815 {α : Type} (q : α → Prop) (a b : aux_sym_7815 α) : (a ⊓ b).AuxNs366 q ↔ a.AuxNs366 q ∧ b.AuxNs366 q := Iff.rfl

theorem aux_le_lem_5857 {α β : Type} (g : α → aux_sym_7815 β) (c : ℕ) (hg : ∀ a, aux_decl_877 (g a) ≤ c) (x : aux_sym_7815 α) :
    aux_decl_877 (x.aux_decl_5 g) ≤ c * aux_decl_877 x := by
  induction x with
  | atom a => simpa [aux_sym_7815.aux_decl_5, aux_decl_877] using hg a
  | sup x y ih ih' =>
    simp only [aux_sym_7815.aux_decl_5, aux_decl_877]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [aux_sym_7815.aux_decl_5, aux_decl_877]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'

theorem sum_eq_lem_429 {α : Type} (x₀ : aux_sym_7815 α) : ∀ l : List (aux_sym_7815 α), aux_decl_877 (aux_sym_7815.listDef_3 x₀ l) = aux_decl_877 x₀ + (l.map aux_decl_877).sum
  | [] => by simp [aux_sym_7815.listDef_3]
  | a :: l => by
    have ih := sum_eq_lem_429 x₀ l
    simp only [aux_sym_7815.listDef_3] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_decl_877, ih]
    omega

theorem sum_eq_lem_933 {α : Type} (x₀ : aux_sym_7815 α) : ∀ l : List (aux_sym_7815 α), aux_decl_877 (aux_sym_7815.listDef_6 x₀ l) = aux_decl_877 x₀ + (l.map aux_decl_877).sum
  | [] => by simp [aux_sym_7815.listDef_6]
  | a :: l => by
    have ih := sum_eq_lem_933 x₀ l
    simp only [aux_sym_7815.listDef_6] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_decl_877, ih]
    omega

theorem sum_eq_lem_174 {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => aux_sym_7815.atom (f b)).map aux_decl_877).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_eq_lem_174 f l, aux_decl_877]
    omega

section AuxStruct286
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : AuxStruct286) {V : Type} [Zero V]

theorem card_le_lem_178 : aux_decl_877 (G.AuxStruct286.M dep s : aux_sym_7815 (G.AuxNs470 dep V)) ≤ 2 * max (Fintype.card (G.aux_sym_788 dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.aux_sym_788 dep))
  rw [Finset.card_univ] at hlen
  unfold G.AuxStruct286.M
  split
  · simp only [aux_decl_877]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [sum_eq_lem_933, List.map_map]
    have h_step_55675 : (aux_decl_877 ∘ G.AuxStruct286.aux_sym_1920 dep s (V := V) : G.aux_sym_788 dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [h_step_55675, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : aux_decl_877 (G.AuxStruct286.aux_sym_1920 dep s β : aux_sym_7815 (G.AuxNs470 dep V)) = 2 := rfl
    rw [h2]
    omega

theorem card_lem_18 : aux_decl_877 (G.AuxStruct286.AuxStruct4 dep s : aux_sym_7815 (G.AuxNs470 dep V)) =
    aux_decl_877 (G.AuxStruct286.M dep s : aux_sym_7815 (G.AuxNs470 dep V)) + 1 + Fintype.card (G.aux_sym_788 dep) := by
  have h := sum_eq_lem_429 (aux_sym_7815.atom (G.AuxStruct286.aux_sym_23 dep s 1 1 : G.AuxNs470 dep V))
    ((Finset.univ : Finset (G.aux_sym_788 dep)).toList.map fun β => aux_sym_7815.atom (G.AuxStruct286.aux_sym_10069 dep β (s.A + s.ε * s.N)))
  rw [sum_eq_lem_174, Finset.length_toList, Finset.card_univ] at h
  show aux_decl_877 (G.AuxStruct286.M dep s : aux_sym_7815 (G.AuxNs470 dep V)) + aux_decl_877 (aux_sym_7815.listDef_3 _ _) = _
  rw [h]
  simp only [aux_decl_877]
  omega

theorem aux_lem_19397 (a : aux_sym_5167.AuxNs4792 ι V) : aux_decl_877 (G.AuxStruct286.S dep s a) =
    aux_decl_877 (G.AuxStruct286.M dep s : aux_sym_7815 (G.AuxNs470 dep V)) + 1 + aux_decl_877 (G.AuxStruct286.AuxStruct4 dep s : aux_sym_7815 (G.AuxNs470 dep V)) := by
  cases a <;> rfl

theorem card_le_lem_358 (a : aux_sym_5167.AuxNs4792 ι V) :
    aux_decl_877 (G.AuxStruct286.S dep s a) ≤ 5 * max (Fintype.card (G.aux_sym_788 dep)) 1 + 2 := by
  rw [aux_lem_19397, card_lem_18]
  have h1 := card_le_lem_178 dep s (V := V)
  have h2 : Fintype.card (G.aux_sym_788 dep) ≤ max (Fintype.card (G.aux_sym_788 dep)) 1 := le_max_left _ _
  omega

theorem card_le_lem_239 (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.aux_sym_788 dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.aux_sym_788 dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.aux_sym_788 dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc

end AuxStruct286

theorem aux_lem_25386 : auxDef_9755 := by
  intro T s m h b x
  have hk := h.wf.card
  have h_step_26231 : Fintype.card (G.aux_sym_788 T.dep) ≤ m ^ 2 := by
    have h1 := card_le_lem_239 T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have aux_sym_3668 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : aux_sym_5167.AuxNs4792 T.ι T.V,
      aux_decl_877 (G.AuxStruct286.S (V := aux_sym_3628 T) T.dep s (G.auxDef_14061 (fun v => ((v, b) : aux_sym_3628 T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := card_le_lem_358 (V := aux_sym_3628 T) T.dep s (G.auxDef_14061 (fun v => ((v, b) : aux_sym_3628 T)) a)
    have h4 : max (Fintype.card (G.aux_sym_788 T.dep)) 1 ≤ m ^ 2 := max_le h_step_26231 aux_sym_3668
    generalize m ^ 2 = M at *
    omega
  exact aux_le_lem_5857 _ _ hS x

theorem aux_lem_28000 : sumDef_194 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold aux_sym_5167.AuxNs441.K at hK
  rw [aux_sym_7815.aux_lem_4021] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold aux_sym_5167.AuxNs441.K
    rw [sum_eq_lem_429, List.map_map]
    rfl
  · have hf' := (aux_iff_lem_1815 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((aux_sym_7815.aux_iff_lem_1905 _ _).1 hf'.2).1⟩

end aux_sym_5167.E.AuxNs3967
