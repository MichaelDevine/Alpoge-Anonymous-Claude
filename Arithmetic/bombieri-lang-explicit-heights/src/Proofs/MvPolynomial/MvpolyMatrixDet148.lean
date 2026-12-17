import Proofs.MvPolynomial.MvpolyComplexComputableEq2

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 Encodable AuxNs3870

namespace AuxNs6615

variable {α β : Type} [Primcodable α] [Primcodable β]

def bound (c : AuxNs44) : ℕ := (c.map fun m => m.2.sum).sum + 1

def listDef_86 (L : List ℕ) : AuxNs44 := (false, [0]) :: L.map fun e => (true, [2 * e + 1])

def listDef_60 (L : List ℕ) : AuxNs44 := [(false, [0]), (true, L.map fun e => 2 * e + 1)]

def aux_sym_1882 (m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun i => (List.range m).map fun j => (i, j)

theorem lt_of_list_lem_3 (c : AuxNs44) (m : Bool × List ℕ) (hm : m ∈ c) (i : ℕ) (hi : i ∈ m.2) : i < bound c := by
  have h1 : i ≤ m.2.sum := List.le_sum_of_mem hi
  have h2 : m.2.sum ≤ (c.map fun m => m.2.sum).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
  unfold bound
  omega

theorem aux_eq_lem_4963 (c : AuxNs44) {y y' : ℕ → ℂ} (h : ∀ m ∈ c, ∀ i ∈ m.2, y i = y' i) : c.val y = c.val y' := by
  unfold AuxNs44.val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

theorem mvpoly_aeval_eq_lem_132 {S : Type} [CommRing S] (g : ℕ → S) (c : AuxNs44) :
    aeval (R := ℤ) g (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val g := by
  have h := aux_lem_27178 (R := MvPolynomial ℕ ℤ) (S := S) (aeval (R := ℤ) g).toRingHom c X
  simpa [Function.comp_def] using h

theorem mvpoly_aeval_of_complex_lem (c : AuxNs44) (z : ℕ → ℂ) :
    aeval (R := ℤ) z (aeval (R := ℤ) (fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)) (c.val X)) =
      c.val fun i => z (2 * i + 1) := by
  have h1 := aux_lem_27178 (R := MvPolynomial ℕ ℤ) (S := MvPolynomial ℕ ℤ)
    (aeval (R := ℤ) fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)).toRingHom c X
  have h2 := aux_lem_27178 (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) z).toRingHom c fun i => X (2 * i + 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, aeval_X] at h1 h2
  rw [h1]
  exact h2

theorem sum_eq_of_complex_list_lem (L : List ℕ) (z : ℕ → ℂ) :
    (listDef_86 L).val z = z 0 - (L.map fun e => z (2 * e + 1)).sum := by
  induction L with
  | nil => simp [listDef_86, AuxNs44.val]
  | cons e L ih =>
    simp only [listDef_86, AuxNs44.val, List.map_cons, List.map_nil, List.sum_cons, List.prod_cons, List.prod_nil,
      Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, neg_mul] at ih ⊢
    linear_combination ih

theorem prod_eq_of_complex_list_lem_3 (L : List ℕ) (z : ℕ → ℂ) :
    (listDef_60 L).val z = z 0 - (L.map fun e => z (2 * e + 1)).prod := by
  simp [listDef_60, AuxNs44.val, List.map_map, Function.comp_def, sub_eq_add_neg]

theorem eval_det (m : ℕ) (z : ℕ → ℂ) :
    aeval z (Matrix.of fun i j : Fin m => (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det =
      (Matrix.of fun i j : Fin m => z (2 * encode ((i : ℕ), (j : ℕ)) + 1)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp

theorem aux_lem_14466 {m i j : ℕ} (hi : i < m) (hj : j < m) : (i, j) ∈ aux_sym_1882 m :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

theorem lt_of_complex_list_lem (l : List ℕ) (g : ℕ → ℂ) (k : ℕ) :
    (l.map g).getD k 0 = if k < l.length then g (l.getD k 0) else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

section Computability

theorem computable_lem_816 {c : α → AuxNs44} (hc : Computable c) : Computable fun a => bound (c a) := by
  unfold bound
  exact Computable.succ.comp (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_9224.aux_sym_7783.map hc (h := fun _ m => m.2.sum)
    (aux_sym_9224.aux_sym_7783.computable_sum_of_list_lem_4 (Computable.snd.comp Computable.snd))))

theorem computable_of_list_lem_31 {l : α → List β} (hl : Computable l) :
    Computable fun a => listDef_86 ((l a).map encode) := by
  unfold listDef_86
  exact aux_sym_9224.aux_sym_7783.aux_decl_83 (aux_sym_9224.aux_sym_7783.map (aux_sym_9224.aux_sym_7783.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
    (h := fun _ e => (true, [2 * e + 1]))
    ((Computable.const true).pair (aux_sym_9224.aux_sym_7783.aux_decl_83 (Computable.const []) (by fun_prop)))) (Computable.const _)

theorem computable_of_list_lem_24 {l : α → List β} (hl : Computable l) :
    Computable fun a => listDef_60 ((l a).map encode) := by
  unfold listDef_60
  exact aux_sym_9224.aux_sym_7783.aux_decl_83 (aux_sym_9224.aux_sym_7783.aux_decl_83 (Computable.const []) ((Computable.const true).pair
    (aux_sym_9224.aux_sym_7783.map (aux_sym_9224.aux_sym_7783.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => 2 * e + 1) (by fun_prop)))) (Computable.const _)

theorem computable_lem_283 {n : α → ℕ} (hn : Computable n) : Computable fun a => aux_sym_1882 (n a) := by
  unfold aux_sym_1882
  exact aux_sym_9224.aux_sym_7783.computable_of_list_lem (aux_sym_9224.aux_sym_7783.aux_lem_230 hn) (h := fun a i => (List.range (n a)).map fun j => (i, j))
    (aux_sym_9224.aux_sym_7783.map (aux_sym_9224.aux_sym_7783.aux_lem_230 (hn.comp Computable.fst)) (h := fun p j => (p.2, j))
      ((Computable.snd.comp Computable.fst).pair Computable.snd))

end Computability

end AuxNs6615

end aux_sym_5167.AuxNs5782
