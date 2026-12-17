import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs1850

open V.aux_sym_956 AuxNs5782

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem of_complex_lem_131 {R S : α → (ℕ → ℂ) → Prop} (h : AuxNs344 R) (e : ∀ a x, S a x ↔ R a x) :
    AuxNs344 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem of_complex_lem_685 {R S : α → (ℕ → ℂ) → Prop} (h : AuxNs125 R) (e : ∀ a x, S a x ↔ R a x) :
    AuxNs125 S :=
  ⟨of_complex_lem_131 h.1 e, of_complex_lem_131 h.2 fun a x => not_congr (e a x)⟩

theorem aux_lem_17448 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : aux_sym_170 φ) (e : ∀ a x, ψ a x = φ a x) : aux_sym_170 ψ := by
  rwa [show ψ = φ from funext fun a => funext fun x => e a x]

theorem of_complex_computable_lem_2 (T : AuxNs210) {R : β → (ℕ → ℂ) → Prop} (h : AuxNs125 R) {f : α → β}
    (hf : Computable f) {v : α × ℕ → ℕ} (aux_sym_6589 : Computable v) :
    AuxNs125 fun a x => R (f a) fun i => x (v (a, i)) :=
  ⟨T.fld_2339.comp h.1 hf aux_sym_6589, T.fld_2339.comp h.2 hf aux_sym_6589⟩

theorem aux_sym_256 (T : AuxNs210) {φ : α → (ℕ → ℂ) → ℂ} (h : aux_sym_170 φ) : AuxNs125 fun a x => φ a x = 0 :=
  of_complex_lem_685 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem of_computable_lem_41 (T : AuxNs210) {c : α → AuxNs44} (hc : Computable c) : aux_sym_170 fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem complex_of_computable_lem_4 (T : AuxNs210) {c : α → AuxNs44} (hc : Computable c) :
    aux_sym_170 fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

@[reducible] def AuxStruct101 (q : List AuxNs44 × AuxNs44) (x : ℕ → ℂ) : Prop := (∀ c ∈ q.1, c.val x = 0) ∧ q.2.val x ≠ 0

theorem list_lem_6 (T : AuxNs210) : AuxNs125 fun (q : List AuxNs44 × AuxNs44) x => AuxStruct101 q x := by
  have h0 : AuxNs125 fun (p : (List AuxNs44 × AuxNs44) × AuxNs44) x => p.2.val x = 0 :=
    aux_sym_256 T (of_computable_lem_41 T Computable.snd)
  have h1 := (T.term.computable_list_fld h0 (l := fun q : List AuxNs44 × AuxNs44 => q.1) Computable.fst).1
  have h2 := T.term.not (aux_sym_256 T (of_computable_lem_41 T (c := fun q : List AuxNs44 × AuxNs44 => q.2) Computable.snd))
  exact of_complex_lem_685 (T.term.and h1 h2) fun q x => Iff.rfl

abbrev AuxNs2423 : Type := List AuxNs44 × List AuxNs44 × List AuxNs44 × AuxNs44 × ℕ

abbrev AuxStruct21 : Type := List AuxNs44 × AuxNs44

abbrev AuxNs306 : Type := List AuxNs2423 × List AuxStruct21

theorem computable_lem_777 : Computable fun p : AuxNs2423 => p.1 := Computable.fst
theorem aux_sym_7312 : Computable fun p : AuxNs2423 => p.2.1 := Computable.fst.comp Computable.snd
theorem computable_lem_727 : Computable fun p : AuxNs2423 => p.2.2.1 := Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem computable_lem_518 : Computable fun p : AuxNs2423 => p.2.2.2.1 :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem computable_lem_849 : Computable fun p : AuxNs2423 => p.2.2.2.2 :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))

def AuxNs153 (p : AuxNs2423) (z : ℕ → ℂ) : ℂ := p.2.2.2.1.val (fun i => z (i + 1)) * z 0 ^ (p.2.2.2.2 + 1) +
  ((List.range (p.2.2.2.2 + 1)).map fun i => (p.2.1.getD i []).val (fun i => z (i + 1)) * z 0 ^ i).sum

def aux_sym_4509 (p : AuxNs2423) (z : ℕ → ℂ) : ℕ → ℂ :=
  aux_sym_4646 (fun i => z (i + 1)) fun j => (p.2.2.1.getD j []).val z / p.2.2.2.1.val fun i => z (i + 1)

@[reducible] def aux_sym_9380 (E : α → List AuxNs44) (q : α × AuxNs2423) (z : ℕ → ℂ) : Prop :=
  AuxStruct101 (q.2.1, q.2.2.2.2.1) (fun i => z (i + 1)) ∧ AuxNs153 q.2 z = 0 ∧ ∃ c ∈ E q.1, c.val (aux_sym_4509 q.2 z) ≠ 0

theorem aux_lem_20974 (T : AuxNs210) : aux_sym_170 fun (p : AuxNs2423) z => AuxNs153 p z := by
  have hθ : aux_sym_170 fun (_ : AuxNs2423) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have h_step_23956 : aux_sym_170 fun (_ : AuxNs2423 × ℕ) (z : ℕ → ℂ) => z 0 := T.term.var (f := fun _ => 0) (Computable.const 0)
  have hs : aux_sym_170 fun (pi : AuxNs2423 × ℕ) (z : ℕ → ℂ) =>
      (pi.1.2.1.getD pi.2 []).val (fun i => z (i + 1)) * z 0 ^ pi.2 :=
    T.term.mul (complex_of_computable_lem_4 T ((Primrec.list_getD []).to_comp.comp (aux_sym_7312.comp Computable.fst) Computable.snd))
      (T.term.pow h_step_23956 Computable.snd)
  have hsum := T.term.sum hs (l := fun p : AuxNs2423 => List.range (p.2.2.2.2 + 1))
    (Primrec.list_range.to_comp.comp (Computable.succ.comp computable_lem_849))
  exact T.term.add (T.term.mul (complex_of_computable_lem_4 T computable_lem_518) (T.term.pow hθ (Computable.succ.comp computable_lem_849))) hsum

theorem aux_lem_908 (T : AuxNs210) : aux_sym_170 fun (pj : AuxNs2423 × ℕ) z => aux_sym_4509 pj.1 z pj.2 := by
  have hb : ComputablePred fun pj : AuxNs2423 × ℕ => pj.2 % 2 = 0 :=
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 0)).computablePred
  have hA : aux_sym_170 fun (pj : AuxNs2423 × ℕ) (z : ℕ → ℂ) => z (pj.2 / 2 + 1) :=
    T.term.var (Computable.succ.comp (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))
  have hB : aux_sym_170 fun (pj : AuxNs2423 × ℕ) (z : ℕ → ℂ) =>
      (pj.1.2.2.1.getD (pj.2 / 2) []).val z / pj.1.2.2.2.1.val fun i => z (i + 1) :=
    T.term.div (of_computable_lem_41 T ((Primrec.list_getD []).to_comp.comp (computable_lem_727.comp Computable.fst)
      (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)))) (complex_of_computable_lem_4 T (computable_lem_518.comp Computable.fst))
  exact aux_lem_17448 (T.term.ite hb hA hB) fun pj z => rfl

theorem of_computable_list_lem (T : AuxNs210) {E : α → List AuxNs44} (hE : Computable E) :
    AuxNs344 fun (q : α × AuxNs2423) z => aux_sym_9380 E q z := by
  have h1 : AuxNs344 fun (q : α × AuxNs2423) (z : ℕ → ℂ) => AuxStruct101 (q.2.1, q.2.2.2.2.1) fun i => z (i + 1) :=
    T.fld_2339.comp (list_lem_6 T).1 (f := fun q : α × AuxNs2423 => (q.2.1, q.2.2.2.2.1))
      ((computable_lem_777.comp Computable.snd).pair (computable_lem_518.comp Computable.snd))
      (v := fun aux_sym_2212 : (α × AuxNs2423) × ℕ => aux_sym_2212.2 + 1) (Computable.succ.comp Computable.snd)
  have h2 : AuxNs344 fun (q : α × AuxNs2423) (z : ℕ → ℂ) => AuxNs153 q.2 z = 0 :=
    (aux_sym_256 T (T.term.comp (aux_lem_20974 T) (f := fun q : α × AuxNs2423 => q.2) Computable.snd
      (v := fun aux_sym_2212 : (α × AuxNs2423) × ℕ => aux_sym_2212.2) Computable.snd)).1
  have aux_sym_6589 : aux_sym_170 fun (qc : (α × AuxNs2423) × AuxNs44) (z : ℕ → ℂ) => qc.2.val (aux_sym_4509 qc.1.2 z) :=
    T.term.val (c := fun qc : (α × AuxNs2423) × AuxNs44 => qc.2) Computable.snd
      (φ := fun (h_step_38826 : ((α × AuxNs2423) × AuxNs44) × ℕ) z => aux_sym_4509 h_step_38826.1.1.2 z h_step_38826.2)
      (T.term.comp (aux_lem_908 T) (f := fun h_step_38826 : ((α × AuxNs2423) × AuxNs44) × ℕ => (h_step_38826.1.1.2, h_step_38826.2))
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
        (v := fun p : (((α × AuxNs2423) × AuxNs44) × ℕ) × ℕ => p.2) Computable.snd)
  have h3 : AuxNs344 fun (q : α × AuxNs2423) (z : ℕ → ℂ) => ∃ c ∈ E q.1, c.val (aux_sym_4509 q.2 z) ≠ 0 :=
    T.fld_2339.any (R := fun (qc : (α × AuxNs2423) × AuxNs44) z => qc.2.val (aux_sym_4509 qc.1.2 z) ≠ 0)
      (T.term.not (aux_sym_256 T aux_sym_6589)).1 (hE.comp Computable.fst)
  exact of_complex_lem_131 (T.fld_2339.and h1 (T.fld_2339.and h2 h3)) fun q z => Iff.rfl

theorem eq_of_complex_lem_185 (z : ℕ → ℂ) : aux_decl_83 (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem finset_list_eq_of_complex_lem (g : ℕ → ℂ) (m : ℕ) : ((List.range m).map g).sum = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

open Polynomial in
theorem complex_list_eq_zero_lem (d : ℂ) (hd : d ≠ 0) (w : ℕ → ℂ) (n : ℕ) :
    ∃ θ : ℂ, d * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => w i * θ ^ i).sum = 0 := by
  let f : ℂ[X] := C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)
  have h1 : (C d * X ^ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := degree_C_mul_X_pow _ hd
  have h2 : (∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree < (C d * X ^ (n + 1)).degree := by
    rw [h1]; exact degree_sum_fin_lt (fun i : Fin (n + 1) => w i)
  have aux_sym_8921 : 0 < f.degree := by
    change 0 < (C d * X ^ (n + 1) + ∑ i : Fin (n + 1), C (w i) * X ^ (i : ℕ)).degree
    rw [degree_add_eq_left_of_degree_lt h2, h1]
    exact_mod_cast Nat.succ_pos n
  obtain ⟨θ, hθ⟩ := Complex.exists_root aux_sym_8921
  refine ⟨θ, ?_⟩
  have h := hθ.eq_zero
  simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum] at h
  rw [finset_list_eq_of_complex_lem, ← h, Fin.sum_univ_eq_sum_range (fun i => w i * θ ^ i)]

end aux_sym_5167.aux_sym_7037.AuxNs1850
