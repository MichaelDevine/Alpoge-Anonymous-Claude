import Proofs.MvPolynomial.MvpolyMatrixDet148

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 Encodable AuxNs3870

namespace AuxNs6615

variable {α β : Type} [Primcodable α] [Primcodable β] (D : RingHomComplexComputableStruct)
include D

theorem of_complex_lem_617 {φ ψ : α → (ℕ → ℂ) → ℂ} {op : ℂ → ℂ → ℂ} {Q : (ℕ → ℂ) → Prop}
    (hQ : AuxNs344 fun (_ : α) z => Q z) (h_step_36244 : ∀ z : ℕ → ℂ, Q z ↔ z 0 = op (z 3) (z 1))
    (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) : aux_sym_170 fun a x => op (φ a x) (ψ a x) := by
  refine of_complex_computable_lem_7 D (of_complex_lem_476 D hφ hψ) (l := fun _ => [true, false]) (Computable.const _) hQ fun a x => ?_
  simp only [h_step_36244, eq_of_complex_lem_904, eq_of_complex_lem_755, aux_eq_lem_4154]
  exact (aux_lem_12694 (G := fun u v => x 0 = op u v)).symm

theorem of_complex_lem_676 {φ : α → (ℕ → ℂ) → ℂ} {op : α → ℂ → ℂ} {Q : α → (ℕ → ℂ) → Prop} (hQ : AuxNs344 Q)
    (h_step_36244 : ∀ a z, Q a z ↔ z 0 = op a (z 1)) (hφ : aux_sym_170 φ) : aux_sym_170 fun a x => op a (φ a x) := by
  refine of_complex_computable_lem_7 D (of_complex_lem_684 D hφ) (l := fun _ => [()]) (Computable.const _) hQ fun a x => ?_
  simp only [h_step_36244, eq_of_complex_lem_904, aux_eq_lem_4154]
  exact (aux_lem_33268 (G := fun u => x 0 = op a u)).symm

theorem of_complex_lem_814 (aux_sym_7773 : mvpolyCoeffMultisetDef) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) :
    aux_sym_170 fun a x => φ a x + ψ a x :=
  of_complex_lem_617 D (op := (· + ·)) (aeval_eq_zero_of_mvpoly_lem_29 D aux_sym_7773 (X 0 - (X 3 + X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem of_complex_lem_964 (aux_sym_7773 : mvpolyCoeffMultisetDef) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) :
    aux_sym_170 fun a x => φ a x - ψ a x :=
  of_complex_lem_617 D (op := (· - ·)) (aeval_eq_zero_of_mvpoly_lem_29 D aux_sym_7773 (X 0 - (X 3 - X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem aux_lem_1615 (aux_sym_7773 : mvpolyCoeffMultisetDef) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) :
    aux_sym_170 fun a x => φ a x * ψ a x :=
  of_complex_lem_617 D (op := (· * ·)) (aeval_eq_zero_of_mvpoly_lem_29 D aux_sym_7773 (X 0 - X 3 * X 1)) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem of_complex_lem_523 (aux_sym_7773 : mvpolyCoeffMultisetDef) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) :
    aux_sym_170 fun a x => φ a x / ψ a x := by
  have hQ : AuxNs344 fun (_ : α) (z : ℕ → ℂ) => (z 1 = 0 ∧ z 0 = 0) ∨ (¬ z 1 = 0 ∧ z 0 * z 1 = z 3) :=
    of_complex_lem_615 (D.or (D.and (aeval_eq_zero_of_mvpoly_lem_29 D aux_sym_7773 (X 1)) (aeval_eq_zero_of_mvpoly_lem_29 D aux_sym_7773 (X 0)))
      (D.and (aeval_eq_zero_of_mvpoly_lem_41 D aux_sym_7773 (X 1)) (aeval_eq_zero_of_mvpoly_lem_29 D aux_sym_7773 (X 0 * X 1 - X 3)))) fun _ z => by
        simp [sub_eq_zero]
  refine of_complex_lem_617 D (op := (· / ·)) hQ (fun z => ?_) hφ hψ
  by_cases h : z 1 = 0
  · simp [h]
  · simp [h, eq_div_iff h]

theorem of_computable_lem_24 (aux_sym_5538 : MvpolyMatrixDetStruct3) {f : α → ℕ} (hf : Computable f) : aux_sym_170 fun a x => x (f a) :=
  of_complex_lem_615 (D.zero (aux_sym_5538.sub (aux_sym_5538.var (f := fun _ : α => 0) (Computable.const 0))
    (aux_sym_5538.var (f := fun a => f a + 1) (by fun_prop)))).1 fun a x => by simp [sub_eq_zero]

theorem complex_of_computable_lem_3 (aux_sym_5538 : MvpolyMatrixDetStruct3) {f : α → ℤ} (hf : Computable f) : aux_sym_170 fun a (_ : ℕ → ℂ) => (f a : ℂ) :=
  of_complex_lem_615 (D.zero (aux_sym_5538.sub (aux_sym_5538.var (f := fun _ : α => 0) (Computable.const 0)) (aux_sym_5538.int hf))).1
    fun a x => by simp [sub_eq_zero]

theorem of_complex_computable_lem_5 (aux_sym_5538 : MvpolyMatrixDetStruct3) {φ : α → (ℕ → ℂ) → ℂ} {n : α → ℕ} (hφ : aux_sym_170 φ) (hn : Computable n) :
    aux_sym_170 fun a x => φ a x ^ n a := by
  have hP : AuxNs4079 fun a => (X 0 - ∏ _i ∈ Finset.range (n a), X 1 : MvPolynomial ℕ ℤ) :=
    aux_sym_5538.sub (aux_sym_5538.var (f := fun _ : α => 0) (Computable.const 0))
      (aux_sym_5538.prod (p := fun _ : α × ℕ => (X 1 : MvPolynomial ℕ ℤ)) hn
        (aux_sym_5538.var (f := fun _ : α × ℕ => 1) (Computable.const 1)))
  exact of_complex_lem_676 D (op := fun a u => u ^ n a) (D.zero hP).1 (fun a z => by simp [sub_eq_zero]) hφ

theorem of_complex_computable_lem (aux_sym_5538 : MvpolyMatrixDetStruct3) {c : α → AuxNs44} {φ : α × ℕ → (ℕ → ℂ) → ℂ} (hc : Computable c) (hφ : aux_sym_170 φ) :
    aux_sym_170 fun a x => (c a).val fun i => φ (a, i) x := by
  have h0 : AuxNs4079 fun a => (c a).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨c, hc, fun _ => rfl⟩
  have h1 : AuxNs4079 fun q : α × ℕ => (X (2 * q.2 + 1) : MvPolynomial ℕ ℤ) := aux_sym_5538.var (by fun_prop)
  have hP := aux_sym_5538.sub (aux_sym_5538.var (f := fun _ : α => 0) (Computable.const 0)) (aux_sym_5538.subst h0 h1)
  refine of_complex_computable_lem_7 D hφ (l := fun a => List.range (bound (c a))) (aux_sym_9224.aux_sym_7783.aux_lem_230 (computable_lem_816 hc))
    (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, mvpoly_aeval_of_complex_lem, eq_of_complex_lem_904, eq_of_complex_lem_369, aux_eq_lem_14883, List.mem_range, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i => φ (a, i) fun i => x (i + 1), fun i _ => rfl, h⟩
  · rintro ⟨y, hy, h⟩
    rw [h]
    exact aux_eq_lem_4963 _ fun m hm i hi => hy i (lt_of_list_lem_3 _ m hm i hi)

theorem sum_of_complex_computable_lem {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : aux_sym_170 φ) (hl : Computable l) :
    aux_sym_170 fun a x => ((l a).map fun b => φ (a, b) x).sum := by
  refine of_complex_computable_lem_7 D hφ hl (eq_zero_of_computable_lem D (P := fun a => listDef_86 ((l a).map encode)) (computable_of_list_lem_31 hl))
    fun a x => ?_
  simp only [sum_eq_of_complex_list_lem, List.map_map, Function.comp_def, eq_of_complex_lem_904, eq_of_complex_lem_369, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem prod_of_complex_computable_lem {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : aux_sym_170 φ) (hl : Computable l) :
    aux_sym_170 fun a x => ((l a).map fun b => φ (a, b) x).prod := by
  refine of_complex_computable_lem_7 D hφ hl (eq_zero_of_computable_lem D (P := fun a => listDef_60 ((l a).map encode)) (computable_of_list_lem_24 hl))
    fun a x => ?_
  simp only [prod_eq_of_complex_list_lem_3, List.map_map, Function.comp_def, eq_of_complex_lem_904, eq_of_complex_lem_369, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem det_of_complex_lem_3 (aux_sym_5538 : MvpolyMatrixDetStruct3) {n : α → ℕ} {φ : α × ℕ × ℕ → (ℕ → ℂ) → ℂ} (hn : Computable n) (hφ : aux_sym_170 φ) :
    aux_sym_170 fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det := by
  have hP : AuxNs4079 fun a => (X 0 - (Matrix.of fun i j : Fin (n a) =>
      (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det) :=
    aux_sym_5538.sub (aux_sym_5538.var (f := fun _ : α => 0) (Computable.const 0))
      (aux_sym_5538.det hn (aux_sym_5538.var (f := fun q : α × ℕ × ℕ => 2 * encode (q.2.1, q.2.2) + 1) (by fun_prop)))
  refine of_complex_computable_lem_7 D hφ (l := fun a => aux_sym_1882 (n a)) (computable_lem_283 hn) (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, eval_det, eq_of_complex_lem_904, eq_of_complex_lem_369, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := ℕ × ℕ) k).elim 0 fun q => φ (a, q) fun i => x (i + 1),
      fun q _ => by dsimp only; rw [encodek]; rfl, ?_⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply, encodek]
    rfl
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hy _ (aux_lem_14466 i.2 j.2)

theorem sum_prod_of_complex_lem {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {φ : α × β → (ℕ → ℂ) → ℂ}
    (he : aux_sym_688 e) (hφ : aux_sym_170 φ) :
    (aux_sym_170 fun a x => ∑ i, φ (a, e a i) x) ∧ aux_sym_170 fun a x => ∏ i, φ (a, e a i) x := by
  obtain ⟨L, hL, h_step_36575⟩ := he
  refine ⟨aux_lem_3520 (sum_of_complex_computable_lem D hφ hL) fun a x => ?_, aux_lem_3520 (prod_of_complex_computable_lem D hφ hL) fun a x => ?_⟩
  · rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, h_step_36575, Multiset.map_map]
    rfl
  · rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, h_step_36575, Multiset.map_map]
    rfl

theorem of_complex_lem_722 {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) :
    aux_sym_170 fun (p : α × ℕ) x => aux_decl_83 (φ p.1 x) (fun i => ψ (p.1, i) x) p.2 := by
  refine aux_lem_3520 (of_complex_lem_371 D (b := fun p : α × ℕ => p.2 = 0) (aux_sym_9224.aux_sym_7783.aux_eq_lem_7371 Computable.snd (Computable.const 0))
    (of_complex_computable_lem_4 D (f := (Prod.fst : α × ℕ → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (of_complex_computable_lem_4 D (f := fun p : α × ℕ => (p.1, p.2 - 1)) (v := Prod.snd) hψ (by fun_prop) Computable.snd))
    fun p x => ?_
  obtain ⟨a, _ | k⟩ := p <;> rfl

theorem of_complex_computable_lem_9 (aux_sym_5538 : MvpolyMatrixDetStruct3) {T : α → List ℕ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hT : Computable T) (hψ : aux_sym_170 ψ) :
    aux_sym_170 fun (p : α × ℕ) x => aux_sym_357 (T p.1) (fun i => ψ (p.1, i) x) p.2 := by
  have hg : Computable fun p : α × ℕ => (p.1, (T p.1).getD p.2 0) :=
    Computable.fst.pair (aux_sym_9224.aux_sym_7783.computable_lem_2 (hT.comp Computable.fst) Computable.snd (Computable.const 0))
  refine aux_lem_3520 (of_complex_lem_371 D (b := fun p : α × ℕ => p.2 < (T p.1).length)
    (aux_sym_9224.aux_sym_7783.aux_lem_30804 Computable.snd (aux_sym_9224.aux_sym_7783.aux_decl_250 (hT.comp Computable.fst)))
    (of_complex_computable_lem_4 D (f := fun p : α × ℕ => (p.1, (T p.1).getD p.2 0)) (v := Prod.snd) hψ hg Computable.snd)
    (complex_of_computable_lem_3 D aux_sym_5538 (f := fun _ : α × ℕ => (0 : ℤ)) (Computable.const 0))) fun p x => ?_
  simp only [AuxNs5782.aux_sym_357, lt_of_complex_list_lem]
  split_ifs <;> simp

end AuxNs6615

end aux_sym_5167.AuxNs5782
