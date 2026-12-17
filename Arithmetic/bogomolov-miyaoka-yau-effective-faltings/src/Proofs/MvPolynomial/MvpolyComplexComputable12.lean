import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix44
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs3031
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable
open scoped Classical

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem of_complex_lem_888 {R S : α → (ℕ → ℂ) → Prop} (h : AuxNs344 R) (e : ∀ a x, S a x ↔ R a x) : AuxNs344 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem aux_lem_22116 {R S : α → (ℕ → ℂ) → Prop} (h : AuxNs125 R) (e : ∀ a x, S a x ↔ R a x) :
    AuxNs125 S :=
  ⟨of_complex_lem_888 h.1 e, of_complex_lem_888 h.2 fun a x => not_congr (e a x)⟩

theorem aux_lem_3520 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : aux_sym_170 φ) (e : ∀ a x, ψ a x = φ a x) : aux_sym_170 ψ := by
  have : ψ = φ := funext fun a => funext fun x => e a x
  rw [this]
  exact h

theorem of_complex_lem_792 (C : aux_sym_7037.auxDef_218) {R : α → (ℕ → ℂ) → Prop} (h : AuxNs344 R) : AuxNs125 R :=
  ⟨h, C α R h⟩

theorem of_complex_computable_lem_11 (T : AuxNs210) {R : β → (ℕ → ℂ) → Prop} {S : α → (ℕ → ℂ) → Prop} (h : AuxNs344 R) {f : α → β}
    {v : α × ℕ → ℕ} (hf : Computable f) (aux_sym_6589 : Computable v)
    (e : ∀ a x, S a x ↔ R (f a) fun i => x (v (a, i))) : AuxNs344 S :=
  of_complex_lem_888 (T.fld_2339.comp h hf aux_sym_6589) e

@[simp] theorem eq_of_complex_lem_674 (x y : ℕ → ℂ) (i : ℕ) : aux_sym_4646 x y (2 * i) = x i := by
  simp [aux_sym_4646]

@[simp] theorem eq_of_complex_lem_369 (x y : ℕ → ℂ) (i : ℕ) : aux_sym_4646 x y (2 * i + 1) = y i := by
  have : (2 * i + 1) / 2 = i := by omega
  simp [aux_sym_4646, this, Nat.add_mod]

@[simp] theorem eq_of_complex_lem_904 (x y : ℕ → ℂ) : aux_sym_4646 x y 0 = x 0 := eq_of_complex_lem_674 x y 0

@[simp] theorem aux_eq_lem_4154 (x y : ℕ → ℂ) : aux_sym_4646 x y 1 = y 0 := eq_of_complex_lem_369 x y 0

theorem eq_of_complex_lem_990 (w : ℕ → ℂ) : aux_sym_4646 (fun i => w (2 * i)) (fun i => w (2 * i + 1)) = w := by
  funext i
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> simp

theorem complex_iff_lem_36 {P : ℂ → Prop} : (∃ τ, P τ) ↔ ∃ y : ℕ → ℂ, P (y 0) :=
  ⟨fun ⟨τ, h⟩ => ⟨fun _ => τ, h⟩, fun ⟨y, h⟩ => ⟨y 0, h⟩⟩

theorem exists_of_complex_lem_42 (T : AuxNs210) {R : α → (ℕ → ℂ) → Prop} (h : AuxNs344 R) :
    AuxNs344 fun a x => ∃ y, R a (aux_sym_4646 x y) :=
  T.fld_2339.ex (R := fun a x y => R a (aux_sym_4646 x y)) (of_complex_lem_888 h fun a z => by rw [eq_of_complex_lem_990])

theorem list_lem_12 : AuxNs344 fun (E : List AuxNs44) x => auxDef_258 E x := ⟨id, Computable.id, fun _ _ => Iff.rfl⟩

theorem aux_sym_44 (T : AuxNs210) : aux_sym_170 fun (_ : α) (_ : ℕ → ℂ) => (0 : ℂ) :=
  aux_lem_3520 (T.term.int (f := fun _ => (0 : ℤ)) (Computable.const 0)) fun _ _ => by simp

theorem complex_lem_365 (T : AuxNs210) : aux_sym_170 fun (_ : α) (_ : ℕ → ℂ) => (1 : ℂ) :=
  aux_lem_3520 (T.term.int (f := fun _ => (1 : ℤ)) (Computable.const 1)) fun _ _ => by simp

theorem complex_of_computable_lem_2 (T : AuxNs210) {n : α → ℕ} (hn : Computable n) : aux_sym_170 fun a (_ : ℕ → ℂ) => (n a : ℂ) :=
  aux_lem_3520 (T.term.sum (β := ℕ) (φ := fun _ _ => (1 : ℂ)) (l := fun a => List.range (n a)) (complex_lem_365 T)
    (Primrec.list_range.to_comp.comp hn)) fun a _ => by simp

theorem of_complex_lem_687 (T : AuxNs210) {φ : α → (ℕ → ℂ) → ℂ} (h : aux_sym_170 φ) : aux_sym_170 fun a x => (φ a x)⁻¹ :=
  aux_lem_3520 (T.term.div (complex_lem_365 T) h) fun _ _ => by simp

theorem eq_zero_of_complex_lem_22 (T : AuxNs210) {φ : α → (ℕ → ℂ) → ℂ} (h : aux_sym_170 φ) : AuxNs125 fun a x => φ a x = 0 :=
  T.term.eq h (aux_sym_44 T)

theorem aux_lem_8521 (T : AuxNs210) {φ ψ : α → (ℕ → ℂ) → ℂ} (h : aux_sym_170 φ) (h' : aux_sym_170 ψ) :
    AuxNs125 fun a x => φ a x ≠ ψ a x :=
  T.term.not (T.term.eq h h')

theorem aux_le_lem_1022 (T : AuxNs210) {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (h : AuxNs125 R) (hn : Computable n) :
    AuxNs125 fun a x => ∀ i ≤ n a, R (a, i) x :=
  aux_lem_22116 (T.term.below h (Computable.succ.comp hn)).1 fun a x => by
    simp only [Nat.lt_succ_iff]

@[simp] theorem aux_eq_lem_15480 {R : Type} (a : R) (x : ℕ → R) : aux_decl_83 a x 0 = a := rfl

@[simp] theorem aux_eq_lem_2928 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : aux_decl_83 a x (i + 1) = x i := rfl

theorem aux_eq_zero_lem_438 {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : aux_decl_83 a x k = if k = 0 then a else x (k - 1) := by
  cases k <;> simp [aux_decl_83]

theorem aux_eq_zero_lem_1017 : PrimrecPred fun k : ℕ => k = 0 := Primrec.eq.comp Primrec.id (Primrec.const 0)

theorem aux_lem_3562 (T : AuxNs210) : aux_sym_170 fun (k : ℕ) x => aux_decl_83 1 x k :=
  aux_lem_3520 (T.term.ite aux_eq_zero_lem_1017.computablePred (complex_lem_365 T)
    (T.term.var (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp)) fun k x => aux_eq_zero_lem_438 1 x k

theorem aux_lem_4831 (T : AuxNs210) : aux_sym_170 fun (p : ℕ × ℕ) x => aux_sym_7037.aux_sym_23 p.1 x p.2 :=
  aux_lem_3520 (T.term.ite (b := fun p : ℕ × ℕ => p.2 < 2 * p.1)
    (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)).computablePred
    (T.term.var Computable.snd) (aux_sym_44 T)) fun _ _ => rfl

theorem aux_lem_20949 (T : AuxNs210) : aux_sym_170 fun (p : ℕ × ℕ) x => aux_decl_83 1 (aux_sym_7037.aux_sym_23 p.1 x) p.2 :=
  aux_lem_3520 (T.term.ite (b := fun p : ℕ × ℕ => p.2 = 0) (aux_eq_zero_lem_1017.comp Primrec.snd).computablePred
    (complex_lem_365 T) (T.term.comp (aux_lem_4831 T) (f := fun p : ℕ × ℕ => (p.1, p.2 - 1))
      (v := fun q : (ℕ × ℕ) × ℕ => q.2)
      (Primrec.pair Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))).to_comp Computable.snd))
    fun p _ => aux_eq_zero_lem_438 1 _ p.2

def aux_sym_7203 (N : ℕ) : List AuxNs44 := (List.range (N + 1)).filterMap (decode₂ AuxNs44)

theorem aux_iff_lem_331 {N : ℕ} {q : AuxNs44} : q ∈ aux_sym_7203 N ↔ encode q ≤ N := by
  rw [aux_sym_7203, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [← Option.mem_def, mem_decode₂] at h
    rw [h]
    exact Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  · intro h
    exact ⟨encode q, List.mem_range.2 (Nat.lt_succ_of_le h), Option.mem_def.1 (mem_decode₂.2 rfl)⟩

theorem computable_lem_178 : Computable aux_sym_7203 :=
  (Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ) (Primrec.decode₂.comp Primrec.snd).to₂).to_comp

theorem of_complex_computable_lem_3 (T : AuxNs210) {N : α → ℕ} (hN : Computable N) {y : α → (ℕ → ℂ) → ℂ}
    {z : α × ℕ → (ℕ → ℂ) → ℂ} (hy : aux_sym_170 y) (hz : aux_sym_170 z) :
    AuxNs125 fun a x => aux_sym_7037.AuxNs306 (N a) (y a x) fun u => z (a, u) x := by
  have hy' : aux_sym_170 fun (b : (α × ℕ) × AuxNs44) x => y b.1.1 x :=
    T.term.comp hy (f := fun b : (α × ℕ) × AuxNs44 => b.1.1) (v := fun p : ((α × ℕ) × AuxNs44) × ℕ => p.2)
      (Computable.fst.comp Computable.fst) Computable.snd
  have hl : aux_sym_170 fun (b : (α × ℕ) × AuxNs44) x => ((b.1.2 + 1 : ℕ) : ℂ) * y b.1.1 x :=
    T.term.mul (complex_of_computable_lem_2 T (n := fun b : (α × ℕ) × AuxNs44 => b.1.2 + 1)
      (Computable.succ.comp (Computable.snd.comp Computable.fst))) hy'
  have hz' : aux_sym_170 fun (q : ((α × ℕ) × AuxNs44) × ℕ) x => z (q.1.1.1, q.2) x :=
    T.term.comp hz (f := fun q : ((α × ℕ) × AuxNs44) × ℕ => (q.1.1.1, q.2))
      (v := fun p : (((α × ℕ) × AuxNs44) × ℕ) × ℕ => p.2)
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd) Computable.snd
  have hc : aux_sym_170 fun (q : ((α × ℕ) × AuxNs44) × ℕ) x => aux_decl_83 (y q.1.1.1 x)⁻¹ (fun u => z (q.1.1.1, u) x) q.2 :=
    T.term.cons (φ := fun (b : (α × ℕ) × AuxNs44) x => (y b.1.1 x)⁻¹)
      (ψ := fun (q : ((α × ℕ) × AuxNs44) × ℕ) x => z (q.1.1.1, q.2) x) (of_complex_lem_687 T hy') hz'
  have hr : aux_sym_170 fun (b : (α × ℕ) × AuxNs44) x => b.2.val (aux_decl_83 (y b.1.1 x)⁻¹ fun u => z (b.1.1, u) x) :=
    T.term.val (c := fun b : (α × ℕ) × AuxNs44 => b.2) Computable.snd hc
  have hq := (T.term.computable_list_fld (l := fun a' : α × ℕ => aux_sym_7203 (N a'.1)) (T.term.eq hl hr)
    (computable_lem_178.comp (hN.comp Computable.fst))).2
  have hm := (T.term.below hq (n := fun a => N a + 1) (Computable.succ.comp hN)).2
  refine aux_lem_22116 hm fun a x => ?_
  simp only [aux_sym_7037.AuxNs306, Nat.lt_succ_iff, aux_iff_lem_331]

end aux_sym_5167.aux_sym_7037.AuxNs3031
