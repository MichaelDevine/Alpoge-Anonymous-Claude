import Proofs.MvPolynomial.MvpolyFinsetCardLe7
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open aux_sym_10583.D aux_sym_10583.aux_sym_9015 Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] {ξ η : Fin N → Ω} {P P' : aux_sym_3505 N} {k k' : ℕ} {S : Set (aux_sym_3199 N)}
def aux_sym_4509 (ξ η : Fin N → Ω) (k : ℕ) (P : aux_sym_3505 N) : Prop := ∃ q : aux_sym_3199 N, q.totalDegree ≤ k ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧
  ∀ a b, aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → P a b
theorem aux_sym_4509.mono (h : aux_sym_4509 ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k ≤ k') : aux_sym_4509 ξ η k' P' :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.1, fun a b i n => m a b (h.2.2 a b i n)⟩
theorem aux_sym_4509.aux_decl_400 (h : aux_sym_4509 ξ η k P) (h' : aux_sym_4509 ξ η k' P') : aux_sym_4509 ξ η (k + k') fun a b => P a b ∧ P' a b := by
  obtain ⟨q, a, b, c⟩ := h
  obtain ⟨q', a', b', c'⟩ := h'
  refine ⟨q * q', (totalDegree_mul _ _).trans (add_le_add a a'), (map_mul _ _ _).trans_ne (mul_ne_zero b b'),
    fun x y i n => ?_⟩
  rw [map_mul] at n
  exact ⟨c x y i (left_ne_zero_of_mul n), c' x y i (right_ne_zero_of_mul n)⟩
theorem aux_sym_9026 (x y : Fin N → Ω) (q : aux_sym_3199 N) : aeval (Sum.elim x y) (rename Sum.swap q) = aeval (Sum.elim y x) q := by
  rw [aeval_rename, Sum.elim_swap]
theorem aux_le_lem_8335 {Ω' : Type} [Field Ω'] [Algebra aux_sym_7787 Ω'] {a b : Fin N → Ω'}
    (h : aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b)) : aux_sym_407 aux_sym_7787 (Sum.elim η ξ) ≤ aux_sym_407 aux_sym_7787 (Sum.elim b a) :=
  fun q hq => (aux_sym_9026 a b q).symm.trans (h ((aux_sym_9026 ξ η q).trans hq))
theorem aux_sym_4509.swap (h : aux_sym_4509 ξ η k P) : aux_sym_4509 η ξ k fun a b => P b a :=
  let ⟨q, a, b, c⟩ := h
  ⟨rename Sum.swap q, (totalDegree_rename_le _ _).trans a, (aux_sym_9026 _ _ q).trans_ne b,
    fun x y i n => c y x (aux_le_lem_8335 i) ((aux_sym_9026 x y q).symm.trans_ne n)⟩
theorem AuxNs4233.swap (h : AuxNs4233 ξ η k P) : AuxNs4233 η ξ k fun a b => P b a := fun q d n =>
  let ⟨a, b, p, i, r⟩ := h (rename Sum.swap q) ((totalDegree_rename_le _ _).trans d) ((aux_sym_9026 _ _ q).trans_ne n)
  ⟨b, a, p, aux_le_lem_8335 i, (aux_sym_9026 a b q).symm.trans_ne r⟩
theorem eval_ne_zero_of_mvpoly_aeval_lem {B : aux_sym_918 N} (h : aeval η B ≠ 0) (d : B.totalDegree ≤ k) : aux_sym_4509 ξ η k fun _ b => eval b B ≠ 0 :=
  ⟨rename Sum.inr B, (totalDegree_rename_le _ _).trans d, (aeval_rename _ _ _).trans_ne h,
    fun a b _ n => (eval_rename Sum.inr (Sum.elim a b) B).symm.trans_ne n⟩
theorem Top.swap (t : Top S (Sum.elim ξ η)) : Top (rename Sum.swap '' S) (Sum.elim η ξ) :=
  ⟨by rintro _ ⟨q, hq, rfl⟩; exact (aux_sym_9026 _ _ q).trans (t.1 q hq), fun Ω' _ _ _ z o l => by
    have := t.2 Ω' (z ∘ Sum.swap) (fun q hq => (aeval_rename _ _ _).symm.trans (o _ ⟨q, hq, rfl⟩))
      (Sum.elim_swap (f := η) (g := ξ) ▸ aux_lem_3807 l Sum.swap)
    rwa [aux_sym_332, Sum.swap_rightInverse.surjective.range_comp z, aux_sym_332, Sum.elim_range, union_comm, ← Sum.elim_range] at this⟩
theorem aux_sym_1168 (x y : Fin N → Ω) : range x ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inl (Sum.elim x y)
theorem aux_sym_74 (x y : Fin N → Ω) : range y ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inr (Sum.elim x y)
theorem aux_sym_774.aux_sym_1534 (h : aux_sym_774 S N) (i : AuxNs292 ξ) (o : aux_sym_7508 S (Sum.elim ξ η)) : Top S (Sum.elim ξ η) :=
  h.top i o ((aux_iff_lem_1351.1 i).trans (aux_le_lem_6629 ((aux_sym_1168 ξ η).trans (aux_lem_17425 _))))
theorem aux_sym_774.eq [IsAlgClosed Ω] (h : aux_sym_774 S N) (i : AuxNs292 ξ) (j : AuxNs292 η) (o : aux_sym_7508 S (Sum.elim ξ η)) :
    aux_decl_224 (range η) = aux_decl_224 (range ξ) :=
  (aux_subset_lem_82 ((aux_sym_74 ξ η).trans (aux_subset_lem_77 i (aux_sym_1168 ξ η) (h Ω ξ η i o)))).antisymm
    (aux_subset_lem_82 ((aux_sym_1168 ξ η).trans (aux_subset_lem_77 j (aux_sym_74 ξ η) (h Ω ξ η i o))))
def aux_sym_297 (i j : Fin 4) : Fin N ⊕ Fin N → Fin 4 × Fin N := Sum.elim (Prod.mk i) (Prod.mk j)
theorem aeval_eq_lem_152 (z : Fin 4 × Fin N → Ω) (i j) (q : aux_sym_3199 N) :
    aeval z (rename (aux_sym_297 i j) q) = aeval (Sum.elim (z ∘ Prod.mk i) (z ∘ Prod.mk j)) q := by
  rw [aeval_rename, aux_sym_297, Sum.comp_elim]
def aux_sym_448 (S : Set (aux_sym_3199 N)) : Set (MvPolynomial (Fin 4 × Fin N) aux_sym_7787) :=
  rename (aux_sym_297 0 1) '' S ∪ (rename (aux_sym_297 2 1) '' S ∪ rename (aux_sym_297 2 3) '' S)
theorem aux_iff_lem_1655 {z : Fin 4 × Fin N → Ω} : aux_sym_7508 (aux_sym_448 S) z ↔ aux_sym_7508 S (Sum.elim (z ∘ Prod.mk 0) (z ∘ Prod.mk 1)) ∧
    aux_sym_7508 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 1)) ∧ aux_sym_7508 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 3)) := by
  simp only [aux_sym_7508, aux_sym_448, mem_union, or_imp, forall_and, forall_mem_image, aeval_eq_lem_152]
theorem aux_lem_7790 {T : ℕ} (d : AuxNs6552 S T) : AuxNs6552 (aux_sym_448 S) T := by
  rintro _ (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩) <;> exact (totalDegree_rename_le _ _).trans (d q h)
theorem aux_lem_2867 [IsAlgClosed Ω] (h : aux_sym_774 S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, AuxNs292 (z ∘ Prod.mk s)) (o : aux_sym_7508 (aux_sym_448 S) z) (t : Fin 4) :
    range z ⊆ aux_decl_224 (range (z ∘ Prod.mk t)) := by
  obtain ⟨a, b, c⟩ := aux_iff_lem_1655.1 o
  have a := h.eq (i 0) (i 1) a
  have b := h.eq (i 2) (i 1) b
  have c := h.eq (i 2) (i 3) c
  have e : ∀ s, aux_decl_224 (range (z ∘ Prod.mk s)) = aux_decl_224 (range (z ∘ Prod.mk 1)) := fun s => by
    fin_cases s
    exacts [a.symm, rfl, b.symm, c.trans b.symm]
  rintro _ ⟨⟨s, l⟩, rfl⟩
  rw [e t, ← e s]
  exact aux_lem_17425 _ ⟨l, rfl⟩
theorem aux_lem_30791 (h : aux_sym_774 S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, AuxNs292 (z ∘ Prod.mk s)) (o : aux_sym_7508 (aux_sym_448 S) z) : Top (aux_sym_448 S) z :=
  ⟨o, fun _ _ _ _ z' o' l => (aux_le_lem_6629 (aux_lem_2867 h (fun s => aux_lem_3904 l _ (i s)) o' 0)).trans ((card_lem_15 _).trans
    ((by simpa using aux_iff_lem_1351.1 (i 0) : _ ≤ aux_sym_332 aux_sym_7787 (z ∘ Prod.mk 0)).trans
      (aux_le_lem_6629 ((range_comp_subset_range _ _).trans (aux_lem_17425 _)))))⟩
def aux_sym_6603 (x y x' y' : Fin N → Ω) (p : Fin 4 × Fin N) : Ω := ![x, y, x', y'] p.1 p.2
theorem aux_lem_15681 {x y x' y' : Fin N → Ω} (a : AuxNs292 x) (b : AuxNs292 y) (c : AuxNs292 x') (d : AuxNs292 y') (s) : AuxNs292 (aux_sym_6603 x y x' y' ∘ Prod.mk s) := by
  fin_cases s
  exacts [a, b, c, d]
theorem aux_le_lem_2776 {ι : Type} {z : ι → Ω} (h : AuxNs292 z) (a : ι → aux_sym_7787) : aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 a := fun q hq => by
  rw [algebraicIndependent_iff.1 h q hq]; exact zero_mem _
theorem aux_ne_zero_lem_664 {ι : Type} {z : ι → Ω} {q : MvPolynomial ι aux_sym_7787} (h : aeval z q ≠ 0) : q ≠ 0 := fun e => h (by simp [e])
theorem aux_lem_553 (int : mvpolyAevalEvalDef_3) (N : ℕ) : ∃ c : ℕ, ∀ (T K k : ℕ) (S : Set (aux_sym_3199 N)) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω]
    (x y x' y' : Fin N → Ω) (A : (Fin N → aux_sym_7787) → Prop) (P₁ P₂ P₃ : aux_sym_3505 N), 2 ≤ T → AuxNs6552 S T → K + K + K + k ≤ T → aux_sym_774 S N →
    AuxNs292 x → AuxNs292 y → AuxNs292 x' → AuxNs292 y' → aux_sym_7508 S (Sum.elim x y) → aux_sym_7508 S (Sum.elim x' y) → aux_sym_7508 S (Sum.elim x' y') → aux_sym_4509 x y K P₁ →
    aux_sym_4509 x' y K P₂ → aux_sym_4509 x' y' K P₃ → (∀ ρ : aux_sym_918 N, ρ ≠ 0 → ρ.totalDegree ≤ T ^ c → ∃ a, A a ∧ eval a ρ ≠ 0) →
      AuxNs4233 x y' k fun a b' => A a ∧ ∃ b a', P₁ a b ∧ P₂ a' b ∧ P₃ a' b' := (int (Fin 4 × Fin N) (Fin N)).imp
  fun c int T K k S Ω _ _ _ x y x' y' A P₁ P₂ P₃ h d l aux_sym_6589 aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_9003 aux_sym_6212 aux_sym_2337 ⟨q₁, a1, aux_sym_8407, c1⟩ ⟨q₂, a2, aux_sym_6691, c2⟩
      ⟨q₃, a3, aux_sym_5404, aux_sym_10146⟩ gen q aux_sym_6438 aux_sym_9087 => by
  have o : aux_sym_7508 (aux_sym_448 S) (aux_sym_6603 x y x' y') := aux_iff_lem_1655.2 ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩
  have i := aux_lem_15681 aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145
  have aux_sym_7125 := fun s t (q : aux_sym_3199 N) => totalDegree_rename_le (aux_sym_297 s t) q
  obtain ⟨ρ, r1, r2, aux_sym_1252⟩ := int T _ Ω _ (Prod.mk 0)
    (rename (aux_sym_297 0 1) q₁ * rename (aux_sym_297 2 1) q₂ * rename (aux_sym_297 2 3) q₃ * rename (aux_sym_297 0 3) q) h (aux_lem_7790 d) (aux_lem_30791 aux_sym_6589 i o) (aux_lem_2867 aux_sym_6589 i o 0)
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add ((aux_sym_7125 _ _ _).trans a1) ((aux_sym_7125 _ _ _).trans a2))) ((aux_sym_7125 _ _ _).trans a3))) ((aux_sym_7125 _ _ _).trans aux_sym_6438))).trans l)
    (by simp only [map_mul, aeval_eq_lem_152]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero aux_sym_8407 aux_sym_6691) aux_sym_5404) aux_sym_9087)
  obtain ⟨a, ha, n⟩ := gen ρ (aux_ne_zero_lem_664 r2) r1
  obtain ⟨O, r, P, m, rfl⟩ := aux_lem_13450 (aux_le_lem_2776 aux_sym_7635 a)
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := aux_sym_1252 O r P m n
  change aeval _ _ ≠ 0 at aux_sym_619
  simp only [map_mul, aeval_eq_lem_152, mul_ne_zero_iff] at aux_sym_619
  have j := fun s t => P.aux_le_lem_2025 (ξ := aux_sym_6603 x y x' y' ∘ Prod.mk s) (η := aux_sym_6603 x y x' y' ∘ Prod.mk t) (fun _ => aux_sym_7014 _) fun _ => aux_sym_7014 _
  exact ⟨_, r ∘ y', ⟨ha, r ∘ y, r ∘ x', c1 _ _ (j 0 1) aux_sym_619.1.1.1, c2 _ _ (j 2 1) aux_sym_619.1.1.2, aux_sym_10146 _ _ (j 2 3) aux_sym_619.1.2⟩, j 0 3, aux_sym_619.2⟩
theorem aux_le_lem_6532 (aux_sym_8430 : auxDef_13383) (N : ℕ) : ∃ c : ℕ, ∀ (S : Set (aux_sym_3199 N)) (f f' : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N) (L W i ρ : ℕ) (U h₀ : ℝ) (Ω : Type)
    [Field Ω] [Algebra aux_sym_7787 Ω] (ξ η : Fin N → Ω), aux_sym_2788 f L W U → aux_sym_2788 f' L W U → (aux_sym_333 f' 0 i).d = (aux_sym_333 f 0 i).d → i ≤ L → 1 ≤ ρ →
    ρ * c ≤ i → 0 ≤ h₀ → AuxNs6552 S (W ^ ρ) → Top S (Sum.elim ξ η) → AuxNs292 ξ → range η ⊆ aux_decl_224 (range ξ) →
    AuxNs4233 ξ η (W ^ (2 * i * c)) (fun a b => AuxNs149 f 0 i a ∧ AuxNs149 f' 0 i b ∧ aux_decl_307 (aux_sym_1032 f 0 a i) ≤ U ∧ ∀ l, aux_decl_69 (aux_sym_1032 f' 0 b i l) ≤ h₀) →
      aux_sym_4509 ξ η (W ^ (2 * i * c + 3 * i + 2)) fun a b => AuxNs149 f 0 i a ∧ AuxNs149 f' 0 i b ∧
        ∀ l, aux_decl_69 (aux_sym_1032 f' 0 b i l) ≤ (1 + 1 / (W ^ ρ : ℕ)) * h₀ + W ^ (ρ * c) * (U + aux_decl_307 (aux_sym_1032 f 0 a i)) :=
  (aux_sym_8430 N).imp fun c aux_sym_8430 S f f' L W i ρ U h₀ Ω _ _ ξ η s s' e l r1 r2 h0 d t i' al g => by
  have h := s.two
  have l' : 0 + i ≤ L := by omega
  have d' := aux_lem_31648 h (s.aux_le_lem_6814 l').2 (b := c) le_rfl
  obtain ⟨o, o'⟩ := g.aux_decl_7 fun _ _ p => ⟨p.1, p.2.1⟩
  refine (((eval_ne_zero_of_mvpoly_aeval_lem (aeval_iff_lem_9.1 o) (s.mvpoly_le_lem_344 l')).swap.aux_decl_400 (eval_ne_zero_of_mvpoly_aeval_lem (aeval_iff_lem_9.1 o') (s'.mvpoly_le_lem_344 l'))).aux_decl_400
    (aux_sym_8430 S _ _ Ω ξ η (W ^ ρ) U h₀ (aux_le_lem_6725 h r1) ((aux_lem_31648 h le_rfl r2).trans (s.aux_le_lem_6814 l').1) e s.one h0 d t i'
      (fun l => aux_sym_6566.1 (al ⟨l, rfl⟩)) (g.mono (fun a b p => ⟨s.aux_decl_176 l' p.1, s'.aux_decl_176 l' p.2.1, by
        rw [p.1.aux_sym_333.2, p.2.1.aux_sym_333.2]; exact p.2.2⟩) d'))).mono (fun a b ⟨⟨p, p'⟩, q⟩ => ?_)
    (aux_lem_19528 h (aux_lem_19528 h le_rfl le_rfl (c := 3 * i + 1) (by omega)) d' (by omega))
  have p := aeval_iff_lem_9.2 p
  have p' := aeval_iff_lem_9.2 p'
  have := q (s.aux_decl_176 l' p) (s'.aux_decl_176 l' p')
  rw [p.aux_sym_333.2, p'.aux_sym_333.2, ← Nat.cast_pow, ← pow_mul, Nat.cast_pow W (ρ * c)] at this
  exact ⟨p, p', this⟩
section
variable {α : Type} (T : α → α → Prop)
def aux_sym_3464 (n : ℕ) : α → α → Prop := Nat.rec Eq (fun _ R a c => a = c ∨ ∃ b, T a b ∧ R b c) n
variable {T}
theorem aux_sym_3464.up {n : ℕ} : ∀ {a b}, aux_sym_3464 T n a b → aux_sym_3464 T (n + 1) a b ∧ ∀ c, T b c → aux_sym_3464 T (n + 1) a c := by
  induction n with
  | zero => rintro a _ rfl; exact ⟨.inl rfl, fun c h => .inr ⟨c, h, rfl⟩⟩
  | succ n ih =>
    rintro a b (rfl | ⟨d, h, k⟩)
    · exact ⟨.inl rfl, fun c h => .inr ⟨c, h, .inl rfl⟩⟩
    · exact ⟨.inr ⟨d, h, (ih k).1⟩, fun c l => .inr ⟨d, h, (ih k).2 c l⟩⟩
theorem aux_decl_65 {a : α} {n : ℕ} (h : {c | aux_sym_3464 T n a c}.encard ≤ n) : ∃ m < n, ∀ c, Relation.ReflTransGen T a c → aux_sym_3464 T m a c := by
  by_contra! H
  have : ∀ m ≤ n, ((m + 1 : ℕ) : ℕ∞) ≤ {c | aux_sym_3464 T m a c}.encard := fun m => by
    induction m with
    | zero => exact fun _ => one_le_encard_iff_nonempty.2 ⟨a, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, p, q⟩ : ∃ c, aux_sym_3464 T (m + 1) a c ∧ ¬ aux_sym_3464 T m a c := by
        by_contra! K
        obtain ⟨c, p, q⟩ := H m hm
        refine q ?_
        clear q
        induction p with
        | refl => exact K a (.inl rfl)
        | tail _ t i => exact K _ (i.up.2 _ t)
      rw [Nat.cast_succ]
      exact (add_le_add (ih (by omega)) le_rfl).trans ((encard_insert_of_notMem q).ge.trans
        (encard_le_encard (insert_subset p fun _ k => (aux_sym_3464.up k).1)))
  have := (this n le_rfl).trans h
  norm_cast at this; omega
end

end aux_sym_10004.K
