import Proofs.MvPolynomial.MvpolyComplexComputable4
set_option autoImplicit false

noncomputable section
namespace aux_sym_4970.ComplexComputableNs2
open AuxNs1903
theorem aux_decl_233 : Primrec₂ fun a _ : ℕ => 2 * a := (Primrec.nat_double.comp Primrec.fst).to₂
theorem aux_decl_287 : Primrec₂ fun a _ : ℕ => 2 * a + 1 := (Primrec.nat_double_succ.comp Primrec.fst).to₂
theorem aux_sym_838 : Primrec₂ fun a _ : ℕ => a.unpair.2 := (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to₂
theorem aux_sym_2364 : Primrec₂ fun a i : ℕ => Nat.pair a.unpair.1 i := (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to₂
theorem aux_sym_7726 {f : ℕ → ℕ} (h : Primrec f) : Primrec₂ fun a _ : ℕ => f a := (h.comp Primrec.fst).to₂

section
variable {σ : Type} {L : σ → Type} {Γ : List σ} {φ ψ : ∀ M : AuxNs3011 L, aux_sym_6649 M Γ → Prop} {s s' s'' : σ}
theorem aux_decl_314 (h : aux_sym_4950 Γ φ) (e : ∀ M x, φ M x ↔ ψ M x) : aux_sym_4950 Γ ψ := (funext fun M => funext fun x => propext (e M x) : φ = ψ) ▸ h
theorem aux_lem_7871 (h : aux_sym_4950 Γ φ) (h' : aux_sym_4950 Γ ψ) : aux_sym_4950 Γ fun M x => φ M x → ψ M x :=
  aux_decl_314 (h.and h'.not).not fun _ _ => ⟨fun u a => by_contra fun b => u ⟨a, b⟩, fun u a => a.2 (u a.1)⟩
theorem aux_iff_lem_1552 (h : aux_sym_4950 Γ φ) (h' : aux_sym_4950 Γ ψ) : aux_sym_4950 Γ fun M x => φ M x ↔ ψ M x := aux_decl_314 ((aux_lem_7871 h h').and (aux_lem_7871 h' h)) fun _ _ => iff_def.symm
theorem aux_sym_3764 {χ : ∀ M : AuxNs3011 L, aux_sym_6649 M (s :: Γ) → Prop} (h : aux_sym_4950 (s :: Γ) χ) : aux_sym_4950 Γ fun M e => ∃ x : M.T s, χ M (x, e) := aux_decl_314 h.not.all.not fun _ _ => not_forall_not
theorem ev {χ : ∀ M : AuxNs3011 L, aux_sym_6649 M [] → Prop} (h : aux_sym_4950 [] χ) (t : χ (aux_sym_5737 L) ()) : aux_sym_9184 fun M => χ M () := ⟨χ, h, t, fun _ u => u⟩
theorem aux_decl_40 : aux_sym_2464 (s :: Γ) s fun (_ : AuxNs3011 L) e => e.1 := .hd Γ s
theorem aux_decl_395 : aux_sym_2464 (s' :: s :: Γ) s fun (_ : AuxNs3011 L) e => e.2.1 := aux_sym_2464.aux_sym_4070 s' (aux_decl_40 (L := L) (Γ := Γ) (s := s))
theorem aux_decl_397 : aux_sym_2464 (s'' :: s' :: s :: Γ) s fun (_ : AuxNs3011 L) e => e.2.2.1 := aux_sym_2464.aux_sym_4070 s'' (aux_decl_395 (L := L) (Γ := Γ) (s := s) (s' := s'))
end

abbrev R (M : aux_sym_6412) (φ : AuxStruct153) : M.T .n → M.T .e → Prop := M.aux_sym_1168 (a := .n) (b := .e) (φ.aux_sym_305 ℂ)
abbrev A (M : aux_sym_6412) : M.T .e → M.T .n → M.T .k := M.ap (a := .e) (b := .n) (c := .k) fun e i => e i
abbrev N (M : aux_sym_6412) (f : ℕ → ℕ → ℕ) : M.T .n → M.T .n → M.T .n := M.ap (a := .n) (b := .n) (c := .n) f
abbrev I (M : aux_sym_6412) : M.T .e → M.T .e → M.T .e := M.ap (a := .e) (b := .e) (c := .e) (aux_sym_3428 (α := ℂ))
abbrev S (M : aux_sym_6412) (r : ℕ → ℕ → ℕ) : M.T .n → M.T .e → M.T .e := M.ap (a := .n) (b := .e) (c := .e) fun (n : ℕ) (e : E) (i : ℕ) => e (r n i)
section
variable {Γ : List aux_sym_8519} {t t' : ∀ M : aux_sym_6412, aux_sym_6649 M Γ → M.T .n} {u u' : ∀ M : aux_sym_6412, aux_sym_6649 M Γ → M.T .e}
theorem aux_sym_10732 (φ : AuxStruct153) (h : aux_sym_2464 Γ .n t) (h' : aux_sym_2464 Γ .e u) : aux_sym_4950 Γ fun M x => R M φ (t M x) (u M x) := aux_sym_4950.aux_sym_1168 _ h h'
theorem aux_sym_6470 (h : aux_sym_2464 Γ .e u) (h' : aux_sym_2464 Γ .n t) : aux_sym_2464 Γ .k fun M x => A M (u M x) (t M x) := aux_sym_2464.ap _ h h'
theorem aux_sym_10779 (f : ℕ → ℕ → ℕ) (h : aux_sym_2464 Γ .n t) (h' : aux_sym_2464 Γ .n t') : aux_sym_2464 Γ .n fun M x => N M f (t M x) (t' M x) := aux_sym_2464.ap _ h h'
theorem aux_sym_2576 (h : aux_sym_2464 Γ .e u) (h' : aux_sym_2464 Γ .e u') : aux_sym_2464 Γ .e fun M x => I M (u M x) (u' M x) := aux_sym_2464.ap _ h h'
theorem aux_sym_569 (r : ℕ → ℕ → ℕ) (h : aux_sym_2464 Γ .n t) (h' : aux_sym_2464 Γ .e u) : aux_sym_2464 Γ .e fun M x => S M r (t M x) (u M x) := aux_sym_2464.ap _ h h'
theorem aux_decl_148 : aux_sym_2464 Γ .n fun (M : aux_sym_6412) _ => aux_sym_225 M 0 := aux_sym_2464.aux_sym_1771 (aux_sym_10005 := aux_sym_10005) Γ .n (0 : ℕ)
theorem aux_decl_162 : aux_sym_2464 Γ .n fun (M : aux_sym_6412) _ => aux_sym_225 M 1 := (aux_sym_10779 (fun a _ => a + 1) (aux_decl_148 (Γ := Γ)) aux_decl_148 :)
theorem aux_decl_177 : aux_sym_2464 Γ .n fun (M : aux_sym_6412) _ => aux_sym_225 M 2 := (aux_sym_10779 (fun a _ => a + 1) (aux_decl_162 (Γ := Γ)) aux_decl_162 :)
end
theorem aux_sym_3724 (φ : AuxStruct153) {χ : ∀ M : aux_sym_6412, aux_sym_6649 M [aux_sym_8519.e, aux_sym_8519.n] → Prop} (h : aux_sym_4950 [aux_sym_8519.e, aux_sym_8519.n] χ) (t : ∀ (a : ℕ) (e : E), φ.aux_sym_305 ℂ a e ↔ χ (aux_sym_5737 aux_sym_10005) (e, a, ())) :
    aux_sym_9184 fun M : aux_sym_6412 => ∀ x e, R M φ x e ↔ χ M (e, x, ()) := (ev (aux_iff_lem_1552 (aux_sym_10732 φ aux_decl_395 aux_decl_40) h).all.all t).mono fun _ u => u

theorem aux_eq_lem_9108 {α : Type} (e e' : ℕ → α) (i : ℕ) : aux_sym_3428 e e' (2 * i) = e i := by
  rw [aux_sym_3428, if_pos (Nat.mul_mod_right 2 i), Nat.mul_div_cancel_left i two_pos]
theorem aux_eq_lem_12359 {α : Type} (e e' : ℕ → α) (i : ℕ) : aux_sym_3428 e e' (2 * i + 1) = e' i := by
  rw [aux_sym_3428, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
theorem aux_lt_lem_1223 {α : Type} {e e' v v' : ℕ → α} {m : ℕ} (h : ∀ i < m, e i = v i) (h' : ∀ i < m, e' i = v' i) : ∀ i < m, aux_sym_3428 e e' i = aux_sym_3428 v v' i := fun i l => by
  rw [aux_sym_3428, aux_sym_3428, h _ ((Nat.div_le_self i 2).trans_lt l), h' _ ((Nat.div_le_self i 2).trans_lt l)]

theorem fin (K : Type) [Field K] (φ : AuxStruct153) : ∀ n, ∃ m, ∀ e v : ℕ → K, (∀ i < m, e i = v i) → (φ.aux_sym_305 K n e ↔ φ.aux_sym_305 K n v) := by
  induction φ with
  | add => exact fun n => ⟨3, fun e v h => show e 0 + e 1 = e 2 ↔ v 0 + v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | mul => exact fun n => ⟨3, fun e v h => show e 0 * e 1 = e 2 ↔ v 0 * v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | one => exact fun n => ⟨1, fun e v h => show e 0 = 1 ↔ v 0 = 1 by rw [h 0 (by omega)]⟩
  | not φ ih => exact fun n => (ih n).imp fun m a e v h => not_congr (a e v h)
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨m, a⟩ := ih n
    obtain ⟨m', b⟩ := ih' n
    exact ⟨m + m', fun e v h => and_congr (a e v fun i l => h i (by omega)) (b e v fun i l => h i (by omega))⟩
  | ex φ ih => exact fun n => (ih n).imp fun m a e v h => exists_congr fun e' => a _ _ (aux_lt_lem_1223 h fun _ _ => rfl)
  | all φ ih =>
    intro n
    choose m a using ih
    exact ⟨(Finset.range n.unpair.2).sup fun j => m (Nat.pair n.unpair.1 j), fun e v h => forall₂_congr fun j l => a _ e v fun i u =>
      h i (u.trans_le (Finset.le_sup (f := fun j => m (Nat.pair n.unpair.1 j)) (Finset.mem_range.2 l)))⟩
  | aux_sym_9758 f r hf hr φ ih =>
    intro n
    obtain ⟨m, a⟩ := ih (f n)
    exact ⟨(Finset.range m).sup (r n) + 1, fun e v h => a _ _ fun i l => h _ (Nat.lt_succ_of_le (Finset.le_sup (f := r n) (Finset.mem_range.2 l)))⟩

theorem aux_lem_5035 (rep : auxDef_380) : aux_sym_9184 fun M : aux_sym_6412 => ∀ e e', aux_sym_2124 M (I M e e') = aux_sym_3428 (aux_sym_2124 M e) (aux_sym_2124 M e') := by
  have s : aux_sym_9184 fun M : aux_sym_6412 => ∀ e e' x, A M (I M e e') (N M (fun a _ => 2 * a) x x) = A M e x ∧ A M (I M e e') (N M (fun a _ => 2 * a + 1) x x) = A M e' x :=
    (ev (L := aux_sym_10005) ((aux_sym_4950.eq (Γ := [aux_sym_8519.n, aux_sym_8519.e, aux_sym_8519.e]) (aux_sym_6470 (aux_sym_2576 aux_decl_397 aux_decl_395) (aux_sym_10779 (fun a _ => 2 * a) aux_decl_40 aux_decl_40)) (aux_sym_6470 aux_decl_397 aux_decl_40)).and
      (aux_sym_4950.eq (aux_sym_6470 (aux_sym_2576 aux_decl_397 aux_decl_395) (aux_sym_10779 (fun a _ => 2 * a + 1) aux_decl_40 aux_decl_40)) (aux_sym_6470 aux_decl_395 aux_decl_40))).all.all.all fun (e e' : E) (x : ℕ) => ⟨aux_eq_lem_9108 e e' x, aux_eq_lem_12359 e e' x⟩).mono fun _ u => u
  refine (s.aux_decl_400 ((rep.1 _ aux_decl_233).aux_decl_400 (rep.1 _ aux_decl_287))).mono fun M h e e' => funext fun i => ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [aux_eq_lem_9108]
    exact (congrArg (A M (I M e e')) (h.2.1 j j)).symm.trans (h.1 e e' _).1
  · rw [aux_eq_lem_12359]
    exact (congrArg (A M (I M e e')) (h.2.2 j j)).symm.trans (h.1 e e' _).2

theorem aux_sym_3101 (rep : auxDef_380) {r : ℕ → ℕ → ℕ} (hr : Primrec₂ r) : aux_sym_9184 fun M : aux_sym_6412 => ∀ a e, aux_sym_2124 M (S M r (aux_sym_225 M a) e) = fun i => aux_sym_2124 M e (r a i) := by
  have s : aux_sym_9184 fun M : aux_sym_6412 => ∀ x e y, A M (S M r x e) y = A M e (N M r x y) :=
    (ev (L := aux_sym_10005) (aux_sym_4950.eq (Γ := [aux_sym_8519.n, aux_sym_8519.e, aux_sym_8519.n]) (aux_sym_6470 (aux_sym_569 r aux_decl_397 aux_decl_395) aux_decl_40) (aux_sym_6470 aux_decl_395 (aux_sym_10779 r aux_decl_397 aux_decl_40))).all.all.all fun _ _ _ => rfl).mono fun _ u => u
  exact (s.aux_decl_400 (rep.1 r hr)).mono fun M h a e => funext fun i => (h.1 _ e _).trans (congrArg (A M e) (h.2 a i))

theorem aux_lem_7747 : auxDef_7186 := by
  intro rep aux_sym_4696 φ
  induction φ with
  | add =>
    exact (aux_sym_3724 .add (aux_sym_4950.eq (aux_sym_2464.ap (c := aux_sym_8519.k) (fun x y : ℂ => x + y) (aux_sym_6470 aux_decl_40 aux_decl_148) (aux_sym_6470 aux_decl_40 aux_decl_162)) (aux_sym_6470 aux_decl_40 aux_decl_177)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.1 (aux_sym_2124 M e 0) (aux_sym_2124 M e 1)).symm)
  | mul =>
    exact (aux_sym_3724 .mul (aux_sym_4950.eq (aux_sym_2464.ap (c := aux_sym_8519.k) (fun x y : ℂ => x * y) (aux_sym_6470 aux_decl_40 aux_decl_148) (aux_sym_6470 aux_decl_40 aux_decl_162)) (aux_sym_6470 aux_decl_40 aux_decl_177)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.2.1 (aux_sym_2124 M e 0) (aux_sym_2124 M e 1)).symm)
  | one => exact (aux_sym_3724 .one (aux_sym_4950.eq (aux_sym_6470 aux_decl_40 aux_decl_148) (aux_sym_2464.aux_sym_1771 _ aux_sym_8519.k (1 : ℂ))) fun _ _ => Iff.rfl).mono fun M h F f a e => (h _ e).trans (Eq.congr_right f.2.2.symm)
  | not φ ih => exact ((aux_sym_3724 φ.not (aux_sym_4950.not (aux_sym_10732 φ aux_decl_395 aux_decl_40)) fun _ _ => Iff.rfl).aux_decl_400 ih).mono fun M h F f a e => (h.1 _ e).trans (not_congr (h.2 F f a e))
  | and φ ψ ih ih' =>
    exact ((aux_sym_3724 (φ.and ψ) (aux_sym_4950.and (aux_sym_10732 φ aux_decl_395 aux_decl_40) (aux_sym_10732 ψ aux_decl_395 aux_decl_40)) fun _ _ => Iff.rfl).aux_decl_400 (ih.aux_decl_400 ih')).mono fun M h F f a e =>
      (h.1 _ e).trans (and_congr (h.2.1 F f a e) (h.2.2 F f a e))
  | ex φ ih =>
    refine ((aux_sym_3724 φ.ex (aux_sym_3764 (s := aux_sym_8519.e) (aux_sym_10732 φ aux_decl_397 (aux_sym_2576 aux_decl_395 aux_decl_40))) fun _ _ => Iff.rfl).aux_decl_400 (ih.aux_decl_400 ((aux_lem_5035 rep).aux_decl_400 aux_sym_4696))).mono fun M h F f a e => (h.1 _ e).trans ?_
    obtain ⟨m, hm⟩ := @fin _ F φ a
    have k : ∀ e', R M φ (aux_sym_225 M a) (I M e e') ↔ @AuxStruct153.aux_sym_305 _ F φ a (aux_sym_3428 (aux_sym_2124 M e) (aux_sym_2124 M e')) := fun e' => by
      rw [← h.2.2.1 e e']
      exact h.2.1 F f a _
    refine ⟨fun ⟨e', u⟩ => ⟨_, (k e').1 u⟩, fun ⟨v, u⟩ => ?_⟩
    obtain ⟨e', he⟩ := h.2.2.2.2 v m
    exact ⟨e', (k e').2 ((hm _ _ (aux_lt_lem_1223 (fun _ _ => rfl) he)).2 u)⟩
  | all φ ih =>
    refine ((aux_sym_3724 φ.all (aux_sym_4950.all (s := aux_sym_8519.n) (aux_lem_7871 (aux_sym_4950.aux_sym_1168 (a := aux_sym_8519.n) (b := aux_sym_8519.n) (fun x y : ℕ => x < y) aux_decl_40 (aux_sym_10779 (fun a _ => a.unpair.2) aux_decl_397 aux_decl_397))
      (aux_sym_10732 φ (aux_sym_10779 (fun a i => Nat.pair a.unpair.1 i) aux_decl_397 aux_decl_40) aux_decl_395))) fun _ _ => Iff.rfl).aux_decl_400 (ih.aux_decl_400 (rep.2.aux_decl_400 ((rep.1 _ aux_sym_838).aux_decl_400 (rep.1 _ aux_sym_2364))))).mono
        fun M h F f a e => (h.1 _ e).trans ?_
    have l : ∀ y, M.aux_sym_1168 (a := .n) (b := .n) (fun x y : ℕ => x < y) y (N M (fun a _ => a.unpair.2) (aux_sym_225 M a) (aux_sym_225 M a)) ↔ ∃ i < a.unpair.2, y = aux_sym_225 M i := fun y =>
      (iff_of_eq (congrArg (M.aux_sym_1168 (a := .n) (b := .n) (fun x y : ℕ => x < y) y) (h.2.2.2.1 a a))).trans (h.2.2.1 y _)
    have k : ∀ i, R M φ (N M (fun a i => Nat.pair a.unpair.1 i) (aux_sym_225 M a) (aux_sym_225 M i)) e ↔ @AuxStruct153.aux_sym_305 _ F φ (Nat.pair a.unpair.1 i) (aux_sym_2124 M e) := fun i =>
      (iff_of_eq (congrArg (fun x => R M φ x e) (h.2.2.2.2 a i))).trans (h.2.1 F f _ e)
    refine ⟨fun u i b => (k i).1 (u _ ((l _).2 ⟨i, b, rfl⟩)), fun u y b => ?_⟩
    obtain ⟨i, c, rfl⟩ := (l y).1 b
    exact (k i).2 (u i c)
  | aux_sym_9758 g r hg hr φ ih =>
    refine ((aux_sym_3724 (.aux_sym_9758 g r hg hr φ) (aux_sym_10732 φ (aux_sym_10779 (fun a _ => g a) aux_decl_395 aux_decl_395) (aux_sym_569 r aux_decl_395 aux_decl_40)) fun _ _ => Iff.rfl).aux_decl_400 (ih.aux_decl_400 ((aux_sym_3101 rep hr).aux_decl_400 (rep.1 _ (aux_sym_7726 hg))))).mono
      fun M h F f a e => (h.1 _ e).trans ?_
    exact (iff_of_eq (congrArg (fun x => R M φ x (S M r (aux_sym_225 M a) e)) (h.2.2.2 a a))).trans ((h.2.1 F f _ _).trans
      (iff_of_eq (congrArg (@AuxStruct153.aux_sym_305 _ F φ (g a)) (h.2.2.1 a e))))
end aux_sym_4970.ComplexComputableNs2
