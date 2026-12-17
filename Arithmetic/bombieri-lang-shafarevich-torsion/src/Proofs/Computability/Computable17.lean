import Proofs.MvPolynomial.MvpolyComplexComputable4
set_option autoImplicit false
namespace aux_sym_4970.ComputableNs4
open AuxNs1903
abbrev AuxNs283 (M : aux_sym_6412) (f : ℕ → ℕ → ℕ) (x y : M.T .n) : M.T .n := M.ap (a := .n) (b := .n) (c := .n) f x y
def R (f : ℕ → ℕ → ℕ) : Prop := aux_sym_9184 fun M : aux_sym_6412 => ∀ a b, AuxNs283 M f (aux_sym_225 M a) (aux_sym_225 M b) = aux_sym_225 M (f a b)
abbrev aux_sym_1183 (t : ∀ M : aux_sym_6412, aux_sym_6649 M [.n, .n] → M.T .n) : Prop := aux_sym_2464 (aux_sym_10005 := aux_sym_10005) [aux_sym_8519.n, aux_sym_8519.n] aux_sym_8519.n t
theorem aux_sym_4382 : aux_sym_1183 fun _ e => e.2.1 := (aux_sym_2464.aux_sym_4070 aux_sym_8519.n (aux_sym_2464.hd (aux_sym_10005 := aux_sym_10005) [] aux_sym_8519.n) :)
theorem aux_decl_309 : aux_sym_1183 fun _ e => e.1 := aux_sym_2464.hd [aux_sym_8519.n] aux_sym_8519.n
theorem aux_sym_3795 : aux_sym_1183 fun M _ => aux_sym_225 M 0 := aux_sym_2464.aux_sym_1771 (aux_sym_10005 := aux_sym_10005) [aux_sym_8519.n, aux_sym_8519.n] aux_sym_8519.n (0 : ℕ)
variable {t u : ∀ M : aux_sym_6412, aux_sym_6649 M [.n, .n] → M.T .n} {f g h p : ℕ → ℕ → ℕ}
theorem aux_sym_323 (f : ℕ → ℕ → ℕ) (a : aux_sym_1183 t) (b : aux_sym_1183 u) : aux_sym_1183 fun M e => AuxNs283 M f (t M e) (u M e) := (aux_sym_2464.ap (aux_sym_10005 := aux_sym_10005) (a := aux_sym_8519.n) (b := aux_sym_8519.n) (c := aux_sym_8519.n) f a b :)
theorem ev (a : aux_sym_1183 t) (b : aux_sym_1183 u) (e : ∀ x y : ℕ, t (aux_sym_5737 aux_sym_10005) (y, x, ()) = u (aux_sym_5737 aux_sym_10005) (y, x, ())) : aux_sym_9184 fun M : aux_sym_6412 => ∀ x y : M.T aux_sym_8519.n, t M (y, x, ()) = u M (y, x, ()) :=
  ⟨_, (aux_sym_4950.eq a b).all.all, e, fun _ h => h⟩
theorem aux_sym_43 (M : aux_sym_6412) (a : ℕ) : aux_sym_225 M (a + 1) = AuxNs283 M (fun a _ => a + 1) (aux_sym_225 M a) (aux_sym_225 M a) := Function.iterate_succ_apply' _ _ _
theorem aux_decl_90 : R fun a _ => a := (ev (aux_sym_323 (fun a _ => a) aux_sym_4382 aux_decl_309) aux_sym_4382 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem snd : R fun _ b => b := (ev (aux_sym_323 (fun _ b => b) aux_sym_4382 aux_decl_309) aux_decl_309 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem aux_sym_1389 : R fun _ _ => 0 := (ev (aux_sym_323 (fun _ _ => 0) aux_sym_4382 aux_decl_309) aux_sym_3795 fun _ _ => rfl).mono fun _ e _ _ => e _ _
theorem aux_lem_19778 : R fun a _ => a + 1 := (ev (aux_sym_323 (fun a _ => a + 1) aux_sym_4382 aux_decl_309) (aux_sym_323 (fun a _ => a + 1) aux_sym_4382 aux_sym_4382) fun _ _ => rfl).mono fun M e a _ => (e _ _).trans (aux_sym_43 M a).symm
theorem R.aux_decl_406 (a : R f) (b : R g) (c : R h) : R fun x y => f (g x y) (h x y) :=
  ((ev (aux_sym_323 (fun x y => f (g x y) (h x y)) aux_sym_4382 aux_decl_309) (aux_sym_323 f (aux_sym_323 g aux_sym_4382 aux_decl_309) (aux_sym_323 h aux_sym_4382 aux_decl_309)) fun _ _ => rfl).aux_decl_400 (a.aux_decl_400 (b.aux_decl_400 c))).mono fun M e x y =>
    (e.1 _ _).trans ((congrArg₂ (AuxNs283 M f) (e.2.2.1 x y) (e.2.2.2 x y)).trans (e.2.1 _ _))
theorem R.aux_decl_157 (a : R f) (e : ∀ x y, g x y = f x y) : R g := (funext₂ e : g = f) ▸ a
theorem aux_sym_267 (a : R f) (b : R g) (c : R p) (e0 : ∀ x, h x 0 = f x x) (e1 : ∀ x y, h x (y + 1) = g (p x y) (h x y)) : R h :=
  (((ev (aux_sym_323 h aux_sym_4382 aux_sym_3795) (aux_sym_323 f aux_sym_4382 aux_sym_4382) fun x _ => e0 x).aux_decl_400 (ev (aux_sym_323 h aux_sym_4382 (aux_sym_323 (fun a _ => a + 1) aux_decl_309 aux_decl_309)) (aux_sym_323 g (aux_sym_323 p aux_sym_4382 aux_decl_309) (aux_sym_323 h aux_sym_4382 aux_decl_309)) e1)).aux_decl_400 (a.aux_decl_400 (b.aux_decl_400 c))).mono
    fun M e x y => by
      induction y with
      | zero => exact (e.1.1 _ (aux_sym_225 M 0)).trans ((e.2.1 x x).trans (congrArg _ (e0 x).symm))
      | succ y ih =>
        rw [aux_sym_43, e1]
        exact (e.1.2 _ _).trans ((congrArg₂ (AuxNs283 M g) (e.2.2.2 x y) ih).trans (e.2.2.1 _ _))
theorem add : R (· + ·) := aux_sym_267 aux_decl_90 (aux_lem_19778.aux_decl_406 snd snd) aux_decl_90 (fun _ => rfl) fun _ _ => rfl
theorem mul : R (· * ·) := aux_sym_267 aux_sym_1389 (add.aux_decl_406 snd aux_decl_90) aux_decl_90 (fun _ => rfl) fun _ _ => rfl
theorem aux_sym_60 : R (· - ·) := aux_sym_267 aux_decl_90 (aux_sym_267 (h := fun _ b => b - 1) aux_sym_1389 aux_decl_90 snd (fun _ => rfl) fun _ _ => rfl) aux_decl_90 (fun _ => rfl) fun _ _ => rfl
theorem aux_sym_352 : R Nat.pair := by
  have o := aux_lem_19778.aux_decl_406 aux_sym_1389 aux_sym_1389
  have i := aux_sym_60.aux_decl_406 o (aux_sym_60.aux_decl_406 snd aux_decl_90)
  refine (add.aux_decl_406 (mul.aux_decl_406 (aux_sym_60.aux_decl_406 o i) (add.aux_decl_406 (mul.aux_decl_406 snd snd) aux_decl_90)) (mul.aux_decl_406 i (add.aux_decl_406 (add.aux_decl_406 (mul.aux_decl_406 aux_decl_90 aux_decl_90) aux_decl_90) snd))).aux_decl_157 fun x y => ?_
  rw [Nat.pair]
  split_ifs with l
  · simp [show 1 - (y - x) = 0 by omega]
  · simp [show y - x = 0 by omega]
theorem aux_decl_130 {l : ℕ → ℕ} (a : R f) (e : ∀ x y, l (Nat.pair x y) = f x y) : R fun x _ => l x :=
  (((ev (aux_sym_323 (fun x _ => l x) aux_sym_4382 aux_decl_309) (aux_sym_323 (fun x _ => l x) aux_sym_4382 aux_sym_4382) fun _ _ => rfl).aux_decl_400 (ev (aux_sym_323 (fun x _ => l x) (aux_sym_323 Nat.pair aux_sym_4382 aux_decl_309) (aux_sym_323 Nat.pair aux_sym_4382 aux_decl_309)) (aux_sym_323 f aux_sym_4382 aux_decl_309) e)).aux_decl_400
    (a.aux_decl_400 aux_sym_352)).mono fun M q x y => by
      obtain ⟨⟨b, c⟩, rfl⟩ : ∃ z : ℕ × ℕ, Nat.pair z.1 z.2 = x := ⟨_, Nat.pair_unpair x⟩
      refine (q.1.1 _ _).trans ?_
      show AuxNs283 M _ (aux_sym_225 M (b.pair c)) (aux_sym_225 M (b.pair c)) = aux_sym_225 M (l (b.pair c))
      rw [e, ← q.2.2 b c]
      exact (q.1.2 _ _).trans (q.2.1 b c)
theorem aux_sym_168 {l : ℕ → ℕ} (a : Nat.Primrec l) : R fun x _ => l x := by
  have le : R fun x _ => x.unpair.1 := aux_decl_130 aux_decl_90 fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have aux_sym_4077 : R fun x _ => x.unpair.2 := aux_decl_130 snd fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  induction a with
  | zero => exact aux_sym_1389
  | succ => exact aux_lem_19778
  | left => exact le
  | right => exact aux_sym_4077
  | pair _ _ a b => exact aux_sym_352.aux_decl_406 a b
  | comp _ _ a b => exact a.aux_decl_406 b b
  | @prec f g _ _ a b =>
    exact (aux_sym_267 (h := fun z n => n.rec (f z) fun y IH => g (z.pair (y.pair IH))) a (b.aux_decl_406 (aux_sym_352.aux_decl_406 le (aux_sym_352.aux_decl_406 aux_sym_4077 snd)) snd) aux_sym_352 (fun _ => rfl)
      fun x y => (congrArg (fun q : ℕ × ℕ => g (q.1.pair (q.2.pair _))) (Nat.unpair_pair x y)).symm).aux_decl_406 le aux_sym_4077

theorem rep : aux_sym_4970.auxDef_380 := by
  refine ⟨fun f a => ((aux_sym_168 (Primrec₂.unpaired'.2 a)).aux_decl_406 aux_sym_352 aux_sym_352).aux_decl_157 fun x y => (congrArg (fun q : ℕ × ℕ => f q.1 q.2) (Nat.unpair_pair x y)).symm, ?_⟩
  have z := aux_sym_4950.aux_sym_1168 (aux_sym_10005 := aux_sym_10005) (a := aux_sym_8519.n) (b := aux_sym_8519.n) (· < ·) aux_sym_4382 aux_sym_3795
  have a := aux_sym_4950.aux_sym_1168 (aux_sym_10005 := aux_sym_10005) (a := aux_sym_8519.n) (b := aux_sym_8519.n) (· < ·) aux_sym_4382 (aux_sym_323 (fun a _ => a + 1) aux_decl_309 aux_decl_309)
  have b := aux_sym_4950.aux_sym_1168 (aux_sym_10005 := aux_sym_10005) (a := aux_sym_8519.n) (b := aux_sym_8519.n) (· < ·) aux_sym_4382 aux_decl_309
  have c := aux_sym_4950.eq aux_sym_4382 aux_decl_309
  refine ⟨_, (z.not.and ((a.and (b.not.and c.not)).not.and ((b.and a.not).not.and (c.and a.not).not))).all.all, fun (x y : ℕ) => ?_, fun M e x n => ?_⟩
  · show ¬ x < 0 ∧ ¬ (x < y + 1 ∧ ¬ x < y ∧ ¬ x = y) ∧ ¬ (x < y ∧ ¬ x < y + 1) ∧ ¬ (x = y ∧ ¬ x < y + 1)
    omega
  induction n with
  | zero => exact iff_of_false (e x x).1 fun ⟨_, l, _⟩ => absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨-, p, q, r⟩ := e x (aux_sym_225 M n)
    rw [aux_sym_43, Nat.exists_lt_succ_right, ← ih]
    exact ⟨fun l => by_contra fun o => p ⟨l, not_or.1 o⟩, fun l => by_contra fun o => l.elim (fun l => q ⟨l, o⟩) fun l => r ⟨l, o⟩⟩
end aux_sym_4970.ComputableNs4
