module

public import Proofs.Finset.FinsetMod19

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448

section tot
variable (a : aux_sym_10314) {M : Type} [Fintype M] (v₀ : a.V)

theorem aux_eq_lem_10015 {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → AuxNs119) (z) :
    (a.aux_sym_5038 v₀ c q).aux_decl_350 z = a.aux_decl_350 fun v => z (.inl v) := by
  have : (a.aux_sym_5038 v₀ c q).aux_decl_350 z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.aux_sym_6643 :=
    congrArg (· + a.aux_sym_6643) (Fintype.sum_sum_type _)
  simpa [aux_sym_10314.aux_decl_350] using this

theorem aux_eq_lem_8777 (g : a.X v₀ → ℝ) (x) : (a.auxDef_14259 v₀ g).aux_decl_350 x = a.aux_decl_350 x + g (x v₀) := by
  have : (a.auxDef_14259 v₀ g).aux_decl_350 x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.aux_sym_6643 := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, aux_sym_10314.aux_decl_350]
  ring

theorem sum_lem_51 (c : a.X v₀ → M) (Y : M → aux_sym_10314) (z) : (a.optionDef_2 v₀ c Y).aux_decl_350 z =
    a.aux_decl_350 (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).aux_sym_6643 +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.optionDef_2 v₀ c Y).aux_decl_350 z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).aux_sym_6643 else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.aux_sym_6643 := by
    refine (congrArg (· + a.aux_sym_6643) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, aux_sym_10314.aux_decl_350]
  ring
end tot

def triv : aux_sym_10314 := aux_sym_10314.aux_sym_303 (V := Empty) Unit Empty.elim

theorem aux_eq_lem_527 (x) : triv.T x = 1 := by simp [triv, aux_sym_10314.aux_sym_303]

theorem aux_ne_zero_lem_590 : triv.T ≠ 0 := fun h => one_ne_zero ((aux_eq_lem_527 fun u : Empty => u.elim).symm.trans (congrFun h _))

namespace aux_sym_10453
variable {H : AuxNs3734} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def aux_decl_669 (H : AuxNs3734) (K : Type) [Fintype K] : aux_sym_10453 H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : aux_sym_10453 H K') (Z : aux_sym_10453 H K) (h s : ℝ)

def aux_sym_111 : Bool → aux_sym_10314 := Bool.rec triv (P.auxDef_12847 h h)

def aux_sym_8914 : aux_sym_10314 := ((aux_decl_669 H K ⊞ Z).auxDef_12847 h s).optionDef_2 .o (aux_sym_5829 (aux_decl_669 H K) Z h s .o) (aux_sym_111 P h)

def auxDef_12238 : aux_sym_10314 := ((P.aux_sym_3228 K ⊞ Z).auxDef_12847 h s).aux_sym_5038 .o (aux_sym_5829 (P.aux_sym_3228 K) Z h s .o) H.d

def auxDef_3794 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (auxDef_12238 P Z h s).X v := Sum.rec (aux_sym_7379.auxDef_202 a b k x) β

def optionDef_39 (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.auxDef_12847 h h).X v)) :
    ∀ v, (aux_sym_8914 P Z h s).X v :=
  Sum.rec (aux_sym_7379.auxDef_202 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem aux_eq_lem_5254 (x : ∀ v, (auxDef_12238 P Z h s).X v) : ∃ a b k y β, x = auxDef_3794 P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.aux_sym_8526 l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem aux_eq_lem_2763 (x : ∀ v, (aux_sym_8914 P Z h s).X v) : ∃ a b k x' y, x = optionDef_39 P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.aux_sym_8526 l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def optionDef_4 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.auxDef_12847 h h).X v) :=
  aux_sym_7379.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def auxDef_11736 (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (auxDef_12238 P Z h s).X v) : ∀ v, (aux_sym_8914 P Z h s).X v :=
  optionDef_39 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (auxDef_11736 (fun l => x (.inl (.aux_sym_8526 l))) fun l => x (.inr l))
    (optionDef_4 P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.aux_sym_8526 l))) fun l => x (.inr l))

theorem aux_lem_19670 (a b k x β) : split P Z h s (auxDef_3794 P Z h s a b k x β) =
    optionDef_39 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (auxDef_11736 x β) (optionDef_4 P Z h a b x β) := rfl

theorem aux_lem_26474 : Loc (auxDef_12238 P Z h s) (aux_sym_8914 P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.aux_sym_8526 l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.aux_sym_8526 l)) rfl)

theorem aux_injective_lem_327 : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := aux_eq_lem_5254 P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := aux_eq_lem_5254 P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have aux_sym_8407 : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have aux_sym_6691 : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have aux_sym_5404 : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have aux_sym_5336 : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.aux_sym_8526 l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .aux_sym_8526 l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [aux_sym_5336]

open Classical in
theorem aux_eq_lem_15385 (a b k x β) : (auxDef_12238 P Z h s).T (auxDef_3794 P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.aux_sym_3228 K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem aux_lem_11585 {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (aux_sym_7379.auxDef_202 a' b' k' x' v)) :
    aux_sym_10314.aux_sym_1333 (X := fun m => (aux_sym_111 P h m).X) true (aux_sym_111 P h true).T (fun p => optionDef_39 P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  aux_eq_lem_14139 (X := fun m => (aux_sym_111 P h m).X) (i := true) (x := aux_sym_7379.auxDef_202 a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem aux_eq_lem_9498 {a b k x y} (hy : ∀ v, y v = none) :
    aux_sym_10314.aux_sym_1333 (X := fun m => (aux_sym_111 P h m).X) false (aux_sym_111 P h false).T (fun p => optionDef_39 P Z h s a b k x y (.inr p)) = 1 :=
  (aux_eq_lem_14139 (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (aux_eq_lem_527 _)

theorem aux_eq_lem_10545 (a b k x y) : (aux_sym_8914 P Z h s).T (optionDef_39 P Z h s a b k x y) = (aux_decl_669 H K ⊞ Z).T a b k x *
    aux_sym_10314.aux_sym_1333 (X := fun m => (aux_sym_111 P h m).X) a.isLeft (aux_sym_111 P h a.isLeft).T fun p => optionDef_39 P Z h s a b k x y (.inr p) :=
  rfl

theorem aux_sym_4511 {a b k x y} (hx : (aux_sym_8914 P Z h s).T (optionDef_39 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (aux_sym_7379.auxDef_202 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [aux_eq_lem_10545] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := aux_ne_zero_lem_757 (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := aux_sym_7379.aux_lem_25038 y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem aux_lem_8720 (a b k' k x) : split P Z h s (auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    optionDef_39 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (aux_sym_7379.auxDef_202 a b k' x v) := by
  rw [aux_lem_19670]
  congr 1
  funext v
  cases v <;> rfl

theorem aux_lem_33011 (a b k x) : split P Z h s (auxDef_3794 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    optionDef_39 P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [aux_lem_19670]
  congr 1
  funext v
  cases v <;> rfl

theorem aux_sym_8475 (x) (hx : (aux_sym_8914 P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (auxDef_3794 P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := aux_eq_lem_2763 P Z h s x
  rcases aux_sym_4511 P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [aux_lem_8720, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [aux_lem_33011, funext hy]⟩

theorem aux_sym_3924 (x) (hx : (auxDef_12238 P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = auxDef_3794 P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := aux_eq_lem_5254 P Z h s x
  rw [aux_eq_lem_15385] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem aux_lem_20824 (a b k' k x) : (auxDef_12238 P Z h s).T (auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (aux_sym_8914 P Z h s).T (split P Z h s (auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [aux_lem_8720, aux_eq_lem_10545, aux_eq_lem_15385]
  exact Eq.trans (by simp) (congrArg _ (aux_lem_11585 P Z h s fun _ => rfl).symm)

theorem aux_lem_12593 (a b k x) : (auxDef_12238 P Z h s).T (auxDef_3794 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (aux_sym_8914 P Z h s).T (split P Z h s (auxDef_3794 P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [aux_lem_33011, aux_eq_lem_10545, aux_eq_lem_15385]
  exact Eq.trans (by simp) (congrArg _ (aux_eq_lem_9498 P Z h s fun _ => rfl).symm)

theorem aux_eq_lem_1659 (x) : (auxDef_12238 P Z h s).T x = (aux_sym_8914 P Z h s).T (split P Z h s x) := by
  by_cases h1 : (auxDef_12238 P Z h s).T x = 0
  · by_contra aux_sym_8036
    rcases aux_sym_8475 P Z h s _ fun h2 => aux_sym_8036 (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact aux_sym_8036 (aux_injective_lem_327 P Z h s e ▸ aux_lem_20824 P Z h s a b k' k y)
    · exact aux_sym_8036 (aux_injective_lem_327 P Z h s e ▸ aux_lem_12593 P Z h s a b k y)
  · rcases aux_sym_3924 P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [aux_lem_20824 P Z h s a b k' k y, aux_lem_12593 P Z h s a b k y]

theorem sum_lem_228 (a b k x y) : (aux_sym_8914 P Z h s).aux_decl_350 (optionDef_39 P Z h s a b k x y) =
    (aux_decl_669 H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.auxDef_12847 h h).wt v) := by
  have h0 : ∀ m, (aux_sym_111 P h m).aux_sym_6643 = 0 := by rintro (_ | _) <;> rfl
  refine (sum_lem_51 _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← sum_eq_lem_255 (aux_decl_669 H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem aux_eq_lem_8730 (x) (hx : (auxDef_12238 P Z h s).T x ≠ 0) : (auxDef_12238 P Z h s).aux_decl_350 x = (aux_sym_8914 P Z h s).aux_decl_350 (split P Z h s x) := by
  refine (aux_eq_lem_10015 _ _ _ _ _).trans ?_
  rcases aux_sym_3924 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [aux_lem_8720, sum_lem_228]
    refine (sum_eq_lem_255 (P.aux_sym_3228 K ⊞ Z) h s _ _ _ _).trans ?_
    have := sum_eq_lem_255 P h h a b k' y
    simp only [aux_sym_10314.aux_decl_350, add_zero] at this
    simp [H.fld_392, this]
  · rw [aux_lem_33011, sum_lem_228]
    refine (sum_eq_lem_255 (P.aux_sym_3228 K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem aux_lem_25801 : (auxDef_12238 P Z h s).aux_sym_7606 (aux_sym_8914 P Z h s) ∧ (aux_sym_8914 P Z h s).aux_sym_7606 (auxDef_12238 P Z h s) :=
  aux_lem_5508 (split P Z h s) (aux_lem_26474 P Z h s) (aux_injective_lem_327 P Z h s) (aux_eq_lem_1659 P Z h s)
    (fun x hx => by rcases aux_sym_8475 P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (aux_eq_lem_8730 P Z h s)

end aux_sym_10453
end aux_sym_4249.AuxNs65.AuxNs1448
