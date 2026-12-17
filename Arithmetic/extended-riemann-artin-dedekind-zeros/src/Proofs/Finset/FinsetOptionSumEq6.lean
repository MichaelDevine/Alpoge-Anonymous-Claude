module

public import Proofs.Finset.FinsetMod40

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448

section tot
variable (a : aux_sym_10314) {M : Type} [Fintype M] (v₀ : a.V)

private theorem aux_eq_lem_10015 {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → AuxNs119)
    (z) : (a.aux_sym_5038 v₀ c q).aux_decl_350 z = a.aux_decl_350 fun v => z (.inl v) := by
  change (∑ v : a.V ⊕ Q, _) + _ = _
  simp [aux_sym_10314.aux_decl_350, aux_sym_10314.aux_sym_5038, Fintype.sum_sum_type]

private theorem sum_lem_51 (c : a.X v₀ → M) (Y : M → aux_sym_10314)
    (z : ∀ v, (a.optionDef_2 v₀ c Y).X v) : (a.optionDef_2 v₀ c Y).aux_decl_350 z = a.aux_decl_350 (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).aux_sym_6643 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  change (∑ v : a.V ⊕ Σ m, (Y m).V, _) + _ = _
  simp [aux_sym_10314.aux_decl_350, aux_sym_10314.optionDef_2, Fintype.sum_sum_type, sum_add_distrib, sum_dite_eq']
  ring

end tot

def triv : aux_sym_10314 := aux_sym_10314.aux_sym_303 (V := Empty) Unit Empty.elim

theorem aux_eq_lem_527 (x) : triv.T x = 1 := by simp [triv, aux_sym_10314.aux_sym_303]

theorem aux_ne_zero_lem_590 : triv.T ≠ 0 := fun h => by
  simpa [aux_eq_lem_527] using congrFun h fun e => Empty.elim e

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

def auxDef_3794 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (β : H.L → Bool) : ∀ v, (auxDef_12238 P Z h s).X v := Sum.rec (aux_sym_7379.auxDef_202 a b k x) β

def optionDef_39 (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (y : ∀ v, Option ((P.auxDef_12847 h h).X v)) : ∀ v, (aux_sym_8914 P Z h s).X v :=
  Sum.rec (aux_sym_7379.auxDef_202 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem aux_eq_lem_5254 (x : ∀ v, (auxDef_12238 P Z h s).X v) :
    ∃ a b k y β, x = auxDef_3794 P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.aux_sym_8526 l)), fun l => x (.inr l),
    funext fun v => by rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem aux_eq_lem_2763 (x : ∀ v, (aux_sym_8914 P Z h s).X v) : ∃ a b k x' y, x = optionDef_39 P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.aux_sym_8526 l)),
    fun v => x (.inr ⟨true, v⟩), funext fun v => by
      rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩ <;> first | rfl | exact Empty.elim v⟩

def optionDef_4 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.auxDef_12847 h h).X v) :=
  aux_sym_7379.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2))
    fun l => if β l then some (x l) else none

def auxDef_11736 (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l :=
  fun l => if β l then H.blank l else x l

def split (x : ∀ v, (auxDef_12238 P Z h s).X v) : ∀ v, (aux_sym_8914 P Z h s).X v :=
  optionDef_39 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z)))
    (x (.inl .t)) (auxDef_11736 (fun l => x (.inl (.aux_sym_8526 l))) fun l => x (.inr l))
    (optionDef_4 P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.aux_sym_8526 l))) fun l => x (.inr l))

theorem aux_lem_19670 (a b k x β) : split P Z h s (auxDef_3794 P Z h s a b k x β) =
    optionDef_39 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (auxDef_11736 x β) (optionDef_4 P Z h a b x β) :=
  rfl

theorem aux_lem_26474 : Loc (auxDef_12238 P Z h s) (aux_sym_8914 P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ hx
  · exact congrArg (Sum.map (fun _ => ()) id) (hx (.inl .o) rfl)
  · exact congrArg (Sum.map (·.2) id) (hx (.inl .z) rfl)
  · exact hx (.inl .t) rfl
  · exact congrArg₂ (fun (c : Bool) y => if c then H.blank l else y) (hx (.inr l) rfl)
      (hx (.inl (.aux_sym_8526 l)) rfl)
  · exact Empty.elim v
  rcases v with _ | _ | _ | l
  · exact congrArg Sum.getLeft? (hx (.inl .o) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1))
      (hx (.inl .z) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2))
      (hx (.inl .z) rfl)
  · exact congrArg₂ (fun (c : Bool) (y : H.X l) => if c then some y else none) (hx (.inr l) rfl)
      (hx (.inl (.aux_sym_8526 l)) rfl)

theorem aux_injective_lem_327 : Function.Injective (split P Z h s) := by
  intro x₁ x₂ he
  obtain ⟨a, b, k, x, β, rfl⟩ := aux_eq_lem_5254 P Z h s x₁
  obtain ⟨a', b', k', x', β', rfl⟩ := aux_eq_lem_5254 P Z h s x₂
  have e := congrFun he
  have ha : a.map (fun _ => ()) id = a'.map (fun _ => ()) id ∧ a.getLeft? = a'.getLeft? :=
    ⟨e (.inl .o), e (.inr ⟨true, .o⟩)⟩
  have hb : b.map (·.2) id = b'.map (·.2) id ∧
      b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) ∧
      b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) :=
    ⟨e (.inl .z), e (.inr ⟨true, .z⟩), e (.inr ⟨true, .t⟩)⟩
  have hl : ∀ l, auxDef_11736 x β l = auxDef_11736 x' β' l ∧
      (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
    fun l => ⟨e (.inl (.aux_sym_8526 l)), e (.inr ⟨true, .aux_sym_8526 l⟩)⟩
  obtain rfl : k = k' := e (.inl .t)
  clear he e
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | _ <;> rcases b' with ⟨⟨_, _⟩, _⟩ | _ <;> simp_all
  have h_step_18680 : ∀ l, x l = x' l ∧ β l = β' l := fun l => by
    obtain ⟨h1, h2⟩ := hl l
    clear hl
    simp only [auxDef_11736] at h1
    cases hb : β l <;> cases hb' : β' l <;> simp_all
  obtain rfl : x = x' := funext fun l => (h_step_18680 l).1
  obtain rfl : β = β' := funext fun l => (h_step_18680 l).2
  rfl

open Classical in
theorem aux_eq_lem_15385 (a b k x β) : (auxDef_12238 P Z h s).T (auxDef_3794 P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.aux_sym_3228 K ⊞ Z).T a b k x else 0 :=
  ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem aux_lem_11585 {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (aux_sym_7379.auxDef_202 a' b' k' x' v)) :
    aux_sym_10314.aux_sym_1333 (X := fun m => (aux_sym_111 P h m).X) true (aux_sym_111 P h true).T
      (fun p => optionDef_39 P Z h s a b k x y (.inr p)) = P.T a' b' k' x' :=
  (aux_eq_lem_14139 (i := true) (x := aux_sym_7379.auxDef_202 a' b' k' x')
    (fun (j : Bool) l hj => by cases j; exacts [Empty.elim l, absurd rfl hj]) hy).trans rfl

theorem aux_eq_lem_9498 {a b k x y} (hy : ∀ v, y v = none) :
    aux_sym_10314.aux_sym_1333 (X := fun m => (aux_sym_111 P h m).X) false (aux_sym_111 P h false).T
      (fun p => optionDef_39 P Z h s a b k x y (.inr p)) = 1 :=
  (aux_eq_lem_14139 (i := false) (x := fun l => Empty.elim l)
    (fun (j : Bool) l hj => by cases j; exacts [absurd rfl hj, hy l])
    fun l => Empty.elim l).trans (aux_eq_lem_527 _)

theorem aux_eq_lem_10545 (a b k x y) : (aux_sym_8914 P Z h s).T (optionDef_39 P Z h s a b k x y) = (aux_decl_669 H K ⊞ Z).T a b k x *
    aux_sym_10314.aux_sym_1333 (X := fun m => (aux_sym_111 P h m).X) a.isLeft (aux_sym_111 P h a.isLeft).T
      fun p => optionDef_39 P Z h s a b k x y (.inr p) :=
  rfl

theorem aux_sym_4511 {a b k x y} (hx : (aux_sym_8914 P Z h s).T (optionDef_39 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧
        ∃ a' b' k' x', ∀ v, y v = some (aux_sym_7379.auxDef_202 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  rcases a with ⟨⟩ | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ : b = k ∧ x = H.blank := by by_contra hc; exact h1 (ite_eq_right hc)
    obtain ⟨-, x', hy, -⟩ := aux_ne_zero_lem_757 h2
    obtain ⟨a', b', k', x'', rfl⟩ := aux_sym_7379.aux_lem_25038 x'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x'', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl,
      fun v => (aux_ne_zero_lem_757 h2).1 true v fun e => Bool.noConfusion e⟩

theorem aux_lem_8720 (a b k' k x) :
    split P Z h s (auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      optionDef_39 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (aux_sym_7379.auxDef_202 a b k' x v) := by
  rw [aux_lem_19670]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem aux_lem_33011 (a b k x) :
    split P Z h s (auxDef_3794 P Z h s (.inr a) (.inr b) k x fun _ => false) =
      optionDef_39 P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [aux_lem_19670]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem aux_sym_8475 (x) (hx : (aux_sym_8914 P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (auxDef_3794 P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, u, y, rfl⟩ := aux_eq_lem_2763 P Z h s x
  rcases aux_sym_4511 P Z h s hx with
    ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [aux_lem_8720, funext hy]⟩
  · exact .inr ⟨a', b', k, u, by rw [aux_lem_33011, funext hy]⟩

theorem aux_sym_3924 (x) (hx : (auxDef_12238 P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = auxDef_3794 P Z h s (.inr a) (.inr b) k y fun _ => false := by
  obtain ⟨a, b, k, y, β, rfl⟩ := aux_eq_lem_5254 P Z h s x
  rw [aux_eq_lem_15385] at hx
  split_ifs at hx with hβ
  swap; · exact absurd rfl hx
  obtain rfl : β = fun _ => a.isLeft := funext hβ
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := by by_contra hc; exact hx (ite_eq_right hc)
    exact .inl ⟨a, b, k', _, y, rfl⟩
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact .inr ⟨a, b, k, y, rfl⟩

theorem aux_lem_20824 (a b k' k x) :
    (auxDef_12238 P Z h s).T (auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      (aux_sym_8914 P Z h s).T
        (split P Z h s (auxDef_3794 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [aux_eq_lem_15385, aux_lem_8720, aux_eq_lem_10545]
  simp [aux_lem_11585 P Z h s (y := fun v => some (aux_sym_7379.auxDef_202 a b k' x v)) fun _ => rfl, aux_sym_10453.add]

theorem aux_lem_12593 (a b k x) :
    (auxDef_12238 P Z h s).T (auxDef_3794 P Z h s (.inr a) (.inr b) k x fun _ => false) =
      (aux_sym_8914 P Z h s).T (split P Z h s (auxDef_3794 P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [aux_eq_lem_15385, aux_lem_33011, aux_eq_lem_10545]
  simp [aux_eq_lem_9498 P Z h s (y := fun _ => none) fun _ => rfl, aux_sym_10453.add]

theorem aux_eq_lem_1659 (x) : (auxDef_12238 P Z h s).T x = (aux_sym_8914 P Z h s).T (split P Z h s x) := by
  by_cases hx : (auxDef_12238 P Z h s).T x = 0
  · by_contra aux_sym_8036
    rw [hx] at aux_sym_8036
    rcases aux_sym_8475 P Z h s _ (Ne.symm aux_sym_8036) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩ <;>
      obtain rfl := aux_injective_lem_327 P Z h s e <;> simp_all [aux_lem_20824, aux_lem_12593]
  rcases aux_sym_3924 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  exacts [aux_lem_20824 P Z h s a b k' k y, aux_lem_12593 P Z h s a b k y]

theorem sum_lem_228 (a b k x y) : (aux_sym_8914 P Z h s).aux_decl_350 (optionDef_39 P Z h s a b k x y) =
    (aux_decl_669 H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.auxDef_12847 h h).wt v) := by
  have : IsEmpty (aux_sym_111 P h false).V := ⟨fun v => Empty.elim v⟩
  have w : ∀ m, (aux_sym_111 P h m).aux_sym_6643 = 0 := fun m => by cases m <;> rfl
  refine (sum_lem_51 ..).trans ?_
  rw [w, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_empty (ι := (aux_sym_111 P h false).V),
    zero_add, add_zero]
  exact congrArg (· + _) (sum_eq_lem_255 (aux_decl_669 H K ⊞ Z) h s a b k x)

theorem aux_eq_lem_8730 (x) (hx : (auxDef_12238 P Z h s).T x ≠ 0) :
    (auxDef_12238 P Z h s).aux_decl_350 x = (aux_sym_8914 P Z h s).aux_decl_350 (split P Z h s x) := by
  rcases aux_sym_3924 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · have hP : ∑ v, (P.auxDef_12847 h h).wt v (aux_sym_7379.auxDef_202 a b k' y v) = P.w a + ∑ l, H.wt l (y l) :=
      (add_zero _).symm.trans (sum_eq_lem_255 P h h a b k' y)
    refine ((aux_eq_lem_10015 ..).trans (sum_eq_lem_255 _ h s _ _ k y)).trans ?_
    rw [aux_lem_8720, sum_lem_228]
    simp [hP, H.fld_392, aux_sym_3228, aux_decl_669]
  · refine ((aux_eq_lem_10015 ..).trans (sum_eq_lem_255 _ h s _ _ k y)).trans ?_
    rw [aux_lem_33011, sum_lem_228]
    simp

theorem aux_lem_25801 : (auxDef_12238 P Z h s).aux_sym_7606 (aux_sym_8914 P Z h s) ∧ (aux_sym_8914 P Z h s).aux_sym_7606 (auxDef_12238 P Z h s) :=
  aux_lem_5508 _ (aux_lem_26474 P Z h s) (aux_injective_lem_327 P Z h s) (aux_eq_lem_1659 P Z h s)
    (fun x hx => (aux_sym_8475 P Z h s x hx).elim (fun ⟨_, _, _, _, _, e⟩ => ⟨_, e.symm⟩)
      fun ⟨_, _, _, _, e⟩ => ⟨_, e.symm⟩) (aux_eq_lem_8730 P Z h s)

end aux_sym_10453
end aux_sym_4249.AuxNs65.AuxNs1448
