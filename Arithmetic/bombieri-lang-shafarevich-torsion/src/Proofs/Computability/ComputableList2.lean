module
public import Proofs.MvPolynomial.MvpolyIdealPrime
public import Proofs.Computability.ComputableListOptionEq

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

variable {α β : Type} [Primcodable α] [Primcodable β]

@[fun_prop] private theorem computable_of_list_lem_30 {f : α → List β} {n : α → ℕ} (hf : Computable f)
    (hn : Computable n) : Computable fun a => (f a).take (n a) :=
  Primrec.list_take.to_comp.comp hn hf

@[fun_prop] private theorem computable_lem_85 [BEq β] [LawfulBEq β] {f g : α → β}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a == g a := by
  classical
  exact (AuxNs4079.aux_lem_591 (AuxNs4079.aux_eq_lem_7371 hf hg) (Computable.const true) (Computable.const false)).of_eq
    fun a => by
    by_cases h : f a = g a <;> simp [h]

@[fun_prop] private theorem computable_lem_279 {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a && g a :=
  Primrec.and.to_comp.comp hf hg

@[fun_prop] private theorem computable_lem_144 {f g : α → Bool} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a || g a :=
  Primrec.or.to_comp.comp hf hg

@[fun_prop] private theorem computable_lem_462 {f : α → Bool} (hf : Computable f) :
    Computable fun a => !f a :=
  Primrec.not.to_comp.comp hf

@[fun_prop] private theorem computable_of_list_lem_18 {f : α → List β} {h : α → β → Bool}
    (hf : Computable f) (hh : Computable fun x : α × β => h x.1 x.2) :
    Computable fun a => (f a).all (h a) :=
  (AuxNs4079.foldr hf (h := fun a b r => h a b && r) (s := fun _ => true) (by fun_prop)
    (by fun_prop)).of_eq fun a => by induction f a <;> simp [*]

@[fun_prop] private theorem computable_of_list_lem_13 {f : α → List ℕ} {x : α → ℕ}
    (hf : Computable f) (hx : Computable x) : Computable fun a => (f a).contains (x a) :=
  (AuxNs4079.foldr hf (h := fun a b r => (x a == b) || r) (s := fun _ => false) (by fun_prop)
    (by fun_prop)).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; simp [Bool.beq_eq_decide_eq]

@[fun_prop] private theorem computable_eq_lem_4 {i j : α → ℕ} {f g : α → β} (hi : Computable i)
    (hj : Computable j) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if i a = j a then f a else g a :=
  AuxNs4079.aux_lem_591 (AuxNs4079.aux_eq_lem_7371 hi hj) hf hg

@[fun_prop] private theorem computable_lem_529 {f g : α → AuxNs2550} (hf : Computable f)
    (hg : Computable g) : Computable fun a => AuxNs2550.add (f a) (g a) :=
  Computable.list_append.comp hf hg

@[fun_prop] private theorem computable_lem_542 {f : α → AuxNs2550} (hf : Computable f) :
    Computable fun a => AuxNs2550.aux_sym_191 (f a) := by
  unfold AuxNs2550.aux_sym_191; fun_prop

@[fun_prop] private theorem computable_of_list_lem_4 {f g : α → List ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => AuxNs2550.listDef_41 (f a) (g a) := by
  unfold AuxNs2550.listDef_41; fun_prop

@[fun_prop] private theorem computable_lem_807 {f g : α → AuxNs2550} (hf : Computable f)
    (hg : Computable g) : Computable fun a => AuxNs2550.mul (f a) (g a) := by
  unfold AuxNs2550.mul; fun_prop

@[fun_prop] private theorem computable_lem_345 {f : α → ℤ} (hf : Computable f) :
    Computable fun a => AuxNs2550.const (f a) := by
  unfold AuxNs2550.const; fun_prop

private theorem aux_eq_lem_11760 (p : AuxNs2550) (k : ℕ) :
    AuxNs2550.pow p k = (AuxNs2550.mul p)^[k] (AuxNs2550.const 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

@[fun_prop] private theorem computable_lem_787 {f : α → AuxNs2550} {k : α → ℕ} (hf : Computable f)
    (hk : Computable k) : Computable fun a => AuxNs2550.pow (f a) (k a) :=
  (AuxNs4079.iterate (h := fun a => AuxNs2550.mul (f a)) (by fun_prop) hk
    (computable_lem_345 (Computable.const 1))).of_eq fun a => (aux_eq_lem_11760 _ _).symm

@[fun_prop] private theorem computable_lem_558 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => AuxNs2550.aux_sym_353 (f a) := by
  unfold AuxNs2550.aux_sym_353; fun_prop

@[fun_prop] private theorem computable_lem_760 {i : α → ℕ} {f : α → AuxNs2550} (hi : Computable i)
    (hf : Computable f) : Computable fun a => AuxNs2550.aux_decl_121 (i a) (f a) := by
  unfold AuxNs2550.aux_decl_121; fun_prop

@[fun_prop] private theorem computable_lem_743 {n : α → ℕ} {f : α → AuxNs2550} (hn : Computable n)
    (hf : Computable f) : Computable fun a => AuxNs2550.trunc (n a) (f a) := by
  unfold AuxNs2550.trunc; fun_prop

@[fun_prop] private theorem computable_of_list_lem_19 {f : α → List (AuxNs2550 × AuxNs2550)}
    (hf : Computable f) : Computable fun a => AuxNs2550.aux_decl_468 (f a) := by
  unfold AuxNs2550.aux_decl_468; fun_prop

@[fun_prop] private theorem computable_of_list_lem_5 {f : α → List ℤ} (hf : Computable f) :
    Computable fun a => AuxNs2550.aux_decl_186 (f a) := by
  unfold AuxNs2550.aux_decl_186; fun_prop

@[fun_prop] private theorem computable_of_list_lem_14 {n : α → ℕ} {l : α → List ℤ}
    {f : α → AuxNs2550} (hn : Computable n) (hl : Computable l) (hf : Computable f) :
    Computable fun a => AuxNs2550.listDef_36 (n a) (l a) (f a) := by
  unfold AuxNs2550.listDef_36; fun_prop

@[fun_prop] private theorem computable_of_list_lem_21 {n : α → ℕ} {f : α → AuxNs2550} {e : α → List ℕ}
    (hn : Computable n) (hf : Computable f) (he : Computable e) :
    Computable fun a => AuxNs2550.auxDef_1910 (n a) (f a) (e a) := by
  unfold AuxNs2550.auxDef_1910; fun_prop

@[fun_prop] private theorem computable_lem_550 {n : α → ℕ} {f g : α → AuxNs2550} (hn : Computable n)
    (hf : Computable f) (hg : Computable g) :
    Computable fun a => AuxNs2550.auxDef_6451 (n a) (f a) (g a) := by
  unfold AuxNs2550.auxDef_6451; fun_prop

@[fun_prop] private theorem computable_lem_695 {n : α → ℕ} {ok : α → ℕ → Bool}
    {f : α → AuxNs2550} (hn : Computable n) (h_step_6258 : Computable fun x : α × ℕ => ok x.1 x.2)
    (hf : Computable f) : Computable fun a => AuxNs2550.listDef_14 (n a) (ok a) (f a) := by
  unfold AuxNs2550.listDef_14; fun_prop

@[fun_prop] private theorem computable_lem_437 {n : α → ℕ} {f : α → AuxNs2550} (hn : Computable n)
    (hf : Computable f) : Computable fun a => AuxNs2550.size (n a) (f a) := by
  unfold AuxNs2550.size; fun_prop

theorem aux_lem_22508 : computableListDef_11 :=
  ⟨computable_lem_529 Computable.fst Computable.snd, computable_lem_542 Computable.id,
    computable_lem_807 Computable.fst Computable.snd, computable_lem_787 Computable.fst Computable.snd,
    computable_lem_345 Computable.id, computable_lem_558 Computable.id,
    computable_lem_760 Computable.fst Computable.snd, computable_lem_743 Computable.fst Computable.snd,
    computable_of_list_lem_19 Computable.id, by fun_prop, by fun_prop, by fun_prop,
    computable_lem_437 Computable.fst Computable.snd⟩

end aux_sym_5167.aux_sym_6953

