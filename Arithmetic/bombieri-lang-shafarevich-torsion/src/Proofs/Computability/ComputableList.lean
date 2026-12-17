import Proofs.Computability.ComputableFinsetListIff

namespace aux_sym_9224.AuxNs3466

open aux_sym_7783 AuxNs3469

abbrev aux_sym_6649 := List ℕ × ℕ
abbrev U := ℕ × aux_sym_6649

def aux_sym_241 (b t : ℕ) (e : aux_sym_6649) : ℕ :=
  Nat.pair (Nat.pair b t) (Nat.pair (Encodable.encode e.1) e.2) + 1

def A (a b : ℕ) : ℕ := aux_sym_241 0 (aux_sym_170.add (.var 0) (.var 1)).aux_sym_293 ([a, b], 0)
def M (a b : ℕ) : ℕ := aux_sym_241 0 (aux_sym_170.mul (.var 0) (.var 1)).aux_sym_293 ([a, b], 0)
def N (a : ℕ) : ℕ := aux_sym_241 0 (aux_sym_170.neg (.var 0)).aux_sym_293 ([a], 0)
def I (a : ℕ) : ℕ := aux_sym_241 0 (aux_sym_170.inv (.var 0)).aux_sym_293 ([a], 0)
def Z : ℕ := aux_sym_241 0 (aux_sym_170.nat 0).aux_sym_293 ([], 0)
def E : ℕ := aux_sym_241 0 (aux_sym_170.nat 1).aux_sym_293 ([], 0)
def Q (a b : ℕ) : U := ((aux_sym_7387.eq (.var 0) (.var 1)).aux_sym_293, [a, b], 0)
def AuxNs3229 (a : ℕ) : U := ((aux_sym_7387.base (.var 0)).aux_sym_293, [a], 0)
def auxDef_1976 (a : ℕ) : U := ((aux_sym_7387.int (.var 0)).aux_sym_293, [a], 0)
def auxDef_10219 (i : ℕ) : ℕ := Nat.pair 0 i
def auxDef_10768 (i : ℕ) : ℕ := Nat.pair 1 i

def aux_sym_8969 (x y z w : ℕ) : List (List U × List U) :=
  [([], [Q x x]),
    ([Q x y], [Q y x]),
    ([Q x y, Q y z], [Q x z]),
    ([Q x y, Q z w], [Q (A x z) (A y w)]),
    ([Q x y, Q z w], [Q (M x z) (M y w)]),
    ([Q x y], [Q (N x) (N y)]),
    ([Q x y], [Q (I x) (I y)]),
    ([Q x y, AuxNs3229 x], [AuxNs3229 y]),
    ([Q x y, auxDef_1976 x], [auxDef_1976 y]),
    ([], [Q (A (A x y) z) (A x (A y z))]),
    ([], [Q (A Z x) x]),
    ([], [Q (A (N x) x) Z]),
    ([], [Q (M (M x y) z) (M x (M y z))]),
    ([], [Q (M x y) (M y x)]),
    ([], [Q (M E x) x]),
    ([], [Q x Z, Q (M x (I x)) E]),
    ([], [Q (I Z) Z]),
    ([], [Q (M x (A y z)) (A (M x y) (M x z))]),
    ([Q Z E], [])]

def listDef_94 (s t x : ℕ) (e : aux_sym_6649) : List (List U × List U) :=
  [([], [Q (aux_sym_241 0 (auxDef_10219 x) e) (e.1.getD x e.2)]),
    ([], [Q (aux_sym_241 0 (auxDef_10768 0) e) Z]),
    ([], [Q (aux_sym_241 0 (auxDef_10768 (x + 1)) e) (A (aux_sym_241 0 (auxDef_10768 x) e) E)]),
    ([], [Q (aux_sym_241 0 (Nat.pair 2 (Nat.pair s t)) e) (A (aux_sym_241 0 s e) (aux_sym_241 0 t e))]),
    ([], [Q (aux_sym_241 0 (Nat.pair 3 (Nat.pair s t)) e) (M (aux_sym_241 0 s e) (aux_sym_241 0 t e))]),
    ([], [Q (aux_sym_241 0 (Nat.pair 4 s) e) (N (aux_sym_241 0 s e))]),
    ([], [Q (aux_sym_241 0 (Nat.pair 5 s) e) (I (aux_sym_241 0 s e))]),
    ([(Nat.pair 0 (Nat.pair s t), e)], [Q (aux_sym_241 0 s e) (aux_sym_241 0 t e)]),
    ([Q (aux_sym_241 0 s e) (aux_sym_241 0 t e)], [(Nat.pair 0 (Nat.pair s t), e)]),
    ([(Nat.pair 1 s, e)], [AuxNs3229 (aux_sym_241 0 s e)]),
    ([AuxNs3229 (aux_sym_241 0 s e)], [(Nat.pair 1 s, e)]),
    ([(Nat.pair 2 s, e)], [auxDef_1976 (aux_sym_241 0 s e)]),
    ([auxDef_1976 (aux_sym_241 0 s e)], [(Nat.pair 2 s, e)])]

def computableListDef_8 (φ ψ x : ℕ) (l : List ℕ) (e : aux_sym_6649) : List (List U × List U) :=
  [([(Nat.pair 3 φ, e), (φ, e)], []),
    ([], [(φ, e), (Nat.pair 3 φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(ψ, e)]),
    ([(φ, e), (ψ, e)], [(Nat.pair 4 (Nat.pair φ ψ), e)]),
    ([(φ, x :: e.1, e.2)], [(Nat.pair 5 φ, e)]),
    ([(Nat.pair 5 φ, e)], [(φ, aux_sym_241 1 φ e :: e.1, e.2)]),
    ([(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)],
      [(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)]),
    ([(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)],
      [(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)])]

section
variable {α : Type} [Primcodable α] {f g k : α → ℕ} {e : α → aux_sym_6649}

@[fun_prop] theorem computable_lem_881 (hf : Computable f) (hg : Computable g) (he : Computable e) :
    Computable fun a => aux_sym_241 (f a) (g a) (e a) := by unfold aux_sym_241; fun_prop
@[fun_prop] theorem computable_lem_501 (hf : Computable f) (hg : Computable g) :
    Computable fun a => A (f a) (g a) := by unfold A; fun_prop
@[fun_prop] theorem computable_lem_161 (hf : Computable f) (hg : Computable g) :
    Computable fun a => M (f a) (g a) := by unfold M; fun_prop
@[fun_prop] theorem aux_lem_29213 (hf : Computable f) (hg : Computable g) :
    Computable fun a => Q (f a) (g a) := by unfold Q; fun_prop
@[fun_prop] theorem computable_lem_553 (hf : Computable f) : Computable fun a => N (f a) := by
  unfold N; fun_prop
@[fun_prop] theorem computable_lem_788 (hf : Computable f) : Computable fun a => I (f a) := by
  unfold I; fun_prop
@[fun_prop] theorem computable_lem_631 (hf : Computable f) : Computable fun a => AuxNs3229 (f a) := by
  unfold AuxNs3229; fun_prop
@[fun_prop] theorem computable_lem_355 (hf : Computable f) : Computable fun a => auxDef_1976 (f a) := by
  unfold auxDef_1976; fun_prop
@[fun_prop] theorem computable_lem_280 (hf : Computable f) : Computable fun a => auxDef_10219 (f a) := by
  unfold auxDef_10219; fun_prop
@[fun_prop] theorem computable_lem_627 (hf : Computable f) : Computable fun a => auxDef_10768 (f a) := by
  unfold auxDef_10768; fun_prop

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_lem_361 {r : α → ℕ} (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (hr : Computable r) : Computable fun a => aux_sym_8969 (f a) (g a) (k a) (r a) := by
  unfold aux_sym_8969; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_lem_590 (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (he : Computable e) : Computable fun a => listDef_94 (f a) (g a) (k a) (e a) := by
  unfold listDef_94; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_of_list_lem_27 {l : α → List ℕ} (hf : Computable f) (hg : Computable g)
    (hk : Computable k) (hl : Computable l) (he : Computable e) :
    Computable fun a => computableListDef_8 (f a) (g a) (k a) (l a) (e a) := by
  unfold computableListDef_8; fun_prop (config := { maxSteps := 1000000 })

end

def aux_sym_995 (aux_sym_3354 : ℕ → ℕ) (c : ℕ) (k : List U × List U) : Prop :=
  (∃ y : ℕ × ℕ × ℕ × ℕ, k ∈ aux_sym_8969 y.1 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × aux_sym_6649, (∃ s : aux_sym_170, s.aux_sym_293 = y.1.1) ∧ (∃ t : aux_sym_170, t.aux_sym_293 = y.1.2) ∧
    k ∈ listDef_94 y.1.1 y.1.2 y.2.1 y.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × List ℕ × aux_sym_6649, (∃ s : aux_sym_7387, s.aux_sym_293 = y.1.1) ∧ (∃ t : aux_sym_7387, t.aux_sym_293 = y.1.2) ∧
    k ∈ computableListDef_8 y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : ℕ × aux_sym_6649, k = ([], [(aux_sym_3354 y.1, y.2)])) ∨ k = ([(c, [], Z)], [])

theorem list_of_computable_lem {aux_sym_3354 : ℕ × ℕ → ℕ} (h : Computable aux_sym_3354) :
    REPred fun x : (ℕ × ℕ) × List U × List U => aux_sym_995 (fun n => aux_sym_3354 (x.1.1, n)) x.1.2 x.2 := by
  refine aux_lem_18321 (aux_exists_lem_440 (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × ℕ × ℕ × ℕ =>
      z.1.2 ∈ aux_sym_8969 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by h_step_26065))
    (aux_lem_18321 (aux_exists_lem_440 (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × aux_sym_6649 =>
      (∃ s : aux_sym_170, s.aux_sym_293 = z.2.1.1) ∧ (∃ t : aux_sym_170, t.aux_sym_293 = z.2.1.2) ∧
        z.1.2 ∈ listDef_94 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
      (aux_lem_30575 (aux_lem_18339 aux_eq_lem_10022 (by fun_prop)) (aux_lem_30575 (aux_lem_18339 aux_eq_lem_10022 (by fun_prop)) (by h_step_26065))))
    (aux_lem_18321 (aux_exists_lem_440 (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × List ℕ × aux_sym_6649 =>
      (∃ s : aux_sym_7387, s.aux_sym_293 = z.2.1.1) ∧ (∃ t : aux_sym_7387, t.aux_sym_293 = z.2.1.2) ∧
        z.1.2 ∈ computableListDef_8 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (aux_lem_30575 (aux_lem_18339 aux_eq_lem_6239 (by fun_prop)) (aux_lem_30575 (aux_lem_18339 aux_eq_lem_6239 (by fun_prop)) (by h_step_26065))))
    (aux_lem_18321 (aux_exists_lem_440 (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × aux_sym_6649 =>
      z.1.2 = ([], [(aux_sym_3354 (z.1.1.1, z.2.1), z.2.2)])) (by h_step_26065))
      (ComputablePred.to_re (by h_step_26065)))))

theorem aux_sym_9434 {τ : U → Prop} {aux_sym_3354 : ℕ → ℕ} {c : ℕ} : (∀ k, aux_sym_995 aux_sym_3354 c k → aux_sym_305 τ k) ↔
    (∀ x y z w, ∀ k ∈ aux_sym_8969 x y z w, aux_sym_305 τ k) ∧
    (∀ (s t : aux_sym_170) x e, ∀ k ∈ listDef_94 s.aux_sym_293 t.aux_sym_293 x e, aux_sym_305 τ k) ∧
    (∀ (φ ψ : aux_sym_7387) x l e, ∀ k ∈ computableListDef_8 φ.aux_sym_293 ψ.aux_sym_293 x l e, aux_sym_305 τ k) ∧
    (∀ n e, τ (aux_sym_3354 n, e)) ∧ ¬ τ (c, [], Z) := by
  constructor
  · intro h
    refine ⟨fun x y z w k hk => h k (.inl ⟨(x, y, z, w), hk⟩),
      fun s t x e k hk => h k (.inr (.inl ⟨((_, _), x, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩)),
      fun s t x l e k hk => h k (.inr (.inr (.inl ⟨((_, _), x, l, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩))),
      fun n e => ?_, ?_⟩
    · simpa [aux_sym_305] using h _ (.inr (.inr (.inr (.inl ⟨(n, e), rfl⟩))))
    · simpa [aux_sym_305] using h _ (.inr (.inr (.inr (.inr rfl))))
  · rintro ⟨h1, h2, h3, h4, h5⟩ k (⟨y, h⟩ | ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ |
      ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ | ⟨y, rfl⟩ | rfl)
    · exact h1 _ _ _ _ k h
    · exact h2 _ _ _ _ k h
    · exact h3 _ _ _ _ _ k h
    · simpa [aux_sym_305] using h4 _ _
    · simpa [aux_sym_305] using h5

section
variable (s t : aux_sym_170) (φ ψ : aux_sym_7387) (i : ℕ) (l : List ℕ)
theorem aux_sym_5270 : auxDef_10219 i = (aux_sym_170.var i).aux_sym_293 := rfl
theorem aux_sym_5336 : auxDef_10768 i = (aux_sym_170.nat i).aux_sym_293 := rfl
theorem aux_sym_5555 : Nat.pair 2 (Nat.pair s.aux_sym_293 t.aux_sym_293) = (aux_sym_170.add s t).aux_sym_293 := rfl
theorem aux_sym_3657 : Nat.pair 3 (Nat.pair s.aux_sym_293 t.aux_sym_293) = (aux_sym_170.mul s t).aux_sym_293 := rfl
theorem aux_sym_9236 : Nat.pair 4 s.aux_sym_293 = (aux_sym_170.neg s).aux_sym_293 := rfl
theorem aux_sym_4183 : Nat.pair 5 s.aux_sym_293 = (aux_sym_170.inv s).aux_sym_293 := rfl
theorem aux_sym_1305 : Nat.pair 0 (Nat.pair s.aux_sym_293 t.aux_sym_293) = (aux_sym_7387.eq s t).aux_sym_293 := rfl
theorem aux_decl_182 : Nat.pair 1 s.aux_sym_293 = (aux_sym_7387.base s).aux_sym_293 := rfl
theorem aux_decl_330 : Nat.pair 2 s.aux_sym_293 = (aux_sym_7387.int s).aux_sym_293 := rfl
theorem aux_sym_2616 : Nat.pair 3 φ.aux_sym_293 = φ.not.aux_sym_293 := rfl
theorem aux_sym_9157 : Nat.pair 4 (Nat.pair φ.aux_sym_293 ψ.aux_sym_293) = (φ.and ψ).aux_sym_293 := rfl
theorem aux_sym_3991 : Nat.pair 5 φ.aux_sym_293 = φ.ex.aux_sym_293 := rfl
theorem aux_sym_2362 : Nat.pair 6 (Nat.pair (Encodable.encode l) φ.aux_sym_293) = (φ.aux_sym_9758 l).aux_sym_293 := rfl
end

theorem iff_of_list_lem_7 {τ : U → Prop} {u : U} {n p : List U} :
    aux_sym_305 τ (u :: n, p) ↔ (τ u → aux_sym_305 τ (n, p)) := by simp [aux_sym_305]

theorem aux_iff_lem_901 {τ : U → Prop} : aux_sym_305 τ ([], []) ↔ False := by simp [aux_sym_305]

theorem aux_iff_lem_1344 {τ : U → Prop} {u : U} : aux_sym_305 τ ([], [u]) ↔ τ u := by simp [aux_sym_305]

theorem aux_iff_lem_1489 {τ : U → Prop} {u v : U} : aux_sym_305 τ ([], [u, v]) ↔ (¬ τ u → τ v) := by
  rw [← or_iff_not_imp_left]
  simp [aux_sym_305]

def aux_decl_410 {Ω : Type} (ι : ℕ → Ω) (e : aux_sym_6649) (i : ℕ) : Ω := ι (e.1.getD i e.2)

theorem aux_eq_lem_1937 {Ω : Type} (ι : ℕ → Ω) (x : ℕ) (e : aux_sym_6649) :
    aux_decl_410 ι (x :: e.1, e.2) = fun i => Nat.casesOn i (ι x) (aux_decl_410 ι e) := by
  funext i
  cases i <;> rfl

theorem eq_of_list_lem_73 {Ω : Type} (ι : ℕ → Ω) (l : List ℕ) (e : aux_sym_6649) :
    aux_decl_410 ι (l.map (e.1.getD · e.2), e.1.getD 0 e.2) = fun i => aux_decl_410 ι e (l.getD i 0) := by
  funext i
  exact congrArg ι (List.getD_map l 0 (e.1.getD · e.2))

end aux_sym_9224.AuxNs3466
