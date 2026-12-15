import Proofs.LinearRecurrence.LinearRecurrenceNs84LinearRecurrenceIff

namespace LinearRecurrenceNs142.LinearRecurrenceNs84

open LinearRecurrenceNatNs8 ArtinGaloisNs1542

abbrev ConvexMeasureNs1330 := List ℕ × ℕ
abbrev U := ℕ × ConvexMeasureNs1330

def linearRecurrenceDef (b t : ℕ) (e : ConvexMeasureNs1330) : ℕ :=
  Nat.pair (Nat.pair b t) (Nat.pair (Encodable.encode e.1) e.2) + 1

def A (a b : ℕ) : ℕ := linearRecurrenceDef 0 (LinearRecurrenceNs8.add (.var 0) (.var 1)).tensorLiouvilleDef_16 ([a, b], 0)
def M (a b : ℕ) : ℕ := linearRecurrenceDef 0 (LinearRecurrenceNs8.mul (.var 0) (.var 1)).tensorLiouvilleDef_16 ([a, b], 0)
def N (a : ℕ) : ℕ := linearRecurrenceDef 0 (LinearRecurrenceNs8.neg (.var 0)).tensorLiouvilleDef_16 ([a], 0)
def I (a : ℕ) : ℕ := linearRecurrenceDef 0 (LinearRecurrenceNs8.inv (.var 0)).tensorLiouvilleDef_16 ([a], 0)
def Z : ℕ := linearRecurrenceDef 0 (LinearRecurrenceNs8.nat 0).tensorLiouvilleDef_16 ([], 0)
def E : ℕ := linearRecurrenceDef 0 (LinearRecurrenceNs8.nat 1).tensorLiouvilleDef_16 ([], 0)
def Q (a b : ℕ) : U := ((LinearRecurrenceNs106.eq (.var 0) (.var 1)).tensorLiouvilleDef_16, [a, b], 0)
def MatrixLinearNs1276 (a : ℕ) : U := ((LinearRecurrenceNs106.base (.var 0)).tensorLiouvilleDef_16, [a], 0)
def linearRecurrenceDef_24 (a : ℕ) : U := ((LinearRecurrenceNs106.int (.var 0)).tensorLiouvilleDef_16, [a], 0)
def linearRecurrenceDef_168 (i : ℕ) : ℕ := Nat.pair 0 i
def linearRecurrenceDef_176 (i : ℕ) : ℕ := Nat.pair 1 i

def linearRecurrenceDef_190 (x y z w : ℕ) : List (List U × List U) :=
  [([], [Q x x]),
    ([Q x y], [Q y x]),
    ([Q x y, Q y z], [Q x z]),
    ([Q x y, Q z w], [Q (A x z) (A y w)]),
    ([Q x y, Q z w], [Q (M x z) (M y w)]),
    ([Q x y], [Q (N x) (N y)]),
    ([Q x y], [Q (I x) (I y)]),
    ([Q x y, MatrixLinearNs1276 x], [MatrixLinearNs1276 y]),
    ([Q x y, linearRecurrenceDef_24 x], [linearRecurrenceDef_24 y]),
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

def linearRecurrenceDef_238 (s t x : ℕ) (e : ConvexMeasureNs1330) : List (List U × List U) :=
  [([], [Q (linearRecurrenceDef 0 (linearRecurrenceDef_168 x) e) (e.1.getD x e.2)]),
    ([], [Q (linearRecurrenceDef 0 (linearRecurrenceDef_176 0) e) Z]),
    ([], [Q (linearRecurrenceDef 0 (linearRecurrenceDef_176 (x + 1)) e) (A (linearRecurrenceDef 0 (linearRecurrenceDef_176 x) e) E)]),
    ([], [Q (linearRecurrenceDef 0 (Nat.pair 2 (Nat.pair s t)) e) (A (linearRecurrenceDef 0 s e) (linearRecurrenceDef 0 t e))]),
    ([], [Q (linearRecurrenceDef 0 (Nat.pair 3 (Nat.pair s t)) e) (M (linearRecurrenceDef 0 s e) (linearRecurrenceDef 0 t e))]),
    ([], [Q (linearRecurrenceDef 0 (Nat.pair 4 s) e) (N (linearRecurrenceDef 0 s e))]),
    ([], [Q (linearRecurrenceDef 0 (Nat.pair 5 s) e) (I (linearRecurrenceDef 0 s e))]),
    ([(Nat.pair 0 (Nat.pair s t), e)], [Q (linearRecurrenceDef 0 s e) (linearRecurrenceDef 0 t e)]),
    ([Q (linearRecurrenceDef 0 s e) (linearRecurrenceDef 0 t e)], [(Nat.pair 0 (Nat.pair s t), e)]),
    ([(Nat.pair 1 s, e)], [MatrixLinearNs1276 (linearRecurrenceDef 0 s e)]),
    ([MatrixLinearNs1276 (linearRecurrenceDef 0 s e)], [(Nat.pair 1 s, e)]),
    ([(Nat.pair 2 s, e)], [linearRecurrenceDef_24 (linearRecurrenceDef 0 s e)]),
    ([linearRecurrenceDef_24 (linearRecurrenceDef 0 s e)], [(Nat.pair 2 s, e)])]

def linearRecurrenceDef_116 (φ ψ x : ℕ) (l : List ℕ) (e : ConvexMeasureNs1330) : List (List U × List U) :=
  [([(Nat.pair 3 φ, e), (φ, e)], []),
    ([], [(φ, e), (Nat.pair 3 φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(ψ, e)]),
    ([(φ, e), (ψ, e)], [(Nat.pair 4 (Nat.pair φ ψ), e)]),
    ([(φ, x :: e.1, e.2)], [(Nat.pair 5 φ, e)]),
    ([(Nat.pair 5 φ, e)], [(φ, linearRecurrenceDef 1 φ e :: e.1, e.2)]),
    ([(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)],
      [(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)]),
    ([(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)],
      [(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)])]

section
variable {α : Type} [Primcodable α] {f g k : α → ℕ} {e : α → ConvexMeasureNs1330}

@[fun_prop] theorem computable_eq_lem_1350 (hf : Computable f) (hg : Computable g) (he : Computable e) :
    Computable fun a => linearRecurrenceDef (f a) (g a) (e a) := by unfold linearRecurrenceDef; fun_prop
@[fun_prop] theorem computable_eq_lem_770 (hf : Computable f) (hg : Computable g) :
    Computable fun a => A (f a) (g a) := by unfold A; fun_prop
@[fun_prop] theorem computable_eq_lem_278 (hf : Computable f) (hg : Computable g) :
    Computable fun a => M (f a) (g a) := by unfold M; fun_prop
@[fun_prop] theorem computable_eq_lem_1162 (hf : Computable f) (hg : Computable g) :
    Computable fun a => Q (f a) (g a) := by unfold Q; fun_prop
@[fun_prop] theorem computable_eq_lem_860 (hf : Computable f) : Computable fun a => N (f a) := by
  unfold N; fun_prop
@[fun_prop] theorem computable_eq_lem_1190 (hf : Computable f) : Computable fun a => I (f a) := by
  unfold I; fun_prop
@[fun_prop] theorem computable_eq_lem_984 (hf : Computable f) : Computable fun a => MatrixLinearNs1276 (f a) := by
  unfold MatrixLinearNs1276; fun_prop
@[fun_prop] theorem computable_eq_lem_562 (hf : Computable f) : Computable fun a => linearRecurrenceDef_24 (f a) := by
  unfold linearRecurrenceDef_24; fun_prop
@[fun_prop] theorem computable_eq_lem_460 (hf : Computable f) : Computable fun a => linearRecurrenceDef_168 (f a) := by
  unfold linearRecurrenceDef_168; fun_prop
@[fun_prop] theorem computable_eq_lem_980 (hf : Computable f) : Computable fun a => linearRecurrenceDef_176 (f a) := by
  unfold linearRecurrenceDef_176; fun_prop

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_eq_lem_568 {r : α → ℕ} (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (hr : Computable r) : Computable fun a => linearRecurrenceDef_190 (f a) (g a) (k a) (r a) := by
  unfold linearRecurrenceDef_190; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_eq_lem_922 (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (he : Computable e) : Computable fun a => linearRecurrenceDef_238 (f a) (g a) (k a) (e a) := by
  unfold linearRecurrenceDef_238; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem computable_eq_lem_1110 {l : α → List ℕ} (hf : Computable f) (hg : Computable g)
    (hk : Computable k) (hl : Computable l) (he : Computable e) :
    Computable fun a => linearRecurrenceDef_116 (f a) (g a) (k a) (l a) (e a) := by
  unfold linearRecurrenceDef_116; fun_prop (config := { maxSteps := 1000000 })

end

def ConvexMeasureGenNs (matrixDef_332 : ℕ → ℕ) (c : ℕ) (k : List U × List U) : Prop :=
  (∃ y : ℕ × ℕ × ℕ × ℕ, k ∈ linearRecurrenceDef_190 y.1 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × ConvexMeasureNs1330, (∃ s : LinearRecurrenceNs8, s.tensorLiouvilleDef_16 = y.1.1) ∧ (∃ t : LinearRecurrenceNs8, t.tensorLiouvilleDef_16 = y.1.2) ∧
    k ∈ linearRecurrenceDef_238 y.1.1 y.1.2 y.2.1 y.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × List ℕ × ConvexMeasureNs1330, (∃ s : LinearRecurrenceNs106, s.tensorLiouvilleDef_16 = y.1.1) ∧ (∃ t : LinearRecurrenceNs106, t.tensorLiouvilleDef_16 = y.1.2) ∧
    k ∈ linearRecurrenceDef_116 y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : ℕ × ConvexMeasureNs1330, k = ([], [(matrixDef_332 y.1, y.2)])) ∨ k = ([(c, [], Z)], [])

theorem linear_recurrence_eq_of_computable_lem_16 {matrixDef_332 : ℕ × ℕ → ℕ} (h : Computable matrixDef_332) :
    REPred fun x : (ℕ × ℕ) × List U × List U => ConvexMeasureGenNs (fun n => matrixDef_332 (x.1.1, n)) x.1.2 x.2 := by
  refine linear_recurrence_eq_lem_550 (computable_exists_lem_44 (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × ℕ × ℕ × ℕ =>
      z.1.2 ∈ linearRecurrenceDef_190 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by tac_step_14))
    (linear_recurrence_eq_lem_550 (computable_exists_lem_44 (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × ConvexMeasureNs1330 =>
      (∃ s : LinearRecurrenceNs8, s.tensorLiouvilleDef_16 = z.2.1.1) ∧ (∃ t : LinearRecurrenceNs8, t.tensorLiouvilleDef_16 = z.2.1.2) ∧
        z.1.2 ∈ linearRecurrenceDef_238 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
      (computable_eq_lem_1214 (computable_eq_lem_722 linear_recurrence_eq_of_computable_lem_34 (by fun_prop)) (computable_eq_lem_1214 (computable_eq_lem_722 linear_recurrence_eq_of_computable_lem_34 (by fun_prop)) (by tac_step_14))))
    (linear_recurrence_eq_lem_550 (computable_exists_lem_44 (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × List ℕ × ConvexMeasureNs1330 =>
      (∃ s : LinearRecurrenceNs106, s.tensorLiouvilleDef_16 = z.2.1.1) ∧ (∃ t : LinearRecurrenceNs106, t.tensorLiouvilleDef_16 = z.2.1.2) ∧
        z.1.2 ∈ linearRecurrenceDef_116 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (computable_eq_lem_1214 (computable_eq_lem_722 computable_exists_lem_18 (by fun_prop)) (computable_eq_lem_1214 (computable_eq_lem_722 computable_exists_lem_18 (by fun_prop)) (by tac_step_14))))
    (linear_recurrence_eq_lem_550 (computable_exists_lem_44 (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × ConvexMeasureNs1330 =>
      z.1.2 = ([], [(matrixDef_332 (z.1.1.1, z.2.1), z.2.2)])) (by tac_step_14))
      (ComputablePred.to_re (by tac_step_14)))))

theorem linear_recurrence_iff_lem_94 {τ : U → Prop} {matrixDef_332 : ℕ → ℕ} {c : ℕ} : (∀ k, ConvexMeasureGenNs matrixDef_332 c k → IsSaturated τ k) ↔
    (∀ x y z w, ∀ k ∈ linearRecurrenceDef_190 x y z w, IsSaturated τ k) ∧
    (∀ (s t : LinearRecurrenceNs8) x e, ∀ k ∈ linearRecurrenceDef_238 s.tensorLiouvilleDef_16 t.tensorLiouvilleDef_16 x e, IsSaturated τ k) ∧
    (∀ (φ ψ : LinearRecurrenceNs106) x l e, ∀ k ∈ linearRecurrenceDef_116 φ.tensorLiouvilleDef_16 ψ.tensorLiouvilleDef_16 x l e, IsSaturated τ k) ∧
    (∀ n e, τ (matrixDef_332 n, e)) ∧ ¬ τ (c, [], Z) := by
  constructor
  · intro h
    refine ⟨fun x y z w k hk => h k (.inl ⟨(x, y, z, w), hk⟩),
      fun s t x e k hk => h k (.inr (.inl ⟨((_, _), x, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩)),
      fun s t x l e k hk => h k (.inr (.inr (.inl ⟨((_, _), x, l, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩))),
      fun n e => ?_, ?_⟩
    · simpa [IsSaturated] using h _ (.inr (.inr (.inr (.inl ⟨(n, e), rfl⟩))))
    · simpa [IsSaturated] using h _ (.inr (.inr (.inr (.inr rfl))))
  · rintro ⟨h1, h2, h3, h4, h5⟩ k (⟨y, h⟩ | ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ |
      ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ | ⟨y, rfl⟩ | rfl)
    · exact h1 _ _ _ _ k h
    · exact h2 _ _ _ _ k h
    · exact h3 _ _ _ _ _ k h
    · simpa [IsSaturated] using h4 _ _
    · simpa [IsSaturated] using h5

section
variable (s t : LinearRecurrenceNs8) (φ ψ : LinearRecurrenceNs106) (i : ℕ) (l : List ℕ)
theorem linear_recurrence_eq_lem_476 : linearRecurrenceDef_168 i = (LinearRecurrenceNs8.var i).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_486 : linearRecurrenceDef_176 i = (LinearRecurrenceNs8.nat i).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_500 : Nat.pair 2 (Nat.pair s.tensorLiouvilleDef_16 t.tensorLiouvilleDef_16) = (LinearRecurrenceNs8.add s t).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_320 : Nat.pair 3 (Nat.pair s.tensorLiouvilleDef_16 t.tensorLiouvilleDef_16) = (LinearRecurrenceNs8.mul s t).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_844 : Nat.pair 4 s.tensorLiouvilleDef_16 = (LinearRecurrenceNs8.neg s).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_372 : Nat.pair 5 s.tensorLiouvilleDef_16 = (LinearRecurrenceNs8.inv s).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_96 : Nat.pair 0 (Nat.pair s.tensorLiouvilleDef_16 t.tensorLiouvilleDef_16) = (LinearRecurrenceNs106.eq s t).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_6 : Nat.pair 1 s.tensorLiouvilleDef_16 = (LinearRecurrenceNs106.base s).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_10 : Nat.pair 2 s.tensorLiouvilleDef_16 = (LinearRecurrenceNs106.int s).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_228 : Nat.pair 3 φ.tensorLiouvilleDef_16 = φ.not.tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_836 : Nat.pair 4 (Nat.pair φ.tensorLiouvilleDef_16 ψ.tensorLiouvilleDef_16) = (φ.and ψ).tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_eq_lem_360 : Nat.pair 5 φ.tensorLiouvilleDef_16 = φ.ex.tensorLiouvilleDef_16 := rfl
theorem linear_recurrence_iff_lem_14 : Nat.pair 6 (Nat.pair (Encodable.encode l) φ.tensorLiouvilleDef_16) = (φ.core_arithmetic_eq_lem_22754 l).tensorLiouvilleDef_16 := rfl
end

theorem linear_recurrence_iff_lem_98 {τ : U → Prop} {u : U} {n p : List U} :
    IsSaturated τ (u :: n, p) ↔ (τ u → IsSaturated τ (n, p)) := by simp [IsSaturated]

theorem linear_recurrence_iff_lem_50 {τ : U → Prop} : IsSaturated τ ([], []) ↔ False := by simp [IsSaturated]

theorem linear_recurrence_iff_lem_70 {τ : U → Prop} {u : U} : IsSaturated τ ([], [u]) ↔ τ u := by simp [IsSaturated]

theorem linear_recurrence_iff_lem_80 {τ : U → Prop} {u v : U} : IsSaturated τ ([], [u, v]) ↔ (¬ τ u → τ v) := by
  rw [← or_iff_not_imp_left]
  simp [IsSaturated]

def linearRecurrenceDef_4 {Ω : Type} (ι : ℕ → Ω) (e : ConvexMeasureNs1330) (i : ℕ) : Ω := ι (e.1.getD i e.2)

theorem linear_recurrence_eq_lem_108 {Ω : Type} (ι : ℕ → Ω) (x : ℕ) (e : ConvexMeasureNs1330) :
    linearRecurrenceDef_4 ι (x :: e.1, e.2) = fun i => Nat.casesOn i (ι x) (linearRecurrenceDef_4 ι e) := by
  funext i
  cases i <;> rfl

theorem linear_recurrence_eq_lem_458 {Ω : Type} (ι : ℕ → Ω) (l : List ℕ) (e : ConvexMeasureNs1330) :
    linearRecurrenceDef_4 ι (l.map (e.1.getD · e.2), e.1.getD 0 e.2) = fun i => linearRecurrenceDef_4 ι e (l.getD i 0) := by
  funext i
  exact congrArg ι (List.getD_map l 0 (e.1.getD · e.2))

end LinearRecurrenceNs142.LinearRecurrenceNs84
