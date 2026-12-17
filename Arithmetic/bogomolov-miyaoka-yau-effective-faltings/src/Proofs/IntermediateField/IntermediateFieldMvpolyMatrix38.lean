import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixDefs3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs4

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs5350

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96
open AuxNs6225.AuxStruct29.aux_sym_4585 (AuxNs5963)
open scoped Classical

abbrev aux_sym_10343 (S : AuxNs38) (w : ℕ) : Type := Fin S.g × Fin (dim S.g w) × Fin S.M

abbrev auxDef_1057 (S : AuxNs38) : Type := Fin S.g ⊕ aux_sym_10343 S 2 ⊕ aux_sym_10343 S S.n₀ ⊕ aux_sym_10343 S S.n₀ ⊕ aux_sym_10343 S S.n₁ ⊕
  aux_sym_10343 S (2 * S.n₀ + S.n₁ - 1) ⊕ aux_sym_10343 S (2 * S.n₀ + S.n₁ + 1) ⊕ (Fin S.g × Fin S.r × Fin (dim S.g 2))

abbrev AuxStruct7 (S : AuxNs38) : Type := auxDef_1057 S ⊕ Fin S.s ⊕ (Fin S.r × Fin S.s) ⊕ Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ ⊕
  (Fin (dim S.g S.m) × Fin S.M') ⊕ (Fin S.g × Fin S.M₁)

def aux_decl_51 (S : AuxNs38) : aux_sym_25 (AuxStruct7 S) S :=
  ⟨fun i => .inr (.inl i), fun a i => .inr (.inr (.inl (a, i))), fun j => .inr (.inr (.inr (.inl j))),
    fun j => .inr (.inr (.inr (.inr (.inl j)))), fun j => .inr (.inr (.inr (.inr (.inr (.inl j))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))), fun ν =>
    ⟨.inl (.inl ν), fun i j => .inl (.inr (.inl (ν, i, j))), fun i j => .inl (.inr (.inr (.inl (ν, i, j)))),
      fun i j => .inl (.inr (.inr (.inr (.inl (ν, i, j))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ν, i, j))))))))⟩⟩

variable {S : AuxNs38}

def aux_sym_271 {k : Type} (z : aux_sym_25 k S) : AuxStruct7 S → k :=
  Sum.elim (Sum.elim (fun ν => (z.c ν).q) <| Sum.elim (fun t => (z.c t.1).A t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).B t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).B' t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).C t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).D t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).E t.2.1 t.2.2) fun t => (z.c t.1).p t.2.1 t.2.2) <|
  Sum.elim z.b <| Sum.elim (fun t => z.u t.1 t.2) <| Sum.elim z.ξ <| Sum.elim z.aux_sym_444 <| Sum.elim z.ξ₁ <|
    Sum.elim (fun t => z.V t.1 t.2) fun t => z.V₁ t.1 t.2

theorem aux_eq_lem_14842 {k : Type} (z : aux_sym_25 k S) : (aux_decl_51 S).map (aux_sym_271 z) = z := rfl

theorem aux_eq_lem_8752 {k W : Type} (y : W ⊕ AuxStruct7 S → k) (z : aux_sym_25 k S) (h : y ∘ Sum.inr = aux_sym_271 z) :
    ((aux_decl_51 S).map Sum.inr).map y = z := by
  rw [← aux_eq_lem_14842 z, ← h]
  rfl

theorem aux_eq_lem_9564 {k k' : Type} (z : aux_sym_25 k S) (φ : k → k') : aux_sym_271 (z.map φ) = φ ∘ aux_sym_271 z := by
  funext i
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i <;> rfl

theorem aux_sym_4821 {k : Type} {z : aux_sym_25 k S} {T : Set k} (h : z.auxDef_76 T) (i : AuxStruct7 S) : aux_sym_271 z i ∈ T := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i
  exacts [(h_step_21241 _).1, (h_step_21241 _).2.1 _ _, ((h_step_21241 _).2.2.1 _ _).1, ((h_step_21241 _).2.2.1 _ _).2, (h_step_21241 _).2.2.2.1 _ _,
    (h_step_21241 _).2.2.2.2.1 _ _, (h_step_21241 _).2.2.2.2.2.1 _ _, (h_step_21241 _).2.2.2.2.2.2 _ _, h1 _, h2 _ _, h3 _, h4 _, h5 _, aux_sym_10106 _ _,
    h7 _ _]

abbrev aux_sym_311 (S : AuxNs38) (n : ℕ) : Type := AuxNs5963 S.g n S.n₀ S.n₁ S.s S.r

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (c : aux_sym_311 S n → k)

def aux_sym_8060 : Fin S.s → k := fun j => c (.inr (.inl j))

def auxDef_1581 : Fin S.r → Fin S.s → k := fun a j => c (.inr (.inr (.inl (a, j))))

def aux_sym_7737 (ν : Fin S.g) (w : ℕ) : Matrix (Fin (dim S.g w)) (Fin (dim S.g w)) k := fun i j =>
  if h : w ∈ aux_decl_303 S.n₀ S.n₁ then c (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0

variable (X : Frame k K) (e : ∀ w, Fin (dim S.g w) → K)

def aux_sym_10990 (f : Fin (dim S.g S.m) ⊕ Fin S.g → K) (Q : Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ → aux_sym_9762 k K) : aux_sym_2482 k K S :=
  ⟨X, aux_sym_8060 c, auxDef_1581 c, fun ν => c (.inr (.inr (.inr (.inl ν)))), fun ν w i => ∑ j, aux_sym_7737 c ν w i j • e w j,
    fun i => f (.inl i), fun i => f (.inr i), fun j => Q (.inl j), fun j => Q (.inr (.inl j)),
    fun j => Q (.inr (.inr j))⟩

def Core (t : AuxStruct7 S → k) : Prop := ∃ f Q, (aux_sym_10990 c X e f Q).aux_sym_7050 ∧ t = aux_sym_271 (aux_sym_10990 c X e f Q).aux_sym_373

def aux_sym_7508 (t : AuxStruct7 S → k) (z : Fin 2 → K) : Prop := AuxNs400 (fun i => c (.inl i)) z ∧
  ∃ X e, AuxNs177 S.g S.n₀ S.n₁ S.L S.L z X (aux_sym_8060 c) e ∧ Core c X e t

def aux_sym_84 (f : AuxNs5070 S.g S.n₀ S.n₁ → K) (w : ℕ) (j : Fin (dim S.g w)) : K :=
  if h : w ∈ aux_decl_303 S.n₀ S.n₁ then f ⟨⟨w, h⟩, j⟩ else 0

theorem aux_eq_lem_12404 : Core c X (aux_sym_84 fun j => e j.1 j.2) = Core c X e := by
  have : aux_sym_10990 c X (aux_sym_84 fun j => e j.1 j.2) = aux_sym_10990 c X e := by
    funext f Q
    unfold aux_sym_10990
    congr 1
    funext ν w i
    by_cases h : w ∈ aux_decl_303 S.n₀ S.n₁ <;> simp [aux_sym_7737, aux_sym_84, h]
  unfold Core
  rw [this]

end

def AuxNs297 {n n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (y : aux_sym_311 S n ⊕ AuxStruct7 S → ℂ) : Prop :=
  mvpolyLinIndepAevalDef p (aux_sym_8060 (y ∘ .inl)) (auxDef_1581 (y ∘ .inl)) ∧ ∃ C : AuxNs3853, C.AuxNs6552 (2 * n) ∧ aux_sym_7508 (y ∘ .inl) (y ∘ .inr) C.z

section
variable {P : Type} [AuxNs32 P] {S : P → AuxNs38}

structure AuxNs5072 (S : P → AuxNs38) : Prop where
  g : AuxNs5212 fun π => (S π).g
  n₀ : AuxNs5212 fun π => (S π).n₀
  n₁ : AuxNs5212 fun π => (S π).n₁
  m : AuxNs5212 fun π => (S π).m
  s : AuxNs5212 fun π => (S π).s
  r : AuxNs5212 fun π => (S π).r
  M : AuxNs5212 fun π => (S π).M
  M' : AuxNs5212 fun π => (S π).M'
  M₁ : AuxNs5212 fun π => (S π).M₁
  L : AuxNs5212 fun π => (S π).L
  L' : AuxNs5212 fun π => (S π).L'
  L₁ : AuxNs5212 fun π => (S π).L₁

theorem aux_eq_lem_1084 (S : AuxNs38) :
    sz S = S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁ := rfl

theorem aux_decl_453 (h : AuxNs5212 S) : AuxNs5072 S := by
  constructor <;> exact h.aux_lem_20965 fun π => by rw [aux_eq_lem_1084, aux_lem_7592]; omega

theorem aux_lem_14150 {g w : P → ℕ} (hg : AuxNs5212 g) (hw : AuxNs5212 w) : AuxNs5212 fun π => dim (g π) (w π) := by
  unfold AuxNs6225.dim
  fun_prop

theorem aux_lem_29340 {a b w : P → ℕ} (ha : AuxNs5212 a) (hb : AuxNs5212 b) (hw : ∀ π, w π ∈ aux_decl_303 (a π) (b π)) : AuxNs5212 w :=
  AuxNs5212.aux_sym_224 (g := fun π => 2 * a π + b π + 2) (by fun_prop) fun π => by
    have := hw π
    simp only [aux_decl_303, Finset.mem_insert, Finset.mem_singleton] at this
    omega

theorem aux_lem_19719 (a b : P → ℕ) : AuxNs1384 fun π => aux_decl_303 (a π) (b π) :=
  ⟨fun _ => inferInstance, (AuxNs5212.const 5).aux_sym_224 fun π => by
    rw [Nat.card_eq_finsetCard]
    exact Finset.card_le_five⟩

theorem aux_lem_31426 (h : AuxNs5212 S) : AuxNs1384 fun π => AuxStruct7 (S π) := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, -, -, -⟩ := aux_decl_453 h
  have e {w : P → ℕ} (hw : AuxNs5212 w) : AuxNs1384 fun π => aux_sym_10343 (S π) (w π) :=
    (AuxNs1384.fin g).aux_decl_100 ((AuxNs1384.fin (aux_lem_14150 g hw)).aux_decl_100 (.fin M))
  exact ((AuxNs1384.fin g).aux_sym_39 <| (e (.const 2)).aux_sym_39 <| (e n₀).aux_sym_39 <| (e n₀).aux_sym_39 <| (e n₁).aux_sym_39 <| (e (by fun_prop)).aux_sym_39 <|
    (e (by fun_prop)).aux_sym_39 ((AuxNs1384.fin g).aux_decl_100 ((AuxNs1384.fin r).aux_decl_100 (.fin (aux_lem_14150 g (.const 2)))))).aux_sym_39 <|
    (AuxNs1384.fin s).aux_sym_39 <| ((AuxNs1384.fin r).aux_decl_100 (.fin s)).aux_sym_39 <| (AuxNs1384.fin M).aux_sym_39 <| (AuxNs1384.fin M').aux_sym_39 <| (AuxNs1384.fin M₁).aux_sym_39 <|
    ((AuxNs1384.fin (aux_lem_14150 g m)).aux_decl_100 (.fin M')).aux_sym_39 ((AuxNs1384.fin g).aux_decl_100 (.fin M₁))

theorem aux_lem_29679 (h : AuxNs5212 S) {n : P → ℕ} (hn : AuxNs5212 n) : AuxNs1384 fun π => aux_sym_311 (S π) (n π) := by
  obtain ⟨g, n₀, n₁, -, s, r, -, -, -, -, -, -⟩ := aux_decl_453 h
  have f1 : AuxNs1384 fun π => Fin (n π + 1) := .fin (by fun_prop)
  have f2 : AuxNs1384 fun p : Σ π, Fin (S π).g × aux_decl_303 (S π).n₀ (S π).n₁ => Fin (dim (S p.1).g p.2.2) :=
    .fin (aux_lem_14150 (g.comp (.aux_decl_341 .id')) (aux_lem_29340 (n₀.comp (.aux_decl_341 .id')) (n₁.comp (.aux_decl_341 .id')) fun p => p.2.2.2))
  exact (f1.aux_decl_100 f1).aux_sym_39 <| (AuxNs1384.fin s).aux_sym_39 <| ((AuxNs1384.fin r).aux_decl_100 (.fin s)).aux_sym_39 <| (AuxNs1384.fin g).aux_sym_39 <|
    ((AuxNs1384.fin g).aux_decl_100 (aux_lem_19719 _ _)).aux_decl_341 (f2.aux_decl_100 f2)

end

end aux_sym_5167.aux_sym_7037.AuxNs5350
