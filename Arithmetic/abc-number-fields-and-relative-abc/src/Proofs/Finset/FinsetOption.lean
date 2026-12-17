module

public import Proofs.Topology.FilterLogFinsetDefs
public import Proofs.Finset.LogFinsetCard13

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_9906
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : AuxNs6751 B) : Type := D.A ⊕ D.J ⊕ D.J

def aux_sym_115 (D : AuxNs6751 B) : Q D → B := Sum.elim D.node (Sum.elim D.auxDef_12353 D.auxDef_12353)

def optionDef_62 (D : AuxNs6751 B) : Q D → Option D.C := Sum.elim D.aux_sym_3239 (Sum.elim (fun j => some (D.fld_1598 j)) fun _ => none)

variable {D : AuxNs6751 B}

def finsetDef_273 (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, optionDef_62 D q = some i

def AuxNs1608 (H : Finset D.C) (q : Q D) : Prop := finsetDef_273 H q ∨ (q.isLeft ∧ D.pt (aux_sym_115 D q) = true)

theorem aux_lem_26954 (q : Q D) : ¬finsetDef_273 ∅ q := fun ⟨_, h, _⟩ => notMem_empty _ h

theorem iff_of_finset_lem_10 {H : Finset D.C} {i : D.C} {q : Q D} :
    finsetDef_273 (insert i H) q ↔ optionDef_62 D q = some i ∨ finsetDef_273 H q := by simp [finsetDef_273]

theorem aux_iff_lem_917 {i : D.C} {q : Q D} : finsetDef_273 {i} q ↔ optionDef_62 D q = some i := by simp [finsetDef_273]

theorem of_finset_lem_38 {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : optionDef_62 D q = some i) :
    ¬finsetDef_273 H q := fun ⟨_, h, e⟩ => hi (Option.some.inj (e.symm.trans hq) ▸ h)

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀)
include hD

omit [Fintype B] in
theorem aux_eq_lem_4371 (j : D.J) : D.auxDef_12353 j = D.aux_sym_1657 (D.fld_1598 j) := hD.fld_213 _ _ (hD.fld_1352 j)

omit [Fintype B] in
theorem aux_eq_lem_1109 {i : D.C} : ∀ {q : Q D}, optionDef_62 D q = some i → aux_sym_115 D q = D.aux_sym_1657 i
  | .inl a, h => hD.fld_213 a i h
  | .inr (.inl j), h => (aux_eq_lem_4371 hD j).trans (congrArg D.aux_sym_1657 (Option.some.inj h))
  | .inr (.inr _), h => nomatch h

omit [Fintype B] in
theorem of_finset_lem_209 {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : optionDef_62 D q = some i) :
    ¬AuxNs1608 H q := by
  rintro (h | ⟨-, h⟩)
  · exact of_finset_lem_38 hi hq h
  · rw [aux_eq_lem_1109 hD hq, hD.fld_2619] at h
    exact Bool.false_ne_true h

end good

variable (t : AuxNs5457 D Z W)

abbrev aux_sym_10343 : Type := (B → t.aux_sym_1288) × (D.J → t.aux_sym_9049)
abbrev aux_sym_7172 : Type := t.aux_sym_1288 × t.aux_sym_9049
abbrev AuxStruct21 : Type := ∀ j, t.Dc j

def aux_sym_6007 : Q D → aux_sym_10343 t → aux_sym_7172 t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.auxDef_12353 j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → aux_sym_7172 t → AuxStruct21 t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def aux_sym_2944 (a : Prop) (q : Q D) (k x : aux_sym_7172 t) (o : AuxStruct21 t) : ℚ := if a then post t q k o else aux_sym_294 (x = k)

theorem aux_eq_lem_9310 {a : Prop} (h : a) (q : Q D) (k x : aux_sym_7172 t) (o : AuxStruct21 t) : aux_sym_2944 t a q k x o = post t q k o :=
  ite_eq_left h

theorem aux_eq_lem_16528 {a : Prop} (h : ¬a) (q : Q D) (k x : aux_sym_7172 t) (o : AuxStruct21 t) : aux_sym_2944 t a q k x o = aux_sym_294 (x = k) :=
  ite_eq_right h

def aux_sym_69 (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → aux_sym_7172 t) (o : AuxStruct21 t) : ℚ :=
  aux_sym_2944 t a q (k ι₀) (x ι₀) o * aux_sym_294 (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem aux_eq_lem_5992 {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → aux_sym_7172 t) (o : AuxStruct21 t) :
    aux_sym_69 t a q ι₀ k x o = aux_sym_294 (x = k) := by
  rw [aux_sym_69, aux_eq_lem_16528 t h, ← aux_eq_lem_15625]
  refine aux_eq_lem_4920 ⟨fun ⟨h₀, h₁⟩ => funext fun ι => ?_, fun e => by simp [e]⟩
  by_cases hι : ι = ι₀
  exacts [hι ▸ h₀, h₁ ι hι]

def finsetDef_135 (V : Type) (H : Finset D.C) : V ⊕ Q D → aux_sym_10343 t → aux_sym_7172 t × AuxStruct21 t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => aux_sym_2944 t (finsetDef_273 H q) q (aux_sym_6007 t q e) x.1 x.2

def aux_sym_201 [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) : (V ⊕ Q D → aux_sym_7172 t × AuxStruct21 t) → ℚ :=
  aux_decl_381 (fun _ => 1) (finsetDef_135 t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def aux_sym_6844 (e : aux_sym_10343 t × (Z₀ → aux_sym_10343 t)) : aux_sym_10343 t × (Z₀ → aux_sym_10343 t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.auxDef_12353 j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.auxDef_12353 j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem aux_eq_lem_1371 (e : aux_sym_10343 t × (Z₀ → aux_sym_10343 t)) : aux_sym_6844 t c (aux_sym_6844 t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [aux_sym_6844, h]
  · cases h : c (D.auxDef_12353 j) <;> simp [aux_sym_6844, h]
  · by_cases h : c b = some ι <;> simp [aux_sym_6844, h]
  · by_cases h : c (D.auxDef_12353 j) = some ι <;> simp [aux_sym_6844, h]

theorem aux_eq_lem_993 (e : aux_sym_10343 t × (Z₀ → aux_sym_10343 t)) (q : Q D) :
    aux_sym_6007 t q (aux_sym_6844 t c e).1 = (c (aux_sym_115 D q)).elim (aux_sym_6007 t q e.1) fun ι => aux_sym_6007 t q (e.2 ι) := by
  rcases q with a | j | j
  · cases h : c (D.node a) <;> simp [aux_sym_6007, aux_sym_6844, aux_sym_115, h]
  · cases h : c (D.auxDef_12353 j) <;> simp [aux_sym_6007, aux_sym_6844, aux_sym_115, h]
  · cases h : c (D.auxDef_12353 j) <;> simp [aux_sym_6007, aux_sym_6844, aux_sym_115, h]

theorem aux_eq_lem_6259 (e : aux_sym_10343 t × (Z₀ → aux_sym_10343 t)) (q : Q D) (ι : Z₀) :
    aux_sym_6007 t q ((aux_sym_6844 t c e).2 ι) = if c (aux_sym_115 D q) = some ι then aux_sym_6007 t q e.1 else aux_sym_6007 t q (e.2 ι) := by
  rcases q with a | j | j
  · by_cases h : c (D.node a) = some ι <;> simp [aux_sym_6007, aux_sym_6844, aux_sym_115, h]
  · by_cases h : c (D.auxDef_12353 j) = some ι <;> simp [aux_sym_6007, aux_sym_6844, aux_sym_115, h]
  · by_cases h : c (D.auxDef_12353 j) = some ι <;> simp [aux_sym_6007, aux_sym_6844, aux_sym_115, h]

theorem aux_lem_29492 (e : aux_sym_10343 t × (Z₀ → aux_sym_10343 t)) (q : Q D) {ι : Z₀} (h : c (aux_sym_115 D q) = some ι) :
    (fun ι' => aux_sym_6007 t q ((aux_sym_6844 t c e).2 ι')) =
      Function.update (fun ι' => aux_sym_6007 t q (e.2 ι')) ι (aux_sym_6007 t q e.1) := by
  funext ι'
  rw [aux_eq_lem_6259, h, Function.update_apply]
  simp only [Option.some.injEq, eq_comm]

theorem aux_eq_lem_6712 (e : aux_sym_10343 t × (Z₀ → aux_sym_10343 t)) (q : Q D) (h : c (aux_sym_115 D q) = none) :
    (fun ι' => aux_sym_6007 t q ((aux_sym_6844 t c e).2 ι')) = fun ι' => aux_sym_6007 t q (e.2 ι') := by
  funext ι'
  rw [aux_eq_lem_6259, h, ite_eq_right (by simp)]

def optionDef_66 {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → aux_sym_10343 t)) × aux_sym_10343 t ≃ aux_sym_10343 t × G × (Z₀ → aux_sym_10343 t) where
  toFun h := ((aux_sym_6844 t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (aux_sym_6844 t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (aux_sym_6844 t (c h.2.1) (h.1, h.2.2)).2), (aux_sym_6844 t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, aux_eq_lem_1371]
  right_inv h := by simp only [Prod.mk.eta, aux_eq_lem_1371]

theorem aux_ne_lem_70 (x k : Z₀ → aux_sym_7172 t) (ι : Z₀) (y : aux_sym_7172 t) :
    aux_sym_294 (Function.update x ι y = k) = aux_sym_294 (y = k ι) * aux_sym_294 (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [← aux_eq_lem_15625, Function.update_eq_iff]

theorem aux_ne_lem_125 (x k : Z₀ → aux_sym_7172 t) (ι : Z₀) (y l : aux_sym_7172 t) :
    aux_sym_294 (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      aux_sym_294 (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  aux_eq_lem_4920 (forall₂_congr fun ι' h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem aux_ne_lem_212 (x k : Z₀ → aux_sym_7172 t) (ι : Z₀) (y l : aux_sym_7172 t) :
    aux_sym_294 (Function.update x ι y = Function.update k ι l) = aux_sym_294 (y = l) * aux_sym_294 (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [aux_ne_lem_70, Function.update_self]
  exact congrArg _ (aux_eq_lem_4920 (forall₂_congr fun ι' h => by rw [Function.update_of_ne h]))

theorem aux_eq_lem_14997 (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → aux_sym_7172 t) (y l : aux_sym_7172 t) (o : AuxStruct21 t) :
    aux_sym_294 (x ι = k ι) * aux_sym_69 t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      aux_sym_69 t a q ι₀ k x o * aux_sym_294 (y = l) := by
  rw [aux_sym_69, aux_sym_69, Function.update_of_ne h, Function.update_of_ne h, mul_left_comm, mul_assoc, ← aux_eq_lem_15625,
    ← aux_eq_lem_15625]
  congr 1
  refine aux_eq_lem_4920 ⟨fun ⟨h₁, h₂⟩ => ⟨fun ι' h' => ?_, by simpa using h₂ ι h.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁ ι h.symm, fun ι' h' => ?_⟩⟩
  · by_cases e : ι' = ι
    · exact e ▸ h₁
    · simpa [e] using h₂ ι' h'
  · by_cases e : ι' = ι
    · simp [e, h₂]
    · simp [e, h₁ ι' h']

end swap

variable (X X₀ Z₀ W₀) in
abbrev AuxNs3734 : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → aux_sym_10343 t)

variable (Z₀ W₀) in
abbrev aux_sym_1797 : Type := (Z₀ × W₀) × (Z₀ → aux_sym_7172 t) × AuxStruct21 t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → aux_sym_7172 t) (x : aux_sym_1797 Z₀ W₀ t) : ℚ :=
  aux_sym_294 (q.isLeft → x.1.2 = w) * aux_sym_294 (hz → x.1.1 = ι₀) * aux_sym_69 t a q ι₀ k x.2.1 x.2.2

def auxDef_11549 (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, AuxNs3734 Z₀ W₀ X X₀ t → aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p → ℚ
  | .inl v, h, x => aux_sym_294 (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (aux_sym_115 D q)) (fun ι => aux_sym_6007 t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def auxDef_926 (T : AuxStruct302 B Z W V X) (l : B → t.aux_sym_1288) : (∀ v, X v) → ℚ :=
  T.aux_decl_17 (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : AuxStruct302 B Z W V X) (T₀ : AuxStruct302 B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : AuxNs3734 Z₀ W₀ X X₀ t) : ℚ :=
  aux_sym_294 (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    auxDef_926 t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype W₀]

def finsetDef_249 (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, aux_sym_10363 (fun v => X v × X₀ v) (fun _ : Q D => aux_sym_1797 Z₀ W₀ t) p) → ℚ :=
  aux_decl_381 (wt t T T₀ s) (auxDef_11549 t (AuxNs1608 H) (finsetDef_273 H) fun q z => z (aux_sym_115 D q))

end aux_sym_4249.AuxNs65.aux_sym_9906
