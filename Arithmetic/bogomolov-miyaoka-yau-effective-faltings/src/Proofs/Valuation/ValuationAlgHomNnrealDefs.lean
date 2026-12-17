import Proofs.Valuation.ValuationMatrixDet

noncomputable section

namespace aux_sym_5167.AuxNs6291

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

structure aux_decl_869 {K : Type} [Field K] [Algebra L K] (T : K) (pt : Option L → aux_sym_9762 L K) : Prop where
  bij : Function.Bijective pt
  inf : ∀ c, (pt none).aux_sym_61 (T - algebraMap L K c) = -1
  fin : ∀ l c, (pt (some l)).aux_sym_61 (T - algebraMap L K c) = if l = c then 1 else 0
  aux_sym_2928 : aux_sym_2928 L K = 0

variable (L Ω F) in
structure AuxNs200 where
  K : Type
  [field : Field K]
  [alg : Algebra L K]
  [aux_sym_5632 : AuxNs699 L K]
  X : Frame L K
  pt : Option L → aux_sym_9762 L K
  line : aux_decl_869 X.x pt
  m : Valuation F ℝ≥0
  red : F → K
  z : F
  τ : aux_sym_9762 Ω F → Option L

attribute [instance] AuxNs200.field AuxNs200.alg AuxNs200.aux_sym_5632

abbrev AuxNs200.auxDef_223 (C : AuxNs200 L Ω F) : AuxNs5357 L where
  ι := Unit
  K _ := C.K
  X _ := C.X
  aux_sym_2786 := id
  pos := ⟨()⟩
  aux_sym_5386 _ := rfl
  fin := by simp
  other _ h := (h rfl).elim

abbrev AuxNs200.aux_decl_222 (C : AuxNs200 L Ω F) : AuxStruct285 F C.auxDef_223 := ⟨fun _ => C.m, fun _ => C.red, fun _ => C.z⟩

structure AuxNs435 (b : Valuation Ω ℝ≥0) {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (β : S.aux_sym_10325) (c : Ω) (C : AuxNs200 L Ω F) : Prop where
  aux_sym_6549 : M.aux_sym_7899 b β c
  mid : M.valuationAlgHomNnrealDef_18 b β c C.m
  verts : AuxStruct159 b C.aux_decl_222
  coord : C.z = M.par β / algebraMap Ω F c
  out : ∀ x, M.Over x β → (C.τ x = none ↔ b c < b (x.val (M.par β)))
  dir : ∀ x, M.Over x β → ∀ l, C.τ x = some l ↔ b (x.val (M.par β) / c - algebraMap L Ω l) < 1

namespace AuxNs5357
variable (S : AuxNs5357 L)

def finsetDef_220 (E : Finset S.aux_sym_10325) : Prop := ∀ β ∈ E, β ∈ S.aux_decl_114 ∧ S.aux_sym_2786 β ∉ E

def finsetDef_117 {E : Finset S.aux_sym_10325} (C : E → AuxNs200 L Ω F) : S.ι ⊕ E → Type
  | .inl i => S.K i
  | .inr e => (C e).K

instance h_step_8224 {E : Finset S.aux_sym_10325} (C : E → AuxNs200 L Ω F) : ∀ i, Field (S.finsetDef_117 C i)
  | .inl i => S.field i
  | .inr e => (C e).field

instance h_step_14582 {E : Finset S.aux_sym_10325} (C : E → AuxNs200 L Ω F) : ∀ i, Algebra L (S.finsetDef_117 C i)
  | .inl i => S.alg i
  | .inr e => (C e).alg

instance h_step_42475 {E : Finset S.aux_sym_10325} (C : E → AuxNs200 L Ω F) : ∀ i, AuxNs699 L (S.finsetDef_117 C i)
  | .inl i => S.aux_sym_5632 i
  | .inr e => (C e).aux_sym_5632

def aux_sym_6542 {E : Finset S.aux_sym_10325} (C : E → AuxNs200 L Ω F) (β : S.aux_sym_10325) : Σ i, aux_sym_9762 L (S.finsetDef_117 C i) := ⟨.inl β.1, β.2⟩

def aux_decl_74 {E : Finset S.aux_sym_10325} (C : E → AuxNs200 L Ω F) (e : E) (l : Option L) : Σ i, aux_sym_9762 L (S.finsetDef_117 C i) :=
  ⟨.inr e, (C e).pt l⟩

structure AuxNs2423 {E : Finset S.aux_sym_10325} (C : E → AuxNs200 L Ω F) where
  aux_sym_2786 : (Σ i, aux_sym_9762 L (S.finsetDef_117 C i)) → Σ i, aux_sym_9762 L (S.finsetDef_117 C i)
  aux_sym_5386 : ∀ β, aux_sym_2786 (aux_sym_2786 β) = β
  fin : {β | aux_sym_2786 β ≠ β}.Finite
  other : ∀ β, aux_sym_2786 β ≠ β → (aux_sym_2786 β).1 ≠ β.1
  keep : ∀ β, β ∉ E → S.aux_sym_2786 β ∉ E → aux_sym_2786 (S.aux_sym_6542 C β) = S.aux_sym_6542 C (S.aux_sym_2786 β)
  head : ∀ e : E, aux_sym_2786 (S.aux_sym_6542 C e.1) = S.aux_decl_74 C e none
  tail : ∀ e : E, aux_sym_2786 (S.aux_sym_6542 C (S.aux_sym_2786 e.1)) = S.aux_decl_74 C e (some 0)
  free : ∀ e l, l ≠ 0 → aux_sym_2786 (S.aux_decl_74 C e (some l)) = S.aux_decl_74 C e (some l)

def AuxNs2423.auxDef_223 {S : AuxNs5357 L} {E : Finset S.aux_sym_10325} {C : E → AuxNs200 L Ω F} (I : S.AuxNs2423 C) : AuxNs5357 L where
  ι := S.ι ⊕ E
  K := S.finsetDef_117 C
  X | .inl i => S.X i
    | .inr e => (C e).X
  aux_sym_2786 := I.aux_sym_2786
  pos := S.pos.map .inl
  aux_sym_5386 := I.aux_sym_5386
  fin := I.fin
  other := I.other

def AuxNs2423.aux_decl_222 {S : AuxNs5357 L} {E : Finset S.aux_sym_10325} {C : E → AuxNs200 L Ω F} (I : S.AuxNs2423 C) (V : AuxStruct285 F S) : AuxStruct285 F I.auxDef_223 where
  v := Sum.elim V.v fun e => (C e).m
  red | .inl i => V.red i
      | .inr e => (C e).red
  z := Sum.elim V.z fun e => (C e).z

def next (T : Set S.ι) (β : S.aux_sym_10325) : S.aux_sym_10325 := if (S.aux_sym_2786 β).1 ∈ T then S.aux_sym_3399 β else S.aux_sym_2786 β

structure AuxStruct234 (T : Set S.ι) : Prop where
  small : ∀ i ∈ T, aux_sym_2928 L (S.K i) = 0 ∧ (S.val i = 1 ∨ S.val i = 2)
  aux_sym_6434 : S.AuxNs2807 T
  aux_sym_1207 : ∀ β ∈ S.aux_decl_114, (S.aux_sym_2786 β).1 ∈ T → S.aux_sym_3399 β ≠ β → (S.aux_sym_3399 β).1 ≠ β.1

def aux_sym_4038 (T : Set S.ι) (β : Σ i : {i // i ∉ T}, aux_sym_9762 L (S.K i.1)) : S.aux_sym_10325 := ⟨β.1.1, β.2⟩

structure AuxNs4597 (T : Set S.ι) where
  aux_sym_2786 : (Σ i : {i // i ∉ T}, aux_sym_9762 L (S.K i.1)) → Σ i : {i // i ∉ T}, aux_sym_9762 L (S.K i.1)
  pos : Nonempty {i // i ∉ T}
  aux_sym_5386 : ∀ β, aux_sym_2786 (aux_sym_2786 β) = β
  fin : {β | aux_sym_2786 β ≠ β}.Finite
  other : ∀ β, aux_sym_2786 β ≠ β → (aux_sym_2786 β).1 ≠ β.1
  spec : ∀ β, S.aux_sym_4038 T (aux_sym_2786 β) = S.next T (S.aux_sym_4038 T β)

def AuxNs4597.auxDef_223 {S : AuxNs5357 L} {T : Set S.ι} (D : S.AuxNs4597 T) : AuxNs5357 L where
  ι := {i // i ∉ T}
  K i := S.K i.1
  X i := S.X i.1
  aux_sym_2786 := D.aux_sym_2786
  pos := D.pos
  aux_sym_5386 := D.aux_sym_5386
  fin := D.fin
  other := D.other

def auxDef_162 : Prop := ∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → aux_sym_2928 L (S.K i) = 0)

end AuxNs5357

namespace AuxStruct121
variable {S S' : AuxNs5357 L} (M : AuxStruct121 Ω F S)

def aux_sym_348 (i : S.ι) (x : aux_sym_9762 Ω F) : Prop := ∃ γ : S.aux_sym_10325, γ.1 = i ∧ M.Over x γ

def auxDef_9103 (b : Valuation Ω ℝ≥0) (β : S.aux_sym_10325) (m : Valuation F ℝ≥0) : Prop :=
  ∃ c, c ≠ 0 ∧ 2 * aux_sym_6360 (b c) = M.aux_sym_272 β ∧ M.valuationAlgHomNnrealDef_18 b β c m

def AuxNs262 (j : AuxNs1877 Ω F F) : Prop := ∀ i, ∃ i', ∀ f, M.v i' (j.σ f) = M.v i f

def AuxNs215 : Prop := ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.aux_sym_2786 β).1 (c' • a) = 1 →
  ∑ᶠ (x) (_ : M.Over x β), x.aux_sym_61 a = β.2.aux_sym_61 (M.red β.1 (c • a)) +
    if β ∈ S.aux_decl_114 then (S.aux_sym_2786 β).2.aux_sym_61 (M.red (S.aux_sym_2786 β).1 (c' • a)) else 0

def aux_sym_5591 (b : Valuation Ω ℝ≥0) : Prop := ∀ β, M.par β ∈ M.AuxStruct4 β ∧ β.2.aux_sym_61 (M.red β.1 (M.par β)) = 1 ∧
  (β ∈ S.aux_decl_114 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c)

def AuxNs4442 (b : Valuation Ω ℝ≥0) : Prop :=
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.AuxStruct4 β, w a ≤ 1

def AuxNs394 (M' : AuxStruct121 Ω F S') (e : S.aux_sym_10325 ≃ S'.aux_sym_10325) : Prop := ∀ β, M'.v (e β).1 = M.v β.1 ∧ ∀ f, M.v β.1 f ≤ 1 →
  (e β).2.aux_sym_61 (M'.red (e β).1 f) = β.2.aux_sym_61 (M.red β.1 f) ∧ (e β).2.val (M'.red (e β).1 f) = β.2.val (M.red β.1 f)

def AuxNs4866 (β : S.aux_sym_10325) (p : F) : Prop :=
  (∀ x, M.aux_sym_348 (S.aux_sym_2786 β).1 x → x.aux_decl_218 0 p) ∧ M.v β.1 p = 1 ∧ β.2.aux_sym_61 (M.red β.1 p) = 1

structure AuxNs79 (M' : AuxStruct121 Ω F S') where
  ι : S.ι ↪ S'.ι
  up : S.aux_sym_10325 ↪ S'.aux_sym_10325
  fst : ∀ β, (up β).1 = ι β.1
  aux_sym_1139 : ∀ (β' : S'.aux_sym_10325) i, β'.1 = ι i → ∃ β, up β = β'
  aux_sym_2928 : ∀ i, aux_sym_2928 L (S'.K (ι i)) = aux_sym_2928 L (S.K i)
  v : ∀ i, M'.v (ι i) = M.v i
  ord : ∀ β a, (up β).2.aux_sym_61 (M'.red (up β).1 a) = β.2.aux_sym_61 (M.red β.1 a)

def aux_sym_310 {T : Set S.ι} (D : S.AuxNs4597 T) (sp : aux_sym_9762 Ω F → D.auxDef_223.aux_sym_10325) (p : S.aux_sym_10325 → F) : AuxStruct121 Ω F D.auxDef_223 where
  v i := M.v i.1
  red i := M.red i.1
  z i := M.z i.1
  sp := sp
  par β := if (S.aux_sym_2786 (S.aux_sym_4038 T β)).1 ∈ T then p (S.aux_sym_4038 T β) else M.par (S.aux_sym_4038 T β)

def aux_sym_374 {E : Finset S.aux_sym_10325} {C : E → AuxNs200 L Ω F} (I : S.AuxNs2423 C) (sp : aux_sym_9762 Ω F → I.auxDef_223.aux_sym_10325) (p : I.auxDef_223.aux_sym_10325 → F) :
    AuxStruct121 Ω F I.auxDef_223 := { I.aux_decl_222 M.toAuxStruct285 with sp := sp, par := p }

end AuxStruct121

variable (L) in
def aux_sym_7570 (b : Valuation Ω ℝ≥0) (j : AuxNs1877 Ω F F) : Prop :=
  (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) ∧ ∀ c, b (j.τ c) = b c

structure FinsetStruct4 {S S' : AuxNs5357 L} {M : AuxStruct121 Ω F S} {M' : AuxStruct121 Ω F S'} (e : M.AuxNs79 M') (E : Finset S.aux_sym_10325)
    (new : S.aux_sym_10325 → S'.ι) : Prop where
  all : ∀ i', (∃ i, e.ι i = i') ∨ ∃ β ∈ E, new β = i'
  aux_sym_2695 : ∀ β ∈ E, (∀ i, e.ι i ≠ new β) ∧ aux_sym_2928 L (S'.K (new β)) = 0 ∧ S'.val (new β) = 2
  inj : Set.InjOn new E
  nodes : ∀ β, e.up β ∈ S'.aux_decl_114 ↔ β ∈ S.aux_decl_114
  val : ∀ i, S'.val (e.ι i) = S.val i
  keep : ∀ β, β ∉ E → S.aux_sym_2786 β ∉ E → S'.aux_sym_2786 (e.up β) = e.up (S.aux_sym_2786 β)
  cut : ∀ β ∈ E, (S'.aux_sym_2786 (e.up β)).1 = new β ∧ (S'.aux_sym_2786 (e.up (S.aux_sym_2786 β))).1 = new β
  par : ∀ β, M'.par (e.up β) = M.par β

structure AlgHomFinsetStruct2 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) {E : Finset S.aux_sym_10325} {C : E → AuxNs200 L Ω F} (I : S.AuxNs2423 C)
    (sp : aux_sym_9762 Ω F → I.auxDef_223.aux_sym_10325) (p : I.auxDef_223.aux_sym_10325 → F) : Prop where
  keep : ∀ β, β ∉ E → S.aux_sym_2786 β ∉ E → ∀ x, (M.aux_sym_374 I sp p).Over x (S.aux_sym_6542 C β) ↔ M.Over x β
  cut : ∀ e l x, (M.aux_sym_374 I sp p).Over x (S.aux_decl_74 C e l) ↔ M.Over x e.1 ∧ (C e).τ x = l
  aux_sym_6542 : ∀ β, p (S.aux_sym_6542 C β) = M.par β
  inf : ∀ e, p (S.aux_decl_74 C e none) = (C e).z⁻¹
  fin : ∀ e l, p (S.aux_decl_74 C e (some l)) = (C e).z - algebraMap Ω F (algebraMap L Ω l)
  nodes : (∀ β, S.aux_sym_6542 C β ∈ I.auxDef_223.aux_decl_114 ↔ β ∈ S.aux_decl_114) ∧
    ∀ e l, S.aux_decl_74 C e l ∈ I.auxDef_223.aux_decl_114 ↔ l = none ∨ l = some 0
  cases : ∀ β' : I.auxDef_223.aux_sym_10325, (∃ β, β' = S.aux_sym_6542 C β) ∨ ∃ e l, β' = S.aux_decl_74 C e l

end aux_sym_5167.AuxNs6291
