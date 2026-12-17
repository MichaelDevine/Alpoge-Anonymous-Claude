import Proofs.Valuation.ValuationDerivationSubmoduleDefs
import Proofs.Galois.GaloisIntermediateFieldValuationDefs
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291

open Module Polynomial
open scoped NNReal Classical

structure AuxNs2722 (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0) : Prop where
  char : CharZero L
  fld_2584 : IsAlgClosed L
  closed : IsAlgClosed Ω
  const : ∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1
  residue : ∀ a, b a ≤ 1 → ∃ c : L, b (a - algebraMap L Ω c) < 1
  small : ∃ c, c ≠ 0 ∧ b c < 1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def aux_sym_10007 (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) : ℝ≥0 := p.support.sup fun k => b (p.coeff k)

def aux_decl_898 (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) (p' : Polynomial L) : Prop :=
  ∀ k, b (p.coeff k - algebraMap L Ω (p'.coeff k)) < 1

variable (L) in
structure ValuationPolyMatrixStruct (b : Valuation Ω ℝ≥0) : Prop where
  coeff : ∀ p k, b (p.coeff k) ≤ aux_sym_10007 b p
  aux_sym_6565 : ∀ p, ∃ k, aux_sym_10007 b p = b (p.coeff k)
  zero : ∀ p, aux_sym_10007 b p = 0 ↔ p = 0
  add : ∀ p q, aux_sym_10007 b (p + q) ≤ max (aux_sym_10007 b p) (aux_sym_10007 b q)
  mul : ∀ p q, aux_sym_10007 b (p * q) = aux_sym_10007 b p * aux_sym_10007 b q
  const : ∀ c, aux_sym_10007 b (C c) = b c
  lin : ∀ c, aux_sym_10007 b (X - C c) = max 1 (b c)
  eval : ∀ p c, b c ≤ 1 → b (p.eval c) ≤ aux_sym_10007 b p
  red : ∀ p, aux_sym_10007 b p ≤ 1 → ∃ p' : Polynomial L, aux_decl_898 b p p'
  uniq : ∀ p (p' p'' : Polynomial L), aux_decl_898 b p p' → aux_decl_898 b p p'' → p' = p''
  size : ∀ p (p' : Polynomial L), aux_decl_898 b p p' → aux_sym_10007 b p ≤ 1 ∧ (p' = 0 ↔ aux_sym_10007 b p < 1)
  lift : ∀ p' : Polynomial L, aux_decl_898 b (p'.map (algebraMap L Ω)) p'
  aux_sym_3771 : ∀ p q (p' q' : Polynomial L), aux_decl_898 b p p' → aux_decl_898 b q q' → aux_decl_898 b (p + q) (p' + q')
  aux_sym_6601 : ∀ p q (p' q' : Polynomial L), aux_decl_898 b p p' → aux_decl_898 b q q' → aux_decl_898 b (p * q) (p' * q')
  aux_sym_615 : ∀ (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω)) (m' : Matrix (Fin d) (Fin d) (Polynomial L)),
    (∀ i j, aux_decl_898 b (m i j) (m' i j)) → aux_decl_898 b m.det m'.det
  between : ∀ c c' : Ω, b c < b c' → ∃ e, b c < b e ∧ b e < b c'
  aux_sym_4140 : ∀ s : ℝ≥0, 0 < s → ∃ c, c ≠ 0 ∧ b c < s

def auxDef_269 (b : Valuation Ω ℝ≥0) {ι : Type} (v : ι → Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ w, AuxNs4021 b w z ↔ ∃ i, v i = w

def valuationNnrealFinsetDef_2 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) : ℝ≥0 := Finset.univ.sup fun i => v i a

def AuxNs652 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) : Prop :=
  (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, ∃ c, w f = b c

variable (Ω) in
abbrev aux_sym_2745 (c : L) : F := algebraMap Ω F (algebraMap L Ω c)

def aux_sym_8326 (x : F) (a a' : Ω) : F := (x - algebraMap Ω F a) / algebraMap Ω F (a' - a)

structure ValuationNnrealFinsetStruct (b : Valuation Ω ℝ≥0) (B : Finset Ω) (p : Ω × Ω → Ω) : Prop where
  aux_sym_8492 : ∀ π ∈ B.offDiag, b (p π - π.1) = b (π.2 - π.1)
  off : ∀ π ∈ B.offDiag, ∀ a ∈ B, b (π.2 - π.1) ≤ b (p π - a)
  aux_sym_3399 : ∀ π ∈ B.offDiag, ∀ π' ∈ B.offDiag, π ≠ π' → b (π.2 - π.1) ≤ b (p π - p π')

def algHomDef_5 (x : F) (p : Ω × Ω → Ω) (π : Ω × Ω) : F := algebraMap Ω F (π.2 - π.1) / (x - algebraMap Ω F (p π))

def AuxNs5357.aux_sym_1352 (S : AuxNs5357 L) (β : S.aux_sym_10325) : ℤ := (S.X β.1).K β.2

namespace AuxStruct285
variable {S : AuxNs5357 L} (V : AuxStruct285 F S) (b : Valuation Ω ℝ≥0)

variable (Ω) in
def A (f : F) : Set F := {a | (∀ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f → x.aux_decl_218 0 a) ∧ ∀ i, V.v i a ≤ 1}

def ev (β : S.aux_sym_10325) (a : F) : L := β.2.val (V.red β.1 a)

def aux_sym_8954 (f : F) (β : S.aux_sym_10325) : Prop := β.2.aux_decl_218 0 (V.red β.1 f)

def AuxNs6466 (β : S.aux_sym_10325) (a : F) : Prop := V.v β.1 a ≤ 1 ∧ β.2.aux_decl_218 1 (V.red β.1 a)

variable (Ω) in
def AuxNs6868 (f : F) (β β' : S.aux_sym_10325) : Prop := V.aux_sym_8954 f β ∧ V.aux_sym_8954 f β' ∧ ∀ a ∈ V.A Ω f, V.ev β a = V.ev β' a

def aux_sym_995 (f : F) (β : S.aux_sym_10325) (x : aux_sym_9762 Ω F) : Prop :=
  V.aux_sym_8954 f β ∧ x.aux_decl_218 0 f ∧ ∀ a ∈ V.A Ω f, b (x.val a - algebraMap L Ω (V.ev β a)) < 1

variable (Ω) in
def aux_sym_120 (β : S.aux_sym_10325) (a : F) : ℤ := β.2.aux_sym_61 (V.red β.1 ((Classical.epsilon fun c : Ω => V.v β.1 (c • a) = 1) • a))

def Loc (β : S.aux_sym_10325) (C : aux_sym_9762 Ω F → Prop) : Set F :=
  {a | (∀ x, C x → x.aux_decl_218 0 a) ∧ V.v β.1 a ≤ 1 ∧ V.v (S.aux_sym_2786 β).1 a ≤ 1}

structure AuxStruct41 : Prop where
  fld_1013 : ∀ i, AuxNs652 b (V.v i)
  smul : ∀ i (c : Ω) a, V.v i (c • a) = b c * V.v i a
  scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1
  zero : ∀ i, V.red i 0 = 0
  one : ∀ i, V.red i 1 = 1
  neg : ∀ i a, V.v i a ≤ 1 → V.red i (-a) = -V.red i a
  sub : ∀ i a a', V.v i a ≤ 1 → V.v i a' ≤ 1 → V.red i (a - a') = V.red i a - V.red i a'
  pow : ∀ i a (n : ℕ), V.v i a ≤ 1 → V.red i (a ^ n) = V.red i a ^ n
  inv : ∀ i a, V.v i a = 1 → V.red i a⁻¹ = (V.red i a)⁻¹
  sum : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∑ j ∈ s, a j) = ∑ j ∈ s, V.red i (a j)
  prod : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∏ j ∈ s, a j) = ∏ j ∈ s, V.red i (a j)
  const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l
  aux_sym_925 : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a
  poly : ∀ i f (p : Polynomial Ω) (p' : Polynomial L), V.v i f ≤ 1 → aux_decl_898 b p p' →
    V.red i (aeval f p) = aeval (V.red i f) p'
  aux_sym_3533 : ∀ i f, AuxNs4021 b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l
  fld_2311 : ∀ i, AuxNs4021 b (V.v i) (V.z i)
  aux_sym_7887 : ∀ (β : S.aux_sym_10325) a (c : Ω), V.v β.1 (c • a) = 1 → V.aux_sym_120 Ω β a = β.2.aux_sym_61 (V.red β.1 (c • a))
  aux_sym_7718 : ∀ β a a', a ≠ 0 → a' ≠ 0 → V.aux_sym_120 Ω β (a * a') = V.aux_sym_120 Ω β a + V.aux_sym_120 Ω β a'
  aux_sym_5399 : ∀ β (c : Ω), c ≠ 0 → V.aux_sym_120 Ω β (algebraMap Ω F c) = 0

structure ValuationPolyAlgHomStruct (f : F) : Prop where
  aux_sym_3533 : ∀ i, AuxNs4021 b (V.v i) f
  aux_sym_1074 : ∀ c : Ω, f ≠ algebraMap Ω F c
  ring : ∃ R : Subring F, (R : Set F) = V.A Ω f
  self : f ∈ V.A Ω f
  const : ∀ c : Ω, b c ≤ 1 → algebraMap Ω F c ∈ V.A Ω f
  reg : ∀ a ∈ V.A Ω f, ∀ β, V.aux_sym_8954 f β → V.aux_sym_8954 a β
  point : ∀ a ∈ V.A Ω f, ∀ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1
  val : ∀ a ∈ V.A Ω f, ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - aux_sym_2745 Ω l) < 1 → ∃ l' : L, w (a - aux_sym_2745 Ω l') < 1
  aux_sym_3258 : ∀ β, V.aux_sym_8954 f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a + a') = V.ev β a + V.ev β a'
  aux_sym_3137 : ∀ β, V.aux_sym_8954 f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a * a') = V.ev β a * V.ev β a'
  aux_sym_904 : ∀ β (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.ev β (algebraMap Ω F c) = l
  fibre : ∀ l : L, {β : S.aux_sym_10325 | V.aux_sym_8954 f β ∧ V.ev β f = l}.Finite ∧
    ∀ i, ∃ P : aux_sym_9762 L (S.K i), V.aux_sym_8954 f ⟨i, P⟩ ∧ V.ev ⟨i, P⟩ f = l
  fin : ∀ β, {β' | V.AuxNs6868 Ω f β β'}.Finite
  aux_sym_9434 : ∀ β β' x, V.aux_sym_995 b f β x → (V.aux_sym_995 b f β' x ↔ V.AuxNs6868 Ω f β β')
  clear : ∀ a : F, ∃ p : Polynomial Ω, aux_sym_10007 b p = 1 ∧ (∀ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f → x.aux_decl_218 0 (aeval f p * a)) ∧
    ∀ c, p.IsRoot c → ∃ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f ∧ x.val f = c ∧ ¬x.aux_decl_218 0 a

structure AuxNs6813 (f : F) : Prop where
  full : auxDef_269 b V.v f
  glue : ∀ β ∈ S.aux_decl_114, V.AuxNs6868 Ω f β (S.aux_sym_2786 β)
  count : 2 * (aux_sym_2928 Ω F + S.n) ≤ 2 * ∑ i, aux_sym_2928 L (S.K i) + S.aux_decl_114.card + 2

structure Germ (β : S.aux_sym_10325) (C : aux_sym_9762 Ω F → Prop) : Prop where
  aux_sym_6565 : ∃ x, C x
  value : ∀ a ∈ V.Loc β C, V.aux_sym_8954 a β ∧ ∀ x, C x → b (x.val a - algebraMap L Ω (V.ev β a)) < 1
  lift : ∀ y, β.2.aux_decl_218 0 y → ∃ a ∈ V.Loc β C, V.red β.1 a = y ∧
    (β ∈ S.aux_decl_114 → V.red (S.aux_sym_2786 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : C x), x.aux_sym_61 a = V.aux_sym_120 Ω β a + if β ∈ S.aux_decl_114 then V.aux_sym_120 Ω (S.aux_sym_2786 β) a else 0

def AuxNs5263 (β β' : S.aux_sym_10325) (C : aux_sym_9762 Ω F → Prop) (t : F) : Prop := (∀ x, C x → x.aux_sym_61 t = 0) ∧ V.v β.1 t ≠ V.v β'.1 t

structure AuxNs150 (X : Frame Ω F) (B : Finset Ω) (f : F) : Prop where
  full : auxDef_269 b V.v f
  aux_sym_5212 : ∀ y : aux_sym_9762 Ω F, y.aux_decl_218 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B
  vert : ∀ i, ∃ π ∈ B.offDiag, V.z i = aux_sym_8326 X.x π.1 π.2
  pole : ∃ p, ValuationNnrealFinsetStruct b B p ∧ ∀ π ∈ B.offDiag, algHomDef_5 X.x p π ∈ V.A Ω f
  aux_sym_3679 : ∀ y : aux_sym_9762 Ω F, (y.aux_decl_218 0 X.x → y.val X.x ∈ B) → y.aux_decl_218 0 f ∧ b (y.val f) ≤ 1
  inf : ∀ β : S.aux_sym_10325, ¬β.2.aux_decl_218 0 (S.X β.1).x → V.aux_sym_8954 f β

variable (Ω) in
def aux_sym_5 (f : F) (β : S.aux_sym_10325) : ℕ := {β' | V.AuxNs6868 Ω f β β'}.ncard

def up (X : Frame Ω F) (f : F) (β : S.aux_sym_10325) : ℤ := ∑ᶠ (x) (_ : V.aux_sym_995 b f β x), X.K x

variable (Ω) in
def aux_decl_44 (f : F) (β : S.aux_sym_10325) : ℤ := ∑ᶠ (β') (_ : V.AuxNs6868 Ω f β β'), S.aux_sym_1352 β'

def AuxNs5212 (X : Frame Ω F) (f : F) (β : S.aux_sym_10325) : Prop := (∀ β', V.AuxNs6868 Ω f β β' → β' = β) ∨
  ∃ β', β' ≠ β ∧ (∀ γ, V.AuxNs6868 Ω f β γ ↔ γ = β ∨ γ = β') ∧ (S.aux_sym_1352 β ≠ 0 ∨ S.aux_sym_1352 β' ≠ 0) ∧
    ∃ a : Ω, V.AuxNs5263 β β' (V.aux_sym_995 b f β) (X.x - algebraMap Ω F a)

variable (Ω) in
def AuxNs2807 (f : F) (R : Finset S.aux_sym_10325) : Prop :=
  (∀ β ∈ R, V.aux_sym_8954 f β) ∧ ∀ β ∈ R, ∀ β' ∈ R, V.AuxNs6868 Ω f β β' → β = β'

end AuxStruct285

def valuationNnrealDef_23 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F],
    Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (b : Valuation Ω ℝ≥0),
    AuxNs2722 L b → p L Ω F b

def valuationNnrealDef_20 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : AuxNs5357 L), AuxStruct285 F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (b : Valuation Ω ℝ≥0)
    (S : AuxNs5357 L) (V : AuxStruct285 F S), AuxNs2722 L b → AuxStruct159 b V → p L Ω F b S V

def auxDef_5384 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F], Ω → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (t : Ω),
    AuxNs311 L t → p L Ω F t

end aux_sym_5167.AuxNs6291
