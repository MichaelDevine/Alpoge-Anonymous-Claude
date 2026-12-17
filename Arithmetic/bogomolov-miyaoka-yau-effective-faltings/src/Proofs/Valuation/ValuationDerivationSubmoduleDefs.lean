import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs3
import Proofs.IntermediateField.IntermediateFieldValuationMatrix6

noncomputable section

namespace aux_sym_5167.AuxNs6291

open Module
open scoped NNReal Classical

structure AuxNs5357 (L : Type) [Field L] where
  ι : Type
  [fint : Fintype ι]
  K : ι → Type
  [field : ∀ i, Field (K i)]
  [alg : ∀ i, Algebra L (K i)]
  [aux_sym_5632 : ∀ i, AuxNs699 L (K i)]
  X : ∀ i, Frame L (K i)
  aux_sym_2786 : (Σ i, aux_sym_9762 L (K i)) → Σ i, aux_sym_9762 L (K i)
  pos : Nonempty ι
  aux_sym_5386 : ∀ β, aux_sym_2786 (aux_sym_2786 β) = β
  fin : {β | aux_sym_2786 β ≠ β}.Finite
  other : ∀ β, aux_sym_2786 β ≠ β → (aux_sym_2786 β).1 ≠ β.1

attribute [instance] AuxNs5357.fint AuxNs5357.field AuxNs5357.alg AuxNs5357.aux_sym_5632

namespace AuxNs5357
variable {L : Type} [Field L] (S : AuxNs5357 L)

abbrev n : ℕ := Fintype.card S.ι

def AuxNs4271 : Prop := ∀ s : Set S.ι, s.Nonempty → (∀ β : Σ i, aux_sym_9762 L (S.K i), β.1 ∈ s → (S.aux_sym_2786 β).1 ∈ s) → s = Set.univ

abbrev aux_sym_10325 : Type := Σ i, aux_sym_9762 L (S.K i)

def aux_decl_114 : Finset S.aux_sym_10325 := S.fin.toFinset

def aux_sym_5043 (i : S.ι) : AuxNs84 L (S.K i) := .auxDef_165 fun P => if ⟨i, P⟩ ∈ S.aux_decl_114 then 1 else 0

def d (i : S.ι) : ℤ := ((S.X i).K + S.aux_sym_5043 i).aux_sym_377

def gen (β : S.aux_sym_10325) : S.K β.1 := (if β ∈ S.aux_decl_114 then β.2.aux_sym_350 else 1) / (S.X β.1).D β.2.aux_sym_350

def aux_sym_4509 (n : ℤ) (E : ∀ i, AuxNs84 L (S.K i)) : Submodule L (∀ i, S.K i) :=
  .span L {q | (∀ i, q i ∈ (S.X i).R n (n • S.aux_sym_5043 i + E i)) ∧ ∀ β ∈ S.aux_decl_114,
    β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.aux_sym_2786 β).2.val (q (S.aux_sym_2786 β).1 * S.gen (S.aux_sym_2786 β) ^ n)}

def auxDef_3918 : Prop := (∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → aux_sym_2928 L (S.K i) = 0)) ∧
  ∀ β ∈ S.aux_decl_114, S.d β.1 = 0 ↔ 0 < S.d (S.aux_sym_2786 β).1

def aux_sym_1207 : Finset S.aux_sym_10325 := S.aux_decl_114.filter fun β => 0 < S.d β.1

def aux_sym_3399 (β : S.aux_sym_10325) : S.aux_sym_10325 :=
  if h : ∃ β' ∈ S.aux_decl_114, β' ≠ β ∧ (S.aux_sym_2786 β').1 = (S.aux_sym_2786 β).1 then h.choose else β

end AuxNs5357

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

variable (F) in
structure AuxStruct285 (S : AuxNs5357 L) where
  v : S.ι → Valuation F ℝ≥0
  red : ∀ i, F → S.K i
  z : S.ι → F

variable (Ω F) in
structure AuxStruct121 (S : AuxNs5357 L) extends AuxStruct285 F S where
  sp : aux_sym_9762 Ω F → S.aux_sym_10325
  par : S.aux_sym_10325 → F

namespace AuxStruct121
variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (X : Frame Ω F)

def Over (x : aux_sym_9762 Ω F) (β : S.aux_sym_10325) : Prop := M.sp x = β ∨ M.sp x = S.aux_sym_2786 β

def AuxStruct4 (β : S.aux_sym_10325) : Set F := {a | (∀ x, M.Over x β → x.aux_decl_218 0 a) ∧ M.v β.1 a ≤ 1 ∧ M.v (S.aux_sym_2786 β).1 a ≤ 1}

def aux_sym_272 (β : S.aux_sym_10325) : ℝ := aux_sym_6360 (M.v (S.aux_sym_2786 β).1 (M.par β))

def aux_decl_49 (β : S.aux_sym_10325) : ℝ := M.aux_sym_272 β + M.aux_sym_272 (S.aux_sym_3399 β)

def aux_sym_134 : ℝ := (∑ β ∈ S.aux_decl_114, M.aux_sym_272 β) / 2

def gen (β : S.aux_sym_10325) : F := (if β ∈ S.aux_decl_114 then M.par β else 1) / X.D (M.par β)

def aux_sym_4658 (n : ℤ) (i : S.ι) (q : F) : ℝ≥0 := M.v i (q / X.D (M.z i) ^ n)

def aux_sym_8801 (n : ℤ) (q : F) (i : S.ι) : S.K i := M.red i (q / X.D (M.z i) ^ n)

def push (E : AuxNs84 Ω F) (i : S.ι) : AuxNs84 L (S.K i) :=
  .auxDef_165 fun P => E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0

end AuxStruct121

structure AuxStruct159 (b : Valuation Ω ℝ≥0) {S : AuxNs5357 L} (M : AuxStruct285 F S) : Prop where
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c
  inj : Function.Injective M.v
  aux_sym_3771 : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f + f') = M.red i f + M.red i f'
  aux_sym_6601 : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f * f') = M.red i f * M.red i f'
  aux_sym_4371 : ∀ i c, M.red i (algebraMap Ω F (algebraMap L Ω c)) = algebraMap L (S.K i) c
  aux_sym_2057 : ∀ i f, M.v i f ≤ 1 → (M.red i f = 0 ↔ M.v i f < 1)
  fld_1338 : ∀ i y, ∃ f, M.v i f ≤ 1 ∧ M.red i f = y
  frame : ∀ i, M.v i (M.z i) ≤ 1 ∧ M.red i (M.z i) = (S.X i).x

structure AuxNs6188 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) : Prop
    extends AuxStruct159 b M.toAuxStruct285 where
  group : ∀ i f, ∃ c, M.v i f = b c
  aux_sym_1508 : ∀ i (a : Derivation ℤ F F), (∀ c, M.v i (a (algebraMap Ω F c)) ≤ b c) → M.v i (a (M.z i)) ≤ 1 →
    ∀ f, M.v i (a f) ≤ M.v i f
  aux_sym_6565 : ∀ β, ∃ x, M.Over x β
  value : ∀ β, ∀ a ∈ M.AuxStruct4 β, β.2.aux_decl_218 0 (M.red β.1 a) ∧
    ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1
  lift : ∀ (β : S.aux_sym_10325) y, β.2.aux_decl_218 0 y → ∃ a ∈ M.AuxStruct4 β, M.red β.1 a = y ∧
    (β ∈ S.aux_decl_114 → M.red (S.aux_sym_2786 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.aux_sym_2786 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.aux_sym_61 a = β.2.aux_sym_61 (M.red β.1 (c • a)) +
      if β ∈ S.aux_decl_114 then (S.aux_sym_2786 β).2.aux_sym_61 (M.red (S.aux_sym_2786 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.AuxStruct4 β ∧ β.2.aux_sym_61 (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.aux_decl_114 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.AuxStruct4 β, w a ≤ 1
  count : 2 * (aux_sym_2928 Ω F + S.n) = 2 * ∑ i, aux_sym_2928 L (S.K i) + S.aux_decl_114.card + 2
  dim : ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
    AuxNs420 b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def AuxNs4021 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ c, w (algebraMap Ω F c) = b c ∧ w (z - algebraMap Ω F c) = max 1 (b c)

def aux_sym_5384 (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (q : F) : ℝ≥0 :=
  sSup {s | ∃ w z, AuxNs4021 b w z ∧ s = w (q / X.D z ^ n)}

variable (L) in
def delta (X : Frame Ω F) (b : Valuation Ω ℝ≥0) : ℝ :=
  sInf {s | ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 X b M ∧ S.auxDef_3918 ∧ s = M.aux_sym_134}

structure ValuationSubmoduleAlgHomStruct (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (β : S.aux_sym_10325) (η : ℝ)
    (m : Valuation F ℝ≥0) (x y : F) (c : Ω) (A : Subring F) : Prop where
  size : c ≠ 0 ∧ b c < 1 ∧ M.aux_decl_49 β - η ≤ 2 * aux_sym_6360 (b c) ∧ 2 * aux_sym_6360 (b c) ≤ M.aux_decl_49 β
  mul : x * y = algebraMap Ω F (c ^ 2)
  aux_sym_3533 : AuxNs4021 b m (x / algebraMap Ω F c)
  le : ∀ a ∈ A, m a ≤ 1
  split : ∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap Ω F e + x * a' + y * a''
  aux_sym_1508 : ∀ f, m (x * X.D f / X.D x) ≤ m f
  aux_sym_5846 : ∀ W : Submodule Ω F, Module.Finite Ω W → AuxNs420 b m W
  form : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, aux_sym_5384 X n b q ≤ 1 → q * (x / X.D x) ^ n ∈ A ∧
    (M.aux_sym_8801 X n q β.1 ≠ 0 →
      aux_sym_6360 (m (q * (x / X.D x) ^ n)) ≤ β.2.aux_sym_61 (M.aux_sym_8801 X n q β.1 * S.gen β ^ n) * ((M.aux_decl_49 β + η) / 2))

variable (L F) in
structure AuxNs409 (t : Ω) where
  N : AuxNs345 L t
  X : Frame Ω F
  ρ : (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F)
  aux_sym_1933 : ∀ γ c, ρ γ (algebraMap Ω F c) = algebraMap Ω F (γ c)
  fix : ∀ γ, ρ γ X.x = X.x
  cont : ∀ f, ∃ N' : AuxNs345 L t, ∀ γ, (∀ a ∈ N'.1, γ a = a) → ρ γ f = f

namespace AuxNs409
variable {t : Ω} (C : AuxNs409 L F t)

def ν (n : ℤ) (b : aux_sym_3292 L t) : F → ℝ≥0 := aux_sym_5384 C.X n b.1

def AuxNs5301 (b : aux_sym_3292 L t) {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.AuxNs3684 γ b → ∀ i, ∃ j, ∀ f, M.v j (C.ρ γ f) = M.v i f

def aux_sym_8606 (b : aux_sym_3292 L t) : Prop := ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M ∧ S.aux_decl_114 = ∅ ∧
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.AuxNs3684 γ b → ∀ i f, M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1

def hat (n : ℤ) (b : aux_sym_3292 L t) : F → ℝ≥0 := aux_sym_156 b.1 {q | q ∈ C.X.R n 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν n b q ≤ 1}

def aux_decl_190 : ℝ := aux_sym_181 fun b : aux_sym_3292 L t => delta L C.X b.1

def la : ℝ := (aux_sym_2348 (C.ν 2) (C.X.R 2 0) + C.aux_decl_190) / 13

def aux_sym_5702 : ℝ := 12 * C.la - C.aux_decl_190

end AuxNs409

def aux_sym_1211 (X : Frame Ω F) (a : Derivation ℤ F F) (q : F) : Ω := ∑ᶠ P : aux_sym_9762 Ω F, X.aux_sym_81 P (q * a P.aux_sym_350 / X.D P.aux_sym_350)

def AuxNs1031 (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) : Prop := ∀ c, a (algebraMap Ω F c) = algebraMap Ω F (d c)

def derivationDef_81 (X : Frame Ω F) : Prop :=
  ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, AuxNs1031 d a → aux_sym_1211 X a q = 0) → q = 0

end aux_sym_5167.AuxNs6291
