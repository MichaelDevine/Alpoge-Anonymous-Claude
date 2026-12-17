import Proofs.MvPolynomial.MvpolyZmodPrime3

noncomputable section
namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

variable (T : aux_sym_5167.AuxNs4834)

def aux_sym_3628 : Type := T.V × Bool
instance : Zero (aux_sym_3628 T) := ⟨(T.o, false)⟩
abbrev aux_sym_6738 : Type := G.AuxNs470 T.dep (aux_sym_3628 T)
def aux_sym_6738.AuxNs149 (m : ℕ) (a : aux_sym_6738 T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def aux_sym_6738.AuxNs177 (a : aux_sym_6738 T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def aux_sym_6738.optionDef_3 : Option T.V → aux_sym_6738 T → Prop
  | some z, a => a.y = (z, true) ∨ aux_sym_6738.AuxNs177 T a
  | none, a => a.y.2 = false
def up (s : AuxStruct286) (b : Bool) (x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)) : aux_sym_7815 (aux_sym_6738 T) :=
  x.aux_decl_5 fun a => G.AuxStruct286.S T.dep s (G.auxDef_14061 (fun v => ((v, b) : aux_sym_3628 T)) a)

structure AuxNs1724 (s : AuxStruct286) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : aux_sym_7861 𝔏]
  val : aux_sym_6738 T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  aux_sym_9982 : aux_sym_5167.AuxNs441 T.ι T.V → aux_sym_5167.AuxNs5604 T.ι T.V → 𝔏 → 𝔏 → ℝ
  eval_fld_2 : ∀ x x' : aux_sym_7815 (aux_sym_6738 T), 0 ≤ io (x.eval val) (x'.eval val)
  aux_sym_1447 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', aux_sym_9982 r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * AuxStruct315.rel S S'
  aux_sym_7907 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', aux_sym_9982 r f S S'' ≤ aux_sym_9982 r f S S' + aux_sym_9982 r f S' S''
  aux_sym_3769 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : aux_sym_7815 (aux_sym_6738 T)) S, aux_sym_9982 r f (x.eval val ⊔ x'.eval val) S ≤
    aux_sym_9982 r f (x.eval val) S + aux_sym_9982 r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  aux_sym_1935 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : aux_sym_7815 (aux_sym_6738 T)) S, aux_sym_9982 r f S (x.eval val ⊓ x'.eval val) ≤
    aux_sym_9982 r f S (x.eval val) + aux_sym_9982 r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : aux_sym_7815 (aux_sym_6738 T)), x.AuxNs366 (aux_sym_6738.AuxNs149 T m) → aux_decl_877 x ≤ w → Ψ v (x.eval val) ≤ ε
  aux_sym_9525 : ∀ v (x x' : aux_sym_7815 (aux_sym_6738 T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  aux_sym_10867 : ∀ v a, aux_sym_6738.AuxNs149 T m a → aux_sym_6738.optionDef_3 T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, aux_sym_9982 r f (val (G.AuxStruct286.aux_sym_3679 T.dep s ((r.z, true) : aux_sym_3628 T) {f.ϖ} r.θ))
    (val (G.AuxStruct286.aux_sym_3679 T.dep s (0 : aux_sym_3628 T) {f.ϖ} (f.g + r.θ))) ≤ ε
  aux_sym_1049 : ∀ r ∈ T.rules, ∀ x x' : aux_sym_7815 (aux_sym_6738 T), x.AuxNs366 (aux_sym_6738.AuxNs149 T m) → x'.AuxNs366 (aux_sym_6738.AuxNs149 T m) → x.AuxNs366 (aux_sym_6738.optionDef_3 T (some r.z)) →
    x'.AuxNs366 (aux_sym_6738.optionDef_3 T none) → aux_decl_877 x + aux_decl_877 x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.AuxStruct286.aux_sym_23 T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * AuxStruct315.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => aux_sym_9982 r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] AuxNs1724.rk

def aux_sym_4681 (s : AuxStruct286) : List (aux_sym_7815 (aux_sym_6738 T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T}
structure AuxNs327 (T : aux_sym_5167.AuxNs4834) (s : AuxStruct286) (m : ℕ) : Prop where
  wf : T.AuxNs406
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  aux_sym_1412 : 1 ≤ m * s.N

variable (T)
def AuxNs1724.ev {s : AuxStruct286} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AuxNs1724 T s m dp w ε) (b : Bool)
    (x : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end aux_sym_5167.E.AuxNs3967
