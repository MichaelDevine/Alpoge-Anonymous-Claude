import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly68

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs5216

open AuxNs6291 AuxNs253
open scoped Classical

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def aux_decl_357 (D : Derivation k F F) {r : ℕ} (e : Fin r → F) : F := (Matrix.of fun i l : Fin r => D^[i] (e l)).det

def wt (n r : ℕ) : ℕ := n * r + r.choose 2

variable (X : Frame k F)

def AuxNs6466 (n : ℤ) (y : aux_sym_9762 k F) (q : F) : Prop := y.aux_decl_218 (1 - n * X.K y) q

def aux_sym_2069 (n : ℕ) : Set (aux_sym_9762 k F) :=
  {y | ∃ (r : ℕ) (e : Fin r → F), submoduleLinIndepDef k e (X.R n 0) ∧ AuxNs6466 X (wt n r) y (aux_decl_357 X.D e)}

def aux_sym_8060 (T : Finset (aux_sym_9762 k F)) : AuxNs84 k F := ∑ y ∈ T, Finsupp.single y 1

def aux_sym_2534 (S : Set (aux_sym_9762 k F)) : Set F := {q | q ≠ 0 ∧ ∃ T : Finset (aux_sym_9762 k F), ↑T ⊆ S ∧ X.R 3 (-aux_sym_8060 T) = k ∙ q}

def aux_sym_243 (S : Set (aux_sym_9762 k F)) : Set k := {c | ∃ q ∈ aux_sym_2534 X S, ∃ q' ∈ aux_sym_2534 X S, ∃ y ∈ S, ∃ y' ∈ S,
  ¬AuxNs6466 X 3 y q' ∧ ¬AuxNs6466 X 3 y' q ∧ c = y.val (q / q') * y'.val (q' / q)}

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k' F']

structure aux_sym_5838 (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : aux_sym_9762 k F → aux_sym_9762 k' F') (u : F') : Prop where
  ne : u ≠ 0
  inj : Function.Injective π
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  aux_sym_1508 : ∀ f, X'.D (j f) = u * j (X.D f)
  on : ∀ P, X'.K (π P) + (π P).aux_sym_61 u = X.K P ∧ ∀ f, (π P).aux_sym_61 (j f) = P.aux_sym_61 f
  off : ∀ P', P' ∉ Set.range π → X'.K P' + P'.aux_sym_61 u = 0 ∧ ∀ f, P'.aux_sym_61 (j f) = 0
  val : ∀ P f, P.aux_decl_218 0 f → (π P).val (j f) = i (P.val f)
  aux_sym_4531 : ∀ (n : ℤ) E, X'.R n (Finsupp.mapDomain π E) = .span k' ((fun q => u ^ n * j q) '' X.R n E)
  indep : ∀ (r : ℕ) (v : Fin r → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)

end

def ringHomDef_95 (p : ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (_ : Frame k F) (_ : Frame k' F') (_ : k →+* k'), (aux_sym_9762 k F → aux_sym_9762 k' F') → Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F'] [Algebra k' F']
    [AuxNs699 k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : aux_sym_9762 k F → aux_sym_9762 k' F')
    (u : F'), aux_sym_5838 X X' i j π u → p k F k' F' X X' i π

def AuxNs6438 (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : AuxNs699 k₀ F₀) (j : F₀ →+* F), AuxNs5990 (algebraMap k₀ k) j

end aux_sym_5167.AuxNs727.AuxNs5216
