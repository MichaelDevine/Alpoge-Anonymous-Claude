import Proofs.Derivation.DerivationKaehlerMvpoly8

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure AuxNs1802 {s : ℕ} (Y₀ Y : AuxNs400 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) : Prop where
  trdeg : HasTrdeg2 k K n
  homogeneous : ∀ l, (g l).IsHomogeneous d
  smooth : ∀ b, Algebra.Smooth k (Y.aux_sym_7565 b)
  aux_sym_2419 : ∀ b, Y₀.aux_sym_7565 (b₀ b) ≤ Y.aux_sym_7565 b
  aux_sym_4632 : ∀ b (q : PrimeSpectrum (Y.aux_sym_7565 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), kaehlerMvpolyFinsetDef Y₀ Y g d (b₀ b) b q z a l

abbrev mvpolySubmoduleDef_5 {s : ℕ} (Y₀ Y : AuxNs400 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.aux_sym_7565 b) (derivationDef_118 k K) :=
  aux_sym_8051 Y b (mvpolySubmoduleDef_6 Y₀ Y g d (b₀ b) b)

abbrev submoduleDef_49 {s : ℕ} (Y₀ Y : AuxNs400 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.aux_sym_7565 b) (Module.Dual K (derivationDef_118 k K)) :=
  aux_decl_939 Y b (mvpolySubmoduleDef_5 Y₀ Y g d b₀ b)

structure AuxNs484 {s : ℕ} (Y₀ Y : AuxNs400 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) where
  R : ℕ
  P : ℕ
  S : ℕ
  e : ℕ
  kf : ℕ
  eB : ℕ
  ν : Fin R → derivationDef_118 k K
  ω : Fin P → Module.Dual K (derivationDef_118 k K)
  β : Fin S → K
  σ : Fin R → Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k
  θ : Fin R → Fin P → MvPolynomial (Fin (Y.M + 1)) k
  u : Fin P → MvPolynomial (Fin (Y.M + 1)) k
  B : Fin S → MvPolynomial (Fin (Y.M + 1)) k
  aux_sym_5529 : 1 ≤ e
  fld_250 : 1 ≤ eB
  fld_163 : ∀ i l, (σ i l).IsHomogeneous e
  fld_2613 : ∀ i a, (θ i a).IsHomogeneous (e + kf)
  fld_96 : ∀ a, (u a).IsHomogeneous (kf + 1)
  fld_2616 : ∀ l, (B l).IsHomogeneous eB
  aeval_fld_3 : ∀ i l, aeval Y.x (σ i l) = auxDef_1229 (ν i) (Y.x l)
  aeval_fld_2 : ∀ i a, aeval Y.x (θ i a) = ω a (ν i)
  aux_sym_2509 : ∀ a, aeval Y.x (u a) = ω a (0, 1)
  aeval_fld_5 : ∀ l, aeval Y.x (B l) = β l
  fld_2134 : ∀ b, mvpolySubmoduleDef_5 Y₀ Y g d b₀ b =
    Submodule.span (Y.aux_sym_7565 b) (Set.range fun i => (Y.x b ^ (e - 1))⁻¹ • ν i)
  fld_1573 : ∀ b, submoduleDef_49 Y₀ Y g d b₀ b =
    Submodule.span (Y.aux_sym_7565 b) (Set.range fun a => (Y.x b ^ (kf + 1))⁻¹ • ω a)
  fld_1895 : ∀ b, mvpolySubmoduleDef_6 Y₀ Y g d (b₀ b) b =
    Submodule.span (Y.aux_sym_7565 b) (Set.range fun l => (Y.x b ^ eB)⁻¹ • β l)
  aux_sym_10934 : ∀ i l, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
    (∀ l', (A l').IsHomogeneous (e - 1)) ∧
      aeval Y.x (∑ j, σ i j * pderiv j (B l)) = aeval Y.x (∑ l', A l' * B l')

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
