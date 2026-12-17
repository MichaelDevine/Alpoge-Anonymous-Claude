module
public import Proofs.Polynomial.PolyCoeffSumDefs

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def aux_sym_10157 (x y : K) (G : k[X][Y]) (n w : ℕ) (u : k[X][Y]) : K :=
  aevalAeval x y u / aevalAeval x y (derivative G) ^ (w * n)

namespace AuxNs38

variable (σ : AuxNs38) (ξ υ : K) (G : σ.Γ → k[X][Y]) (N : σ.aux_sym_4509 → k[X][Y])

abbrev polyDef_167 (w : ℕ) (u : k[X][Y]) : K := aux_sym_10157 ξ υ (G σ.aux_decl_918) σ.auxDef_1669 w u

abbrev auxDef_284 (s : σ.aux_sym_4509) : K := σ.polyDef_167 ξ υ G (σ.wt s) (N s)

def auxDef_6814 (c : σ.Γ) (j : Fin 3) : K := σ.polyDef_167 ξ υ G 4 (N (σ.s c j))

abbrev aux_sym_10431 (c : σ.Γ) : K := auxDef_2065 (σ.auxDef_6814 ξ υ G N c)

abbrev aux_sym_2797 (c : σ.Γ) : K := auxDef_13601 (σ.auxDef_6814 ξ υ G N c)

def polyDef_134 (c : σ.Γ) (w : ℕ) (u : k[X][Y]) : K :=
  aux_sym_10157 (σ.aux_sym_10431 ξ υ G N c) (σ.aux_sym_2797 ξ υ G N c) (G c) σ.auxDef_1669 w u *
    aux_sym_1376 k ξ (σ.aux_sym_10431 ξ υ G N c) ^ w

abbrev auxDef_920 (c : σ.Γ) (P : aux_sym_360 k K) : Prop := AuxNs6688 (σ.aux_sym_10431 ξ υ G N c) (σ.aux_sym_2797 ξ υ G N c) (G c) P

structure AuxNs1586 : Prop where
  monic : ∀ c, (G c).Monic
  natDegree_eq : ∀ c, (G c).natDegree = σ.auxDef_1669
  fld_1937 : ∀ c, AuxNs5989 σ.auxDef_1669 (G c)
  ne_zero : ∀ c, σ.auxDef_6814 ξ υ G N c 0 ≠ 0
  aux_sym_3472 : ∀ c, AuxNs2547 (σ.aux_sym_10431 ξ υ G N c) (σ.aux_sym_2797 ξ υ G N c) (G c)
  aux_sym_4098 : ∀ c, auxDef_12956 k (σ.aux_sym_10431 ξ υ G N c)
  fld_1807 : σ.aux_sym_10431 ξ υ G N σ.aux_decl_918 = ξ
  fld_2242 : σ.aux_sym_2797 ξ υ G N σ.aux_decl_918 = υ

variable [IsAlgClosed k] [aux_sym_6047 k K]

structure AuxStruct20 : Prop where
  aux_sym_9579 : aux_sym_2928 k K = σ.g
  natDegree_eq : ∀ c, (G c).natDegree = σ.auxDef_1669
  aux_sym_7565 : ∀ c, AuxNs5568 (((4 : ℕ) : ℤ) • aux_sym_10661 k ξ) (σ.auxDef_6814 ξ υ G N c) (G c)
  fld_1807 : σ.aux_sym_10431 ξ υ G N σ.aux_decl_918 = ξ
  fld_2242 : σ.aux_sym_2797 ξ υ G N σ.aux_decl_918 = υ
  mem : ∀ s, σ.auxDef_284 ξ υ G N s ∈ submoduleDef_147 k ξ (σ.wt s)
  cover : ∀ P, σ.auxDef_920 ξ υ G N (σ.base 0) P ∨ σ.auxDef_920 ξ υ G N (σ.base 1) P
  aux_sym_6812 : ∀ P : aux_sym_360 k K, -1 ≤ P.aux_sym_61 ξ

variable {σ}

structure AuxNs5939 (x : σ.AuxInd2 → k) (ξ υ : K) : Prop extends σ.AuxStruct20 ξ υ (aux_sym_4716 x) (polyDef_198 x) where
  value : ∀ c s, σ.auxDef_284 ξ υ (aux_sym_4716 x) (polyDef_198 x) s =
    σ.polyDef_134 ξ υ (aux_sym_4716 x) (polyDef_198 x) c (σ.wt s) (aux_sym_1845 x c s)

end AuxNs38

variable [IsAlgClosed k] [aux_sym_6047 k K]

structure AuxNs4401.AuxNs4128 {σ : AuxNs38} (β : AuxNs4401 σ) (ξ : K) (h : σ.aux_sym_4509 → K) (π : k[X])
    (a : Fin β.r → k) : Prop where
  injective : Function.Injective a
  aux_sym_4098 : auxDef_12956 k (aeval ξ π)
  aux_sym_6812 : ∀ P : aux_sym_360 k K, P.1 ξ ≤ 1 → (∀ i, ¬P.1 (aeval ξ π - algebraMap k K (a i)) < 1) →
    auxDef_1521 k (aeval ξ π) P = 0
  aux_sym_9253 : ∀ (P : aux_sym_360 k K) (i : Fin β.r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
    ∃ e : Fin (σ.auxDef_1669 * β.d), P.aux_sym_61 (aeval ξ π - algebraMap k K (a i)) = e.val + 1 ∧
      auxDef_1521 k (aeval ξ π) P = e.val ∧ h β.eta ≠ 0 ∧ P.aux_sym_61 (h β.eta) + σ.wt β.eta * aux_sym_10661 k ξ P = 1 ∧
      AuxNs2323 ((σ.wt (β.top i e) : ℤ) • aux_sym_10661 k ξ) (h (β.top i e)) P ∧
      AuxNs2323 ((σ.wt (β.bot i e) : ℤ) • aux_sym_10661 k ξ) (h (β.bot i e)) P
  infinity : ∀ P : aux_sym_360 k K, ¬P.1 ξ ≤ 1 → P.aux_sym_61 ξ = -1 ∧ P.aux_sym_61 (aeval ξ π) = -β.d

end aux_sym_5167.aux_sym_3096
