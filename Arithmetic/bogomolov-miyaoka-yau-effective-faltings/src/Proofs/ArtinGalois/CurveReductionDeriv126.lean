module
public import Proofs.CoreArithmetic.CurveReductionWittSubspaceNs8

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def derivDef_126 (x y : K) (G : k[X][Y]) (n w : ℕ) (u : k[X][Y]) : K :=
  aevalAeval x y u / aevalAeval x y (derivative G) ^ (w * n)

namespace WittSubspaceNs8

variable (σ : WittSubspaceNs8) (ξ υ : K) (G : σ.Γ → k[X][Y]) (N : σ.CoreArithmeticStepNs2 → k[X][Y])

abbrev artinGaloisDef_1272 (w : ℕ) (u : k[X][Y]) : K := derivDef_126 ξ υ (G σ.polynomial_rings_eq_lem_6236) σ.coreArithmeticDef_362 w u

abbrev artinGaloisDef_68 (s : σ.CoreArithmeticStepNs2) : K := σ.artinGaloisDef_1272 ξ υ G (σ.wt s) (N s)

def artinGaloisDef_798 (c : σ.Γ) (j : Fin 3) : K := σ.artinGaloisDef_1272 ξ υ G 4 (N (σ.s c j))

abbrev artinGaloisDef_1550 (c : σ.Γ) : K := artinGaloisDef_278 (σ.artinGaloisDef_798 ξ υ G N c)

abbrev artinGaloisDef_428 (c : σ.Γ) : K := artinGaloisDef_1564 (σ.artinGaloisDef_798 ξ υ G N c)

def artinGaloisDef_1016 (c : σ.Γ) (w : ℕ) (u : k[X][Y]) : K :=
  derivDef_126 (σ.artinGaloisDef_1550 ξ υ G N c) (σ.artinGaloisDef_428 ξ υ G N c) (G c) σ.coreArithmeticDef_362 w u *
    matrixLinearDef_196 k ξ (σ.artinGaloisDef_1550 ξ υ G N c) ^ w

abbrev IsArtinGaloisEqPred104 (c : σ.Γ) (P : CoreArithmeticNs226 k K) : Prop := ArtinGaloisNs3078 (σ.artinGaloisDef_1550 ξ υ G N c) (σ.artinGaloisDef_428 ξ υ G N c) (G c) P

structure ArtinGaloisNs640 : Prop where
  monic : ∀ c, (G c).Monic
  natDegree_eq : ∀ c, (G c).natDegree = σ.coreArithmeticDef_362
  nat_deg_fld_2 : ∀ c, ArtinGaloisNs2758 σ.coreArithmeticDef_362 (G c)
  ne_zero : ∀ c, σ.artinGaloisDef_798 ξ υ G N c 0 ≠ 0
  CombinatoricsGraphNs350 : ∀ c, ArtinGaloisNs1122 (σ.artinGaloisDef_1550 ξ υ G N c) (σ.artinGaloisDef_428 ξ υ G N c) (G c)
  IsMvpolyPolyExistsPred114 : ∀ c, IsDerivCoeffExistsPred2 k (σ.artinGaloisDef_1550 ξ υ G N c)
  prop_fld_1428 : σ.artinGaloisDef_1550 ξ υ G N σ.polynomial_rings_eq_lem_6236 = ξ
  prop_fld_1776 : σ.artinGaloisDef_428 ξ υ G N σ.polynomial_rings_eq_lem_6236 = υ

variable [IsAlgClosed k] [CoreArithmeticNs2252 k K]

structure MatrixLinearNs52 : Prop where
  finrank_mem_lem_8 : genus k K = σ.g
  natDegree_eq : ∀ c, (G c).natDegree = σ.coreArithmeticDef_362
  artin_galois_eq_lem_7100 : ∀ c, ArtinGaloisNs2528 (((4 : ℕ) : ℤ) • submoduleSuppDef k ξ) (σ.artinGaloisDef_798 ξ υ G N c) (G c)
  prop_fld_1428 : σ.artinGaloisDef_1550 ξ υ G N σ.polynomial_rings_eq_lem_6236 = ξ
  prop_fld_1776 : σ.artinGaloisDef_428 ξ υ G N σ.polynomial_rings_eq_lem_6236 = υ
  mem : ∀ s, σ.artinGaloisDef_68 ξ υ G N s ∈ submoduleDef_316 k ξ (σ.wt s)
  cover : ∀ P, σ.IsArtinGaloisEqPred104 ξ υ G N (σ.base 0) P ∨ σ.IsArtinGaloisEqPred104 ξ υ G N (σ.base 1) P
  discr_log_prime_le_lem : ∀ P : CoreArithmeticNs226 k K, -1 ≤ P.nat_deg_exists_lem ξ

variable {σ}

structure MatrixLinearNs2520 (x : σ.AbsVariant6 → k) (ξ υ : K) : Prop extends σ.MatrixLinearNs52 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) where
  value : ∀ c s, σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) s =
    σ.artinGaloisDef_1016 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c (σ.wt s) (coreArithmeticDef_472 x c s)

end WittSubspaceNs8

variable [IsAlgClosed k] [CoreArithmeticNs2252 k K]

structure CoreArithmeticNs2576.ArtinGaloisNs1884 {σ : WittSubspaceNs8} (β : CoreArithmeticNs2576 σ) (ξ : K) (h : σ.CoreArithmeticStepNs2 → K) (π : k[X])
    (a : Fin β.r → k) : Prop where
  injective : Function.Injective a
  IsMvpolyPolyExistsPred114 : IsDerivCoeffExistsPred2 k (aeval ξ π)
  discr_log_prime_le_lem : ∀ P : CoreArithmeticNs226 k K, P.1 ξ ≤ 1 → (∀ i, ¬P.1 (aeval ξ π - algebraMap k K (a i)) < 1) →
    artinGaloisDef_216 k (aeval ξ π) P = 0
  IsAbsExistsPred328 : ∀ (P : CoreArithmeticNs226 k K) (i : Fin β.r), P.1 (aeval ξ π - algebraMap k K (a i)) < 1 →
    ∃ e : Fin (σ.coreArithmeticDef_362 * β.d), P.nat_deg_exists_lem (aeval ξ π - algebraMap k K (a i)) = e.val + 1 ∧
      artinGaloisDef_216 k (aeval ξ π) P = e.val ∧ h β.eta ≠ 0 ∧ P.nat_deg_exists_lem (h β.eta) + σ.wt β.eta * submoduleSuppDef k ξ P = 1 ∧
      ArtinGaloisNs998 ((σ.wt (β.top i e) : ℤ) • submoduleSuppDef k ξ) (h (β.top i e)) P ∧
      ArtinGaloisNs998 ((σ.wt (β.bot i e) : ℤ) • submoduleSuppDef k ξ) (h (β.bot i e)) P
  infinity : ∀ P : CoreArithmeticNs226 k K, ¬P.1 ξ ≤ 1 → P.nat_deg_exists_lem ξ = -1 ∧ P.nat_deg_exists_lem (aeval ξ π) = -β.d

end Arithmetic2.CurveReduction
