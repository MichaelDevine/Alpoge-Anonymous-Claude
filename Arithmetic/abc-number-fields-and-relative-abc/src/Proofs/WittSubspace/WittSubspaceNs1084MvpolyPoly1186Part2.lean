import Proofs.WittSubspace.VAbelianHeights608Part2

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084
open AbcStatement NumberField Height Real Module MvPolynomial

def mvpolyPolyDef_1186 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure CombinatoricsGraphNs30 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  convexMeasureDef_460 : ℕ
  sum_eq_lem_2612 : ℕ
  artin_galois_eq_lem_7100 : Fin convexMeasureDef_460 → Fin (P.M + 1)
  s : Fin convexMeasureDef_460 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin convexMeasureDef_460 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with artin_galois_eq_lem_7100 t = b, mvpolyPolyDef_1186 P b (r t * s t) = den
  c : Fin convexMeasureDef_460 → Fin N → Fin sum_eq_lem_2612 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin convexMeasureDef_460 → Fin sum_eq_lem_2612 → Fin m → Fin P.n → P.K
  expand : ∀ t i, mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (s t) * (f i / P.x (artin_galois_eq_lem_7100 t) ^ k) =
    ∑ a, mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (c t i a) * ∏ l, P.matrixDetDef_90 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (s t * P.g j ^ n) * u t a l i = mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) p ∧
    mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) p'

def logNorm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

structure ArtinGaloisNs80 {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  supp_coeff_eq_zero_of_mvpoly_poly_lem : e 0 = 0
  polynomial_rings_eq_lem_5546 : ∀ b, P.x b = ι (γ b) * z (e b)
  combinatorics_graph_eq_lem_462 : ∀ i, ∃ b, e b = i
  artin_galois_mem_lem_718 : ∀ b c, ι c ∈ P.artin_galois_eq_lem_7100 b
  empty : ∀ j, P.g j = 1
  generic : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d →
      (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.deriv_sum_eq_of_coeff_lem j (z i.succ.castSucc) = if i = j then 1 else 0

end Arithmetic2.V.WittSubspaceNs1084
