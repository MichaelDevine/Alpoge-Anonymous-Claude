module
public import Proofs.ArtinGalois.CurveReductionPolyAbsMem

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K] {σ : WittSubspaceNs8} {ξ υ : K}
  {x : σ.AbsVariant6 → k}

namespace WittSubspaceNs8
omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_zero_lem_222 (P : CoreArithmeticNs226 k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (P.2.2 a ha).le

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_le_lem_3484 (P : CoreArithmeticNs226 k K) {μ : ℤᵐ⁰} (d : ℕ) (q : k[X][Y]) {w u v : K}
    (hw : P.1 w ≤ μ) (hu : P.1 u ≤ μ) (core_arithmetic_eq_lem_15176 : P.1 v ≤ μ) : P.1 (coeffNatDegSumDef_20 d q w u v) ≤ μ ^ d := by
  unfold coeffNatDegSumDef_20
  refine Valuation.map_sum_le _ fun j hj => Valuation.map_sum_le _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  calc _ ≤ 1 * μ ^ i * μ ^ j * μ ^ (d - i - j) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (artin_galois_eq_zero_lem_222 P _) (pow_le_pow_left' hu i))
          (pow_le_pow_left' core_arithmetic_eq_lem_15176 j)) (pow_le_pow_left' hw _)
    _ = μ ^ d := by rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega

private theorem artin_galois_eq_lem_7530 {a b A B : ℤᵐ⁰} (ha : a ≤ A) (hb : b ≤ B) (hA : A ≠ 0) (h : A * B ≤ a * b) :
    b = B := by
  by_contra coeff_ne_zero_of_val_lem
  have hlt : A * b < A * B := (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hA)).2 (lt_of_le_of_ne hb coeff_ne_zero_of_val_lem)
  exact (h.trans (mul_le_mul' ha le_rfl)).not_gt hlt

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem Core.schemes_curves_eq_lem_2768 (h : Core x) (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)) (b : Fin 2)
    (j : Fin 3) :
    σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b) j ^ (4 * σ.coreArithmeticDef_362 + 1) =
      ∑ b', coeffNatDegSumDef_20 (3 * σ.coreArithmeticDef_362 + 1) (coreArithmeticDef_1020 x b j b')
          (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b') 0)
          (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b') 1)
          (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b') 2) *
        (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b') 0 *
          coeffNatDegSumDef_20 (σ.coreArithmeticDef_362 - 1) (derivative (mvpolyPolyDef_636 x (σ.base b')))
            (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b') 0)
            (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b') 1)
            (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b') 2)) := by
  have hn : 1 ≤ σ.coreArithmeticDef_362 := by have := σ.two_le; unfold coreArithmeticDef_362; omega
  have hb := hc.deriv_ne_zero_lem_48
  have key := (hb.1.artin_galois_iff_lem_128 hb.2.1 σ.coreArithmeticDef_362 (4 * (4 * σ.coreArithmeticDef_362 + 1)) _ _).2 (h.cover b j)
  have hF : ∀ c d q, derivDef_126 ξ υ (mvpolyPolyDef_636 x σ.polynomial_rings_eq_lem_6236) σ.coreArithmeticDef_362 (4 * d) (σ.coreArithmeticDef_1896 (coreArithmeticDef_2572 x) c d q) =
      coeffNatDegSumDef_20 d q (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 0)
        (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 1) (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 2) :=
    fun c d q => hc.artin_galois_eq_lem_10310 c d q
  rw [show 4 * (4 * σ.coreArithmeticDef_362 + 1) = (4 * σ.coreArithmeticDef_362 + 1) * 4 by ring, artin_galois_eq_lem_4288] at key
  refine key.trans ?_
  rw [show (4 * σ.coreArithmeticDef_362 + 1) * 4 = 4 * (3 * σ.coreArithmeticDef_362 + 1) + (4 + 4 * (σ.coreArithmeticDef_362 - 1)) by omega]
  rw [← Finset.sum_congr rfl fun b' _ => one_smul k (σ.coreArithmeticDef_1896 (coreArithmeticDef_2572 x) (σ.base b') (3 * σ.coreArithmeticDef_362 + 1)
    (coreArithmeticDef_1020 x b j b') * (coreArithmeticDef_2572 x (σ.s (σ.base b') 0) * σ.derivDef_90 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b'))),
    sum_mem_lem_470]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [one_smul, artin_galois_eq_lem_6374, artin_galois_eq_lem_6374, hF]
  exact congrArg _ (congrArg _ (hF _ _ _))

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem deriv_eq_lem_474 (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)) (c : σ.Γ) :
    σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 0 *
        coeffNatDegSumDef_20 (σ.coreArithmeticDef_362 - 1) (derivative (mvpolyPolyDef_636 x c))
          (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 0)
          (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 1)
          (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 2) =
      σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 0 ^ σ.coreArithmeticDef_362 *
        aevalAeval (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) (σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)
          (derivative (mvpolyPolyDef_636 x c)) := by
  have hn : 1 ≤ σ.coreArithmeticDef_362 := by have := σ.two_le; unfold coreArithmeticDef_362; omega
  have hp := hc.artin_galois_eq_lem_2582 c
  have hF := hc.artin_galois_eq_lem_10310 c (σ.coreArithmeticDef_362 - 1) (derivative (mvpolyPolyDef_636 x c))
  unfold derivNatDegDef at hp
  rw [hc.natDegree_eq] at hp
  rw [← hp, ← hF]
  simp only [artinGaloisDef_1272]
  rw [show 4 * σ.coreArithmeticDef_362 = 4 + 4 * (σ.coreArithmeticDef_362 - 1) by omega, artin_galois_eq_lem_6374]
  rfl

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem Core.artin_galois_prop_lem_1284 (h : Core x) (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)) (P : CoreArithmeticNs226 k K) :
    σ.IsArtinGaloisEqPred104 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base 0) P ∨
      σ.IsArtinGaloisEqPred104 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base 1) P := by
  classical
  have hn : 1 ≤ σ.coreArithmeticDef_362 := by have := σ.two_le; unfold coreArithmeticDef_362; omega
  let S : Fin 2 → Fin 3 → K := fun b j => σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b) j
  obtain ⟨⟨b, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 3))
    (fun p => P.1 (S p.1 p.2)) Finset.univ_nonempty
  have hle : ∀ b' j', P.1 (S b' j') ≤ P.1 (S b j) := fun b' j' => hmax ⟨b', j'⟩ (Finset.mem_univ _)
  have hμ : P.1 (S b j) ≠ 0 := by
    intro h0
    have h_step_hyp_49946 := le_antisymm ((hle 0 0).trans h0.le) zero_le
    exact hc.ne_zero _ ((Valuation.zero_iff _).1 h_step_hyp_49946)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m, P.1 (S b j) ^ m ≠ 0 := fun m => pow_ne_zero _ hμ
  have coreArithmeticDef_2274 := h.schemes_curves_eq_lem_2768 hc b j
  have hex : ∃ b', P.1 (S b j) ^ (4 * σ.coreArithmeticDef_362 + 1) ≤
      P.1 (coeffNatDegSumDef_20 (3 * σ.coreArithmeticDef_362 + 1) (coreArithmeticDef_1020 x b j b') (S b' 0) (S b' 1) (S b' 2) *
        (S b' 0 * coeffNatDegSumDef_20 (σ.coreArithmeticDef_362 - 1) (derivative (mvpolyPolyDef_636 x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2))) := by
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_exists, not_le] at coeff_ne_zero_of_val_lem
    have hlt := Valuation.map_sum_lt (P.1) (s := Finset.univ) (deriv_coeff_nat_deg_le_lem_6 _) fun b' _ => coeff_ne_zero_of_val_lem b'
    rw [← coreArithmeticDef_2274, map_pow] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b', hb'⟩ := hex
  have hH := artin_galois_le_lem_3484 P (3 * σ.coreArithmeticDef_362 + 1) (coreArithmeticDef_1020 x b j b') (hle b' 0) (hle b' 1) (hle b' 2)
  have hQ := artin_galois_le_lem_3484 P (σ.coreArithmeticDef_362 - 1) (derivative (mvpolyPolyDef_636 x (σ.base b'))) (hle b' 0) (hle b' 1)
    (hle b' 2)
  rw [map_mul, map_mul] at hb'
  rw [show P.1 (S b j) ^ (4 * σ.coreArithmeticDef_362 + 1) =
      P.1 (S b j) ^ (3 * σ.coreArithmeticDef_362 + 1) * (P.1 (S b j) * P.1 (S b j) ^ (σ.coreArithmeticDef_362 - 1)) by
    rw [← pow_succ', ← pow_add]; congr 1; omega] at hb'
  have h1 := artin_galois_eq_lem_7530 hH (mul_le_mul' (hle b' 0) hQ) (deriv_coeff_nat_deg_le_lem_6 _) hb'
  have h2 : P.1 (S b' 0) = P.1 (S b j) := by
    refine artin_galois_eq_lem_7530 hQ (hle b' 0) (deriv_coeff_nat_deg_le_lem_6 _) ?_
    rw [mul_comm _ (P.1 (S b' 0)), h1, mul_comm]
  have h3 : P.1 (coeffNatDegSumDef_20 (σ.coreArithmeticDef_362 - 1) (derivative (mvpolyPolyDef_636 x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2)) =
      P.1 (S b j) ^ (σ.coreArithmeticDef_362 - 1) := by
    refine artin_galois_eq_lem_7530 (hle b' 0) hQ hμ ?_
    rw [h1]
  have hS0 : S b' 0 ≠ 0 := fun h0 => hμ (by rw [← h2, h0, map_zero])
  have mvpoly_poly_log_height_exists_lem_14 := deriv_eq_lem_474 hc (σ.base b')
  have hsplit : ∀ z : K, z ^ σ.coreArithmeticDef_362 = z * z ^ (σ.coreArithmeticDef_362 - 1) := fun z => by
    rw [← pow_succ']; congr 1; omega
  rw [hsplit, mul_assoc] at mvpoly_poly_log_height_exists_lem_14
  have h_exp_hyp_148 := mul_left_cancel₀ hS0 mvpoly_poly_log_height_exists_lem_14
  have h_step_hyp_58940 : σ.IsArtinGaloisEqPred104 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.base b') P := by
    refine ⟨?_, ?_⟩
    · change P.1 (S b' 1 / S b' 0) ≤ 1
      rw [map_div₀, h2]
      exact (div_le_one₀ (zero_lt_iff.2 hμ)).2 (hle b' 1)
    · have core_arithmetic_eq_lem_15176 := congrArg P.1 h_exp_hyp_148
      rw [h3, map_mul, map_pow, h2] at core_arithmetic_eq_lem_15176
      exact (mul_eq_left₀ (deriv_coeff_nat_deg_le_lem_6 _)).1 core_arithmetic_eq_lem_15176.symm
  fin_cases b'
  · exact Or.inl h_step_hyp_58940
  · exact Or.inr h_step_hyp_58940

theorem Core.artin_galois_eq_lem_6860 (h : Core x) (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)) (c : σ.Γ)
    (s : σ.CoreArithmeticStepNs2) : σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) s =
      σ.artinGaloisDef_1016 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c (σ.wt s) (coreArithmeticDef_472 x c s) :=
  (hc.artin_galois_iff_lem_452 c _ (polynomial_rings_prop_lem_674 x c s)).1 (h.transition c s)

theorem Core.artin_galois_mem_lem_1086 (h : Core x) (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)) (s : σ.CoreArithmeticStepNs2) :
    σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) s ∈ submoduleDef_316 k ξ (σ.wt s) :=
  hc.artin_galois_mem_lem_1286 (h.artin_galois_prop_lem_1284 hc) (h.artin_galois_eq_lem_6860 hc _ s)

theorem Core.artin_galois_prop_lem_2344 (h : Core x) (hc : σ.ArtinGaloisNs640 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x)) {c : σ.Γ}
    {P : CoreArithmeticNs226 k K} (hP : σ.IsArtinGaloisEqPred104 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c P) :
    ArtinGaloisNs998 (((4 : ℕ) : ℤ) • submoduleSuppDef k ξ) (σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 0) P := by
  have zmodDef_48 := hc.artin_galois_eq_lem_6346 hP (σ.wt (σ.s c 0)) (coreArithmeticDef_472 x c (σ.s c 0))
  rw [← h.artin_galois_eq_lem_6860 hc c (σ.s c 0)] at zmodDef_48
  have h_step_hyp_7254 : σ.artinGaloisDef_68 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) (σ.s c 0) =
      σ.artinGaloisDef_798 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c 0 := by
    change σ.artinGaloisDef_1272 ξ υ (mvpolyPolyDef_636 x) (σ.wt (σ.s c 0)) _ = σ.artinGaloisDef_1272 ξ υ (mvpolyPolyDef_636 x) 4 _
    rw [σ.prop_fld_1860]
  rw [h_step_hyp_7254, σ.prop_fld_1860] at zmodDef_48
  unfold ArtinGaloisNs998
  rw [zmodDef_48]
  have matrix_linear_eq_lem_8968 := hc.CombinatoricsGraphNs350 c
  have hx := hP.1
  have hy := artin_galois_le_lem_34 P matrix_linear_eq_lem_8968.monic matrix_linear_eq_lem_8968.aeval_eq_zero hx
  obtain ⟨q, hq⟩ := h.unit c
  have he := congrArg (aevalAeval (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)
    (σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)) hq
  rw [map_sub, map_mul, map_mul, matrix_linear_eq_lem_8968.aeval_eq_zero, zero_mul, sub_eq_zero, map_pow] at he
  have h1 : P.1 (aevalAeval (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) (σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)
      (coreArithmeticDef_472 x c (σ.s c 0))) * P.1 (aevalAeval (σ.artinGaloisDef_1550 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)
      (σ.artinGaloisDef_428 ξ υ (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c) (coreArithmeticDef_290 x c)) = 1 := by
    rw [← map_mul, he, map_pow, hP.2, one_pow]
  have hN := le_antisymm (artin_galois_le_lem_358 P hx hy _)
    (h1.symm.le.trans (mul_le_of_le_one_right' (artin_galois_le_lem_358 P hx hy _)))
  rw [hN, one_mul]

end WittSubspaceNs8

end Arithmetic2.CurveReduction
