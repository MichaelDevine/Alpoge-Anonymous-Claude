module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart6
public import Proofs.ArtinGalois.CurveReductionDeriv126
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNe
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart6

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K] {σ : WittSubspaceNs8} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.CoreArithmeticStepNs2 → k[X][Y]}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_lem_8296 (d : ℕ) (q : k[X][Y]) (a b c t : K) (ht : t ≠ 0) :
    coeffNatDegSumDef_20 d q (a / t) (b / t) (c / t) = coeffNatDegSumDef_20 d q a b c / t ^ d := by
  simp only [coeffNatDegSumDef_20, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have e : t ^ d = t ^ i * t ^ j * t ^ (d - i - j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hi
    omega
  rw [e, div_pow, div_pow, div_pow]
  field_simp

namespace WittSubspaceNs8

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem MatrixLinearNs52.nat_deg_eq_lem_198 (h : σ.MatrixLinearNs52 ξ υ G N) : σ.ArtinGaloisNs640 ξ υ G N := by
  refine ⟨fun c => (h.artin_galois_eq_lem_7100 c).CombinatoricsGraphNs350.monic, h.natDegree_eq, fun c => ?_, fun c => (h.artin_galois_eq_lem_7100 c).matrix_linear_ne_zero_lem_18.1,
    fun c => (h.artin_galois_eq_lem_7100 c).CombinatoricsGraphNs350, fun c => (h.artin_galois_eq_lem_7100 c).IsMvpolyPolyExistsPred114, h.prop_fld_1428, h.prop_fld_1776⟩
  have := (h.artin_galois_eq_lem_7100 c).nat_deg_fld_2
  rwa [h.natDegree_eq c] at this

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem ArtinGaloisNs640.deriv_ne_zero_lem_48 (h : σ.ArtinGaloisNs640 ξ υ G N) :
    ArtinGaloisNs1122 ξ υ (G σ.polynomial_rings_eq_lem_6236) ∧ IsDerivCoeffExistsPred2 k ξ ∧ aevalAeval ξ υ (derivative (G σ.polynomial_rings_eq_lem_6236)) ≠ 0 := by
  have hp := h.CombinatoricsGraphNs350 σ.polynomial_rings_eq_lem_6236
  have hs := h.IsMvpolyPolyExistsPred114 σ.polynomial_rings_eq_lem_6236
  rw [h.prop_fld_1428, h.prop_fld_1776] at hp
  rw [h.prop_fld_1428] at hs
  exact ⟨hp, hs, hp.deriv_iff_lem_8.2 hs⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem ArtinGaloisNs640.artin_galois_ne_zero_lem_54 (h : σ.ArtinGaloisNs640 ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (N (σ.s c 0)) ≠ 0 := by
  intro e
  apply h.ne_zero c
  simp only [artinGaloisDef_798, artinGaloisDef_1272, derivDef_126, e, zero_div]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem ArtinGaloisNs640.core_arithmetic_ne_zero_lem_6 (h : σ.ArtinGaloisNs640 ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    σ.artinGaloisDef_798 ξ υ G N c j / σ.artinGaloisDef_798 ξ υ G N c 0 * aevalAeval ξ υ (N (σ.s c 0)) =
      aevalAeval ξ υ (N (σ.s c j)) := by
  have h1 := h.deriv_ne_zero_lem_48.2.2
  have h2 := h.artin_galois_ne_zero_lem_54 c
  simp only [artinGaloisDef_798, artinGaloisDef_1272, derivDef_126]
  field_simp

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem ArtinGaloisNs640.artin_galois_eq_lem_9490 (h : σ.ArtinGaloisNs640 ξ υ G N) (c : σ.Γ) :
    σ.artinGaloisDef_1550 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 1)) :=
  h.core_arithmetic_ne_zero_lem_6 c 1

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem ArtinGaloisNs640.artin_galois_eq_lem_7344 (h : σ.ArtinGaloisNs640 ξ υ G N) (c : σ.Γ) :
    σ.artinGaloisDef_428 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 2)) :=
  h.core_arithmetic_ne_zero_lem_6 c 2

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem ArtinGaloisNs640.deriv_eq_lem_340 (h : σ.ArtinGaloisNs640 ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.derivDef_90 G N c) = aevalAeval ξ υ (N (σ.s c 0)) ^ (σ.coreArithmeticDef_362 - 1) *
      aevalAeval (σ.artinGaloisDef_1550 ξ υ G N c) (σ.artinGaloisDef_428 ξ υ G N c) (derivative (G c)) :=
  core_arithmetic_eq_lem_14840 (h.artin_galois_eq_lem_9490 c) (h.artin_galois_eq_lem_7344 c) (h.nat_deg_fld_2 c).mvpoly_poly_deriv_mem_lem

private theorem ArtinGaloisNs640.deriv_eq_lem_770 (h : σ.ArtinGaloisNs640 ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.coreArithmeticDef_2314 G N c) = aevalAeval ξ υ (derivative (G σ.polynomial_rings_eq_lem_6236)) *
      aevalAeval ξ υ (N (σ.s c 0)) ^ 2 * matrixLinearDef_196 k ξ (σ.artinGaloisDef_1550 ξ υ G N c) := by
  obtain ⟨hp, hξ, -⟩ := h.deriv_ne_zero_lem_48
  have hD : ∀ u, aevalAeval ξ υ (polynomial_rings_eq_lem_660 (G σ.polynomial_rings_eq_lem_6236) u) =
      aevalAeval ξ υ (derivative (G σ.polynomial_rings_eq_lem_6236)) * matrixLinearDef_196 k ξ (aevalAeval ξ υ u) := fun u => by
    have := deriv_eq_lem_636 (matrixLinearDef_196 k ξ) hp.aeval_eq_zero u
    rwa [artin_galois_eq_lem_9070 hξ, mul_one] at this
  have ha := h.artin_galois_eq_lem_9490 c
  have hx := congrArg (matrixLinearDef_196 k ξ) ha
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hx
  simp only [coreArithmeticDef_2314, polynomial_rings_eq_lem_1032, map_sub, map_mul, hD]
  linear_combination (-(aevalAeval ξ υ (derivative (G σ.polynomial_rings_eq_lem_6236)) * aevalAeval ξ υ (N (σ.s c 0)))) * hx +
    (aevalAeval ξ υ (derivative (G σ.polynomial_rings_eq_lem_6236)) * matrixLinearDef_196 k ξ (aevalAeval ξ υ (N (σ.s c 0)))) * ha

private theorem artin_galois_eq_lem_9822 (σ : WittSubspaceNs8) : σ.coreArithmeticDef_362 = (σ.coreArithmeticDef_362 - 1) + 1 := by
  have := σ.two_le
  unfold coreArithmeticDef_362
  omega

theorem ArtinGaloisNs640.artin_galois_iff_lem_452 (h : σ.ArtinGaloisNs640 ξ υ G N) (c : σ.Γ) {w : ℕ} (u : k[X][Y]) {u' : k[X][Y]}
    (hu' : ArtinGaloisNs2758 (w * σ.coreArithmeticDef_362 ^ 2) u') :
    σ.PolynomialRingsNs66 G N c w u u' ↔ σ.artinGaloisDef_1272 ξ υ G w u = σ.artinGaloisDef_1016 ξ υ G N c w u' := by
  obtain ⟨hp, -, hy0⟩ := h.deriv_ne_zero_lem_48
  have hd := h.artin_galois_ne_zero_lem_54 c
  have hgy : aevalAeval (σ.artinGaloisDef_1550 ξ υ G N c) (σ.artinGaloisDef_428 ξ υ G N c) (derivative (G c)) ≠ 0 :=
    (h.CombinatoricsGraphNs350 c).deriv_iff_lem_8.2 (h.IsMvpolyPolyExistsPred114 c)
  rw [PolynomialRingsNs66, ← hp.polynomial_rings_iff_lem_186, map_sub, sub_eq_zero]
  simp only [map_mul, map_pow, h.deriv_eq_lem_340 c, h.deriv_eq_lem_770 c,
    core_arithmetic_eq_lem_14840 (h.artin_galois_eq_lem_9490 c) (h.artin_galois_eq_lem_7344 c) hu', artinGaloisDef_1272, artinGaloisDef_1016, derivDef_126]
  obtain ⟨m, hm⟩ : ∃ m, σ.coreArithmeticDef_362 = m + 1 := ⟨_, σ.artin_galois_eq_lem_9822⟩
  rw [hm, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hy0) (pow_ne_zero _ hgy)]
  refine Iff.trans ?_ (mul_right_inj' (pow_ne_zero (w * ((m + 1) ^ 2 + 2)) hd))
  constructor <;> intro H <;> linear_combination H

theorem ArtinGaloisNs640.artin_galois_eq_lem_10304 (h : σ.ArtinGaloisNs640 ξ υ G N) (w : ℕ) (u : k[X][Y]) :
    σ.artinGaloisDef_1016 ξ υ G N σ.polynomial_rings_eq_lem_6236 w u = σ.artinGaloisDef_1272 ξ υ G w u := by
  rw [artinGaloisDef_1016, h.prop_fld_1428, h.prop_fld_1776, artin_galois_eq_lem_9070 h.deriv_ne_zero_lem_48.2.1, one_pow, mul_one]

theorem ArtinGaloisNs640.artin_galois_eq_lem_6346 (h : σ.ArtinGaloisNs640 ξ υ G N) {c : σ.Γ} {P : CoreArithmeticNs226 k K}
    (hP : σ.IsArtinGaloisEqPred104 ξ υ G N c P) (w : ℕ) (u : k[X][Y]) :
    P.1 (σ.artinGaloisDef_1016 ξ υ G N c w u) =
      P.1 (aevalAeval (σ.artinGaloisDef_1550 ξ υ G N c) (σ.artinGaloisDef_428 ξ υ G N c) u) * WithZero.exp (((w : ℤ) • submoduleSuppDef k ξ) P) := by
  obtain ⟨-, hξ, -⟩ := h.deriv_ne_zero_lem_48
  have hxc := h.IsMvpolyPolyExistsPred114 c
  have hD : matrixLinearDef_196 k ξ (σ.artinGaloisDef_1550 ξ υ G N c) ≠ 0 := (artin_galois_iff_lem_552 hξ).1 hxc
  have h0 : artinGaloisDef_216 k (σ.artinGaloisDef_1550 ξ υ G N c) P = 0 :=
    ArtinGaloisNs3078.artin_galois_eq_zero_lem_84 hP (h.monic c) (h.CombinatoricsGraphNs350 c).aeval_eq_zero (h.CombinatoricsGraphNs350 c).artin_galois_eq_lem_5068
  have log_height_le_lem_26 := congrArg (fun D : CoreArithmeticNs1746 k K => D P) (artin_galois_eq_lem_1198 hξ hxc)
  simp only [Finsupp.add_apply, supp_eq_lem_4, artin_galois_ne_zero_lem_34 hxc, h0] at log_height_le_lem_26
  have core_arithmetic_eq_lem_15176 : P.1 (matrixLinearDef_196 k ξ (σ.artinGaloisDef_1550 ξ υ G N c)) = WithZero.exp (submoduleSuppDef k ξ P) := by
    rw [CoreArithmeticNs226.sum_eq_zero_lem_206 P hD]
    congr 1
    omega
  obtain ⟨-, hP2⟩ := id hP
  rw [artinGaloisDef_1016, derivDef_126, map_mul, map_div₀, map_pow, map_pow, hP2, one_pow, div_one, core_arithmetic_eq_lem_15176,
    Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem ArtinGaloisNs640.artin_galois_mem_lem_1286 (h : σ.ArtinGaloisNs640 ξ υ G N)
    (hcov : ∀ P : CoreArithmeticNs226 k K, σ.IsArtinGaloisEqPred104 ξ υ G N (σ.base 0) P ∨ σ.IsArtinGaloisEqPred104 ξ υ G N (σ.base 1) P) {w : ℕ}
    {u u' : k[X][Y]} (hu : σ.artinGaloisDef_1272 ξ υ G w u = σ.artinGaloisDef_1016 ξ υ G N (σ.base 1) w u') :
    σ.artinGaloisDef_1272 ξ υ G w u ∈ submoduleDef_316 k ξ w := by
  rw [submoduleDef_316, artin_galois_iff_lem_392]
  intro P
  have key : ∀ c, σ.IsArtinGaloisEqPred104 ξ υ G N c P → ∀ v,
      P.1 (σ.artinGaloisDef_1016 ξ υ G N c w v) ≤ WithZero.exp (((w : ℤ) • submoduleSuppDef k ξ) P) := by
    intro c hc v
    rw [h.artin_galois_eq_lem_6346 hc]
    obtain ⟨hx1, -⟩ := id hc
    have hy1 := artin_galois_le_lem_34 P (h.monic c) (h.CombinatoricsGraphNs350 c).aeval_eq_zero hx1
    exact mul_le_of_le_one_left' (artin_galois_le_lem_358 P hx1 hy1 v)
  rcases hcov P with hc | hc
  · rw [← h.artin_galois_eq_lem_10304]
    exact key _ hc u
  · rw [hu]
    exact key _ hc u'

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem ArtinGaloisNs640.artin_galois_eq_lem_2582 (h : σ.ArtinGaloisNs640 ξ υ G N) (c : σ.Γ) :
    σ.artinGaloisDef_1272 ξ υ G (4 * σ.coreArithmeticDef_362) (N (σ.s c 0) * σ.derivDef_90 G N c) =
      derivNatDegDef (σ.artinGaloisDef_798 ξ υ G N c) (G c) := by
  have hy0 := h.deriv_ne_zero_lem_48.2.2
  rw [derivNatDegDef, h.natDegree_eq c, artinGaloisDef_1272, derivDef_126, map_mul, h.deriv_eq_lem_340 c]
  simp only [artinGaloisDef_798, artinGaloisDef_1272, derivDef_126]
  obtain ⟨m, hm⟩ : ∃ m, σ.coreArithmeticDef_362 = m + 1 := ⟨_, σ.artin_galois_eq_lem_9822⟩
  rw [hm, Nat.add_sub_cancel, div_pow, ← pow_mul]
  ring

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem ArtinGaloisNs640.artin_galois_eq_lem_10310 (h : σ.ArtinGaloisNs640 ξ υ G N) (c : σ.Γ) (d : ℕ) (q : k[X][Y]) :
    σ.artinGaloisDef_1272 ξ υ G (4 * d) (σ.coreArithmeticDef_1896 N c d q) =
      coeffNatDegSumDef_20 d q (σ.artinGaloisDef_798 ξ υ G N c 0) (σ.artinGaloisDef_798 ξ υ G N c 1) (σ.artinGaloisDef_798 ξ υ G N c 2) := by
  have hy0 := h.deriv_ne_zero_lem_48.2.2
  simp only [artinGaloisDef_798, artinGaloisDef_1272, derivDef_126, coreArithmeticDef_1896, core_arithmetic_eq_lem_7376]
  rw [artin_galois_eq_lem_8296 _ _ _ _ _ _ (pow_ne_zero _ hy0), ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem artin_galois_eq_lem_8614 {N' : σ.CoreArithmeticStepNs2 → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j)) :
    σ.artinGaloisDef_798 ξ υ G N' = σ.artinGaloisDef_798 ξ υ G N := by
  funext c j
  simp only [artinGaloisDef_798, hN]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem MatrixLinearNs52.congr (h : σ.MatrixLinearNs52 ξ υ G N) {N' : σ.CoreArithmeticStepNs2 → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j))
    (hmem : ∀ s, σ.artinGaloisDef_68 ξ υ G N' s ∈ submoduleDef_316 k ξ (σ.wt s)) : σ.MatrixLinearNs52 ξ υ G N' := by
  have e : σ.artinGaloisDef_798 ξ υ G N' = σ.artinGaloisDef_798 ξ υ G N := artin_galois_eq_lem_8614 hN
  refine ⟨h.finrank_mem_lem_8, h.natDegree_eq, fun c => ?_, ?_, ?_, hmem, fun P => ?_, h.discr_log_prime_le_lem⟩
  · rw [e]
    exact h.artin_galois_eq_lem_7100 c
  · simp only [artinGaloisDef_1550, e]
    exact h.prop_fld_1428
  · simp only [artinGaloisDef_428, e]
    exact h.prop_fld_1776
  · simp only [IsArtinGaloisEqPred104, artinGaloisDef_1550, artinGaloisDef_428, e]
    exact h.cover P

end WittSubspaceNs8

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem artin_galois_eq_lem_6374 (x y : K) (G : k[X][Y]) (n w w' : ℕ) (u u' : k[X][Y]) :
    derivDef_126 x y G n (w + w') (u * u') = derivDef_126 x y G n w u * derivDef_126 x y G n w' u' := by
  rw [derivDef_126, derivDef_126, derivDef_126, map_mul, add_mul, pow_add, mul_div_mul_comm]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem artin_galois_eq_lem_4288 (x y : K) (G : k[X][Y]) (n w m : ℕ) (u : k[X][Y]) :
    derivDef_126 x y G n (m * w) (u ^ m) = derivDef_126 x y G n w u ^ m := by
  rw [derivDef_126, derivDef_126, map_pow, div_pow, ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem sum_mem_lem_470 {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (t : α → k)
    (u : α → k[X][Y]) : derivDef_126 x y G n w (∑ a ∈ s, t a • u a) = ∑ a ∈ s, t a • derivDef_126 x y G n w (u a) := by
  simp only [derivDef_126, map_sum, map_smul, Finset.sum_div, smul_div_assoc]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem ArtinGaloisNs1122.artin_galois_iff_lem_128 {x y : K} {G : k[X][Y]} (h : ArtinGaloisNs1122 x y G) (hx : IsDerivCoeffExistsPred2 k x)
    (n w : ℕ) (u u' : k[X][Y]) : derivDef_126 x y G n w u = derivDef_126 x y G n w u' ↔ G ∣ u - u' := by
  have hy := h.deriv_iff_lem_8.2 hx
  rw [derivDef_126, derivDef_126, div_left_inj' (pow_ne_zero _ hy), ← sub_eq_zero, ← map_sub, h.polynomial_rings_iff_lem_186]

end Arithmetic2.CurveReduction
