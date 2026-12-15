import Proofs.CombinatoricsGraph.TNormLe1096
import Proofs.PolynomialRings.CoreArithmeticNs4000PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.T.K
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.CoreArithmeticNs4000 hiding polynomial_rings_eq_of_matrix_lem_166 artin_galois_iff_lem_86 submoduleDef_248
class MvpolyPolyStruct378 where
  K : IntermediateField ℚ ℂ
  Q : ℕ
  un : ∀ z : ℂ, z ^ (2 * Q ^ 2) = 1 → z ∈ K
variable [κ : MvpolyPolyStruct378] {g : ℕ} {τ : ArtinGaloisNs1088 g} {s x y : ℂ} {B B' : ℝ}
def CombinatoricsGraphNs186 (B : ℝ) (x : ℂ) : Prop := W.CombinatoricsGraphNs186 B x ∧ x ∈ κ.K
theorem mono (h : CombinatoricsGraphNs186 B x) (l : B ≤ B') : CombinatoricsGraphNs186 B' x := ⟨W.MatrixLinearNs852.mono h.1 l, h.2⟩
theorem mvpoly_poly_eq_lem_20 : CombinatoricsGraphNs186 B 0 := ⟨W.MatrixLinearNs852.mvpoly_poly_eq_lem_20, zero_mem _⟩
theorem mul (h : CombinatoricsGraphNs186 B x) (h' : CombinatoricsGraphNs186 B' y) : CombinatoricsGraphNs186 (B + B') (x * y) := ⟨W.MatrixLinearNs852.mul h.1 h'.1, mul_mem h.2 h'.2⟩
theorem pow (h : CombinatoricsGraphNs186 B x) (n : ℕ) : CombinatoricsGraphNs186 (n * B) (x ^ n) := ⟨W.MatrixLinearNs852.pow h.1 n, pow_mem h.2 n⟩
theorem sum_prop_of_exp_card_lem {ι : Type} [Fintype ι] (f : ι → ℂ) (h : ∀ i, CombinatoricsGraphNs186 B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    CombinatoricsGraphNs186 (B' + B) (∑ i, f i) := ⟨T.sum_prop_of_exp_card_lem f (fun i => (h i).1) hc, sum_mem fun i _ => (h i).2⟩
theorem combinatorics_graph_eq_of_exp_abs_lem (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : CombinatoricsGraphNs186 B n := ⟨T.combinatorics_graph_eq_of_exp_abs_lem n h, intCast_mem _ n⟩
theorem polynomial_rings_eq_lem_2418 (R k : ℕ) : CombinatoricsGraphNs186 (k * R) ((R : ℂ) ^ k) := ⟨T.polynomial_rings_eq_lem_2418 R k, pow_mem (natCast_mem _ R) k⟩
theorem polynomial_rings_prop_of_mvpoly_poly_lem_1076 {z : ℂ} {n : ℕ} (d : n ∣ 2 * κ.Q ^ 2) (hn : 0 < n) (h : z ^ n = 1) : CombinatoricsGraphNs186 0 z :=
  ⟨T.polynomial_rings_prop_of_mvpoly_poly_lem_1076 hn h, κ.un z (d.elim fun c e => by rw [e, pow_mul, h, one_pow])⟩
omit κ in
theorem artin_galois_eq_lem_2642 {k : ℕ} {a : ℂ} (n : ℤ) (h : k * a = n) : ex a ^ k = 1 := by
  rw [← zpow_natCast, ← polynomial_rings_eq_lem_1718, Int.cast_natCast, h, artin_galois_ne_zero_lem_124]
theorem matrix_linear_exists_lem_750 (q : ℚ) (n : ℤ) (h : 2 * κ.Q ^ 2 * q = n) : CombinatoricsGraphNs186 0 (ex q) := ⟨T.matrix_linear_exists_lem_750 q, κ.un _ (artin_galois_eq_lem_2642 n (by exact_mod_cast h))⟩
def CoreArithmeticNs186 (s : ℂ) (B : ℝ) (τ : ArtinGaloisNs1088 g) : Prop := ∀ (y : artinGaloisDef_1040 g → ℚ) (n : artinGaloisDef_1040 g → ℤ), (∀ i, κ.Q * y i = n i) → CombinatoricsGraphNs186 B (s * MatrixLinearNs2372.mvpolyPolyDef_720 τ y)
theorem convex_measure_exists_lem_240 (hτ : τ ∈ absDef_314 g) (h : CoreArithmeticNs186 s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, CombinatoricsGraphNs186 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) (hQ : κ.Q = R) (n : Fin g → ℤ)
    (ha : ∀ j, R * a j = n j) :
    CombinatoricsGraphNs186 (2 * g * R + B) (R ^ g * s * ∑' w, F w * E τ (CoreArithmeticNs4000.submoduleDef_248 w - fun i => (a i : ℂ))) := by
  let y : (Fin g → Fin R) → artinGaloisDef_1040 g → ℚ := fun k => Sum.elim (fun j => (schemesCurvesDef_654 k j : ℚ) / R) a
  let q : (Fin g → Fin R) × (Fin g → Fin R) → ℚ := fun p => (∑ j, (a j / 2 - schemesCurvesDef_654 p.2 j) * schemesCurvesDef_654 p.1 j) / R
  have e : ∀ w, (R : ℂ) ^ g * s * (F w * E τ (CoreArithmeticNs4000.submoduleDef_248 w - fun i => (a i : ℂ))) =
      ∑ p, F (schemesCurvesDef_654 p.2) * ex (q p) * (s * term τ (fun i => y p.1 i) w) := fun w => by
    rw [mul_mul_mul_comm, card_prod_ne_zero_lem hR hp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (ex _), E, term, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166]
    congr 2
    change _ = _ + ((CoreArithmeticNs4000.submoduleDef_248 w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (CoreArithmeticNs4000.submoduleDef_248 w - fun i => (a i : ℂ)) / 2 + _ + _)
    generalize (CoreArithmeticNs4000.submoduleDef_248 w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (CoreArithmeticNs4000.submoduleDef_248 w - fun i => (a i : ℂ)) / 2 = t
    rw [add_comm, add_assoc, add_left_comm]
    congr 1
    simp only [q, y, dotProduct, Finset.sum_div, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [complex_analytic_eq_lem_268]
    ring
  rw [← tsum_mul_left, tsum_congr e, Summable.tsum_finsetSum fun p _ =>
    ((diff_norm_eq_lem_6 hτ _).of_norm.mul_left _).mul_left _]
  refine sum_prop_of_exp_card_lem _ (fun p => ?_) (by convert exp_le_lem_636 R (2 * g) using 1 <;> simp [two_mul, pow_add])
  rw [tsum_mul_left, tsum_mul_left]
  simpa [sum_eq_lem_1106, artinGaloisDef_1422] using mul (mul (hF (schemesCurvesDef_654 p.2)) (matrix_linear_exists_lem_750 (q p) (∑ j, (n j - 2 * R * schemesCurvesDef_654 p.2 j) * schemesCurvesDef_654 p.1 j) (by
    simp only [q, hQ, Finset.sum_div, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rw [← ha]; field_simp)))
    (h (y p.1) (Sum.elim (schemesCurvesDef_654 p.1) n) (by
      rw [hQ]; rintro (j | j)
      exacts [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hR.ne'), ha j]))
theorem det_eq_lem_342 (hτ : τ ∈ absDef_314 g) (h : CoreArithmeticNs186 s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    (X D S : Matrix (Fin g) (Fin g) ℤ)
    (hX : X * D = ((N : ℤ) ^ 2) • 1) {τ' : ArtinGaloisNs1088 g} (h' : τ' ∈ absDef_314 g)
    (e : τ' = ((N : ℂ) ^ 2)⁻¹ • ((CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 X)ᵀ * τ * CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 X + CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 S)) (c : MatrixLinearNs1568 g M) :
    CombinatoricsGraphNs186 (g * N + (2 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + B)) ((2 * N ^ 4 * M ^ 2 : ℕ) ^ g * s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c) := by
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have m0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inj : Function.Injective X.mulVec := fun a b hab => by
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := X) (fun h0 => ?_) (by rw [mulVec_sub, hab, sub_self]))
    have := congrArg det hX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact absurd this.symm (by positivity)
  rw [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, sum_eq_lem_1106, artinGaloisDef_1422, split hN (diff_norm_eq_lem_6 h' _).of_norm, Finset.mul_sum]
  refine sum_prop_of_exp_card_lem _ (fun r => ?_) (by simpa using exp_le_lem_636 N g)
  let u : (Fin g → ℤ) → Fin g → ℤ := fun m => (M : ℤ) • (schemesCurvesDef_654 r + (N : ℤ) • m) - schemesCurvesDef_654 (c ∘ .inr)
  let φ : (Fin g → ℤ) → ℂ := fun m => ex ((((u m ⬝ᵥ S *ᵥ u m + 2 * N ^ 2 * (u m ⬝ᵥ schemesCurvesDef_654 (c ∘ .inl)) +
    N ^ 2 * (schemesCurvesDef_654 (c ∘ .inr) ⬝ᵥ schemesCurvesDef_654 (c ∘ .inl)) : ℤ) : ℚ) / (2 * N ^ 2 * M ^ 2) : ℚ))
  have h_eq_hyp_5824 : ∀ m v, φ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = φ m := fun m v => by
    obtain ⟨t, ht⟩ : ∃ t, u (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = u m + (2 * N ^ 2 * M ^ 2 : ℤ) • t :=
      ⟨(M * N : ℤ) • v, funext fun j => by simp [u]; ring⟩
    refine complex_analytic_exists_lem_2 (t ⬝ᵥ S *ᵥ u m + u m ⬝ᵥ S *ᵥ t + 2 * N ^ 2 * M ^ 2 * (t ⬝ᵥ S *ᵥ t) + 2 * N ^ 2 * (t ⬝ᵥ schemesCurvesDef_654 (c ∘ .inl))) ?_
    simp only [ht, add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have sh : ∀ m v, X *ᵥ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • D *ᵥ v) = X *ᵥ m + ((2 * N ^ 4 * M ^ 2 : ℕ) : ℤ) • v := fun m v => by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hX, smul_mulVec, one_mulVec, smul_smul]
    congr 2
    push_cast
    ring
  convert convex_measure_exists_lem_240 hτ h (R := 2 * N ^ 4 * M ^ 2) (by positivity) (F := Function.extend X.mulVec φ 0) (fun w => ?_) (fun w v => ?_)
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) hQ (fun i => -(X *ᵥ u 0) i * (2 * N ^ 3 * M))
    (fun i => by push_cast; field_simp) using 2
  · refine Eq.trans (tsum_congr fun m => ?_) (inj.tsum_eq fun w hw => by_contra fun H => hw
      (mul_eq_zero_of_left (Function.extend_apply' φ (0 : (Fin g → ℤ) → ℂ) w H) _))
    have e1 : CoreArithmeticNs4000.submoduleDef_248 (schemesCurvesDef_654 r + (N : ℤ) • m) - (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ .inr = (M : ℂ)⁻¹ • CoreArithmeticNs4000.submoduleDef_248 (u m) := by
      ext j; simp [u, complex_analytic_eq_lem_268, schemesCurvesDef_654]; field_simp
    have e2 : ∀ f : Fin g → artinGaloisDef_1040 g, (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ f = (M : ℂ)⁻¹ • CoreArithmeticNs4000.submoduleDef_248 (schemesCurvesDef_654 (c ∘ f)) := fun f => by
      ext j; simp [complex_analytic_eq_lem_268, schemesCurvesDef_654]; field_simp
    have matrix_linear_eq_lem_9940 : (CoreArithmeticNs4000.submoduleDef_248 (X *ᵥ m) - fun i => ((-((X *ᵥ u 0) i : ℚ) / (N * M) : ℚ) : ℂ)) = ((N : ℂ) * M)⁻¹ • CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 X *ᵥ CoreArithmeticNs4000.submoduleDef_248 (u m) := by
      have : u m = u 0 + (N * M : ℤ) • m := funext fun j => by simp [u]; ring
      rw [matrix_eq_lem_1022, this, mulVec_add, mulVec_smul]
      ext j; simp [complex_analytic_eq_lem_268]; field_simp; ring
    rw [inj.extend_apply, E, matrix_linear_eq_lem_9940, term, e1, e2, e2, ← artin_galois_eq_lem_10166, e]
    congr 1
    simp only [smul_mulVec, add_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec _ (CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 X)ᵀ, vecMul_transpose, matrix_eq_lem_1022 S, matrix_linear_eq_lem_13424]
    push_cast
    field_simp
    ring
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [inj.extend_apply]
      exact matrix_linear_exists_lem_750 _ (_ * (4 * N ^ 6 * M ^ 2)) (by
        rw [hQ, Int.cast_mul, mul_comm, div_mul_eq_mul_div, mul_div_assoc]; congr 1; push_cast; field_simp; ring)
    · rw [Function.extend_apply' _ _ _ H]
      exact mvpoly_poly_eq_lem_20
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, h_eq_hyp_5824]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩
theorem linear_recurrence_le_lem {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ absDef_314 g) (s0 : s ≠ 0) (h : CoreArithmeticNs186 s B τ)
    (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    {α : AbelianHeightsNs14 g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      CombinatoricsGraphNs186 (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (artinGaloisDef_1512 α τ) i ^ 2)
        (fun i => ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂).det * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : combinatoricsGraphDef_32 A = _⟩ := clear hd
  have sp : ∀ (α : AbelianHeightsNs14 g ℚ) (A : AbelianHeightsNs14 g ℤ), α ∈ symplecticGroup (Fin g) ℚ → combinatoricsGraphDef_32 A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => core_arithmetic_exists_lem_626 (by
    rw [matrix_eq_lem_772, matrix_eq_lem_772, core_arithmetic_eq_lem_12340, matrix_eq_lem_1510, abs_lt_lem_476, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := norm_le_lem_1096 A (by positivity) (sp α A hα hA)
  obtain ⟨l1, sqrtNormIntegralDef, -, core_arithmetic_le_lem_1308⟩ := abelian_heights_eq_lem_1568 g
  have hp := mul_mem (sqrtNormIntegralDef γ).1 hα
  have hP : combinatoricsGraphDef_32 (γ.1 * A) = (N : ℚ) • (combinatoricsGraphDef_32 γ.1 * α) := by rw [matrix_eq_lem_772, hA, mul_smul_comm]
  have ha : α = combinatoricsGraphDef_32 γ⁻¹.1 * (combinatoricsGraphDef_32 γ.1 * α) := by
    rw [← mul_assoc, ← matrix_eq_lem_772, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [combinatoricsGraphDef_32]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, combinatoricsGraphDef_32 γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have core_arithmetic_le_lem_4580 : ((N : ℂ)⁻¹ • (CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 a)ᵀ) * ((N : ℂ)⁻¹ • CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 d) = 1 := by
    rw [smul_mul_smul_comm, ← matrix_eq_lem_1354, ← map_mul, ad, CoreArithmeticNs4000.matrix_eq_lem_2880, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : polynomial_rings_eq_of_matrix_lem_166 p = fromBlocks ((N : ℂ)⁻¹ • CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 a) ((N : ℂ)⁻¹ • CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 b') 0 ((N : ℂ)⁻¹ • CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 d) := by
    have := congrArg polynomial_rings_eq_of_matrix_lem_166 hP
    rw [matrix_eq_lem_2880, combinatorics_graph_exists_lem_160, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [CoreArithmeticNs4000.matrix_eq_lem_2764]
  have ap : artinGaloisDef_1512 p τ = ((N : ℂ)⁻¹ • CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 a * τ + (N : ℂ)⁻¹ • CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 b') * ((N : ℂ)⁻¹ • (CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 a)ᵀ) := by
    change ((polynomial_rings_eq_of_matrix_lem_166 p).toBlocks₁₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 p).toBlocks₁₂) * ((polynomial_rings_eq_of_matrix_lem_166 p).toBlocks₂₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv core_arithmetic_le_lem_4580]
    simp
  obtain ⟨p1, -, p2⟩ := (core_arithmetic_le_lem_1308 p hp).2 τ hτ
  have deriv_norm_integral_le_lem_2 : (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂ = den δ.1 (artinGaloisDef_1512 p τ) * ((N : ℂ)⁻¹ • CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 d) := by
    rw [ha, matrix_eq_lem_2202, combinatorics_graph_exists_lem_160, ← fromBlocks_toBlocks (CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, core_arithmetic_le_lem_4580, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := det_eq_lem_342 hτ h hN hM hQ aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, matrix_eq_lem_1354, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38⟩ := b.mono δ
  obtain ⟨t, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_ne_zero_lem_38 _ p1
  have d0 := ((sqrtNormIntegralDef δ).2 _ p1).1
  have witt_subspace_eq_lem_336 : 8 * M ^ 2 ∣ 2 * κ.Q ^ 2 := ⟨N ^ 8 * M ^ 2, by rw [hQ]; ring⟩
  replace h := fun i : MatrixLinearNs1568 g M => h (fun j => ((i j : ℕ) : ℚ) / M) (fun j => (i j : ℕ) * (2 * N ^ 4 * M)) fun j => by
    rw [hQ]; push_cast; field_simp
  have MatrixLinearNs1918 : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [deriv_norm_integral_le_lem_2, ha, p2 _ (sqrtNormIntegralDef δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (artinGaloisDef_1512 p τ)).det = Δ at *
  have ArtinGaloisNs1956 : (R : ℂ) ≠ 0 := by exact_mod_cast MatrixLinearNs1918.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [ArtinGaloisNs1956, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (polynomial_rings_eq_lem_2418 N g) (polynomial_rings_prop_of_mvpoly_poly_lem_1076 (z := t ^ 2 / Δ * ζ i ^ 2) witt_subspace_eq_lem_336 (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, matrix_linear_le_lem_2088]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), matrix_linear_mem_lem_1776, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have mvpoly_poly_det_exists_lem_2 : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (exp_le_lem_636 N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (polynomial_rings_eq_lem_2418 R (2 * g)) (combinatorics_graph_eq_of_exp_abs_lem _ mvpoly_poly_det_exists_lem_2)) (pow (h i) 2) using 1
      rw [Sum.elim_inr, show (CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, matrix_linear_eq_zero_of_mvpoly_poly_lem_124, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]
theorem all (CoreArithmeticNs3418 : 0 < κ.Q) (h : T.CoreArithmeticNs186 s B τ) (m : ∀ i, s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 κ.Q τ i ∈ κ.K) : CoreArithmeticNs186 s B τ := fun y n e => ⟨h y, by
  have q0 : (κ.Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 CoreArithmeticNs3418.ne'
  have witt_subspace_eq_lem_336 : (κ.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 CoreArithmeticNs3418.ne'
  choose r a u using fun i => show ∃ (r : Fin κ.Q) (a : ℤ), n i = (r : ℕ) + κ.Q * a from
    ⟨⟨(n i).natMod κ.Q, Int.natMod_lt CoreArithmeticNs3418.ne'⟩, n i / κ.Q, (Int.emod_add_mul_ediv _ _).symm.trans
      (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg (n i) (by omega))).symm)⟩
  rw [show y = fun i => ((r i : ℕ) : ℚ) / κ.Q + a i from funext fun i => mul_left_cancel₀ q0 (by
    rw [e, u]; push_cast; field_simp), core_arithmetic_eq_lem_23850, mul_left_comm]
  refine mul_mem (κ.un _ (artin_galois_eq_lem_2642 (∑ j, κ.Q * ((r (.inl j) : ℕ) * a (.inr j) - (r (.inr j) : ℕ) * a (.inl j) +
    κ.Q * (a (.inl j) * a (.inr j)))) ?_)) (m r)
  simp only [Finset.sum_div, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; field_simp⟩
end PureShimura.CoreArithmeticNs3740.T.K
