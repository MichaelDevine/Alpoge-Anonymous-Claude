import Proofs.WittSubspace.DMvpolyPolyDiscr
import Proofs.MatrixLinear.DMatrixCoeffEq
import Proofs.CombinatoricsGraph.FNormLe1184
import Proofs.ArtinGalois.FNormLe208

noncomputable section
namespace Arithmetic2.D.PolynomialRingsNs2298
open NumberField Polynomial Module

theorem mvpoly_poly_eq_lem_336 {K : Type} [Field K] {P : MvPolynomial (Fin 2) K} {n : ℕ}
    (hP : P.IsHomogeneous n) (c : K) (v : Fin 2 → K) :
    MvPolynomial.eval (fun i => c * v i) P = c ^ n * MvPolynomial.eval v P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ m.support, m i = n := by
    have h := hP (MvPolynomial.mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    simpa only [Finsupp.sum] using h
  have hp : ∏ i ∈ m.support, (c * v i) ^ m i = c ^ n * ∏ i ∈ m.support, v i ^ m i := by
    rw [← IsPolyCoeffNatDegLePred6, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    simp_rw [mul_pow]
  rw [hp]
  ring

theorem coeff_eq_lem_104 {K : Type} [Field K] (p : K[X]) (c : K) (i : ℕ) :
    (p.comp (C c * X)).coeff i = p.coeff i * c ^ i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finset_sum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp [Polynomial.notMem_support_iff.mp h]

theorem deriv_coprime_prop_lem_2 {K : Type} [Field K] {g g₁ : K[X]} {s e : K} (hs : s ≠ 0) (he : e ≠ 0)
    (hg : g = C e * g₁.comp (C s⁻¹ * X)) (h₁ : IsCoprime g₁ (derivative g₁)) : IsCoprime g (derivative g) := by
  obtain ⟨u, v, huv⟩ := h₁
  set q : K[X] := C s⁻¹ * X
  have hc : u.comp q * g₁.comp q + v.comp q * (derivative g₁).comp q = 1 := by
    have := congrArg (fun p => p.comp q) huv
    simpa only [add_comp, mul_comp, one_comp] using this
  have linear_recurrence_eq_lem_486 : C e⁻¹ * C e = (1 : K[X]) := by rw [← C_mul, inv_mul_cancel₀ he, C_1]
  have linear_recurrence_eq_lem_500 : C (e⁻¹ * s) * C e * C s⁻¹ = (1 : K[X]) := by
    rw [← C_mul, ← C_mul]
    have : e⁻¹ * s * e * s⁻¹ = 1 := by field_simp
    rw [this, C_1]
  refine ⟨u.comp q * C e⁻¹, v.comp q * C (e⁻¹ * s), ?_⟩
  rw [hg, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, derivative_C_mul_X]
  linear_combination (u.comp q * g₁.comp q) * linear_recurrence_eq_lem_486 + (v.comp q * (derivative g₁).comp q) * linear_recurrence_eq_lem_500 + hc

theorem coprime_prop_lem_30 {K : Type} [Field K] {g h : K[X]} (hg : g.Monic)
    (hn : Algebra.norm K (AdjoinRoot.mk g h) ≠ 0) : IsCoprime g h := by
  have pb := AdjoinRoot.powerBasis' hg
  haveI : Module.Free K (AdjoinRoot g) := Module.Free.of_basis pb.basis
  haveI : Module.Finite K (AdjoinRoot g) := Module.Finite.of_basis pb.basis
  rw [Algebra.norm_apply] at hn
  have hu := (LinearMap.isUnit_iff_isUnit_det _).2 (Ne.isUnit hn)
  obtain ⟨w, hw⟩ := ((Module.End.isUnit_iff _).1 hu).2 1
  obtain ⟨w₀, rfl⟩ := AdjoinRoot.mk_surjective w
  have h1 : AdjoinRoot.mk g (h * w₀ - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    simpa using sub_eq_zero.2 hw
  obtain ⟨k, hk⟩ := AdjoinRoot.mk_eq_zero.1 h1
  exact ⟨-k, w₀, by linear_combination hk⟩

theorem polynomial_rings_ne_zero_of_coprime_lem {K : Type} [Field K] {g h : K[X]} (hg : g.Monic) (hc : IsCoprime g h) :
    Algebra.norm K (AdjoinRoot.mk g h) ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hc
  have hunit : IsUnit (AdjoinRoot.mk g h) := by
    refine isUnit_iff_exists_inv.2 ⟨AdjoinRoot.mk g v, ?_⟩
    have := congrArg (AdjoinRoot.mk g) huv
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at this
    rw [mul_comm]; exact this
  exact (hunit.map (Algebra.norm K)).ne_zero

theorem mvpoly_poly_deriv_ne_zero_lem_36 {K : Type} [Field K] {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) {x t : K}
    (hx : x ≠ 0) (h₁ : MvPolynomial.eval ![1, t] (tensor_liouville_le_lem_2 G (derivative G)) ≠ 0) :
    MvPolynomial.eval ![x, x * t] (tensor_liouville_le_lem_2 G (derivative G)) ≠ 0 := by
  have core_arithmetic_eq_lem_15176 : (![x, x * t] : Fin 2 → K) = fun i => x * (![1, t] : Fin 2 → K) i := by
    funext i; fin_cases i <;> simp
  unfold tensor_liouville_le_lem_2 at h₁ ⊢
  rw [matrix_linear_eq_lem_9520 _ hG.monic, ← derivative_map] at h₁ ⊢
  set e₁ := MvPolynomial.eval (![1, t] : Fin 2 → K)
  set h_mvpoly_poly_eq_hyp_40 := MvPolynomial.eval (![x, x * t] : Fin 2 → K)
  have hm₁ : (G.map e₁).Monic := hG.monic.map e₁
  have h_eq_hyp_3070 : (G.map h_mvpoly_poly_eq_hyp_40).Monic := hG.monic.map h_mvpoly_poly_eq_hyp_40
  have hd₁ : (G.map e₁).natDegree = N := by rw [hG.monic.natDegree_map, hG.deg]
  have hcop := coprime_prop_lem_30 hm₁ h₁
  refine polynomial_rings_ne_zero_of_coprime_lem h_eq_hyp_3070 (deriv_coprime_prop_lem_2 (s := x ^ a) (e := x ^ (a * N))
    (pow_ne_zero _ hx) (pow_ne_zero _ hx) ?_ hcop)
  ext i
  rw [coeff_map, coeff_C_mul, coeff_eq_lem_104, coeff_map]
  rcases le_or_gt i N with hi | hi
  · have hs := mvpoly_poly_eq_lem_336 (hG.hom i hi) x ![1, t]
    rw [← core_arithmetic_eq_lem_15176] at hs
    rw [hs]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left, inv_pow, ← pow_mul, mul_add, pow_add]
    field_simp
    rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact hi)]
    simp

theorem mvpoly_poly_eq_zero_lem_62 {K : Type} [Field K] {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) {s t : K} (x : K)
    (h : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    G.eval₂ (MvPolynomial.eval ![x, x * t]) (s * x ^ a) = 0 := by
  have core_arithmetic_eq_lem_15176 : (![x, x * t] : Fin 2 → K) = fun i => x * (![1, t] : Fin 2 → K) i := by
    funext i; fin_cases i <;> simp
  rw [eval₂_eq_sum_range, hG.deg] at h ⊢
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (N + 1), MvPolynomial.eval ![x, x * t] (G.coeff i) * (s * x ^ a) ^ i =
      x ^ (a * N) * (MvPolynomial.eval ![1, t] (G.coeff i) * s ^ i) := by
    intro i hi
    have convexMeasureDef_912 : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [core_arithmetic_eq_lem_15176, mvpoly_poly_eq_lem_336 (hG.hom i convexMeasureDef_912)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le convexMeasureDef_912
    rw [Nat.add_sub_cancel_left]
    ring
  rw [Finset.sum_congr rfl h_abs_hyp_36, ← Finset.mul_sum, h, mul_zero]

theorem norm_le_of_sum_lem_26 {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : 0 ≤ μ) (c : ℕ → ℂ) (y : ℂ)
    (hc : ∀ i < N, ‖c i‖ ≤ μ ^ (N - i)) (hy : y ^ N + ∑ i ∈ Finset.range N, c i * y ^ i = 0) :
    ‖y‖ ≤ N * μ := by
  by_contra hlt
  push_neg at hlt
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_norm_lt_hyp_56 : μ < ‖y‖ := lt_of_le_of_lt (le_mul_of_one_le_left hμ hN1) hlt
  have h_norm_le_hyp_24 : μ ≤ ‖y‖ := h_norm_lt_hyp_56.le
  have hy0 : 0 < ‖y‖ := lt_of_le_of_lt hμ h_norm_lt_hyp_56
  have hsum : ‖y‖ ^ N ≤ ∑ i ∈ Finset.range N, μ * ‖y‖ ^ (N - 1) := by
    have h1 : y ^ N = -∑ i ∈ Finset.range N, c i * y ^ i := eq_neg_of_add_eq_zero_left hy
    rw [← norm_pow, h1, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    rw [norm_mul, norm_pow]
    obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
    have hk' : N - 1 = k + i := by omega
    calc ‖c i‖ * ‖y‖ ^ i ≤ μ ^ (N - i) * ‖y‖ ^ i := by gcongr; exact hc i hi'
      _ = μ * μ ^ k * ‖y‖ ^ i := by rw [hk, pow_succ]; ring
      _ ≤ μ * ‖y‖ ^ k * ‖y‖ ^ i := by gcongr
      _ = μ * ‖y‖ ^ (N - 1) := by rw [hk', pow_add]; ring
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have deriv_coeff_nat_deg_le_lem_6 : ‖y‖ ^ N = ‖y‖ * ‖y‖ ^ (N - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [deriv_coeff_nat_deg_le_lem_6] at hsum
  have hpos : 0 < ‖y‖ ^ (N - 1) := pow_pos hy0 _
  nlinarith

theorem finrank_norm_abs_le_lem {F : Type} [Field F] [NumberField F] (w : F) (x : 𝓞 F) (φ : F →+* ℂ) :
    ‖φ w‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (w * x) * max 1 (house (x : F)) ^ (finrank ℚ F - 1) := by
  classical
  let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
  have hN := Arithmetic2.F.CombinatoricsGraphNs386.norm_abs_eq_of_prod_lem x
  have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (x : F)‖)
    (Finset.mem_univ σ)
  have h_prod_mem_hyp_4 : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (x : F)‖ ≤
      max 1 (house (x : F)) ^ (finrank ℚ F - 1) := by
    calc _ ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (x : F)) := by
          gcongr with τ
          exact (Arithmetic2.F.CombinatoricsGraphNs386.norm_le_lem_1184 (x : F) τ.toRingHom).trans (le_max_right _ _)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
            Arithmetic2.F.CombinatoricsGraphNs386.finrank_card_abs_ne_zero_lem]
  have hwx : ‖σ w‖ * ‖σ (x : F)‖ ≤ house (w * x) := by
    rw [← norm_mul, ← map_mul]; exact Arithmetic2.F.CombinatoricsGraphNs386.norm_le_lem_1184 _ σ.toRingHom
  have e : ‖φ w‖ = ‖σ w‖ := rfl
  calc ‖φ w‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)| =
        ‖σ w‖ * ‖σ (x : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (x : F)‖ := by
        rw [e, ← hN, ← hs, mul_assoc]
    _ ≤ _ := mul_le_mul hwx h_prod_mem_hyp_4 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (house_nonneg _)

theorem discr_finrank_sqrt_le_lem_6 {F : Type} [Field F] [NumberField F] (x u : 𝓞 F) (hx : x ≠ 0) :
    ∃ q : 𝓞 F, house ((u - q * x : 𝓞 F) : F) ≤
      house (x : F) * (finrank ℚ F * (Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) ^ finrank ℚ F) := by
  obtain ⟨θ, hθ, h_log_height_hyp_22⟩ := Arithmetic2.F.discr_finrank_sqrt_le_lem_10 F
  obtain ⟨pb, hpb⟩ := Arithmetic2.F.artin_galois_eq_lem_8798 (θ : F) hθ
  set M : ℝ := Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 with h_step_hyp_22732
  have hM1 : 1 ≤ M := by
    have : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F := by positivity
    linarith
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  set r := pb.basis.repr ((u : F) / x)
  let q : 𝓞 F := ∑ k, ((⌊r k⌋ : ℤ) : 𝓞 F) * θ ^ (k : ℕ)
  refine ⟨q, ?_⟩
  have hsum : (u : F) / x = ∑ k, (r k : F) * (θ : F) ^ (k : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr ((u : F) / x)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerBasis.coe_basis, hpb, Algebra.smul_def]
    rfl
  have hq : ((q : 𝓞 F) : F) = ∑ k, ((⌊r k⌋ : ℤ) : F) * (θ : F) ^ (k : ℕ) := by
    simp only [q]
    push_cast
    rfl
  have heq : ((u - q * x : 𝓞 F) : F) = (x : F) * ∑ k, ((Int.fract (r k) : ℚ) : F) * (θ : F) ^ (k : ℕ) := by
    have h1 : ((u - q * x : 𝓞 F) : F) = (x : F) * ((u : F) / x - (q : F)) := by
      push_cast; field_simp
    rw [h1, hsum, hq, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_mul, Int.fract]
    push_cast
    ring
  rw [heq]
  refine (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
  have hdim : Fintype.card (Fin pb.dim) = finrank ℚ F := by rw [Fintype.card_fin, pb.finrank]
  refine Arithmetic2.F.CombinatoricsGraphNs386.finrank_card_le_of_norm_lem _ (by positivity) fun φ => ?_
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖φ (((Int.fract (r k) : ℚ) : F) * (θ : F) ^ (k : ℕ))‖ ≤ ∑ _k : Fin pb.dim, M ^ finrank ℚ F := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [map_mul, map_pow, map_ratCast, norm_mul, norm_pow]
        have hf : ‖((Int.fract (r k) : ℚ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_ratCast]
          rw [abs_of_nonneg (by exact_mod_cast Int.fract_nonneg (r k))]
          exact_mod_cast (Int.fract_lt_one (r k)).le
        have h_norm_hyp_86 : ‖φ (θ : F)‖ ≤ M :=
          (Arithmetic2.F.CombinatoricsGraphNs386.norm_le_lem_1184 _ φ).trans (by rw [h_step_hyp_22732]; linarith)
        have hk : (k : ℕ) ≤ finrank ℚ F := by rw [pb.finrank]; exact k.2.le
        calc ‖((Int.fract (r k) : ℚ) : ℂ)‖ * ‖φ (θ : F)‖ ^ (k : ℕ) ≤ 1 * M ^ (k : ℕ) := by
              gcongr
          _ ≤ M ^ finrank ℚ F := by rw [one_mul]; exact pow_le_pow_right₀ hM1 hk
    _ = finrank ℚ F * M ^ finrank ℚ F := by
        rw [Finset.sum_const, Finset.card_univ, hdim, nsmul_eq_mul]

end Arithmetic2.D.PolynomialRingsNs2298
