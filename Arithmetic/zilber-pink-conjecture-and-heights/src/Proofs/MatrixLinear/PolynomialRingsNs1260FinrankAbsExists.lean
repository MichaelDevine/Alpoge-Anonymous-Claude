import Proofs.ArtinGalois.ArtinGaloisNs46ArtinGaloisNs2522
import Proofs.PolynomialRings.PolynomialRingsNs1260PolySumMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.PolynomialRingsNs1260
open Matrix MvPolynomial PureShimura.H PureShimura.N PureShimura.N.MatrixLinearNs1030 PureShimuraBounds.ArtinGaloisNs2080.ArtinGaloisNs46
open Finsupp (degree)
open MatrixLinearNs2372.CurveReduction (PolynomialRingsNs1260 MatrixLinearNs1270)
open PureShimuraBounds.K (CoreArithmeticNs1070 absDef coreArithmeticDef_2880)
theorem finrank_abs_exists_of_submodule_lem (K : AlgClosureLoc10) [FiniteDimensional ℚ K] {D₀ : ℕ} (d0 : 0 < D₀)
    (hD : ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | ArtinGaloisNs818 K D₀ ω}) :
    ∃ (T : ℂ →+ ℂ) (c : ℕ), c = Module.finrank ℚ K + 2 * D₀ ∧ (∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x) ∧
    (∀ D e ω z, D ≤ 2 ^ e → ArtinGaloisNs818 K D₀ ω → ArtinGaloisNs818 K D z → ∃ m : ℤ, (m : ℂ) = (D₀ * D : ℕ) * T (ω * z) ∧ |m| ≤ 2 ^ (c + 2 * e)) ∧
    0 < D₀ ∧ ∀ z ∈ K, (∀ ω, ArtinGaloisNs818 K D₀ ω → T (ω * z) = 0) → z = 0 := by
  classical
  choose τ hτ using fun σ : K →ₐ[ℚ] ℂ => (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 K.toSubfield card_le_of_mvpoly_poly_lem_20).1 σ.toRingHom
  obtain ⟨T, hT⟩ : ∃ T : ℂ →+ ℂ, ∀ z, T z = ∑ σ, τ σ z := ⟨∑ σ, (τ σ).toAddMonoidHom, fun z => AddMonoidHom.finsetSum_apply _ _ _⟩
  have t1 : ∀ z : K, algebraMap ℚ ℂ (Algebra.trace ℚ K z) = T z := fun z =>
    (trace_eq_sum_embeddings ℂ).trans ((hT z).trans (Finset.sum_congr rfl fun σ _ => hτ σ z)).symm
  have t2 : ∀ x z, (∀ τ : ℂ ≃+* ℂ, τ x = x) → T (z * x) = T z * x := fun x z h => by simp only [hT, map_mul, h, Finset.sum_mul]
  refine ⟨T, Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀, by rw [AlgHom.card], t2, fun D e ω z l h h' => ?_, d0, fun z m h => ?_⟩
  · have s := h.mul h'
    have s' := (artin_galois_eq_lem_5192 (le_refl (D₀ * D))).mul s
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ)
      ((isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective (x := ⟨_, s'.1⟩)).1 s.2.1))
    have e1 : (m : ℂ) = T ((D₀ * D : ℕ) * (ω * z)) := by rw [← t1 ⟨_, s'.1⟩, ← hm]; simp
    refine ⟨m, by rw [e1, mul_comm, t2 _ _ fun τ => map_natCast τ _, mul_comm], ?_⟩
    have := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun σ _ => s'.2.2 (τ σ))
    rw [← hT, ← e1, Complex.norm_intCast, nsmul_eq_mul] at this
    have sqrtNormIntegralDef := Nat.mul_le_mul (D₀.lt_two_pow_self).le l
    have core_arithmetic_le_lem_1308 : Fintype.card (K →ₐ[ℚ] ℂ) * (D₀ * D * (D₀ * D)) ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) :=
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul sqrtNormIntegralDef sqrtNormIntegralDef)).trans_eq (by ring)
    rw [Finset.card_univ] at this
    have core_arithmetic_le_lem_2090 : |(m : ℝ)| ≤ 2 ^ (Fintype.card (K →ₐ[ℚ] ℂ) + 2 * D₀ + 2 * e) := this.trans (by exact_mod_cast core_arithmetic_le_lem_1308)
    exact_mod_cast core_arithmetic_le_lem_2090
  · have k : ∀ y ∈ Submodule.span ℚ {ω | ArtinGaloisNs818 K D₀ ω}, T (y * z) = 0 := fun y o => by
      induction o using Submodule.span_induction with
      | mem y o => exact h y o
      | zero => rw [zero_mul, map_zero]
      | add a b _ _ p q => rw [add_mul, map_add, p, q, add_zero]
      | smul a b _ p => rw [smul_mul_assoc, map_rat_smul, p, smul_zero]
    refine congrArg Subtype.val ((traceForm_nondegenerate ℚ K).1 ⟨z, m⟩ fun y => ?_)
    rw [Algebra.traceForm_apply, ← map_eq_zero (algebraMap ℚ ℂ), t1, mul_comm]
    exact k _ (hD _ y.2)
theorem finrank_card_eq_zero_of_submodule_abs_lem (K : AlgClosureLoc10) [FiniteDimensional ℚ K] {D₀ : ℕ} (d0 : 0 < D₀)
    (hD : ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | ArtinGaloisNs818 K D₀ ω}) :
    ∃ c₀ : ℕ, c₀ = Module.finrank ℚ K + 2 * D₀ ∧ ∀ (ι E : Type) (s : Finset ι) (c : E → ι → ℂ) (b : E → ℂ) (D e m v : ℕ)
    (x : ι → ℂ), 0 < D → D ≤ 2 ^ e → s.card ≤ m → v = (2 * m + 2 * (c₀ + 2 * e)) * (m + 1) →
    (∀ α, ArtinGaloisNs818 K D (b α) ∧ ∀ i ∈ s, ArtinGaloisNs818 K D (c α i)) → (∀ i (τ : ℂ ≃+* ℂ), τ (x i) = x i) → (∀ α, b α + ∑ i ∈ s, x i * c α i = 0) →
    ∃ (Δ : ℕ) (X : ι → ℤ), 0 < Δ ∧ Δ ≤ 2 ^ v ∧ (∀ i ∈ s, |X i| ≤ 2 ^ v) ∧ ∀ α, Δ * b α + ∑ i ∈ s, X i * c α i = 0 := by
  obtain ⟨T, c₀, e₀, t1, t2, -, matrix_linear_le_lem_2088⟩ := finrank_abs_exists_of_submodule_lem K d0 hD
  refine ⟨c₀, e₀, fun ι E s c b D e m v x p l hm core_arithmetic_eq_lem_15176 h hx hs => ?_⟩
  choose b' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun a : E × {ω // ArtinGaloisNs818 K D₀ ω} => t2 D e _ _ l a.2.2 (h a.1).1.mvpoly_poly_eq_lem_14
  choose c' c1 c2 using fun (a : E × {ω // ArtinGaloisNs818 K D₀ ω}) (i : s) => t2 D e _ _ l a.2.2 ((h a.1).2 i i.2)
  have k : ∀ (y : ι → ℂ) (δ : ℂ), (∀ i (τ : ℂ ≃+* ℂ), τ (y i) = y i) → (∀ τ : ℂ ≃+* ℂ, τ δ = δ) → ∀ a,
      ∑ i : s, c' a i * y i - δ * b' a = (D₀ * D : ℕ) * T (a.2 * (δ * b a.1 + ∑ i ∈ s, y i * c a.1 i)) := fun y δ h1 h2 a => by
    rw [mvpoly_poly_eq_lem_1986, mul_neg, map_neg, mul_add, map_add, mul_comm δ (b _), ← mul_assoc a.2.1, t1 _ _ h2, Finset.mul_sum, map_sum, mul_add,
      Finset.mul_sum, ← Finset.sum_coe_sort s, Finset.sum_congr rfl fun i _ => show c' a i * y i =
        (D₀ * D : ℕ) * T (a.2 * (y i * c a.1 i)) by rw [c1, mul_comm (y i), ← mul_assoc a.2.1, t1 _ _ (h1 i), mul_assoc]]
    ring
  obtain ⟨Δ, X, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := matrix_linear_eq_lem_11546 c' b' (by simpa using hm) (fun a => ⟨polynomial_rings_eq_lem_4406 a, c2 a⟩) (fun i => x i) fun a => by
    have := k x 1 hx (fun τ => map_one τ) a
    rwa [one_mul, one_mul, hs, mul_zero, map_zero, mul_zero, sub_eq_zero] at this
  obtain ⟨X', hX⟩ : ∃ X' : ι → ℤ, ∀ i : s, X' i = X i := ⟨_, Subtype.val_injective.extend_apply X 0⟩
  refine ⟨Δ, X', x1, by rw [core_arithmetic_eq_lem_15176]; exact core_arithmetic_le_lem_5742, fun i m => by rw [core_arithmetic_eq_lem_15176, hX ⟨i, m⟩]; exact core_arithmetic_le_lem_5916 _,
    fun α => matrix_linear_le_lem_2088 _ (add_mem (mul_mem (natCast_mem K _) (h α).1.1)
    (sum_mem fun i m => mul_mem (intCast_mem K _) ((h α).2 i m).1)) fun ω o => ?_⟩
  have := k (fun i => X' i) Δ (fun i τ => map_intCast τ _) (fun τ => map_natCast τ _) (α, ⟨ω, o⟩)
  simp only [hX] at this
  rw [sub_eq_zero.2 (by exact_mod_cast core_arithmetic_le_lem_306 _)] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 (Nat.mul_pos d0 p).ne')
theorem finrank_eq_lem_256 : PureShimuraBounds.ArtinGaloisNs2080.MatrixLinearNs1450 := fun r₀ K r b ⟨_, linear_recurrence_eq_lem_486, d₀, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ l => by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Module.finrank ℚ K) 0 := ⟨linear_recurrence_eq_lem_486⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) d₀ 0 := ⟨linear_recurrence_eq_lem_500⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) r 0 := ⟨l⟩
  obtain ⟨c₀, e₀, matrix_linear_le_lem_2338⟩ := finrank_card_eq_zero_of_submodule_abs_lem K linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) c₀ 2 := ⟨e₀ ▸ absDef _ _ _⟩
  clear e₀
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (K →ₐ[ℚ] ℂ) = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun W => n * W * (W * (n * W) + 1) ^ r := ⟨_, rfl⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) n 0 := ⟨by rw [← hn, AlgHom.card]; exact linear_recurrence_eq_lem_486⟩
  have pm : ArtinGaloisNs2522 (coreArithmeticDef_2880 b) 8 m := by
    rw [hm]
    repeat' with_reducible first
      | exact ArtinGaloisNs2522.const (absDef _ _ _) | exact ArtinGaloisNs2522.polynomial_rings_eq_lem_6 | apply ArtinGaloisNs2522.add | apply ArtinGaloisNs2522.mul | refine ArtinGaloisNs2522.pow ?_ (absDef _ _ _)
  obtain ⟨c, _, hc⟩ : MatrixLinearNs776 (coreArithmeticDef_2880 b) 28 fun W =>
      m W + (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) *
      (n * W + 1) + W * (n * W) + n * W := ArtinGaloisNs2522.ex (by
    repeat' with_reducible first
      | exact pm.up (by decide) | exact ArtinGaloisNs2522.const (absDef _ _ _) | exact ArtinGaloisNs2522.polynomial_rings_eq_lem_6 | apply ArtinGaloisNs2522.add | apply ArtinGaloisNs2522.mul | refine ArtinGaloisNs2522.pow ?_ (nb _ _ _))
  refine ⟨c + n, absDef (coreArithmeticDef_2880 b) _ 30, fun A _ _ N R ι t f j d M H p h p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 => ?_⟩
  obtain ⟨D₁, CoreArithmeticNs646, D1, hD⟩ := artin_galois_exists_lem_714 h
  have p0 : 0 < D₁ * 2 ^ M := by positivity
  replace hD := fun a m => (hD a m).up ((dvd_mul_right D₁ (2 ^ M)).trans (dvd_pow_self _ one_ne_zero)) (pow_pos p0 1)
  have idealSubmoduleDef := fun a => deg_prop_lem_6 (R := R) (t := t) (y := f a) p0 (dvd_mul_left _ _) (fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩))
    fun w l => hD _ (.inr ⟨a, w, l, rfl⟩)
  obtain ⟨P, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := card_coeff_exists_of_mvpoly_poly_lem K (fun a e ν w l => (idealSubmoduleDef a e ν w l).1) ⟨p1, rfl, core_arithmetic_ne_zero_lem_70⟩ matrix_linear_le_lem_512
  rw [hn] at witt_subspace_eq_lem_336
  have complexAnalyticDef_38 : 2 ≤ M + H + j + d + 2 := by omega
  have y := (hc _ complexAnalyticDef_38).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c n))
  have d0 := Nat.mul_le_mul (Nat.le_add_left n c) p2
  have d1 : n * p.natDegree ≤ n * (M + H + j + d + 2) := Nat.mul_le_mul_left _ (by omega)
  have d2 := Nat.mul_le_mul (show j ≤ M + H + j + d + 2 by omega) d1
  have e1 : D₁ * 2 ^ M ≤ 2 ^ (3 * (M + H + j + d + 2)) := (Nat.mul_le_mul_right _ D1).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  beta_reduce at y
  generalize n * p.natDegree = D at witt_subspace_eq_lem_336 d0 d1 d2
  generalize M + H + j + d + 2 = W at y d1 d2 e1 ⊢
  have c1 : (primeDef_258 r j D).card ≤ m W := by
    rw [hm]; exact log_height_exp_card_exists_lem.trans (Nat.mul_le_mul d1 (Nat.pow_le_pow_left (Nat.succ_le_succ d2) r))
  obtain ⟨Δ, X, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := matrix_linear_le_lem_2338 _ (ι × {w : List (Fin N) // w.length ≤ M}) (primeDef_258 r j D)
    (fun a i => R.mvpoly_poly_ideal_eq_zero_lem_10 a.2 (prod_eq_lem_2 t i.2 * f a.1 ^ i.1)) (fun a => R.mvpoly_poly_ideal_eq_zero_lem_10 a.2 (f a.1 ^ D)) _ _ _ _ (fun i => (P.coeff i.1).coeff i.2)
    (pow_pos p0 (2 * (n * W) + 2 * (W * (n * W)))) ((Nat.pow_le_pow_left e1 _).trans_eq (pow_mul _ _ _).symm) c1 rfl
    (fun a => ⟨by simpa using (idealSubmoduleDef a.1 D 0 _ a.2.2).le p0 (by rw [map_zero]; omega), fun i k => (idealSubmoduleDef a.1 _ _ _ a.2.2).le p0 (by
      have := (card_deg_iff_lem.1 k).2.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have := (card_deg_iff_lem.1 k).1
      omega)⟩) (fun i => core_arithmetic_exists_lem_182 _ _) fun a => by
      have := matrix_linear_ne_zero_lem_334 a.1 _ a.2.2
      rw [witt_subspace_eq_lem_336.eq, poly_sum_mem_lem_10] at this
      exact this
  generalize (2 * m W + 2 * (c₀ + 2 * (3 * W * (2 * (n * W) + 2 * (W * (n * W)))))) * (m W + 1) = v at y core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916
  have k := poly_eq_lem_352 (j := j) (D := D) fun i => (Δ : ℤ) ^ (D - (i.1 + 1)) * X i
  refine ⟨Δ, _, x1, ⟨k.1, k.2.1.trans_le (by omega), poly_coeff_prop_of_card_abs_lem (v := v * (n * W + 1)) (fun i l => ?_) (by omega) (by omega)⟩,
    k.2.1.trans_le d0, k.log_height_finrank_le_lem, fun a w l => mul_left_cancel₀ (Nat.cast_ne_zero.2 x1.ne' : (Δ : ℂ) ≠ 0) ?_⟩
  · rw [abs_mul, abs_pow, Nat.abs_cast, pow_mul, pow_succ]
    exact mul_le_mul ((pow_le_pow_left₀ Δ.cast_nonneg (by exact_mod_cast core_arithmetic_le_lem_5742) _).trans (pow_le_pow_right₀
      (one_le_pow₀ one_le_two) (by omega))) (core_arithmetic_le_lem_5916 i l) (abs_nonneg _) (by positivity)
  have s : ∀ (g : A) e, R.mvpoly_poly_ideal_eq_zero_lem_10 w (g * ((Δ : A) * f a) ^ e) = Δ ^ e * R.mvpoly_poly_ideal_eq_zero_lem_10 w (g * f a ^ e) := fun g e => by
    rw [← map_natCast (algebraMap ℂ A), ← Algebra.smul_def, smul_pow, mul_smul_comm, exp_norm_sum_eq_lem, _root_.map_smul, ← exp_norm_sum_eq_lem, smul_eq_mul]
  have core_arithmetic_le_lem_2382 : Δ * R.mvpoly_poly_ideal_eq_zero_lem_10 w (f a ^ D) + ∑ i ∈ primeDef_258 r j D, X i * R.mvpoly_poly_ideal_eq_zero_lem_10 w (prod_eq_lem_2 t i.2 * f a ^ i.1) = 0 := core_arithmetic_le_lem_306 (a, ⟨w, l⟩)
  rw [RingHom.ext_int (Int.castRingHom A) ((algebraMap ℂ A).comp (Int.castRingHom ℂ)), poly_sum_mem_lem_10, mul_zero, ← mul_zero ((Δ : ℂ) ^ D),
    ← core_arithmetic_le_lem_2382, ← one_mul ((_ * f a) ^ D), s, one_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, mul_left_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i k => ?_)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show i.1 + 1 ≤ D from (card_deg_iff_lem.1 k).1)
  rw [s, Nat.add_sub_cancel_left, eq_intCast]
  push_cast
  ring
end PureShimura.ArtinGaloisNs2080.PolynomialRingsNs1260
