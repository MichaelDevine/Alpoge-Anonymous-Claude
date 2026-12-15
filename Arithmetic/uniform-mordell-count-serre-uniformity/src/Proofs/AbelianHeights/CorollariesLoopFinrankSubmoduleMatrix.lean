module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998
public import Proofs.AbelianHeights.CorollariesLocalArtinGaloisLe
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart58
public import Proofs.AbelianHeights.CorollariesNodeAbelianHeightsEq

@[expose] public section

namespace Corollaries
namespace AbelianHeightsLoopNs2
open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def finrankSubmoduleMatrixDef {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem abelian_heights_eq_of_prime_zmod_lem_16 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem abelian_heights_eq_of_prime_zmod_lem_22 {p : ℕ} [Fact p.Prime] {a b : Fin 2 → ZMod p} (h : finrankSubmoduleMatrixDef a b ≠ 0)
    (x : Fin 2 → ZMod p) :
    x = (finrankSubmoduleMatrixDef x b / finrankSubmoduleMatrixDef a b) • a + (finrankSubmoduleMatrixDef a x / finrankSubmoduleMatrixDef a b) • b := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  fin_cases i <;> simp [finrankSubmoduleMatrixDef] <;> ring

private theorem zmod_eq_of_prime_lem_86 {p : ℕ} [Fact p.Prime] {a y : Fin 2 → ZMod p} (ha : a ≠ 0)
    (h : finrankSubmoduleMatrixDef a y = 0) : ∃ μ : ZMod p, y = μ • a := by
  unfold finrankSubmoduleMatrixDef at h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
    refine ⟨y 1 / a 1, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨y 0 / a 0, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination h

private theorem det_eq_of_matrix_zmod_lem_2 {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (matrix_linear_mem_lem_1702 : J.trace = 0) (x : Fin 2 → ZMod p) : (x ᵥ* J) ᵥ* J = (-J.det) • x := by
  rw [Matrix.trace_fin_two] at matrix_linear_mem_lem_1702
  funext i; fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 1 * J 1 0 + x 0 * J 0 0) * matrix_linear_mem_lem_1702
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 0 * J 0 1 + x 1 * J 1 1) * matrix_linear_mem_lem_1702

private theorem abelian_heights_ne_zero_of_matrix_prime_lem {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {x : Fin 2 → ZMod p} (hx : x ≠ 0) : finrankSubmoduleMatrixDef x (x ᵥ* J) ≠ 0 := by
  intro h
  obtain ⟨μ, hμ⟩ := zmod_eq_of_prime_lem_86 hx h
  have h2 := det_eq_of_matrix_zmod_lem_2 J matrix_eq_zero_lem_168.1 x
  rw [hμ, Matrix.smul_vecMul, hμ, smul_smul] at h2
  have h3 : (μ * μ + J.det) • x = 0 := by
    rw [add_smul, h2]; simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact matrix_eq_zero_lem_168.2 μ (by linear_combination h4)
  · exact hx h4

private theorem det_eq_of_matrix_zmod_lem_10 {p : ℕ} (x y : Fin 2 → ZMod p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    finrankSubmoduleMatrixDef (x ᵥ* M) (y ᵥ* M) = finrankSubmoduleMatrixDef x y * M.det := by
  simp [finrankSubmoduleMatrixDef, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem zmod_ne_zero_of_prime_inj_lem {p : ℕ} [Fact p.Prime] (h : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hinj : Function.Injective h) : ∃ δ : ZMod p, δ ≠ 0 ∧ ∀ x y, finrankSubmoduleMatrixDef (h x) (h y) = δ * finrankSubmoduleMatrixDef x y := by
  set e₀ : Fin 2 → ZMod p := ![1, 0]
  set e₁ : Fin 2 → ZMod p := ![0, 1]
  have hx : ∀ x : Fin 2 → ZMod p, h x = x 0 • h e₀ + x 1 • h e₁ := by
    intro x
    have : x = x 0 • e₀ + x 1 • e₁ := by funext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [this]
    rw [map_add, abelian_heights_eq_of_prime_zmod_lem_16, abelian_heights_eq_of_prime_zmod_lem_16]
  refine ⟨finrankSubmoduleMatrixDef (h e₀) (h e₁), ?_, ?_⟩
  · intro h0
    have coeff_ne_zero_of_val_lem : h e₀ ≠ 0 := by
      intro h1
      have := hinj (h1.trans (map_zero h).symm)
      have := congrFun this 0
      simp [e₀] at this
    obtain ⟨μ, hμ⟩ := zmod_eq_of_prime_lem_86 coeff_ne_zero_of_val_lem h0
    rw [← abelian_heights_eq_of_prime_zmod_lem_16] at hμ
    have := congrFun (hinj hμ) 1
    simp [e₀, e₁] at this
  · intro x y
    rw [hx x, hx y]
    simp only [finrankSubmoduleMatrixDef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem abelian_heights_eq_of_matrix_prime_lem_4 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (s : ℤˣ)
    (h_step_hyp_26212 : ∀ a, f (a ᵥ* J) = (s : ℤ) • (f a ᵥ* J)) (S : AddSubgroup (Fin 2 → ZMod p)) (hS : S ≠ ⊤)
    (artin_galois_exists_lem_314 : ∀ a ∈ S, f a ∈ S) (matrix_linear_eq_lem_7668 : ∀ a, f a - a ∈ S ∨ f a + a ∈ S) (t : ZMod p)
    (ht : ∀ a b, finrankSubmoduleMatrixDef (f a) (f b) = t * finrankSubmoduleMatrixDef a b) : t = 1 ∨ t = -1 := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (k : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → k • a ∈ S := by
    intro k a ha
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha n
  have htop : ∀ a b, a ∈ S → b ∈ S → finrankSubmoduleMatrixDef a b = 0 := by
    intro a b ha hb
    by_contra h
    apply hS
    rw [eq_top_iff]
    intro x _
    rw [abelian_heights_eq_of_prime_zmod_lem_22 h x]
    exact S.add_mem (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ ha) (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ _ hb)
  obtain ⟨c, hc, μ, hμ, h_step_hyp_14332⟩ : ∃ c : Fin 2 → ZMod p, c ≠ 0 ∧ ∃ μ : ZMod p, f c = μ • c ∧
      ∀ k : ZMod p, k • (c ᵥ* J) ∈ S → k = 0 := by
    by_cases hS0 : ∃ c ∈ S, c ≠ 0
    · obtain ⟨c, h_mem_hyp_1054, hc⟩ := hS0
      obtain ⟨μ, hμ⟩ := zmod_eq_of_prime_lem_86 hc (htop c (f c) h_mem_hyp_1054 (artin_galois_exists_lem_314 c h_mem_hyp_1054))
      refine ⟨c, hc, μ, hμ, fun k hk => ?_⟩
      by_contra core_arithmetic_exists_lem_758
      have : c ᵥ* J ∈ S := by
        have := polynomial_rings_eq_of_mvpoly_poly_lem_560 k⁻¹ _ hk
        rwa [smul_smul, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_smul] at this
      exact abelian_heights_ne_zero_of_matrix_prime_lem matrix_eq_zero_lem_168 hc (htop c _ h_mem_hyp_1054 this)
    · push Not at hS0
      have hc : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have hd : (![1, 0] : Fin 2 → ZMod p) ᵥ* J ≠ 0 := by
        intro h; apply abelian_heights_ne_zero_of_matrix_prime_lem matrix_eq_zero_lem_168 hc; rw [h]; simp [finrankSubmoduleMatrixDef]
      refine ⟨![1, 0], hc, ?_⟩
      rcases matrix_linear_eq_lem_7668 ![1, 0] with h | h
      · refine ⟨1, ?_, ?_⟩
        · have := hS0 _ h; rw [one_smul]; exact sub_eq_zero.mp this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
      · refine ⟨-1, ?_, ?_⟩
        · have := hS0 _ h; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
  set d := c ᵥ* J with hd
  set σ : ZMod p := ((s : ℤ) : ZMod p) * μ
  have hfd : f d = σ • d := by
    rw [hd, h_step_hyp_26212, hμ, Matrix.smul_vecMul, ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul]
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases matrix_linear_eq_lem_7668 d with h | h
    · left
      have : (σ - 1) • d ∈ S := by rwa [sub_smul, one_smul, ← hfd]
      exact sub_eq_zero.mp (h_step_hyp_14332 _ this)
    · right
      have : (σ + 1) • d ∈ S := by rwa [add_smul, one_smul, ← hfd]
      exact eq_neg_of_add_eq_zero_left (h_step_hyp_14332 _ this)
  have hcd := abelian_heights_ne_zero_of_matrix_prime_lem matrix_eq_zero_lem_168 hc
  have htμ : t = μ * σ := by
    have := ht c d
    rw [hμ, hfd] at this
    unfold finrankSubmoduleMatrixDef at this hcd
    simp only [Pi.smul_apply, smul_eq_mul] at this
    apply mul_right_cancel₀ hcd
    linear_combination -this
  have det_eq_lem_132 : ((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p) = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have h_le_hyp_15306 : μ * μ = 1 := by
    have : σ * σ = (((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p)) * (μ * μ) := by simp only [σ]; ring
    rw [det_eq_lem_132, one_mul, hσ2] at this; exact this.symm
  have : t = (s : ℤ) := by
    rw [htμ]; simp only [σ]; linear_combination ((s : ℤ) : ZMod p) * h_le_hyp_15306
  rcases Int.units_eq_one_or s with h | h <;> simp [h] at this <;> simp [this]


private theorem det_eq_of_matrix_zmod_lem_12 {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    finrankSubmoduleMatrixDef (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * finrankSubmoduleMatrixDef x y * M.det := by
  simp [finrankSubmoduleMatrixDef, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem convex_measure_prop_lem_20 {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem abelian_heights_exists_of_prime_lem_4 (p : ℕ) (hp : p.Prime) (h_le_hyp_11598 : 20 ≤ p) :
    ∃ n s k, IsPrimeZmodDvdPred p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold IsPrimeZmodDvdPred
  have h_dvd_hyp_98 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h_eq_hyp_9622 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h_eq_hyp_9622 with h_eq_hyp_9622 | h_eq_hyp_9622
  · rcases h_dvd_hyp_98 with h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases h_dvd_hyp_98 with h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (ArtinGaloisNs1126 : WeierstrassCurve K)

private theorem abelian_heights_le_lem_350 (h : IsAbelianHeightsNeZeroPred68 v ArtinGaloisNs1126) : abelianHeightsDef_714 v ArtinGaloisNs1126 0 = 1 := by
  have : √(v ArtinGaloisNs1126.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [abelianHeightsDef_714, this]

private theorem abelian_heights_le_lem_1164 (h : IsAbelianHeightsNeZeroPred68 v ArtinGaloisNs1126) (P : ArtinGaloisNs1126.toAffine.Point) :
    √(v ArtinGaloisNs1126.b₈) ≤ abelianHeightsDef_714 v ArtinGaloisNs1126 P ∧ abelianHeightsDef_714 v ArtinGaloisNs1126 P ≤ 1 ∧ 0 < abelianHeightsDef_714 v ArtinGaloisNs1126 P := by
  have h_dvd_hyp_98 : 0 < v ArtinGaloisNs1126.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v ArtinGaloisNs1126.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr h_dvd_hyp_98).trans_le (le_max_right _ _)

variable (hL : AbelianHeightsStruct120) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (h : IsAbelianHeightsNeZeroPred68 v ArtinGaloisNs1126)
include hL core_arithmetic_eq_lem_15176 h

private theorem abelian_heights_eq_lem_2522 (P Q : ArtinGaloisNs1126.toAffine.Point) (hQ : abelianHeightsDef_714 v ArtinGaloisNs1126 Q = 1) :
    abelianHeightsDef_714 v ArtinGaloisNs1126 (P + Q) = abelianHeightsDef_714 v ArtinGaloisNs1126 P := by
  obtain ⟨hs, hs1, hs0⟩ := abelian_heights_le_lem_1164 v ArtinGaloisNs1126 h P
  have h_step_hyp_28838 := hL K v ArtinGaloisNs1126 core_arithmetic_eq_lem_15176 h P Q _ 1 rfl hQ.symm
  have h_dvd_hyp_98 : v ArtinGaloisNs1126.b₈ / (abelianHeightsDef_714 v ArtinGaloisNs1126 P * 1) ≤ abelianHeightsDef_714 v ArtinGaloisNs1126 P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left h_dvd_hyp_98, mul_one] at h_step_hyp_28838
  have hm : abelianHeightsDef_714 v ArtinGaloisNs1126 (P + Q) ∈
      ({abelianHeightsDef_714 v ArtinGaloisNs1126 (P + Q), abelianHeightsDef_714 v ArtinGaloisNs1126 (P - Q)} : Multiset ℝ) := by simp
  rw [h_step_hyp_28838] at hm
  simpa using hm

private theorem abelian_heights_eq_lem_1612 (Q : ArtinGaloisNs1126.toAffine.Point) :
    abelianHeightsDef_714 v ArtinGaloisNs1126 (-Q) = abelianHeightsDef_714 v ArtinGaloisNs1126 Q := by
  obtain ⟨hs, hs1, hs0⟩ := abelian_heights_le_lem_1164 v ArtinGaloisNs1126 h Q
  have h_step_hyp_28838 := hL K v ArtinGaloisNs1126 core_arithmetic_eq_lem_15176 h 0 Q 1 _ (abelian_heights_le_lem_350 v ArtinGaloisNs1126 h).symm rfl
  have h_dvd_hyp_98 : v ArtinGaloisNs1126.b₈ / (1 * abelianHeightsDef_714 v ArtinGaloisNs1126 Q) ≤ 1 * abelianHeightsDef_714 v ArtinGaloisNs1126 Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left h_dvd_hyp_98, one_mul] at h_step_hyp_28838
  have hm : abelianHeightsDef_714 v ArtinGaloisNs1126 (0 - Q) ∈
      ({abelianHeightsDef_714 v ArtinGaloisNs1126 (0 + Q), abelianHeightsDef_714 v ArtinGaloisNs1126 (0 - Q)} : Multiset ℝ) := by simp
  rw [h_step_hyp_28838] at hm
  simpa using hm

private theorem abelian_heights_eq_lem_452 (P Q : ArtinGaloisNs1126.toAffine.Point) (hPQ : abelianHeightsDef_714 v ArtinGaloisNs1126 P = abelianHeightsDef_714 v ArtinGaloisNs1126 Q) :
    abelianHeightsDef_714 v ArtinGaloisNs1126 (P + Q) = 1 ∨ abelianHeightsDef_714 v ArtinGaloisNs1126 (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := abelian_heights_le_lem_1164 v ArtinGaloisNs1126 h P
  have h_step_hyp_28838 := hL K v ArtinGaloisNs1126 core_arithmetic_eq_lem_15176 h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at h_step_hyp_28838
  have hm : (1 : ℝ) ∈ ({1, max (abelianHeightsDef_714 v ArtinGaloisNs1126 P * abelianHeightsDef_714 v ArtinGaloisNs1126 P)
      (v ArtinGaloisNs1126.b₈ / (abelianHeightsDef_714 v ArtinGaloisNs1126 P * abelianHeightsDef_714 v ArtinGaloisNs1126 P))} : Multiset ℝ) := by simp
  rw [← h_step_hyp_28838] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem abelian_heights_eq_lem_368 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W) :
    (schemesCurvesDef_452 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : SchemesCurvesStruct92 W) = 0 from rfl, map_zero]
    simp
  | some h => simp [schemesCurvesDef_452, WeierstrassCurve.Affine.Point.map_some]

end AbelianHeightsLoopNs2

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

open AbelianHeightsLoopNs2 in
theorem prime_eq_lem_104 : AbelianHeightsLoopNs2 := by
  intro hL h_step_hyp_10878 h_step_hyp_44922 h_eq_hyp_8870 h_step_hyp_15340 h_step_hyp_36902 hMod F _ _ W p w hΔ hp h_le_hyp_12504 hd hN hw
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_lt_hyp_824 : 0 < valPrimeSpectrumDef_6 w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold valPrimeSpectrumDef_6; omega
  have hp1 : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith [hp.one_lt]
  by_cases hj : 0 ≤ valPrimeSpectrumDef_6 w (jInv W)
  · nlinarith
  push Not at hj
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_31844, h_sum_eq_zero_hyp⟩ := AbelianHeightsLocalNs.artin_galois_ne_of_prime_spectrum_ideal_norm_lem_2 w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with h_step_hyp_57466
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [h_step_hyp_57466]; exact_mod_cast this
  have hj0 : jInv W ≠ 0 := by
    intro h; rw [h] at hj; simp [valPrimeSpectrumDef_6] at hj
  have h_eq_zero_hyp_56 : v (algebraMap F _ (jInv W)) = N ^ (-valPrimeSpectrumDef_6 w (jInv W)) := h_step_hyp_31844 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-valPrimeSpectrumDef_6 w (p : F)) := by
    rw [← h_step_hyp_31844 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have h_lt_hyp_536 : 1 < v (algebraMap F _ (jInv W)) := by rw [h_eq_zero_hyp_56]; exact one_lt_zpow₀ hN1 (by omega)
  by_contra hcon
  push Not at hcon
  obtain ⟨CoreArithmeticNs2152, core_arithmetic_eq_lem_20322, r, h_le_hyp_10234, hu2, coreArithmeticDef_2740, h_mvpoly_poly_hyp_140, e, he⟩ := AbelianHeightsNodeNs2.abelian_heights_exists_lem_34 h_step_hyp_10878 v core_arithmetic_eq_lem_15176 W hΔ h_lt_hyp_536
  have hoff : ∃ T : SchemesCurvesStruct92 CoreArithmeticNs2152, p • T = 0 ∧
      abelianHeightsDef_714 v (CoreArithmeticNs2152.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    have h := AbelianHeightsNs244.abelian_heights_le_of_prime_lem_12 h_step_hyp_44922 v core_arithmetic_eq_lem_15176 CoreArithmeticNs2152 h_le_hyp_10234 coreArithmeticDef_2740 p (by omega) core_arithmetic_eq_lem_7230
    have h_val_hyp_224 : v (algebraMap F (AlgebraicClosure F) CoreArithmeticNs2152.Δ) = N ^ (valPrimeSpectrumDef_6 w (jInv W)) := by
      rw [eq_inv_of_mul_eq_one_left h_mvpoly_poly_hyp_140, h_eq_zero_hyp_56, _root_.zpow_neg, inv_inv]
    rw [hvp, h_val_hyp_224, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    nlinarith
  obtain ⟨MatrixLinearNs2180, h_step_hyp_8242, val_fld_2864⟩ := hoff
  set ArtinGaloisNs1126 := CoreArithmeticNs2152.baseChange (AlgebraicClosure F) with h_step_hyp_59764
  have hx : ∀ X : SchemesCurvesStruct92 W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ core_arithmetic_eq_lem_20322 := by
    intro X hX
    have h := he (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) core_arithmetic_eq_lem_20322 ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (schemesCurvesDef_452 W σ P)) = abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have h_step_hyp_49362 : schemesCurvesDef_452 W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [schemesCurvesDef_452, WeierstrassCurve.Affine.Point.map_some] at h
    have h_step_hyp_43982 : (e.symm (schemesCurvesDef_452 W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ h_step_hyp_49362, hx _ hP, abelian_heights_eq_lem_368, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold abelianHeightsDef_714
    rw [h_step_hyp_43982, hσ]
  obtain ⟨coreArithmeticDef_782, J, h_le_hyp_5800, matrix_eq_zero_lem_168, hcomm⟩ := hN
  obtain ⟨n, s, k, h_step_hyp_8866⟩ := abelian_heights_exists_of_prime_lem_4 p hp h_le_hyp_12504
  obtain ⟨κ, hκ⟩ := h_step_hyp_15340 n h_step_hyp_8866.1
  obtain ⟨ρ, hρ⟩ := h_step_hyp_36902 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, absDef_164, -⟩ := hMod _ _ hc
  obtain ⟨eg, linear_recurrence_eq_lem_96, ζ, hbg, -, hζ, hact⟩ := h_eq_hyp_8870 F W p n s k κ ρ ι τ μ hΔ (by omega) h_step_hyp_8866 hκ hρ absDef_164
  have h_step_hyp_40630 : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  have hpm1 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      σ ζ = ζ ∨ σ ζ * ζ = 1 := by
    intro σ hσ
    obtain ⟨t, g, h_step_hyp_28446, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := convex_measure_prop_lem_20 coreArithmeticDef_782 h_le_hyp_5800.1 h_le_hyp_5800.2 coreArithmeticDef_782 (schemesCurvesDef_452 W σ)
    obtain ⟨h, hh⟩ := convex_measure_prop_lem_20 eg hbg.1 hbg.2 coreArithmeticDef_782 (AddMonoidHom.id _)
    have h_inj_hyp_266 : Function.Injective h := fun a b hab => h_le_hyp_5800.1 (by
      have h1 := hh a; have h2 := hh b; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2, hab])
    obtain ⟨δ, hδ, h_step_hyp_16040⟩ := zmod_ne_zero_of_prime_inj_lem h h_inj_hyp_266
    have hhf : ∀ a, h (f a) = ![h a 0, t * h a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      have h1 := hh (f a); have h2 := hh a; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [h1, hf, ← h2, hg]
    have ht : ∀ a b, finrankSubmoduleMatrixDef (f a) (f b) = t * finrankSubmoduleMatrixDef a b := by
      intro a b
      have h1 := h_step_hyp_16040 (f a) (f b)
      rw [hhf, hhf, det_eq_of_matrix_zmod_lem_12, h_step_hyp_16040 a b, Matrix.SpecialLinearGroup.det_coe, mul_one] at h1
      apply mul_left_cancel₀ hδ
      linear_combination -h1
    obtain ⟨sg, hsg⟩ := hcomm σ
    have h_step_hyp_26212 : ∀ a, f (a ᵥ* J) = (sg : ℤ) • (f a ᵥ* J) := by
      intro a
      apply h_le_hyp_5800.1
      rw [hf, map_zsmul]
      exact hsg a (f a) (hf a).symm
    let S : AddSubgroup (Fin 2 → ZMod p) :=
      { carrier := {a | abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (coreArithmeticDef_782 a)) = 1}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at *
          rw [abelian_heights_eq_lem_2522 v ArtinGaloisNs1126 hL core_arithmetic_eq_lem_15176 coreArithmeticDef_2740 _ _ hb, ha]
        zero_mem' := by simp [abelian_heights_le_lem_350 v ArtinGaloisNs1126 coreArithmeticDef_2740]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq, map_neg] at *
          rw [abelian_heights_eq_lem_1612 v ArtinGaloisNs1126 hL core_arithmetic_eq_lem_15176 coreArithmeticDef_2740, ha] }
    have h_mem_hyp_3954 : ∀ a, a ∈ S ↔ abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (coreArithmeticDef_782 a)) = 1 := fun a => Iff.rfl
    have hS : S ≠ ⊤ := by
      obtain ⟨a, ha⟩ := h_le_hyp_5800.2 (e MatrixLinearNs2180) (by rw [← map_nsmul, h_step_hyp_8242, map_zero])
      intro htop
      have : a ∈ S := htop ▸ AddSubgroup.mem_top a
      rw [h_mem_hyp_3954, ha, e.symm_apply_apply] at this
      exact val_fld_2864 this
    have artin_galois_exists_lem_314 : ∀ a ∈ S, f a ∈ S := by
      intro a ha
      rw [h_mem_hyp_3954] at ha ⊢
      rw [hf, hinv σ hσ, ha]
    have matrix_linear_eq_lem_7668 : ∀ a, f a - a ∈ S ∨ f a + a ∈ S := by
      intro a
      have heq : abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (coreArithmeticDef_782 (f a))) = abelianHeightsDef_714 v ArtinGaloisNs1126 (e.symm (coreArithmeticDef_782 a)) := by
        rw [hf, hinv σ hσ]
      rcases abelian_heights_eq_lem_452 v ArtinGaloisNs1126 hL core_arithmetic_eq_lem_15176 coreArithmeticDef_2740 _ _ heq with h1 | h1
      · right; rw [h_mem_hyp_3954, map_add, map_add]; exact h1
      · left; rw [h_mem_hyp_3954, map_sub, map_sub]; exact h1
    rcases abelian_heights_eq_of_matrix_prime_lem_4 matrix_eq_zero_lem_168 f sg h_step_hyp_26212 S hS artin_galois_exists_lem_314 matrix_linear_eq_lem_7668 t ht with rfl | rfl
    · left; rw [h_step_hyp_28446, ZMod.val_one, pow_one]
    · right
      rw [h_step_hyp_28446, ← pow_succ]
      have hdvd : p ∣ (-1 : ZMod p).val + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [ZMod.natCast_val, ZMod.cast_id', id]
        ring
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, h_step_hyp_40630, one_pow]
  have h1 := h_sum_eq_zero_hyp ζ h_step_hyp_40630 hζ1 hpm1
  have h2 := AbelianHeightsLocalNs.finrank_le_of_prime_spectrum_prime_lem_6 w p hp
  omega

end Corollaries
