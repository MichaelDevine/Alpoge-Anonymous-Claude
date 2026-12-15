import Proofs.ArtinGalois.SharpFormLogPrimeEq

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs
open AbcStatement (tower)

namespace PolynomialRingsNs980

theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem abelian_heights_le_lem_18 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self (n := L)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := L)).le)

theorem artin_galois_prop_lem_30 {K ι : Type} [Field K] [CharZero K] {τ : ι → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, AlgOfSize g τ f) :
    IsTranscendenceBasis ℚ τ := by
  refine hτ.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f => ?_⟩
  obtain ⟨g, H, hH, -, hz⟩ := h f
  by_contra hf
  have hi := (hτ.option_iff_transcendental f).2 hf
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hi (by rw [MvPolynomial.aeval_map_algebraMap, hz, map_zero])
  exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    (by rw [h0, map_zero]))

theorem abs_le_lem_20 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}
    (𝒜 : V.MatrixLinearNs52 q s) : V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

theorem polynomial_rings_prop_lem_262 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}
    (𝒜 : V.MatrixLinearNs52 q s) {x : V.X} {i : Fin (q + 1)} (hx : x ∈ (𝒜.U i).1) (j : Fin s) :
    PolynomialRingsNs314 x (𝒜.t i j) :=
  (𝒜.mvpolyPolyDef_1202 i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem polynomial_rings_dvd_of_abs_lem (m : ℕ) : ∀ k : ℕ, m.factorial ^ k ∣ (k * m).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul_right (polynomial_rings_dvd_of_abs_lem m k) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem core_arithmetic_dvd_lem_88 {S M : ℕ} (h : S * 2 ^ S ≤ M) :
    ((IsLogPrimeEqPred 1 S : ℕ+) : ℕ) ∣ ((factorial_2 M : ℕ+) : ℕ) := by
  rw [IsLogPrimeEqPred, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
  exact (polynomial_rings_dvd_of_abs_lem _ S).trans (Nat.factorial_dvd_factorial h)

theorem witt_subspace_le_lem_860 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
    {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => N'.ne_zero (by rw [hc, h₀, mul_zero])
  have hN : N' = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem abs_le_lem_308 {y : ℕ} (hy : 2 ≤ y) : y + 2 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

theorem polynomial_rings_le_lem_1072 (g : ℕ) :
    g + 1 + sumDef_256 (g + 1) 5 + 1 ≤ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5) := by
  have hc : sumDef_256 (g + 1) 5 = 10 ^ 15 * (g + 2) ^ 5 := by simp only [sumDef_256]; ring
  have h₁ : (g + 2) ^ 5 ≤ 32 * (g + 1) ^ 5 :=
    calc (g + 2) ^ 5 ≤ (2 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * (g + 1) ^ 5 := by ring
  have h₂ : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  set y := 10 ^ 16 * (g + 1) ^ 5 with hy
  have h₃ : g + 1 + sumDef_256 (g + 1) 5 + 1 ≤ 4 * y := by
    rw [hc, hy]; nlinarith
  have h₄ : 2 ≤ y := by
    rw [hy]; nlinarith
  have h₅ : 4 * y < 2 ^ (y + 2) :=
    calc 4 * y < 4 * 2 ^ y := by have := Nat.lt_two_pow_self (n := y); omega
      _ = 2 ^ (y + 2) := by rw [pow_add]; norm_num [mul_comm]
  exact h₃.trans (h₅.le.trans (Nat.pow_le_pow_right (by norm_num) (abs_le_lem_308 h₄)))

theorem polynomial_rings_le_lem_1428 (g : ℕ) :
    size (g + 1 + sumDef_256 (g + 1) 5) * 2 ^ size (g + 1 + sumDef_256 (g + 1) 5) ≤ fiveExponentials g := by
  set m := g + 1 + sumDef_256 (g + 1) 5
  have hm := polynomial_rings_le_lem_1072 g
  have h₁ : size m * 2 ^ size m ≤ 2 ^ (2 * size m) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := size m)).le
  have h₂ : 2 * size m ≤ 2 ^ 2 ^ (m + 1) := by
    have h := Nat.one_le_two_pow (n := m)
    calc 2 * size m = 2 ^ (2 ^ m + 1) := by rw [size, pow_succ']
      _ ≤ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)
  have h₃ : size m * 2 ^ size m ≤ 2 ^ 2 ^ 2 ^ (m + 1) :=
    h₁.trans (Nat.pow_le_pow_right (by norm_num) h₂)
  refine h₃.trans ?_
  change _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) hm))

end PolynomialRingsNs980

open PolynomialRingsNs980 in
theorem polynomial_rings_eq_lem_5688 : PolynomialRingsNs980 := by
  intro hL hD hP hA hB g k _ _ V q s 𝒜 hsize F _ _ _ P h_eq_hyp_6392
  obtain ⟨z, h_step_hyp_8818, h_mem_hyp_1534, hloc, h_eq_hyp_7502⟩ := hP k V F P
  obtain ⟨hτ, deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := hD k V 𝒜.τ 𝒜.independent
  have hreg : ∀ i j, 𝒜.t i j ∈ z.A := fun i j => (h_mem_hyp_1534 _).2 (polynomial_rings_prop_lem_262 𝒜 (h_eq_hyp_6392 i) j)
  let 𝒢 : Germ F :=
    { K := V.K
      s := V.dim
      T := 𝒜.τ
      basis := artin_galois_prop_lem_30 𝒜.independent hτ
      D := fun i => deriv_sum_eq_of_coeff_lem i
      dual := fun i j => by
        rw [diff_deriv_eq_lem_12]
        rcases eq_or_ne i j with rfl | h
        · simp
        · simp [h, h.symm]
      z := z
      isLocal := hloc
      mvpoly_poly_exists_lem_126 := h_eq_hyp_7502
      mem := fun i => hreg 0 (𝒜.base i) }
  have hdim : V.dim ≤ s := abs_le_lem_20 𝒜
  have hqs : q + s ≤ g := hsize.1
  have hS := polynomial_rings_le_lem_1428 g
  have log_height_finrank_log_le_lem_8 : size (g + 1 + sumDef_256 (g + 1) 5) ≤ fiveExponentials g :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hS
  by_cases hR : 𝒢.SchemesCurvesNs180 (g + 1) 2 (g + 1) 1
  · right
    intro w i h_step_hyp_7160 j
    have h_eq_hyp_6796 : ∀ i j, 𝒢.MatrixLinearNs2330 2 (g + 1) (𝒜.t i j) := fun i j => by
      obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hsize.2 i j
      have hg : g ≤ size (g + 1) := (Nat.le_succ g).trans (abelian_heights_le_lem_18 _)
      exact ⟨hreg i j, H, hH,
        ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩
    obtain ⟨i₀, hi₀⟩ := hB F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t hR (by omega)
      (fun i j => ⟨𝒜.ne_zero i j, h_eq_hyp_6796 i j⟩) (hA k V q s 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12).1 w
    have hB₁ : 1 ≤ w.bound (IsLogPrimeEqPred 1 (size (g + 1 + sumDef_256 (g + 1) 5))) := ((hL F).2.1 w _ 1).1
    refine (h_step_hyp_7160.2 i₀ (h_eq_hyp_6392 i₀) _ hB₁ (fun j => ?_) j).trans
      (witt_subspace_le_lem_860 hL w (core_arithmetic_dvd_lem_88 hS))
    rw [← h_step_hyp_8818]
    exact hi₀ j
  · left
    have hex : ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧
        WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs 2 (size (g + 1 + sumDef_256 (g + 1) 1)) H ∧
          MvPolynomial.aeval (z.val ∘ 𝒜.τ) H = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      push Not at coeff_ne_zero_of_val_lem
      exact hR ⟨show V.dim ≤ g + 1 by omega, le_rfl, le_rfl, fun H h₀ hs => coeff_ne_zero_of_val_lem H h₀ hs⟩
    obtain ⟨H, h₀, ⟨hd, hc⟩, hz⟩ := hex
    have hle : size (g + 1 + sumDef_256 (g + 1) 1) ≤ fiveExponentials g :=
      (polynomial_rings_le_lem_1326 (by
        have : sumDef_256 (g + 1) 1 ≤ sumDef_256 (g + 1) 5 := by
          unfold sumDef_256; exact Nat.pow_le_pow_right (by omega) (by norm_num)
        omega)).trans log_height_finrank_log_le_lem_8
    refine abelian_heights_prop_lem_178 hle ⟨H, h₀, ⟨hd, hc⟩, ?_⟩
    rw [← h_step_hyp_8818]
    exact hz

end Arithmetic2.V.SharpForm
