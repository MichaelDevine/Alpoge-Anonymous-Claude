module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt
public import Proofs.ArtinGalois.CurvesArtinGaloisSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

namespace ArtinGaloisRegularNs2
open ArtinGaloisNs1660

section Regular
variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem artin_galois_prop_of_sum_lem_70 [CharZero k] (h_sum_hyp_218 : WittSubspaceNs276) (𝓑 : CombinatoricsGraphNs10 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.Smooth2 := by
  intro a
  have ht : Transcendental k 𝓑.t := 𝓑.transcendental
  obtain ⟨l₀, j⟩ := a
  have matrix_linear_exists_lem_1318 : 𝓑.t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have h_finite_hyp_38 : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l₀ := by omega
  simp only [CombinatoricsGraphNs10.s]
  apply artin_galois_prop_of_submodule_abs_lem matrix_linear_exists_lem_1318
  · refine (h_sum_hyp_218 k K 𝓑.t _ ht h_finite_hyp_38).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hfin f hf
    have h := sum_eq_lem_1910 𝓑 (fun l => ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
      mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ _)⟩) l₀
    have he : 𝓑.t ^ (j : ℕ) * 𝓑.dual l₀ * ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
          mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (artin_galois_mem_of_mvpoly_poly_lem_90 _ _)⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [he, h]
    show 𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l₀) ∈ Algebra.adjoin k {𝓑.t}
    exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k 𝓑.t) _) (aeval_mem_adjoin_singleton k _)
  · have h_finite_hyp_200 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [artin_galois_eq_lem_688]; exact h_finite_hyp_38
    have hti : Transcendental k 𝓑.t⁻¹ := fun h => ht   (IsAlgebraic.inv_iff.1 h)
    refine (h_sum_hyp_218 k K 𝓑.t⁻¹ _ hti h_finite_hyp_200).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hinf f hf
    have hmem : ∀ l, -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l) ∈ k⟮𝓑.t⟯ := fun l =>
      have ht' : 𝓑.t ∈ k⟮𝓑.t⟯ := mem_adjoin_simple_self k _
      neg_mem (div_mem (mul_mem (mul_mem (pow_mem ht' _) (pow_mem ht' _))
        (artin_galois_eq_lem_688 (k := k) 𝓑.t ▸ artin_galois_mem_of_mvpoly_poly_lem_90 _ _)) (pow_mem ht' _))
    have h := sum_eq_lem_1910 𝓑 (fun l => ⟨_, hmem l⟩) l₀
    have he : -(𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l₀)) * ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨_, hmem l⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [artin_galois_eq_lem_688, he, h]
    show -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l₀) / 𝓑.t ^ 𝓑.d l₀) ∈ Algebra.adjoin k {𝓑.t⁻¹}
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    have hx := artin_galois_eq_lem_408 matrix_linear_exists_lem_1318 (aeval 𝓑.t⁻¹ (c l₀)) (j : ℕ) n
    rw [← hn] at hx
    rw [hx]
    exact neg_mem (mul_mem (aeval_mem_adjoin_singleton k _)
      (pow_mem (Algebra.self_mem_adjoin_singleton k _) _))

end Regular

section ConvexMeasureNs2232
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem log_height_le_lem_88 (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

private theorem sum_le_lem_770 (P : F[X][X]) : 0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _

omit [NumberField F] in
private theorem artin_galois_prop_lem_2202 {P : F[X][X]} {n n' : ℕ} (h : DegreeLe P n) (hn : n ≤ n') : DegreeLe P n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem artin_galois_prop_lem_2054 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  exact ⟨A, B, hB, artin_galois_prop_lem_2202 hA hg, h_step_hyp_16512.trans hg, fun i j => (h_step_hyp_20170 i j).trans hH,
    fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

private theorem abelian_heights_le_lem_56 {b b' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hb : b ≤ b') :
    (b : ℝ) * (1 + H) ≤ b' * (1 + H) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by linarith)

end ConvexMeasureNs2232

end ArtinGaloisRegularNs2

open ArtinGaloisRegularNs2

theorem artin_galois_eq_lem_10604 : IsArtinGaloisEqPred2258 := by
  intro h_step_hyp_7706 h_step_hyp_47216 h_eq_hyp_9320 h_step_hyp_26672 h_sum_hyp_218 _ G G' matrix_eq_zero_lem_168 hrep F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ IsPolyCoeffNatDegLePred6 hH
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have h_step_hyp_46212 : jump G g ≤ G' g := by simpa using matrix_eq_zero_lem_168.2 g
  obtain ⟨-, -, -, hmono, -, -, -, -, deriv_coeff_nat_deg_le_lem_6, -, -⟩ := h_eq_hyp_9320 G hG
  have h3 : G^[3] g ≤ jump G g :=
    (hmono 3 99 g g (by norm_num) le_rfl).trans (by simpa using deriv_coeff_nat_deg_le_lem_6 1 (by norm_num) g)
  have h_ne_zero_hyp_280 : 0 ≤ H := (sum_le_lem_770 P₀).trans hH
  obtain ⟨t, y, P, e, hP, h_step_hyp_18768, h_eq_hyp_6742, h_step_hyp_17424, he, ht₀, hy₀, h_step_hyp_7018, hinf⟩ :=
    h_step_hyp_7706 G hG F K P₀ t₀ y₀ g H hK hP₀ IsPolyCoeffNatDegLePred6 hH
  obtain ⟨𝓑, rfl, hfin, h_step_hyp_57044, hcard, hd, hbasis, htable⟩ :=
    h_step_hyp_47216 h_eq_hyp_9320 h_step_hyp_26672 h_sum_hyp_218 G hG hrep F K t y P e g H hK hP h_step_hyp_18768 h_eq_hyp_6742 h_step_hyp_17424 he h_ne_zero_hyp_280 h_step_hyp_7018 hinf
  have h_step_hyp_40434 : G^[3] g ≤ G' g := h3.trans h_step_hyp_46212
  have h_lt_hyp_1960 : ∀ {b : ℕ}, b ≤ G' g → (b : ℝ) * (1 + H) ≤ G' g * (1 + H) :=
    fun hb => abelian_heights_le_lem_56 h_ne_zero_hyp_280 hb
  refine ⟨𝓑, P, y, ⟨hK, hP, artin_galois_prop_lem_2202 h_eq_hyp_6742 h_step_hyp_40434, h_step_hyp_17424.trans (h_lt_hyp_1960 h_step_hyp_40434),
    artin_galois_prop_of_sum_lem_70 h_sum_hyp_218 𝓑 hfin h_step_hyp_57044, hfin, h_step_hyp_57044, hcard.trans h_step_hyp_46212, fun l => (hd l).trans h_step_hyp_46212,
    fun l => ⟨artin_galois_prop_lem_2054 (hbasis l).1 h_step_hyp_46212 (h_lt_hyp_1960 h_step_hyp_46212), artin_galois_prop_lem_2054 (hbasis l).2 h_step_hyp_46212 (h_lt_hyp_1960 h_step_hyp_46212)⟩,
    fun l l' a j => (htable l l' a j).trans (h_lt_hyp_1960 h_step_hyp_46212)⟩,
    artin_galois_prop_lem_2054 ht₀ h_step_hyp_40434 (h_lt_hyp_1960 h_step_hyp_40434), artin_galois_prop_lem_2054 hy₀ h_step_hyp_40434 (h_lt_hyp_1960 h_step_hyp_40434)⟩

end Corollaries.Curves
