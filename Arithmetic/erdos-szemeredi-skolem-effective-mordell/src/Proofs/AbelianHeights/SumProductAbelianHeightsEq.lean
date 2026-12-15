module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe
public import Proofs.CoreArithmetic.SumProductSum614
public import Proofs.CoreArithmetic.SumProductSumMem2128
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs616SumMem546
public import Proofs.AbelianHeights.AbelianHeightsNs448AbsPrimeSpectrum
public import Proofs.AbelianHeights.AbelianHeightsNs420AbelianHeightsNe
public import Proofs.CoreArithmetic.CoreArithmeticNs2834CoreArithmeticExists
public import Proofs.AbelianHeights.AbelianHeightsNs192AbelianHeightsLe
public import Proofs.AbelianHeights.AbelianHeightsNs162AbelianHeightsLe
public import Proofs.AbelianHeights.AbelianHeightsLawsNs8LawsLogSumMem
public import Proofs.AbelianHeights.AbelianHeightsLawsNs2LawsAbelianHeightsEq
public import Proofs.AbelianHeights.AbelianHeightsLawsNsLawsAbelianHeightsIff
public import Proofs.AbelianHeights.AbelianHeightsLawsNs4LawsAbelianHeightsEq

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset NumberField IsDedekindDomain AbelianHeightsNs542 AbelianHeightsNs448
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma abelian_heights_eq_lem_1010 {Ω γ : Type} (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (W : Ω → γ) : (μ.IsSumEqPred W).IsSumLePred20 := by
  refine ⟨AbelianHeightsNs420.abelian_heights_le_lem_348 μ hμ W, ?_⟩
  have h := CoreArithmeticNs616.core_arithmetic_eq_lem_17022 μ W hμ fun _ => True
  simp only [CoreArithmeticNs1810.normDef_24, filter_true] at h
  rw [h]
  exact hμ.2

private lemma abelian_heights_eq_of_prime_spectrum_lem_4 (q : HeightOneSpectrum (𝓞 K)) {k : ℤ} {x y : K}
    (h : x - y ∈ abelianHeightsDef_676 q k) : absPrimeSpectrumDef q k x = absPrimeSpectrumDef q k y := by
  ext z
  constructor
  · intro hz
    change z - y ∈ abelianHeightsDef_676 q k
    have := (abelianHeightsDef_676 q k).add_mem (show z - x ∈ abelianHeightsDef_676 q k from hz) h
    rwa [sub_add_sub_cancel] at this
  · intro hz
    change z - x ∈ abelianHeightsDef_676 q k
    have := (abelianHeightsDef_676 q k).sub_mem (show z - y ∈ abelianHeightsDef_676 q k from hz) h
    rwa [sub_sub_sub_cancel_right] at this

private lemma abelian_heights_mem_of_prime_spectrum_lem (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : x ∈ absPrimeSpectrumDef q k x := by
  change x - x ∈ abelianHeightsDef_676 q k
  rw [sub_self]
  exact (abelianHeightsDef_676 q k).zero_mem

private def IsCoreArithmeticExistsPred22 {X : Type} [Zero X] (s : Set X) : X := if h : s.Nonempty then h.some else 0

private lemma sum_mem_lem_1432 {X : Type} [Zero X] {s : Set X} (h : s.Nonempty) : IsCoreArithmeticExistsPred22 s ∈ s := by
  simp only [IsCoreArithmeticExistsPred22, h, ↓reduceDIte]
  exact h.some_mem

private def artinGaloisDef_20 (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (v : ℤ × Set K × Set K × Set K × Set K) : ℤ × Set K :=
  (v.1, absPrimeSpectrumDef q (lift Δ + v.1) ((IsCoreArithmeticExistsPred22 v.2.2.1 - IsCoreArithmeticExistsPred22 v.2.1) / (IsCoreArithmeticExistsPred22 v.2.2.2.1 - IsCoreArithmeticExistsPred22 v.2.2.2.2)))

private lemma abelian_heights_prop_of_prime_spectrum_lem_56 {P : Finset (HeightOneSpectrum (𝓞 K))} {B C : Finset K} {σ : MatrixLinearStateNs K}
    (h_log_eq_hyp_24 : (0 : K) ∉ C) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    {x : (K × K × K) × (K × K × K)}
    (hx : x ∈ ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)).supp)
    (hG : x.1.1 - x.2.1 ∉ abelianHeightsDef_676 q (σ.n q + 1)) :
    artinGaloisDef_20 q Δ (artinGaloisDef_40 q m Δ x.1.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        absPrimeSpectrumDef q (σ.n q + lift Δ) x.1.2.1, absPrimeSpectrumDef q (σ.n q + lift Δ) x.2.2.1) =
      (artinGaloisDef_40 q m Δ x.1.2.2, absPrimeSpectrumDef q (lift Δ + artinGaloisDef_40 q m Δ x.1.2.2) x.1.2.2) := by
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := x
  simp only [CoreArithmeticNs1810.IsSumEqPred, MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, mem_filter, mem_product, Prod.mk.injEq] at hx
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, hsum, hres⟩ := hx
  simp only at hG ⊢
  have hc0 : c ≠ 0 := fun h => h_log_eq_hyp_24 (h ▸ hc)
  have h_step_hyp_14118 : a - a' ∈ abelianHeightsDef_676 q (σ.n q) := (abelian_heights_iff_of_prime_spectrum_lem_16 q σ.n a a' hq).1 (congrFun hres q)
  have ht : a' - a ≠ 0 := by
    intro h
    apply hG
    rw [sub_eq_zero.1 h, sub_self]
    exact (abelianHeightsDef_676 q _).zero_mem
  have hn : nat_deg_exists_lem q (a' - a) = σ.n q := by
    rw [abelian_heights_ne_zero_lem_254]
    rcases h_step_hyp_14118 with h | h
    · exact absurd (by rw [h]; exact (abelianHeightsDef_676 q _).zero_mem) hG
    · by_contra coeff_ne_zero_of_val_lem
      exact hG (Or.inr (by omega))
  have hlift : 1 ≤ lift Δ := by unfold lift matrix_det_eq_lem_112; omega
  have he := abelian_heights_le_lem_86 q m hΔ c
  set e := artinGaloisDef_40 q m Δ c
  set k := σ.n q + lift Δ
  have hY := sum_mem_lem_1432 ⟨b, abelian_heights_mem_of_prime_spectrum_lem q k b⟩
  have hY' := sum_mem_lem_1432 ⟨b', abelian_heights_mem_of_prime_spectrum_lem q k b'⟩
  have hX := sum_mem_lem_1432 ⟨a * c, abelian_heights_mem_of_prime_spectrum_lem q (k + e) (a * c)⟩
  have hX' := sum_mem_lem_1432 ⟨a' * c, abelian_heights_mem_of_prime_spectrum_lem q (k + e) (a' * c)⟩
  have ht₀ : (IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q k b) - IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q k b')) - (a' - a) ∈ abelianHeightsDef_676 q (σ.n q + lift Δ) := by
    have h1 : (IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q k b) - IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q k b')) - (a' - a) =
        (IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q k b) - b) - (IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q k b') - b') + ((a + b) - (a' + b')) := by ring
    rw [h1, hsum, sub_self, add_zero]
    exact (abelianHeightsDef_676 q k).sub_mem hY hY'
  have h_ne_zero_hyp_810 : (IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q (k + e) (a' * c)) - IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q (k + e) (a * c))) - (a' - a) * c ∈
      abelianHeightsDef_676 q (σ.n q + lift Δ + e) := by
    have h1 : (IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q (k + e) (a' * c)) - IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q (k + e) (a * c))) - (a' - a) * c =
        (IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q (k + e) (a' * c)) - a' * c) - (IsCoreArithmeticExistsPred22 (absPrimeSpectrumDef q (k + e) (a * c)) - a * c) := by ring
    rw [h1]
    exact (abelianHeightsDef_676 q (k + e)).sub_mem hX' hX
  have hmem := abelian_heights_mem_lem_90 q ht hn hlift hc0 he ht₀ h_ne_zero_hyp_810
  simp only [artinGaloisDef_20, Prod.mk.injEq, true_and]
  refine abelian_heights_eq_of_prime_spectrum_lem_4 q ?_
  have := (abelianHeightsDef_676 q (lift Δ + e)).neg_mem hmem
  rwa [neg_sub] at this

private theorem abelian_heights_prop_of_prime_spectrum_lem_44 (hE : IsLogEqZeroPred) (hC' : ExpStruct18) {ε κ val_fld_1698 h_step_hyp_32378 : ℝ} (hκ : 0 < κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MatrixLinearStateNs K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_log_eq_hyp_24 : (0 : K) ∉ C) (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    (h1 : κ < ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)).normDef_24
      fun p => p.1.1 - p.2.1 ∉ abelianHeightsDef_676 q (σ.n q + 1))
    (hy : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) ≤ val_fld_1698)
    (hξ : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846
      (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ h_step_hyp_32378) :
    (κ / 8 * Real.exp (-8 * (2 * val_fld_1698 + 2 * h_step_hyp_32378) / κ)) ^ 2 ≤ σ.IsPrimeSpectrumLePred B C q Δ R₀ := by
  have hμ := AbelianHeightsNs420.abelian_heights_prop_lem_438 hst.1.2.1 hB hC
  have hν := abelian_heights_eq_lem_1010 (σ.schemes_curves_eq_lem_2 B C) hμ fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)
  have val_fld_2596 := AbelianHeightsNs192.abelian_heights_le_of_prime_spectrum_lem_16 hB hC hst q (σ.n q + 1) h1
  have h5 := AbelianHeightsNs162.abelian_heights_prop_of_prime_spectrum_lem_24 hE hB hC hst m hy hξ
  obtain ⟨τ, hτ⟩ := hC' _ _ _ (fun x => x.1.1 - x.2.1 ∉ abelianHeightsDef_676 q (σ.n q + 1) ∧ R₀ ≤ σ.convexMeasureDef_866 C x.1.1 x.1.2.2) _ _ hν
    (by positivity : (0 : ℝ) < κ / 4) h5 val_fld_2596
  have h_exp_hyp_74 : κ / 4 / 2 * Real.exp (-2 * (2 * val_fld_1698 + 2 * h_step_hyp_32378) / (κ / 4)) =
      κ / 8 * Real.exp (-8 * (2 * val_fld_1698 + 2 * h_step_hyp_32378) / κ) := by
    congr 1
    · ring
    · congr 1; field_simp; ring
  rw [h_exp_hyp_74] at hτ
  have core_arithmetic_eq_lem_23628 : κ / 8 * Real.exp (-8 * (2 * val_fld_1698 + 2 * h_step_hyp_32378) / κ) ≤ (σ.schemes_curves_eq_lem_2 B C).normDef_24 fun ω =>
      (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (lift Δ + artinGaloisDef_40 q m Δ ω.2.2) ω.2.2) =
        artinGaloisDef_20 q Δ (τ (Quotient.mk σ.F (ω.1, ω.2.2), combinatoricsGraphDef_30 P σ.n ω.2.1)) ∧ R₀ ≤ σ.convexMeasureDef_866 C ω.1 ω.2.2 := by
    rw [← CoreArithmeticNs616.core_arithmetic_eq_lem_17022 (σ.schemes_curves_eq_lem_2 B C) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) hμ]
    refine hτ.trans (AbelianHeightsNs420.abelian_heights_le_lem_20 _ hν.1 fun x hx hx' => ?_)
    obtain ⟨⟨val_fld_4718, hrx⟩, hT⟩ := hx'
    refine ⟨?_, hrx⟩
    rw [← hT]
    exact (abelian_heights_prop_of_prime_spectrum_lem_56 h_log_eq_hyp_24 hq hΔ m hx val_fld_4718).symm
  obtain ⟨b₀, -, hb⟩ := CoreArithmeticNs2834.core_arithmetic_exists_lem_614 σ.A' B C hB fun a b c =>
    (artinGaloisDef_40 q m Δ c, absPrimeSpectrumDef q (lift Δ + artinGaloisDef_40 q m Δ c) c) =
      artinGaloisDef_20 q Δ (τ (Quotient.mk σ.F (a, c), combinatoricsGraphDef_30 P σ.n b)) ∧ R₀ ≤ σ.convexMeasureDef_866 C a c
  exact AbelianHeightsNs420.abelian_heights_prop_of_prime_spectrum_lem_36 hB hC h_log_eq_hyp_24 hst.1 q hΔ m R₀
    (fun f => artinGaloisDef_20 q Δ (τ (f, combinatoricsGraphDef_30 P σ.n b₀))) (by positivity) (core_arithmetic_eq_lem_23628.trans hb)

end Corollaries.SumProduct

namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset NumberField IsDedekindDomain
open scoped Classical

theorem abelian_heights_le_lem_928 (t : ℕ) (ht : (1 : ℝ) ≤ t) :
    0 ≤ AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t ∧ AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t ≤ 7 * t := by
  unfold AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred
  have h1 : 0 ≤ Real.log (2 + 3 * (t : ℝ)) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + 3 * (t : ℝ)) ≤ 2 + 3 * t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  constructor <;> linarith

theorem exp_le_lem_270 (t : ℕ) (ε : ℝ) (h_tendsto_hyp_2 : 1 ≤ ε * t) :
    1 / (4 * t) * Real.exp (-(84 * (t : ℝ) ^ 3)) ≤ AbelianHeightsLawsNs2.expDef_10 ε (1 / t) t := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have ht : (1 : ℝ) ≤ t := by
    have core_arithmetic_eq_lem_4152 : t ≠ 0 := by
      rintro rfl
      norm_num at h_tendsto_hyp_2
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr core_arithmetic_eq_lem_4152)
  have hinv : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  obtain ⟨h_le_hyp_4022, val_fld_3896⟩ := abelian_heights_le_lem_928 t ht
  have h_scheme_hyp_4 : AbelianHeightsLawsNs2.IsPrimeSpectrumLogIffPred t = AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t := rfl
  have hbc : AbelianHeightsLawsNs2.abelianHeightsDef_620 ε t ≤ 21 * (t : ℝ) ^ 2 := by
    unfold AbelianHeightsLawsNs2.abelianHeightsDef_620
    rw [h_scheme_hyp_4]
    have h1 : 2 * AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t / ε ≤ 2 * AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t * t := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have h2 : AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t * t ≤ 7 * t * t := mul_le_mul_of_nonneg_right val_fld_3896 matrix_linear_exists_lem_1318
    nlinarith
  unfold AbelianHeightsLawsNs2.expDef_10
  have e : -4 * AbelianHeightsLawsNs2.abelianHeightsDef_620 ε t / (1 / (t : ℝ)) = -(4 * t * AbelianHeightsLawsNs2.abelianHeightsDef_620 ε t) := by
    field_simp
  have e2 : 1 / (4 * (t : ℝ)) = 1 / t / 4 := by ring
  rw [e, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h3 := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ 4 * t)
  nlinarith

theorem log_exp_le_lem_116 (t : ℕ) (ε κ : ℝ) (h_tendsto_hyp_2 : 1 ≤ ε * t) (h_step_hyp_26230 : 1 ≤ κ * t) :
    1 / (2 : ℝ) ^ 2 ^ (200 * t ^ 3) ≤
      (κ / 8 * Real.exp (-8 * (2 * (2 * Real.log 2 / (ε * AbelianHeightsLawsNs2.expDef_10 ε (1 / t) t)) + 2 *
          (AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t +
        (AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t + 2 * Real.log 2 / (ε * AbelianHeightsLawsNs2.expDef_10 ε
            (1 / t) t)) / ε)) / κ)) ^ 2 := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have core_arithmetic_eq_lem_4152 : t ≠ 0 := by
    rintro rfl
    norm_num at h_tendsto_hyp_2
  have h_le_hyp_10316 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr core_arithmetic_eq_lem_4152
  have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr h_le_hyp_10316
  have h_le_hyp_928 : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  have h_le_hyp_7530 : 1 / κ ≤ t := by rw [div_le_iff₀ hκ]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (84 * (t : ℝ) ^ 3) := ⟨_, rfl⟩
  have val_fld_2826 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hs := exp_le_lem_270 t ε h_tendsto_hyp_2
  have h_exp_hyp_26 : Real.exp (-(84 * (t : ℝ) ^ 3)) = 1 / E := by rw [hE, Real.exp_neg, one_div]
  rw [h_exp_hyp_26] at hs
  set sF := AbelianHeightsLawsNs2.expDef_10 ε (1 / t) t with hsF
  set L := AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t with hL
  obtain ⟨h_le_hyp_4022, val_fld_3896⟩ := abelian_heights_le_lem_928 t ht
  have hs0 : 0 < 1 / (4 * t) * (1 / E) := by positivity
  have h_ne_zero_hyp_998 : 0 < sF := lt_of_lt_of_le hs0 hs
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 := Real.log_two_lt_d9
  set val_fld_1698 := 2 * Real.log 2 / (ε * sF) with h_le_hyp_14860
  have h_le_hyp_6274 : 0 ≤ val_fld_1698 := div_nonneg (by linarith) (by positivity)
  have h_le_hyp_1378 : val_fld_1698 ≤ 8 * (t : ℝ) ^ 2 * E := by
    have hden : 1 / (4 * (t : ℝ) ^ 2 * E) ≤ ε * sF := by
      have h1 : 1 / (t : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (4 * (t : ℝ) ^ 2 * E) = 1 / t * (1 / (4 * t) * (1 / E)) := by field_simp
        _ ≤ ε * sF := mul_le_mul h1 hs hs0.le hε.le
    have matrix_linear_le_lem_796 : 1 ≤ 4 * (t : ℝ) ^ 2 * E * (ε * sF) := by
      rw [div_le_iff₀ (by positivity)] at hden
      linarith
    rw [h_le_hyp_14860, div_le_iff₀ (by positivity)]
    nlinarith
  have h_le_hyp_3006 : (L + val_fld_1698) / ε ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := by
    calc (L + val_fld_1698) / ε = (L + val_fld_1698) * (1 / ε) := by ring
      _ ≤ (L + val_fld_1698) * t := mul_le_mul_of_nonneg_left    h_le_hyp_928 (by linarith)
      _ ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := mul_le_mul_of_nonneg_right (by linarith) matrix_linear_exists_lem_1318
  have h_le_hyp_2126 : 0 ≤ (L + val_fld_1698) / ε := div_nonneg (by linarith) hε.le
  have polynomial_rings_eq_lem_2624 : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht (by norm_num)
  have polynomial_rings_le_lem_24 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ ht (by norm_num)
  have matrix_linear_prop_lem_1010 : (t : ℝ) ≤ (t : ℝ) ^ 4 := le_self_pow₀ ht (by norm_num)
  have val_fld_2980 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 * E := le_mul_of_one_le_right (by positivity) val_fld_2826
  have hA2 : (t : ℝ) ^ 2 * E ≤ (t : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right polynomial_rings_le_lem_24 (by linarith)
  set X := 2 * val_fld_1698 + 2 * (L + (L + val_fld_1698) / ε) with hX
  have h_step_hyp_61424 : 0 ≤ X := by rw [hX]; linarith
  have h_log_le_hyp_1170 : X ≤ 60 * (t : ℝ) ^ 3 * E := by
    have h1 : (7 * t + 8 * (t : ℝ) ^ 2 * E) * t = 7 * (t : ℝ) ^ 2 + 8 * ((t : ℝ) ^ 3 * E) := by ring
    rw [hX]
    nlinarith
  have val_fld_1674 : E ≤ (2 : ℝ) ^ (122 * t ^ 3) := by
    have e : (2 : ℝ) ^ (122 * t ^ 3) = Real.exp (((122 * t ^ 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hE, e, Real.exp_le_exp]
    push_cast
    have : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    nlinarith
  have log_height_abs_le_lem : 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ (200 * t ^ 3) := by
    have h4 : t ^ 4 ≤ 2 ^ (4 * t) := by
      rw [pow_mul', ]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
    have h3 : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    have h31 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ h_le_hyp_10316
    calc 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ 11 * 2 ^ (4 * t) * 2 ^ (122 * t ^ 3) := by
          gcongr
          norm_num
      _ = 2 ^ (11 + 4 * t + 122 * t ^ 3) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (200 * t ^ 3) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have h_eq_hyp_6764 : (2048 : ℝ) * (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by exact_mod_cast log_height_abs_le_lem
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by positivity
  have key : 16 * (t : ℝ) + 16 * t * X ≤ (2 : ℝ) ^ (200 * t ^ 3) * Real.log 2 := by
    have hX' : 16 * (t : ℝ) * X ≤ 16 * t * (60 * (t : ℝ) ^ 3 * E) := mul_le_mul_of_nonneg_left h_log_le_hyp_1170 (by positivity)
    have hT : (t : ℝ) ≤ (t : ℝ) ^ 4 * E := matrix_linear_prop_lem_1010.trans (le_mul_of_one_le_right (by positivity) val_fld_2826)
    have hB : (t : ℝ) ^ 4 * E ≤ (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) := mul_le_mul_of_nonneg_left val_fld_1674 (by positivity)
    have e : 16 * (t : ℝ) * (60 * (t : ℝ) ^ 3 * E) = 960 * ((t : ℝ) ^ 4 * E) := by ring
    nlinarith
  have hy : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ κ / 8 * Real.exp (-8 * X / κ) := by
    have h1 : 1 / (8 * (t : ℝ)) ≤ κ / 8 := by
      have : 1 / (t : ℝ) ≤ κ := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (8 * (t : ℝ)) = 1 / t / 8 := by ring
        _ ≤ κ / 8 := by gcongr
    have h2 : -(8 * t * X) ≤ -8 * X / κ := by
      have : 8 * X * (1 / κ) ≤ 8 * X * t := mul_le_mul_of_nonneg_left h_le_hyp_7530 (by linarith)
      have e : -8 * X / κ = -(8 * X * (1 / κ)) := by ring
      rw [e]
      linarith
    have h3 : Real.exp (-(8 * (t : ℝ))) ≤ 1 / (8 * t) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.add_one_le_exp (8 * (t : ℝ))
      linarith
    calc Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ Real.exp (-(8 * (t : ℝ)) + -(8 * t * X)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(8 * (t : ℝ))) * Real.exp (-(8 * t * X)) := Real.exp_add _ _
      _ ≤ κ / 8 * Real.exp (-8 * X / κ) :=
          mul_le_mul (h3.trans h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  have e1 : (1 : ℝ) / 2 ^ 2 ^ (200 * t ^ 3) = Real.exp (-(((2 ^ (200 * t ^ 3) : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have e2 : ((2 ^ (200 * t ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ (200 * t ^ 3) := by push_cast; ring
  have matrix_linear_eq_lem_9940 : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2)) =
      Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, matrix_linear_eq_lem_9940]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hy 2

theorem abelian_heights_eq_lem_2000 : IsPrimeSpectrumLePred6 := by
  intro t ε κ h_tendsto_hyp_2 h_step_hyp_26230 hA R₀ K _ _ P A B C σ hB hC h_log_eq_hyp_24 hst q hq Δ m mvpoly_poly_supp_mem_lem_114
  have hE : IsLogEqZeroPred := core_arithmetic_le_lem_932
  have hC' : ExpStruct18 := core_arithmetic_eq_lem_17788 core_arithmetic_le_lem_932
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have core_arithmetic_eq_lem_4152 : t ≠ 0 := by
    rintro rfl
    norm_num at h_tendsto_hyp_2
  have hK₁ : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero core_arithmetic_eq_lem_4152
  have hκ₁ : (0 : ℝ) < 1 / t := by positivity
  set val_fld_1698 := 2 * Real.log 2 / (ε * AbelianHeightsLawsNs2.expDef_10 ε (1 / t) t) with h_le_hyp_14860
  set h_step_hyp_32378 := AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t + (AbelianHeightsLawsNs4.IsPrimeSpectrumLogIffPred t + val_fld_1698) / ε with h_le_hyp_3006
  have h_ideal_hyp_104 : q ∈ P := (mem_filter.1 hq).1
  have h1 := AbelianHeightsLawsNs6.AbelianHeightsLawsNs8.abelian_heights_lt_of_prime_spectrum_lem_2 hA hB hC hst h_ideal_hyp_104
  obtain ⟨x₀, hx₀⟩ := AbelianHeightsLawsNs2.prime_spectrum_le_lem_2 hE hC' hε hκ₁ hK₁ hB hC h_log_eq_hyp_24 hst h_ideal_hyp_104 mvpoly_poly_supp_mem_lem_114
  have hpos : 0 < AbelianHeightsLawsNs2.expDef_10 ε (1 / t) t := by
    unfold AbelianHeightsLawsNs2.expDef_10; positivity
  have hy := AbelianHeightsLawsNs.abelian_heights_eq_of_prime_spectrum_lem_46 hE hε hpos hB hC hst h_ideal_hyp_104 mvpoly_poly_supp_mem_lem_114.1 x₀ hx₀
  have hξ := AbelianHeightsLawsNs4.abelian_heights_prop_of_prime_spectrum_lem_4 hE hε hK₁ hB hC h_log_eq_hyp_24 hst h_ideal_hyp_104 mvpoly_poly_supp_mem_lem_114 hy
  exact (log_exp_le_lem_116 t ε κ h_tendsto_hyp_2 h_step_hyp_26230).trans (abelian_heights_prop_of_prime_spectrum_lem_44 hE hC' hκ hB hC h_log_eq_hyp_24 hst h_ideal_hyp_104 mvpoly_poly_supp_mem_lem_114.1 m h1 hy hξ)


end Corollaries.SumProduct.ExplicitConstantsForm
