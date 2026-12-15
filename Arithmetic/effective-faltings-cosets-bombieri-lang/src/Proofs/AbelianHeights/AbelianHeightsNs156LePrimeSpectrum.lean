module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNePart5

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Real Module Height Polynomial AbcStatement Arithmetic2.V.EffectiveForm CombinatoricsGraphPointsNs

variable {F : Type} [Field F] [NumberField F]

private lemma val_le_of_prime_spectrum_lem_40 (v : HeightOneSpectrum (𝓞 F)) {y : F}
    (hy : v.valuation F y < 1) : v.valuation F y ≤ WithZero.exp (-1) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  simpa using hy

private lemma val_le_of_prime_spectrum_lem_58 (v : HeightOneSpectrum (𝓞 F)) {y z : F}
    (hz : v.valuation F z < 1) (hyz : v.valuation F y < v.valuation F z) :
    v.valuation F y ≤ WithZero.exp (-2) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  exact hyz.trans_le ((val_le_of_prime_spectrum_lem_40 v hz).trans (by norm_num))

private lemma fin_place_ideal_norm_le_of_prime_spectrum_val_lem_10 (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0)
    (k : ℕ) (hk : v.valuation F y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal) ≤ log⁺ (FinitePlace.mk v y⁻¹) := by
  have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal :=
    mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hle : FinitePlace.mk v y ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(k : ℤ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hk
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at this
    exact_mod_cast this
  have hpos : 0 < FinitePlace.mk v y := FinitePlace.pos_iff.2 hy
  rw [map_inv₀, ← log_pow, posLog_apply]
  refine (log_le_log (by positivity) ?_).trans (le_max_right _ _)
  rw [zpow_neg, zpow_natCast] at hle
  exact le_inv_of_le_inv₀ hpos (by simpa using hle)

private lemma prime_spectrum_fin_place_supp_eq_lem_2 {y : F} (hy : y ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => log⁺ (FinitePlace.mk v y⁻¹)).Finite := by
  have h := FinitePlace.hasFiniteMulSupport (K := F) (inv_ne_zero hy)
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v core_arithmetic_eq_lem_15176 => ?_
  contrapose! core_arithmetic_eq_lem_15176
  simp only [Set.mem_preimage, Function.mem_mulSupport, not_not] at core_arithmetic_eq_lem_15176
  simp only [Function.mem_support, not_not]
  exact core_arithmetic_eq_lem_15176 ▸ posLog_one

private lemma fin_place_log_height_le_of_sum_lem_6 {y : F} :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ (FinitePlace.mk v y⁻¹) ≤ logHeight₁ y := by
  have h : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ (FinitePlace.mk v y⁻¹) =
      ∑ᶠ w : FinitePlace F, log⁺ (w y⁻¹) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w => log⁺ (w y⁻¹))
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq, h, le_add_iff_nonneg_left]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg

private lemma abelian_heights_le_lem_442 (P : F[X]) {x : F} (hx : P.eval x ≠ 0) :
    2 * abelianHeightsDef_528 P x - IsPolyPrimeSpectrumIdealNormLePred P x ≤ ht (P.eval x) := by
  classical
  rw [abelianHeightsDef_528, IsPolyPrimeSpectrumIdealNormLePred, ht]
  set y := P.eval x
  have ha := prime_spectrum_fin_place_supp_eq_lem_2 hx
  have hsub (Q : HeightOneSpectrum (𝓞 F) → Prop) [DecidablePred Q]
      (hQ : ∀ v, Q v → v.valuation F y < 1) :
      (fun v => if Q v then log (Ideal.absNorm v.asIdeal) else 0).support ⊆ ha.toFinset := by
    intro v core_arithmetic_eq_lem_15176
    have h_eq_hyp_7032 : Q v := by_contra fun h => core_arithmetic_eq_lem_15176 (ite_eq_right_iff.2 fun h' => (h h').elim)
    have := fin_place_ideal_norm_le_of_prime_spectrum_val_lem_10 v hx 1 (by simpa using val_le_of_prime_spectrum_lem_40 v (hQ v h_eq_hyp_7032))
    have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
      log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    push_cast at this
    linarith
  simp only [finsum_eq_if]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub _ fun v h => h.2),
    finsum_eq_finsetSum_of_support_subset _ (hsub _ fun v h => h.2.1), mul_div_assoc',
    ← sub_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ fin_place_log_height_le_of_sum_lem_6) (Nat.cast_nonneg _)
  rw [finsum_eq_finsetSum_of_support_subset (fun v => log⁺ (FinitePlace.mk v y⁻¹))
    ha.coe_toFinset.ge, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := fin_place_ideal_norm_le_of_prime_spectrum_val_lem_10 v hx 1
  have h2 := fin_place_ideal_norm_le_of_prime_spectrum_val_lem_10 v hx 2
  push_cast at h1 h2
  split_ifs with hA hB hB
  · linarith [h1 (by simpa using val_le_of_prime_spectrum_lem_40 v hA.2)]
  · push Not at hB
    obtain ⟨z, hz, hyz⟩ := hB hA.1 hA.2
    linarith [h2 (by simpa using val_le_of_prime_spectrum_lem_58 v hz hyz)]
  · exact (hA ⟨hB.1, hB.2.1⟩).elim
  · simpa using posLog_nonneg

private lemma abelian_heights_le_lem_820 (P : F[X]) {x : F} (hx : P.eval x ≠ 0) :
    IsPrimeSpectrumIdealNormIdealLtPred6 P x ≤ IsPrimeSpectrumIdealNormIdealLtPred8 x + abelianHeightsDef_528 P x := by
  classical
  let A : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hA (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ A v := log_natCast_nonneg _
  let s := primeSpectrumFinPlaceValDef x ∪ primeSpectrumFinPlaceValDef (P.eval x)
  have h_step_hyp_59630 (v : HeightOneSpectrum (𝓞 F)) (h : 1 < v.valuation F x) : v ∈ s := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    exact Finset.mem_union_left _ ((val_iff_of_prime_spectrum_lem_14 hx0).2 h.ne')
  have witt_subspace_eq_zero_lem_174 (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (P.eval x) < 1) : v ∈ s :=
    Finset.mem_union_right _ ((val_iff_of_prime_spectrum_lem_14 hx).2 h.ne)
  have hfin (Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : ∀ v, Q v → v ∈ s) :
      (Function.support fun v => ∑ᶠ (_ : Q v), A v).Finite := by
    refine s.finite_toSet.subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    exact core_arithmetic_eq_lem_15176 (show ∑ᶠ (_ : Q v), A v = 0 by rw [finsum_eq_if, ite_eq_right fun hv' => h (hQ v hv')])
  have hT := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1)
    fun v h => h.elim (h_step_hyp_59630 v) (witt_subspace_eq_zero_lem_174 v)
  have hP := hfin (fun v => 1 < v.valuation F x) h_step_hyp_59630
  have hR := hfin (fun v => v.valuation F x ≤ 1 ∧ v.valuation F (P.eval x) < 1)
    fun v h => witt_subspace_eq_zero_lem_174 v h.2
  have matrix_linear_exists_lem_288 (v : HeightOneSpectrum (𝓞 F)) :
      ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1), A v ≤
        ∑ᶠ (_ : 1 < v.valuation F x), A v +
          ∑ᶠ (_ : v.valuation F x ≤ 1 ∧ v.valuation F (P.eval x) < 1), A v := by
    simp only [finsum_eq_if]
    split_ifs with h₁ h₂ h₃ h₃ h₂ h₃ <;> first
      | linarith [hA v]
      | exact absurd ⟨not_lt.1 h₂, h₁.resolve_left h₂⟩ h₃
  rw [IsPrimeSpectrumIdealNormIdealLtPred6, IsPrimeSpectrumIdealNormIdealLtPred8, abelianHeightsDef_528, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← finsum_add_distrib hP hR]
  exact finsum_le_finsum hT ((hP.union hR).subset (Function.support_add _ _)) matrix_linear_exists_lem_288

private lemma abelian_heights_le_lem_434 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * G g + (g + 1) ^ 2 ≤ G' g := by
  have h₀ := hG.1.witt_subspace_le_lem_236 g
  have h₁ : G g ≤ G^[1] g := le_rfl
  have h₂ : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have h₃ : 2 ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have h₄ : G g + G g ≤ G^[2] g := hG.1.log_le_lem_14 h₁ h₁
  have h₅ : (g + 1) ^ 2 ≤ G^[2] g := hG.1.artin_galois_le_of_nat_deg_lem h₂ h₃
  have : G g + G g + (g + 1) ^ 2 ≤ G^[3] g := hG.1.log_le_lem_14 h₄ h₅
  rw [two_mul]
  exact Lift.le hG this (by norm_num)

theorem abelian_heights_eq_lem_186 : IsAbelianHeightsEqPred162 := by
  intro G G' hG zmodDef_48 F _ _ g₀ h_step_hyp_45128 g P hg hP hsep x hx
  have h_eq_hyp_2632 := h_step_hyp_45128 g P hg hP hsep x hx
  have log_height_le_lem_26 := abelian_heights_le_lem_820 P hx
  have h_step_hyp_59630 := abelian_heights_eq_lem_702 F x
  have h_eq_hyp_7622 := log_height_le_lem_88 x
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [g.cast_nonneg (α := ℝ)]
  have h_le_hyp_7406 := mul_le_mul_of_nonneg_right hε h_eq_hyp_7622
  have hC : (2 * G g + (g + 1) ^ 2 : ℝ) ≤ G' g := by exact_mod_cast abelian_heights_le_lem_434 hG g
  have h_le_hyp_724 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ((P.natDegree : ℝ) - 3) * ht x ≤ abelianHeightsDef_528 P x + G g := by nlinarith
  refine ⟨by nlinarith [sq_nonneg ((g : ℝ) + 1)], ?_⟩
  have h_eq_hyp_322 := abelian_heights_le_lem_442 P hx
  have h_eventually_hyp_74 := zmodDef_48 F P P.natDegree g x le_rfl fun k => hP.2 k
  have hn : (P.natDegree : ℝ) ≤ g := by exact_mod_cast hP.1
  have hsq : ((P.natDegree : ℝ) + 1) * ((g : ℝ) + 1) ≤ ((g : ℝ) + 1) ^ 2 := by
    rw [sq]
    gcongr
  linarith

end Corollaries.AbelianHeightsNs156
