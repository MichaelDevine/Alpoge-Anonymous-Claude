module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg
public import Proofs.AbelianHeights.CorollariesFinPlaceIdeal

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm

variable {F : Type} [Field F] [NumberField F]

private lemma abelian_heights_le_lem_416 {f : ℚ[X]} {P q : F[X]} {x : F}
    (hf : aeval x f = P.eval x * q.eval x) (hP : P.eval x ≠ 0) (hq : q.eval x ≠ 0) :
    IsPrimeSpectrumIdealNormIdealLtPred4 f x ≤ IsPrimeSpectrumIdealNormIdealLtPred6 P x + abelianHeightsDef_184 (q.eval x) := by
  classical
  let A : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hA (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ A v := log_natCast_nonneg _
  let s := primeSpectrumFinPlaceValDef x ∪ primeSpectrumFinPlaceValDef (P.eval x) ∪ primeSpectrumFinPlaceValDef (q.eval x)
  have h_step_hyp_59630 (v : HeightOneSpectrum (𝓞 F)) (h : 1 < v.valuation F x) : v ∈ s := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    simp [s, (val_iff_of_prime_spectrum_lem_14 hx0).2 h.ne']
  have witt_subspace_eq_zero_lem_174 (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (P.eval x) < 1) : v ∈ s := by
    simp [s, (val_iff_of_prime_spectrum_lem_14 hP).2 h.ne]
  have hzero' (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (q.eval x) < 1) : v ∈ s := by
    simp [s, (val_iff_of_prime_spectrum_lem_14 hq).2 h.ne]
  have hfin (Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : ∀ v, Q v → v ∈ s) :
      Function.HasFiniteSupport fun v => ∑ᶠ (_ : Q v), A v := by
    refine s.finite_toSet.subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    have : IsEmpty (Q v) := ⟨fun hv' => h (hQ v hv')⟩
    exact core_arithmetic_eq_lem_15176 (finsum_of_isEmpty _)
  have key (v : HeightOneSpectrum (𝓞 F))
      (h : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) :
      (1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1) ∨ v.valuation F (q.eval x) < 1 := by
    rw [hf, map_mul] at h
    by_contra hc
    push Not at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    rcases h with h | h
    · exact absurd h (not_lt.2 h₁)
    · exact absurd h (not_lt.2 (one_le_mul h₂ h₃))
  have hT := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1)
    fun v h => (key v h).elim (fun h' => h'.elim (h_step_hyp_59630 v) (witt_subspace_eq_zero_lem_174 v)) (hzero' v)
  have hD := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1)
    fun v h => h.elim (h_step_hyp_59630 v) (witt_subspace_eq_zero_lem_174 v)
  have IsConvexMeasureExistsPred82 := hfin (fun v => v.valuation F (q.eval x) < 1) hzero'
  have matrix_linear_exists_lem_288 (v : HeightOneSpectrum (𝓞 F)) :
      ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1), A v ≤
        ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1), A v +
          ∑ᶠ (_ : v.valuation F (q.eval x) < 1), A v := by
    simp only [finsum_eq_if]
    split_ifs <;> first
      | linarith [hA v]
      | (rcases key v ‹_› with h | h <;> contradiction)
  rw [IsPrimeSpectrumIdealNormIdealLtPred4, IsPrimeSpectrumIdealNormIdealLtPred6, abelianHeightsDef_184, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← finsum_add_distrib hD IsConvexMeasureExistsPred82]
  exact finsum_le_finsum hT (hD.add IsConvexMeasureExistsPred82) matrix_linear_exists_lem_288

private lemma abelian_heights_le_lem_1124 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (G (G g) + 1) ^ 2 + G (G g) ≤ G' g ∧
      G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
  have hh : G (G g) ≤ G^[2] g := le_rfl
  have h₀ := hG.1.artin_galois_le_lem_3310 2 g
  have h₁ : 1 ≤ G^[2] g := by omega
  have h₂ : 2 ≤ G^[2] g := by omega
  have h₃ : G (G g) + 1 ≤ G^[3] g := hG.1.log_le_lem_14 hh h₁
  have h₄ : (G (G g) + 1) ^ 2 ≤ G^[4] g := hG.1.artin_galois_le_of_nat_deg_lem h₃ (hG.1.up h₂ (by norm_num))
  have h₅ : (G (G g) + 1) ^ 2 + G (G g) ≤ G^[5] g := hG.1.log_le_lem_14 h₄ (hG.1.up hh (by norm_num))
  have h₆ : 2 * (G (G g) + 1) ≤ G^[4] g := hG.1.tensor_liouville_le_lem_8 (hG.1.up h₂ (by norm_num)) h₃
  have h₇ : 2 * (G (G g) + 1) * G (G g) ≤ G^[5] g := hG.1.tensor_liouville_le_lem_8 h₆ (hG.1.up hh (by norm_num))
  have h₈ : 2 * (G (G g) + 1) * G (G g) + 1 ≤ G^[6] g :=
    hG.1.log_le_lem_14 h₇ (hG.1.up h₁ (by norm_num))
  have h₉ : G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G^[7] g :=
    hG.1.tensor_liouville_le_lem_8 (hG.1.up hh (by norm_num)) h₈
  exact ⟨hG.le h₅ (by norm_num), hG.le h₉ (by norm_num)⟩

theorem abelian_heights_le_lem_408 : IsFinrankLePred44 := by
  intro G G' hG zmodDef_48 witt_subspace_prop_of_mvpoly_poly_lem_138 hint h_eq_hyp_4600 F _ _ g₀ hF h_step_hyp_45128 g P hg hP hsep x hx
  have h_le_hyp_13138 : g ≤ G g := (hG.1.core_arithmetic_le_lem_36 g).le
  have h_step_hyp_40434 : G g ≤ G (G g) := (hG.1.core_arithmetic_le_lem_36 (G g)).le
  have hinj : Function.Injective (Int.castRingHom F) := RingHom.injective_int _
  obtain ⟨f, hf, matrix_eq_lem_1888, q, hfq⟩ := hint g F P (hF.trans hg) hP hsep
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, Polynomial.map_eq_zero_iff hinj] at hfq
    exact matrix_eq_lem_1888.ne_zero (by rw [hfq, Polynomial.map_zero])
  have IsPolyCoeffNatDegLePred6 : (f.map (Int.castRingHom ℚ)).natDegree = P.natDegree + q.natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _),
      ← natDegree_map_eq_of_injective hinj f, hfq, natDegree_mul hsep.ne_zero polynomial_rings_eq_lem_1442]
  have heval (y : F) : aeval y (f.map (Int.castRingHom ℚ)) = P.eval y * q.eval y := by
    rw [← eval_mul, ← hfq, eval_map, aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ F).comp (Int.castRingHom ℚ)) (Int.castRingHom F)]
  have h_eq_hyp_1520 : MatrixLinearNs1500 (G g) (P * q) := by
    rw [← hfq]
    refine ⟨natDegree_map_le.trans hf.1, fun k => ?_⟩
    rw [coeff_map, eq_intCast, log_abs_le_lem_132]
    have h₁ : |((f.coeff k : ℤ) : ℝ)| ≤ G g := by exact_mod_cast hf.2 k
    have h₂ : (1 : ℝ) ≤ G g := by
      have := hG.1.witt_subspace_le_lem_236 g
      exact_mod_cast (by omega : 1 ≤ G g)
    exact (Real.log_le_self (by positivity)).trans (max_le h₁ h₂)
  have hq := h_eq_hyp_4600 (G g) F P q hsep.ne_zero (hP.mono h_le_hyp_13138) h_eq_hyp_1520
  have hx0 := log_height_le_lem_88 x
  have hε : 1 / ((G g : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
    gcongr
  have hε₀ : 0 ≤ 1 / ((g : ℝ) + 1) := by positivity
  have log_height_le_lem_26 : 0 ≤ IsPrimeSpectrumIdealNormIdealLtPred6 P x :=
    div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hC₁ : ((G (G g) : ℝ) + 1) ^ 2 + G (G g) ≤ G' g := by
    exact_mod_cast (abelian_heights_le_lem_1124 hG g).1
  have hC₂ : (G (G g) : ℝ) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
    exact_mod_cast (abelian_heights_le_lem_1124 hG g).2
  by_cases h_ideal_hyp_46 : q.eval x = 0
  · have hxh := witt_subspace_prop_of_mvpoly_poly_lem_138 F F q (G (G g)) (G (G g)) x polynomial_rings_eq_lem_1442 hq.1 hq.2 (by simpa using h_ideal_hyp_46)
    have hdP : (P.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hP.1.trans (h_le_hyp_13138.trans h_step_hyp_40434)
    calc ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ P.natDegree * ht x :=
          mul_le_mul_of_nonneg_right (by linarith) hx0
      _ ≤ G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) := by
          refine mul_le_mul hdP (by exact_mod_cast hxh) hx0 (Nat.cast_nonneg _)
      _ ≤ IsPrimeSpectrumIdealNormIdealLtPred6 P x + G' g := by linarith
  have h₁ := h_step_hyp_45128 (G g) f (hg.trans h_le_hyp_13138) hf matrix_eq_lem_1888 x (by rw [heval]; exact mul_ne_zero hx h_ideal_hyp_46)
  rw [IsPolyCoeffNatDegLePred6, Nat.cast_add] at h₁
  have h₂ := abelian_heights_le_lem_416 (heval x) hx h_ideal_hyp_46
  have h₃ := prime_spectrum_fin_place_log_height_lt_lem F (q.eval x) h_ideal_hyp_46
  have h₄ := zmodDef_48 F q q.natDegree (G (G g)) x le_rfl hq.2
  have h_diff_hyp_96 : (q.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hq.1
  have h₅ : ((q.natDegree : ℝ) + 1) * ((G (G g) : ℝ) + 1) ≤ ((G (G g) : ℝ) + 1) ^ 2 := by
    rw [sq]
    gcongr
  have h₆ := mul_le_mul_of_nonneg_right hε hx0
  linarith

end Corollaries.AbelianHeightsNs156
