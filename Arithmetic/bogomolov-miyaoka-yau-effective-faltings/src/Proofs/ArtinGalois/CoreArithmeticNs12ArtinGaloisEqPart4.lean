import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.ArtinGalois.MatrixLinearNs1896CoreArithmetic584

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem artin_galois_eq_lem_7306 : IsMatrixLinearEqPred56 := by
  intro k hU hS hG L Ω K _ _ _ _ _ t x ht hx B hB D N
  have := hx.closed
  have h := k.artin_galois_eq_lem_4804 ht
  refine ⟨fun N' s hs hV => (MatrixLinearNs1896.PolynomialRingsChainNs4.right hB ⟨s, hs, fun V hO => ?_⟩ D).symm, fun ψ hψ hc => ?_⟩
  · obtain ⟨u, h1, h2⟩ := hV V hO
    rw [← MatrixLinearNs1896.prime_iff_lem_2.1 h1, ← MatrixLinearNs1896.prime_iff_lem_2.1 h2, map_mul]
  obtain ⟨g1, g2, -⟩ := hG L Ω t ht
  have hf : ∀ b : ArtinGaloisDefsNs6 L t, ∃ c : Ω, b.1 c = max 1 (b.1 t) ∧ ∀ V, MatrixLinearNs622 b.1 V →
      V.valuation (algebraMap Ω K c) = MatrixLinearNs1896.matrix_linear_le_lem_4 (convex_measure_eq_lem_120 K t) V := fun b => by
    have e : ∀ V : ValuationSubring K, MatrixLinearNs1896.matrix_linear_le_lem_4 (convex_measure_eq_lem_120 K t) V = max 1 (V.valuation (algebraMap Ω K t)) := fun V => by
      rw [convex_measure_eq_lem_120, MatrixLinearNs1896.val_eq_lem_270 (Function.ne_iff.2 ⟨0, by simp⟩)]
      simp [Finset.univ_fin2]
    rcases le_total (b.1 t) 1 with h1 | h1
    · exact ⟨1, by simp [h1], fun V hV => by simpa [e] using hV t h1⟩
    · have h0 : t ≠ 0 := fun h0 => by simp [h0] at h1
      refine ⟨t, by simp [h1], fun V hV => ?_⟩
      have := (V.valuation_le_one_iff _).2 (hV t⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1))
      rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at this
      rw [e, max_eq_right this]
  have IsSchemesCurvesNeZeroPred10 : ∀ (p : ℤ) (E : ArtinGaloisNs28 K) V, MatrixLinearNs1896.matrix_linear_le_lem_4 ((p : ℚ) • E) V = MatrixLinearNs1896.matrix_linear_le_lem_4 E V ^ p := fun p E V => by
    obtain ⟨n, rfl | rfl⟩ := p.eq_nat_or_neg <;> simp [MatrixLinearNs1896.artin_galois_eq_lem_1982, MatrixLinearNs1896.abs_sum_prod_mem_lem_12]
  have artin_galois_eq_lem_2630 : ∀ p q : ℤ, 0 < p * integrable_integral_eq_of_tendsto_lem ψ + q → EffectiveForm L Ω ((p : ℚ) • N + (q : ℚ) • convex_measure_eq_lem_120 K t) := fun p q hpq => by
    have s1 := h.map₂ (fun a _ => p * a) _ _ (by simp) hψ hψ
    have s2 := h.map₂ (fun a _ => -q * a) _ _ (by simp) g1 g1
    obtain ⟨a, ha, h1⟩ := hS L Ω t ht _ (h.map₂ (· + ·) _ _ (by simp) s1 s2) (by
      have e := h.val_fld_2324.add _ _ s1 s2
      have e1 := h.val_fld_2324.smul p _ hψ
      have e2 := h.val_fld_2324.smul (-q) _ g1
      rw [g2] at e2
      exact hpq.trans_eq (e.trans (congrArg₂ _ e1 (e2.trans (by ring)))).symm)
    refine MatrixLinearNs1896.val_ne_zero_lem_58.2 ⟨algebraMap Ω K a, by simpa using ha, fun V hO => ?_⟩
    obtain ⟨b, hb⟩ := (hU L Ω t ht K V).1.1 hO
    obtain ⟨c, c1, c2⟩ := hc b
    obtain ⟨d, d1, d2⟩ := hf b
    have c0 : c ≠ 0 := by simpa using MatrixLinearNs1896.artin_galois_ne_zero_lem_104 (c2 V hb)
    have d0 : d ≠ 0 := (map_ne_zero b.1).1 (d1 ▸ (zero_lt_one.trans_le (le_max_left _ _)).ne')
    have e0 := mul_ne_zero (zpow_ne_zero p c0) (zpow_ne_zero q d0)
    have := (V.valuation_le_one_iff _).2 (hb (a / (c ^ p * d ^ q)) (by
      rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero _).2 e0)),
        ← log_iff_lem_6 ((map_ne_zero _).2 e0) ((map_ne_zero _).2 ha), map_mul, map_zpow₀, map_zpow₀,
        artin_galois_le_lem_1172 (zpow_ne_zero _ ((map_ne_zero _).2 c0)) (zpow_ne_zero _ ((map_ne_zero _).2 d0)), log_iff_lem_4, log_iff_lem_4,
        c1, d1]
      linarith [h1 b]))
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 e0)))] at this
    simpa [MatrixLinearNs1896.core_arithmetic_le_lem_6606, IsSchemesCurvesNeZeroPred10, ← d2 V hb, ← MatrixLinearNs1896.prime_iff_lem_2.1 (c2 V hb)] using this
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' a a' => simp [a, a', mul_add]
  | single T r =>
    have key : ∀ p q : ℤ, 0 < p * integrable_integral_eq_of_tendsto_lem ψ + q →
        0 ≤ p * B (Finsupp.single T 1) N + q * B (Finsupp.single T 1) (convex_measure_eq_lem_120 K t) := fun p q hpq => by
      simpa [Rat.smul_def] using hB.core_arithmetic_eq_lem_8186 T _ (artin_galois_eq_lem_2630 p q hpq)
    rw [← mul_one r, ← smul_eq_mul r, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Rat.smul_def, Rat.smul_def, mul_left_comm]
    congr 1
    generalize B (Finsupp.single T 1) N = α at key
    generalize B (Finsupp.single T 1) (convex_measure_eq_lem_120 K t) = β at key
    have hβ : 0 ≤ β := by simpa using key 0 1 (by simp)
    have two : ∀ e : ℤ, e * (integrable_integral_eq_of_tendsto_lem ψ * β) ≤ e * α := fun e => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := exists_rat_btwn (sub_lt_self (e * integrable_integral_eq_of_tendsto_lem ψ) (div_pos hε (add_pos_of_nonneg_of_pos hβ one_pos)))
      have hd : (0 : ℝ) < q.den := Nat.cast_pos.2 q.den_pos
      have hq : (q.num : ℝ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
      have h1 := key (q.den * e) (-q.num) (by push_cast; rw [hq]; nlinarith)
      push_cast at h1
      rw [hq] at h1
      have h2 : 0 ≤ e * α - q * β := le_of_mul_le_mul_left (a := (q.den : ℝ)) (by linarith) hd
      have h3 : ε / (β + 1) * β ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have h1 := two 1
    have h2 := two (-1)
    push_cast at h1 h2
    linarith

end Arithmetic2.Parshin.CoreArithmeticNs12
