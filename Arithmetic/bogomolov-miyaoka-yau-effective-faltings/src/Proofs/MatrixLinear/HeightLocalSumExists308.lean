import Proofs.MatrixLinear.HeightDiffDerivSum

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

namespace MatrixLinearLocalNs6

open Module
open scoped NNReal

section Local
variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {W : Submodule Ω V}

theorem sum_exists_lem_308 (h : AbelianHeightsNs22 b ν W) {v : V} (core_arithmetic_eq_lem_15176 : v ∈ W) :
    ∃ (r : ℕ) (e : Fin r → V) (a : Fin r → Ω), MatrixLinearNs1310 b ν e ∧ ∑ i, a i • e i = v := by
  obtain ⟨r, e, hs, he⟩ := h
  rw [← hs] at core_arithmetic_eq_lem_15176
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 core_arithmetic_eq_lem_15176
  exact ⟨r, e, a, he, ha⟩

theorem matrix_linear_eq_lem_100 (h : AbelianHeightsNs22 b ν W) {v : V} (core_arithmetic_eq_lem_15176 : v ∈ W) (c : Ω) : ν (c • v) = b c * ν v := by
  obtain ⟨r, e, a, he, rfl⟩ := sum_exists_lem_308 h core_arithmetic_eq_lem_15176
  have h1 := he fun i => c * a i
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  rw [h1, he, NNReal.mul_finset_sup]
  simp only [map_mul]

theorem polynomial_rings_eq_zero_lem_8 (h : AbelianHeightsNs22 b ν W) {v : V} (core_arithmetic_eq_lem_15176 : v ∈ W) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨r, e, a, he, rfl⟩ := sum_exists_lem_308 h core_arithmetic_eq_lem_15176
  rw [he] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hi := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    rw [h0] at hi
    exact b.zero_iff.1 (le_zero_iff.1 hi)
  simp [ha]

end Local

theorem log_eq_zero_lem_40 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : matrixLinearDef_900 y ≤ matrixLinearDef_900 x := by
  unfold matrixLinearDef_900
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem convex_measure_le_lem_610 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hm : ArtinGaloisStruct332 L t)
    {φ ψ : ArtinGaloisDefsNs6 L t → ℝ} (hφ : ConvexMeasureNs18 φ) (hψ : ConvexMeasureNs18 ψ) (h : ∀ b, φ b ≤ ψ b) : integrable_integral_eq_of_tendsto_lem φ ≤ integrable_integral_eq_of_tendsto_lem ψ := by
  have hd : ConvexMeasureNs18 fun b => ψ b - φ b := hm.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have e : ψ = (fun b => ψ b - φ b) + φ := funext fun b => by simp
  rw [e, hm.val_fld_2324.add _ _ hd hφ]
  have := hm.val_fld_2324.nonneg _ hd fun b => sub_nonneg.2 (h b)
  linarith

end MatrixLinearLocalNs6

open Module MatrixLinearLocalNs6
open scoped NNReal

theorem matrix_linear_eq_lem_6110 : IsPolynomialRingsEqPred492 := by
  unfold IsPolynomialRingsEqPred492 IsSumFrequentlyPred
  intro hA L Ω _ _ _ t ht V _ _ ν W l φ hW hl hφ
  have hm := hA.mean L Ω t ht
  have hd := hA.degree L Ω t ht V Ω Ω
  have h_tot_deg_eq_hyp := hA.degree L Ω t ht Ω Ω Ω
  have h1 : (1 : Ω) ∈ W.map l := by
    obtain ⟨v, core_arithmetic_eq_lem_15176, hlv⟩ := hl
    exact Submodule.mem_map.2 ⟨(l v)⁻¹ • v, W.smul_mem _ core_arithmetic_eq_lem_15176, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]⟩
  have hq : ∀ b : ArtinGaloisDefsNs6 L t, ∃ v ∈ W, l v = 1 ∧ ν b v = coreArithmeticDef_68 (ν b) l W 1 := fun b =>
    ((hA.norm Ω V Ω b.1).prop_fld_1910 (ν b) l W (hW.1 b)).2 1 h1
  have h_step_hyp_56714 : ∀ (b : ArtinGaloisDefsNs6 L t) v, v ∈ W → l v ≠ 0 → coreArithmeticDef_68 (ν b) l W 1 * b.1 (l v) ≤ ν b v := by
    intro b v core_arithmetic_eq_lem_15176 hlv
    have hb : b.1 (l v) ≠ 0 := fun h0 => hlv (b.1.zero_iff.1 h0)
    have hle : coreArithmeticDef_68 (ν b) l W 1 ≤ ν b ((l v)⁻¹ • v) :=
      csInf_le (OrderBot.bddBelow _) ⟨_, W.smul_mem _ core_arithmetic_eq_lem_15176, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv], rfl⟩
    rw [matrix_linear_eq_lem_100 (hW.1 b) core_arithmetic_eq_lem_15176, map_inv₀] at hle
    calc coreArithmeticDef_68 (ν b) l W 1 * b.1 (l v) ≤ (b.1 (l v))⁻¹ * ν b v * b.1 (l v) := by gcongr
      _ = ν b v := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  have h_mem_hyp_2086 : ∀ b : ArtinGaloisDefsNs6 L t, 0 < coreArithmeticDef_68 (ν b) l W 1 := fun b => by
    obtain ⟨v, core_arithmetic_eq_lem_15176, hlv, he⟩ := hq b
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [← he] at h0
    have := polynomial_rings_eq_zero_lem_8 (hW.1 b) core_arithmetic_eq_lem_15176 h0
    simp [this] at hlv
  have h_step_hyp_61478 : ∀ b : ArtinGaloisDefsNs6 L t, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) → φ b ≤ coreArithmeticDef_68 (ν b) l W 1 := by
    intro b h
    obtain ⟨v, core_arithmetic_eq_lem_15176, hlv, he⟩ := hq b
    have := h v core_arithmetic_eq_lem_15176
    rwa [hlv, map_one, one_mul, he] at this
  have h_step_hyp_17600 : ∀ b : ArtinGaloisDefsNs6 L t, (∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) → coreArithmeticDef_68 (ν b) l W 1 ≤ φ b := by
    rintro b ⟨v, core_arithmetic_eq_lem_15176, hlv, mvpoly_poly_ideal_exists_lem_42⟩
    have hb : 0 < b.1 (l v) := pos_iff_ne_zero.2 fun h0 => hlv (b.1.zero_iff.1 h0)
    exact le_of_mul_le_mul_right ((h_step_hyp_56714 b v core_arithmetic_eq_lem_15176 hlv).trans (mvpoly_poly_ideal_exists_lem_42.trans_eq (mul_comm _ _))) hb
  have hQ := hd.schemes_curves_prop_lem_1224 ν l W hW
  have h_step_hyp_45128 := h_tot_deg_eq_hyp.line (fun b => coreArithmeticDef_68 (ν b) l W) (W.map l) 1 hQ.1 h1 one_ne_zero
  have htop : W.map l = Ω ∙ (1 : Ω) :=
    le_antisymm (fun x _ => Submodule.mem_span_singleton.2 ⟨x, by simp⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
  have IsPolyCoeffNatDegLePred6 : submoduleDef_78 ν W - submoduleDef_78 ν (W ⊓ LinearMap.ker l) = integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (coreArithmeticDef_68 (ν b) l W 1) := by
    rw [← hQ.2, htop, h_step_hyp_45128.2]
    rfl
  refine ⟨fun h => ?_, fun hS => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e : (fun b => matrixLinearDef_900 (φ b)) = fun b => matrixLinearDef_900 (coreArithmeticDef_68 (ν b) l W 1) :=
      funext fun b => congrArg matrixLinearDef_900 (le_antisymm (h_step_hyp_61478 b (h b).1) (h_step_hyp_17600 b (h b).2))
    rw [e]
    exact h_step_hyp_45128.1
  · rw [IsPolyCoeffNatDegLePred6]
    exact convex_measure_le_lem_610 hm h_step_hyp_45128.1 hS fun b => log_eq_zero_lem_40 (pos_iff_ne_zero.2 (hφ b)) (h_step_hyp_61478 b (h b))
  · rw [IsPolyCoeffNatDegLePred6]
    exact convex_measure_le_lem_610 hm hS h_step_hyp_45128.1 fun b => log_eq_zero_lem_40 (h_mem_hyp_2086 b) (h_step_hyp_17600 b (h b))

end Arithmetic2.CoreArithmeticNs3662.Height
