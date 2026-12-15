module

public import Proofs.CoreArithmetic.ArtinGaloisNs3036CoreArithmetic1700
public import Proofs.ArtinGalois.ArtinGaloisNs36ExpEqZero

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs3036

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsExpCardLePred2 (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 c : ℝ) (cp : ArtinGaloisStruct10 h.toExt) : Prop :=
  ∀ (p : CoreArithmeticNs226 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
    1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
    (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
    (∀ i, norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).1) ≤ o ∧ norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).2) ≤ o) →
    (∀ i, norm_integral_eq_of_measurable_lem (ℓ i).1 ≤ ρ / 2 ∧ norm_integral_eq_of_measurable_lem (ℓ i).2 ≤ ρ / 2) →
    2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
    (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → artinGaloisDef_1328 ≤ Real.exp E →
    ∃ S : ConvexMeasureIncNs h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (AbsVariant h.toExt ℓ o) A ρ (c * artinGaloisDef_1328 * ρ ^ 2 * o)

theorem artin_galois_prop_lem_1424 (hR : IsGaloisExistsPred6 L) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 : ℝ) (m0 : ℕ),
    CoreArithmeticNs134 h artinGaloisDef_1328 m0 → ∃ cp : ArtinGaloisStruct10 h.toExt, IsExpCardLePred2 h artinGaloisDef_1328 c cp := hR

theorem artin_galois_prop_lem_2962 {h : ConvexMeasureReductionNs L} {cp : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L} {S : ConvexMeasureIncNs h cp p}
    {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hI : Indep S 𝒢 A ρ γ) (hsub : 𝒢' ⊆ 𝒢)
    (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (0 : ℝ) ≤ A := A.2
  have h_step_hyp_41906 : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ hA
  refine ⟨fun y u hy => hI.size y u (hsub hy), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hy z hz hap m hm hd
    linarith [hI.sup y u (hsub hy) z hz hap m hm hd]
  · intro y u hy z hz hap o ho hr
    linarith [hI.matrix_linear_eq_zero_lem_1342 y u (hsub hy) z hz hap o ho hr]
  · intro y u hy z v hz core_arithmetic_eq_lem_15176 hap
    exact (hI.coreArithmeticDef_1080 y u (hsub hy) z v hz core_arithmetic_eq_lem_15176 hap).trans h_step_hyp_41906
  · intro y u hy z v hz core_arithmetic_eq_lem_15176 hap
    exact (hI.drop y u (hsub hy) z v hz core_arithmetic_eq_lem_15176 hap).trans h_step_hyp_41906
  · intro y u hy z v hz core_arithmetic_eq_lem_15176 hap
    linarith [hI.sub y u (hsub hy) z v hz core_arithmetic_eq_lem_15176 hap]
  · intro y u hy z v hz core_arithmetic_eq_lem_15176 hap o ho hr
    linarith [hI.strip y u (hsub hy) z v hz core_arithmetic_eq_lem_15176 hap o ho hr]

theorem polynomial_rings_exists_lem_214 {h : ConvexMeasureReductionNs L} {artinGaloisDef_1328 c : ℝ} {cp : ArtinGaloisStruct10 h.toExt} (hs : IsExpCardLePred2 h artinGaloisDef_1328 c cp) (p : CoreArithmeticNs226 L) :
    Nonempty (ConvexMeasureIncNs h cp p) := by
  have val_fld_1674 : (2 : ℝ) ≤ max 2 artinGaloisDef_1328 + 2 := by have := le_max_left (2 : ℝ) artinGaloisDef_1328; linarith
  have h_step_hyp_4904 : (0 : ℝ) ≤ max 2 artinGaloisDef_1328 + 2 := by linarith
  have matrix_linear_eq_lem_5150 : max 2 artinGaloisDef_1328 + 2 + 1 ≤ Real.exp (max 2 artinGaloisDef_1328 + 2) := Real.add_one_le_exp _
  have h1 : (1 : ℝ) ≤ Real.exp (max 2 artinGaloisDef_1328 + 2) := Real.one_le_exp h_step_hyp_4904
  obtain ⟨S, -, -⟩ := hs p Empty (fun i => i.elim) 1 0 0 2 (1 / 2) (max 2 artinGaloisDef_1328 + 2) le_rfl le_rfl
    (by norm_num) (by norm_num) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) val_fld_1674
    (by rw [Fintype.card_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le)
    (Real.exp_pos _).le (Real.exp_pos _).le (by exact_mod_cast h1) (by linarith)
    (by rw [one_div, inv_inv]; linarith) (by linarith [le_max_right (2 : ℝ) artinGaloisDef_1328])
  exact ⟨S⟩

theorem artin_galois_prop_of_exp_lem_4 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {matrixDef_284 : ℕ} {B' : ℝ} (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B') {c : ℝ}
    (hc : 1 ≤ c) {cp : ArtinGaloisStruct10 w.toExt} (hs : IsExpCardLePred2 w.toConvexMeasureReductionNs w.artinGaloisDef_1328 c cp) (p : CoreArithmeticNs226 L) (g : CoreArithmeticNs2422) (Z : ℝ)
    (hcR : 4 ≤ matrixDef_284) (h_le_hyp_13804 : (matrixDef_284 : ℝ) ≤ sc.T) (he : sc.e = (sc.T ^ matrixDef_284)⁻¹) (hY : sc.lo ≤ sc.Y)
    (hg : w.ArtinGaloisNs1530 matrixDef_284 sc g) (hB : g.β * sc.T ≤ B') (hA : 1 ≤ g.β * Z) (h_step_hyp_7626 : g.β * Z ≤ Real.exp (sc.T ^ 5))
    (hG : sc.G ≤ Real.exp (sc.T ^ 5)) (prop_fld_2202 : w.artinGaloisDef_1328 ≤ Real.exp (sc.T ^ 5)) :
    ∃ S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p, S.len ≤ Real.exp ((sc.T ^ 5) ^ c * c) ∧
      Indep S (artinGaloisDef_328 ℛ g) (g.β * Z).toNNReal sc.T (c * max w.artinGaloisDef_1328 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2))) := by
  obtain ⟨ι, hι, ℓ, hcard, hℓ, hmem⟩ :=
    ArtinDedekindLSeries.ArtinGaloisNs36.computable_dvd_lem_4 ℛ g (by omega) (by omega) he.ge hY hg hB
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_lt_hyp_200 : (0 : ℝ) < sc.T ^ matrixDef_284 := by positivity
  have he1 : sc.e * sc.T ^ matrixDef_284 = 1 := by rw [he]; exact inv_mul_cancel₀ h_lt_hyp_200.ne'
  have h4 : sc.T ^ 4 ≤ sc.T ^ matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hcR
  have hP : 10 * sc.T ^ 3 ≤ sc.T ^ matrixDef_284 := by
    have h_eq_hyp_9418 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right hT (pow_pos val_fld_2864 3).le
    nlinarith [pow_pos val_fld_2864 3]
  have val_fld_5458 : sc.T ≤ sc.T ^ 5 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_678 : sc.T ^ 4 ≤ sc.T ^ 5 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_le_hyp_15180 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_exp_hyp_92 : sc.T ^ 5 + 1 ≤ Real.exp (sc.T ^ 5) := Real.add_one_le_exp _
  have ho : 0 < 10 * (sc.e * sc.T ^ 2) := by positivity
  have h_le_hyp_14604 : 10 * (sc.e * sc.T ^ 2) ≤ sc.T⁻¹ := by
    rw [← one_div, le_div_iff₀ val_fld_2864]
    calc 10 * (sc.e * sc.T ^ 2) * sc.T = sc.e * (10 * sc.T ^ 3) := by ring
      _ ≤ sc.e * sc.T ^ matrixDef_284 := mul_le_mul_of_nonneg_left hP he0.le
      _ = 1 := he1
  have h_exp_le_hyp_20 : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ Real.exp (sc.T ^ 5) := by
    have val_fld_6406 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ val_fld_5822
    have hinv : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ sc.T ^ matrixDef_284 := by
      rw [inv_le_comm₀ ho h_lt_hyp_200, ← he]
      nlinarith [mul_le_mul_of_nonneg_left val_fld_6406 he0.le]
    have h_exp_le_hyp_136 : sc.T ^ matrixDef_284 ≤ Real.exp (sc.T ^ 5) := by
      have h_step_hyp_45116 : sc.T ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
      calc sc.T ^ matrixDef_284 ≤ Real.exp sc.T ^ matrixDef_284 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_45116 matrixDef_284
        _ = Real.exp (matrixDef_284 * sc.T) := (Real.exp_nat_mul sc.T matrixDef_284).symm
        _ ≤ Real.exp (sc.T ^ 5) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right h_le_hyp_13804 val_fld_2864.le
          nlinarith
    exact hinv.trans h_exp_le_hyp_136
  have h_le_hyp_4726 : ((g.β * Z).toNNReal : ℝ) = g.β * Z := Real.coe_toNNReal _ (by linarith)
  obtain ⟨S, hlen, hI⟩ := hs p ι ℓ (g.β * Z).toNNReal sc.G sc.G sc.T (10 * (sc.e * sc.T ^ 2)) (sc.T ^ 5)
    (by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_le_hyp_4726]; exact hA) (by linarith) ho h_le_hyp_14604
    (fun i => ⟨(hℓ i).1, (hℓ i).2.1⟩) (fun i => ⟨(hℓ i).2.2.2.2.1, (hℓ i).2.2.2.2.2⟩)
    (fun i => ⟨(hℓ i).2.2.1, (hℓ i).2.2.2.1⟩) (by nlinarith)
    (hcard.trans (Real.exp_le_exp.mpr h_le_hyp_678)) hG hG (by rw [h_le_hyp_4726]; exact h_step_hyp_7626) (by linarith) h_exp_le_hyp_20 prop_fld_2202
  have hsub : artinGaloisDef_328 ℛ g ⊆ AbsVariant w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
    intro y hy
    obtain ⟨m, q, hq, a, a', X, hm1, hmn, ha, ha', hadm, hX, rfl⟩ := hy
    exact @hmem m q hq a a' X hm1 hmn ha ha' hadm hX
  have hγ : c * w.artinGaloisDef_1328 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) ≤
      c * max w.artinGaloisDef_1328 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) (by positivity)) ho.le
  exact ⟨S, hlen, artin_galois_prop_lem_2962 hI hsub hγ⟩

end ArtinDedekindLSeries.ArtinGaloisNs3036
