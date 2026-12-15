module
public import Proofs.CoreArithmetic.CoreArithmeticNs562Lam
public import Proofs.CombinatoricsGraph.FieldSumExists184
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs562
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

private theorem card_prod_le_lem_4 (s : Finset ℕ) (g : ℕ → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ i, NumberField.house ((g i : 𝓞 L) : L) ≤ H) :
    NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) ≤ H ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (((∏ i ∈ (∅ : Finset ℕ), g i : 𝓞 L)) : L) = ((1 : ℤ) : L) := by simp
    rw [h1, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hm : (((g a * ∏ i ∈ s, g i : 𝓞 L)) : L) = ((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L) := by
      push_cast
      rfl
    rw [hm]
    calc NumberField.house (((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L))
        ≤ NumberField.house ((g a : 𝓞 L) : L) * NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) :=
          NumberField.house_mul_le _ _
      _ ≤ H * H ^ s.card := mul_le_mul (hg a) ih (NumberField.house_nonneg _) hH
      _ = H ^ s.card * H := by ring

variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem convex_measure_ne_lem_136 {j k : ℕ} (hj : j < G.N) (hk : k < G.n) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω))) ≠ core_arithmetic_iff_lem_206 b (G.X k ω) + G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)) ≤
      1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n)
      (fun i : Fin G.n => convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀))).prodCongr
      (Equiv.refl (convexMeasureDef_696 D G.B₀ × convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × convexMeasureDef_696 D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have h_mem_hyp_2146 : MatrixLinearNs1134 fun ω => e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 G.deriv_norm_eventually_lem e
  obtain ⟨h_step_hyp_7792, -, hind⟩ := (convex_measure_iff_lem_102
    (E := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω))).1)
    (E' := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω))).2)).mp h_mem_hyp_2146
  have hF : IsConvexMeasureEqPred184 (fun ω => G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)) (fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω,
      G.R ω, fun i : Fin G.N => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω))).2) := by
    intro ω ω' h
    have h2 := congrArg (fun p => (p.2.2.2 ⟨j, hj⟩).1) h
    have hR : G.CoreArithmeticNs286 j ω = G.CoreArithmeticNs286 j ω' := h2
    show G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω) = G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω')
    rw [hR]
  have h_step_hyp_24806 : MatrixLinearNs1134 (G.X k) := h_step_hyp_7792
  have h_step_hyp_26658 : Indep (G.X k) (fun ω => G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)) := hind.mono (fun _ _ h => h) hF
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.CoreArithmeticNs3984 k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have h_step_hyp_41072 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have h_le_hyp_9688 : 0 ≤ G.val_fld_1494 := by linarith [G.prop_fld_2388]
  have hPi : NumberField.house ((G.prodDef_2 k : 𝓞 L) : L) ≤ G.val_fld_1494 ^ (G.n - k) := by
    have := card_prod_le_lem_4 (Finset.Ico k G.n) G.π h_le_hyp_9688 G.inf_place_exp_le_lem_6
    rw [Nat.card_Ico] at this
    exact this
  have hK0 : 0 ≤ c ^ 3 * G.val_fld_1494 ^ (G.n - k) * (G.PolynomialRingsNs134 : ℝ) :=
    mul_nonneg (mul_nonneg hc3 (pow_nonneg h_le_hyp_9688 _)) (Nat.cast_nonneg _)
  have hB : ∀ ω, coreArithmeticDef_548 b (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)) ≤ ⌊c ^ 3 * G.val_fld_1494 ^ (G.n - k) * (G.PolynomialRingsNs134 : ℝ)⌋₊ := by
    intro ω
    apply Nat.le_floor
    have hlt : (coreArithmeticDef_548 b (core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)) : ℝ) ≤ (G.PolynomialRingsNs134 : ℝ) := by
      exact_mod_cast (core_arithmetic_lt_lem_790 b (G.CoreArithmeticNs286 j ω)).le
    calc (coreArithmeticDef_548 b (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.prodDef_2 k : 𝓞 L) : L) * coreArithmeticDef_548 b (core_arithmetic_iff_lem_206 b (G.CoreArithmeticNs286 j ω)) :=
          G.law.core_arithmetic_le_lem_2758 _ _
      _ ≤ c ^ 3 * G.val_fld_1494 ^ (G.n - k) * (G.PolynomialRingsNs134 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPi hc3) hlt (Nat.cast_nonneg _)
            (mul_nonneg hc3 (pow_nonneg h_le_hyp_9688 _))
  have hKu : c ^ 4 * G.val_fld_1494 ^ (G.n - k) * (G.PolynomialRingsNs134 : ℝ) * (G.u : ℝ) ≤ (G.CoreArithmeticNs3984 k : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m, G.n - k = m + 1 := ⟨G.n - k - 1, by omega⟩
    have hm' : G.n - k - 1 = m := by omega
    have h_le_hyp_9864 : (G.CoreArithmeticNs3984 k : ℝ) = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by
      simp only [CoreArithmeticNs3528.CoreArithmeticNs3984, CoreArithmeticNs3528.u, CoreArithmeticNs3528.s]
      rw [hm']
      push_cast
      ring
    have hle : c ^ 4 * G.val_fld_1494 * (G.PolynomialRingsNs134 : ℝ) ≤ (G.B₀ : ℝ) := G.prop_fld_1816
    have h_le_hyp_12138 : G.val_fld_1494 ≤ (G.u : ℝ) := by
      have h4 : 1 ≤ c ^ 4 := one_le_pow₀ hc1
      have h5 : c ^ 4 * G.val_fld_1494 ≤ (G.u : ℝ) := G.le_u
      nlinarith
    have hus : (G.u : ℝ) ≤ (G.s : ℝ) := by
      have artin_galois_eq_lem_9628 : (G.s : ℝ) = (G.u : ℝ) * (G.u : ℝ) := by
        simp only [CoreArithmeticNs3528.s, CoreArithmeticNs3528.u]
        push_cast
        ring
      have hu1 : (1 : ℝ) ≤ (G.u : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
      rw [artin_galois_eq_lem_9628]
      nlinarith
    have deriv_coeff_nat_deg_le_lem_6 : G.val_fld_1494 ^ m ≤ (G.s : ℝ) ^ m := pow_le_pow_left₀ h_le_hyp_9688 (h_le_hyp_12138.trans hus) m
    rw [h_le_hyp_9864, hm, pow_succ]
    calc c ^ 4 * (G.val_fld_1494 ^ m * G.val_fld_1494) * (G.PolynomialRingsNs134 : ℝ) * (G.u : ℝ)
        = (c ^ 4 * G.val_fld_1494 * (G.PolynomialRingsNs134 : ℝ)) * (G.val_fld_1494 ^ m * (G.u : ℝ)) := by ring
      _ ≤ (G.B₀ : ℝ) * ((G.s : ℝ) ^ m * (G.u : ℝ)) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 hu.le)
            (mul_nonneg (pow_nonneg h_le_hyp_9688 _) hu.le) (Nat.cast_nonneg _)
      _ = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by ring
  refine (card_ne_lem_10 b h_step_hyp_24806 h_step_hyp_26658 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.val_fld_1494 ^ (G.n - k) * (G.PolynomialRingsNs134 : ℝ)⌋₊ : ℝ) ≤ c ^ 3 * G.val_fld_1494 ^ (G.n - k) * (G.PolynomialRingsNs134 : ℝ) :=
    Nat.floor_le hK0
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.val_fld_1494 ^ (G.n - k) * (G.PolynomialRingsNs134 : ℝ)⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.val_fld_1494 ^ (G.n - k) * (G.PolynomialRingsNs134 : ℝ)) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_step_hyp_41072 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.val_fld_1494 ^ (G.n - k) * (G.PolynomialRingsNs134 : ℝ) * (G.u : ℝ) := by ring
    _ ≤ (G.CoreArithmeticNs3984 k : ℝ) := hKu
    _ = 1 * (G.CoreArithmeticNs3984 k : ℝ) := by ring

end AnalyticZeroFree.Field.CoreArithmeticNs562
