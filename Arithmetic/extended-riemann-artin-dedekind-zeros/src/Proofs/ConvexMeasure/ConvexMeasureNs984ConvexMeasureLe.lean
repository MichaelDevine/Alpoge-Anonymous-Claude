module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.CoreArithmeticNs1602FlatConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1602LogLe456
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs984

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440
open ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs1602

open Classical in
theorem convex_measure_le_lem_1452 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ B : towerBound → Box Q, MatrixLinearNs1134 B →
      w.ConvexMeasureNs14 ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y B) (sc.G ^ 2) (sc.G ^ 4) (sc.T ^ c₁)⁻¹ ∧
      sc.ω.ConvexMeasureNs2124 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_hyp_8564 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => B o α) →
          dist (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y B))
            ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
              (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ (sc.T ^ c₁)⁻¹ := by
  refine ⟨4 * (c₁ + 3), ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
  have h_lt_hyp_112 : (0 : ℝ) < sc.T ^ c := by positivity
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans hR.2.2.2.1
  have h_mem_hyp_3552 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have h_le_hyp_3402 : sc.T ^ c ≤ sc.G := (pow_le_pow_left₀ val_fld_2864.le h_mem_hyp_3552 c).trans hG
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hcard0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨MatrixLinearNs996, h_step_hyp_6088⟩ : ∃ MatrixLinearNs996 : ℕ, MatrixLinearNs996 = Fintype.card σ + 1 := ⟨_, rfl⟩
  have h_card_eq_hyp_38 : (MatrixLinearNs996 : ℝ) = Fintype.card σ + 1 := by rw [h_step_hyp_6088]; push_cast; ring
  have h_step_hyp_55122 : (1 : ℝ) ≤ MatrixLinearNs996 := by rw [h_card_eq_hyp_38]; linarith
  have h_le_hyp_502 : (MatrixLinearNs996 : ℝ) ≤ 2 * sc.T := by rw [h_card_eq_hyp_38]; linarith
  have h_le_hyp_4510 : sc.T ^ (c₁ + 8) ≤ sc.G := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_le_hyp_3402
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := log_le_lem_456 c₁ hT h_le_hyp_4510 h_step_hyp_55122 h_le_hyp_502
  have h_le_hyp_9536 : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
    h_ideal_eq_hyp_18.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_le_hyp_13278 : (0 : ℝ) < (sc.T ^ (c₁ + 3))⁻¹ := by positivity
  have h_le_hyp_3900 : (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have val_fld_2938 : 1 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; exact val_fld_5822)
  have h_step_hyp_26470 : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) he0 he1
  have hΛ := convexMeasureDef_106.trans ((pow_le_pow_left₀ (by linarith) h_step_hyp_26470 20).trans sc.prop_fld_1558)
  have hsum := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := MatrixLinearNs996) (by rw [Finset.card_univ, h_step_hyp_6088]; omega)
    (by rw [h_step_hyp_6088]; omega)
    (fun α => (J α).Y fun o => e.wittSubspaceDef_454 u (B o) α) (fun _ => (1 : ℝ≥0)) sc.ω
    (R₀ := sc.G) (B₀ := sc.G) (e₀ := (sc.T ^ (c₁ + 3))⁻¹) (e₁ := (sc.T ^ (c₁ + 3))⁻¹)
    (S := (MatrixLinearNs996 : ℝ) * (sc.G + 2))
    (fun α _ => (J α).mean _ (convex_measure_eq_lem_3108 e u hB α))
    (fun α _ => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (convex_measure_eq_lem_3108 e u hB α)
      exact ⟨y, hy, hd.trans h_le_hyp_9536⟩)
    (fun _ _ => le_rfl) val_fld_2938 (by linarith) h_le_hyp_13278 h_le_hyp_3900 h_le_hyp_13278 rfl hΛ
  simp only [one_smul] at hsum
  have hY : (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y B =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y fun o => e.wittSubspaceDef_454 u (B o) α := rfl
  refine ⟨?_, ?_⟩
  · rw [hY]
    refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hsum.1 n1 polynomial_rings_not_lem_24 ?_
    have : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
    linarith
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℝ, M = sc.T ^ (c₁ + 2) := ⟨_, rfl⟩
  have hM1 : sc.T ≤ M := by rw [h_step_hyp_22732]; exact le_self_pow₀ val_fld_5822 (by omega)
  have prop_fld_1538 : 0 < M := by linarith
  have h_ne_zero_hyp_806 : M ^ 4 ≤ sc.T ^ c := by
    rw [h_step_hyp_22732, ← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_mem_hyp_2276 : sc.e ≤ (M ^ 4)⁻¹ := h_ideal_eq_hyp_18.trans (inv_anti₀ (by positivity) h_ne_zero_hyp_806)
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ val_fld_2864 (by norm_num)]; norm_num; linarith
  have h_step_hyp_29554 : M⁻¹ ≤ sc.T⁻¹ := inv_anti₀ val_fld_2864 hM1
  have h_le_hyp_9894 : (M ^ 4)⁻¹ ≤ M⁻¹ := inv_anti₀ prop_fld_1538 (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨τ', h_step_hyp_7552⟩ : ∃ τ' : ℝ, τ' = 3 * (M ^ 4)⁻¹ := ⟨_, rfl⟩
  have h_step_hyp_1286 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le val_fld_5822
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]; linarith [sc.tot_deg_le_lem_36, (div_le_one val_fld_2864).mpr (show (1:ℝ) ≤ sc.T from val_fld_5822)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.prop_fld_2020]
  have hK : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
  have hKM : ((g.β * sc.T) ^ c)⁻¹ ≤ (M ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (h_ne_zero_hyp_806.trans (pow_le_pow_left₀ val_fld_2864.le h_mem_hyp_3552 c))
  have h_step_hyp_51768 : 2 * sc.τ + ((g.β * sc.T) ^ c)⁻¹ ≤ τ' := by rw [h_step_hyp_7552]; linarith
  have hττ' : sc.τ ≤ τ' := by linarith [sc.core_arithmetic_lt_lem_244, inv_nonneg.2 hK.le]
  have hτ2 : 2 * τ' ≤ 1 := by rw [h_step_hyp_7552]; linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_step_hyp_49020 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.computable_exists_lem_38 P hP).2 _
  have hq : ∀ (Q' : ℕ) [NeZero Q'], 10 * sc.Y ^ sc.n ≤ sc.τ * Q' →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q' ≤ sc.τ := by
    intro Q' _ hQ' P hP
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q'))]
    linarith [h_step_hyp_49020 P hP, pow_nonneg (hP0 P hP).le sc.n]
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.computable_exists_lem_38 P hP).2
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.log_le_fld_60
  have hW : ∀ α, ∃ J' : w.ArtinGaloisNs814 sc.ω (Q α) sc.n (st α) sc.G sc.G (sc.e + 4 * artinGaloisDef_72 (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_le_lem_586 w (J α).toArtinGaloisNs814 (J α).convex_measure_eq_lem_2594 (J α).le_one hττ' hτ2 (hq _ (J α).hat) hh
  choose h_fin_place_finite_hyp h_lt_hyp_1398 using hW
  obtain ⟨κ, h_step_hyp_31482⟩ : ∃ κ : ℝ, κ = sc.e + 4 * artinGaloisDef_72 (2 * τ') sc.T := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs842, h_nat_deg_hyp_20⟩ : ∃ CoreArithmeticNs842 : σ → Nat.Primes → Prop, CoreArithmeticNs842 = fun (α : σ) (P : Nat.Primes) => ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n),
      ConvexMeasureNs634 τ' E (core_arithmetic_iff_lem_206 fun o => e.wittSubspaceDef_454 u (B o) α) →
        dist (w.A.primeDef_126 P ((J α).Y fun o => e.wittSubspaceDef_454 u (B o) α)) (w.cone_2 P sc.n (st α) E) ≤ κ := ⟨_, rfl⟩
  have h_eq_hyp_1912 : ∀ α ∈ (Finset.univ : Finset σ), sc.ω.ConvexMeasureNs2124 sc.e (CoreArithmeticNs842 α) := by
    intro α _
    have h := (h_fin_place_finite_hyp α).names _ (convex_measure_eq_lem_3108 e u hB α)
    rw [h_lt_hyp_1398 α] at h
    rw [h_nat_deg_hyp_20, h_step_hyp_31482]
    exact h
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω Finset.univ (fun _ => sc.e) CoreArithmeticNs842 h_eq_hyp_1912) hsum.2
  have h_step_hyp_34028 : (∑ _α ∈ (Finset.univ : Finset σ), sc.e) + (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : sc.e ≤ 3 * (sc.T ^ (c₁ + 2))⁻¹ := by
      have : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := h_ideal_eq_hyp_18.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
      have : (0 : ℝ) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by positivity
      linarith
    have h2 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) :=
      mul_le_mul hcard h1 he0.le val_fld_2864.le
    have h3 := abelian_heights_le_lem_264 c₁ hT
    have h4 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ / 2 := by positivity
    linarith
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω core_arithmetic_eq_lem_7230 (le_trans le_rfl h_step_hyp_34028) ?_
  rintro P - ⟨hnm, abs_eq_lem_1044⟩ h_step_hyp_8564 _ E hE
  have val_fld_2332 : ∀ π, H * (g.β * sc.T) ^ c * Q (e.lo π) ≤ Q (e.up π) := fun π => by
    have := hC.val_fld_5682 π
    rwa [mul_one] at this
  obtain ⟨h_le_hyp_642, h_step_hyp_29080⟩ := convex_measure_eq_of_abs_zmod_lem (m := (P : ℕ) ^ sc.n) e hK sc.core_arithmetic_lt_lem_244.le hu val_fld_2332 hB hE
  obtain ⟨E', h_exp_le_hyp_114⟩ : ∃ E' : σ → towerBound → ZMod ((P : ℕ) ^ sc.n),
      E' = fun α o => e.wittSubspaceDef_454 (q := fun _ => (P : ℕ) ^ sc.n) u (fun β => E β o) α := ⟨_, rfl⟩
  have h_step_hyp_27048 : MatrixLinearNs1134 fun o α => E' α o := by rw [h_exp_le_hyp_114]; exact h_le_hyp_642
  have core_arithmetic_eq_lem_3242 : ∀ α, dist (w.A.primeDef_126 P ((J α).Y fun o => e.wittSubspaceDef_454 u (B o) α))
      (w.cone_2 P sc.n (st α) (E' α)) ≤ κ := by
    intro α
    have h := hnm α (Finset.mem_univ α)
    simp only [h_nat_deg_hyp_20] at h
    refine h (E' α) ⟨convex_measure_eq_of_zmod_lem_98 h_step_hyp_27048 α, ?_⟩
    rw [h_exp_le_hyp_114]
    exact (h_step_hyp_29080 α).trans h_step_hyp_51768
  have hc : ∀ α, w.cone_2 P sc.n (st α) (E' α) =
      (w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st α) (E' α)) := by
    intro α
    simp [CombinatoricsGraphNs232.cone_2, h_step_hyp_8564]
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := (w.sys P h_step_hyp_8564).convex_measure_eq_zero_of_zmod_lem_32 h_step_hyp_27048
  have h_step_hyp_62074 : ∀ α, primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st α) (E' α) ∈ ℒ := fun α =>
    hmem α _ (Cone.abs_mem_lem_258 _ (J α).convex_measure_eq_lem_2594)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ π, E' (e.up π) =
      fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω := by
    intro π
    rw [h_exp_le_hyp_114]
    funext ω
    exact convex_measure_prop_of_zmod_lem_272 e u _ π
  have hlo : ∀ π, E' (e.lo π) = E (e.lo π) := by
    intro π
    rw [h_exp_le_hyp_114]
    funext ω
    exact e.core_arithmetic_eq_lem_1172 u _ _ (convex_measure_eq_lem_6248 e π)
  have coreArithmeticDef_2274 : ∀ i, E' (e (Sum.inr i)) = E (e (Sum.inr i)) := by
    intro i
    rw [h_exp_le_hyp_114]
    funext ω
    exact e.core_arithmetic_eq_lem_1172 u _ _ (convex_measure_eq_lem_4528 e i)
  have h_zmod_eq_hyp_14 : (w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim
        (fun π => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e.up π))
            (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
          primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e.lo π)) (E (e.lo π)))
        (fun i => primeZmodDef_20 (w.sys P h_step_hyp_8564) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (st α) (E' α) := by
    simp only [hc]
    rw [← convex_measure_eq_lem_4208, convex_measure_eq_lem_5668 h_step_hyp_57356 e _ h_step_hyp_62074]
    simp only [mvpoly_poly_ideal_exists_lem_42, hlo, coreArithmeticDef_2274]
  rw [h_zmod_eq_hyp_14, hY]
  have h2 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P ((J α).Y fun o => e.wittSubspaceDef_454 u (B o) α))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (st α) (E' α)) ≤ ∑ _α ∈ (Finset.univ : Finset σ), κ :=
    (sum_le_lem_600 _ _ _).trans (Finset.sum_le_sum fun α _ => core_arithmetic_eq_lem_3242 α)
  have hk := convex_measure_le_lem_2800 hT hM1
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 (2 * τ') sc.T := Real.sqrt_nonneg _
  have h_le_hyp_5262 : 0 ≤ κ := by rw [h_step_hyp_31482]; linarith
  have hκ : κ ≤ 3 * M⁻¹ := by
    have : artinGaloisDef_72 (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [h_step_hyp_7552]; exact hk
    rw [h_step_hyp_31482]
    linarith
  have h3 : ∑ _α ∈ (Finset.univ : Finset σ), κ ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_hyp_22732]
    exact mul_le_mul hcard hκ h_le_hyp_5262 val_fld_2864.le
  have h4 := abelian_heights_le_lem_264 c₁ hT
  have h_eq_hyp_6180 := dist_triangle (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y fun o => e.wittSubspaceDef_454 u (B o) α))
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.A.primeDef_126 P ((J α).Y fun o => e.wittSubspaceDef_454 u (B o) α))
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (st α) (E' α))
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs984
