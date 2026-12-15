module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpPrimeLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExpPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLogPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGalois82
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1334
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree

abbrev convexMeasureDef_154 (L η : ℝ) : ℝ → ℝ := fun x => (IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) x : ℝ)

def logDef_74 (g : CoreArithmeticNs2422) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def convexMeasureDef_120 (g : CoreArithmeticNs2422) (L m : ℕ) (ℓ : ℝ) (j₁ j₂ : ℤ) : ℝ → ℝ :=
  IsLogLtPred2 (convexMeasureDef_154 (200 * ℓ) (1 / 20)) (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.convexMeasureDef_266 L / 2) j₁ j₂

def convexMeasureDef_718 (g : CoreArithmeticNs2422) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  convexMeasureDef_120 g L m ℓ 0 (logDef_74 g L m (m * wd))

def convexMeasureDef_352 (g : CoreArithmeticNs2422) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  convexMeasureDef_120 g L m ℓ (logDef_74 g L m (m * wd)) (logDef_74 g L m ((m : ℝ) ^ 2 * wd))

def IsExpSumIntegralLePred (g : CoreArithmeticNs2422) (L m h : ℕ) (ℓ wd : ℝ) (iA artinGaloisDef_970 : ℕ → ℕ) : Prop :=
  (∀ α < 2 ^ h, iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K ∧
    0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
    g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
    0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) ∧
    g.β * Real.exp (artinGaloisDef_970 α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
      (absDef_2 (2 ^ h) α (convexMeasureDef_352 g L m ℓ wd μ) - g.sumDef_520 (iA α) (artinGaloisDef_970 α) 0 μ) ^ 2 / μ ≤
    2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), convexMeasureDef_352 g L m ℓ wd μ ≤
    ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.convexMeasureDef_266 L),
      (absDef_2 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
    2 + 2 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ∀ μ, μ ≤ g.convexMeasureDef_266 L / 3 → convexMeasureDef_718 g L m ℓ wd μ = 0

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open AnalyticZeroFree.ConvexMeasureNs272

theorem artin_galois_le_of_galois_lem_2 (hP : IsLogExpSqrtExistsPred) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (g : CoreArithmeticNs2422) (L m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : CoreArithmeticNs3364) (iA artinGaloisDef_970 : ℕ → ℕ)
      {σ : Type} [Fintype σ] [DecidableEq σ] (h_step_hyp_6698 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : σ → ℕ)
      [∀ x, NeZero (q x)],
      ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd → IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970 →
      sc.ω = ω → sc.n = 1 → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ tau_2 S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      (∀ x, ConvexMeasureNs1712 κ ω m ℓ S wd 1 (q x)) → (∀ x, Real.exp ((200 * ℓ) ^ (κ + 3)) ≤ q x) →
      (∀ x x', (h_step_hyp_6698 x).2 = (h_step_hyp_6698 x').2 → q x = q x') →
      ∀ J : ∀ x, w.ConvexMeasureNs1206 sc (q x) (g.sumDef_520 (iA (h_step_hyp_6698 x).1) (artinGaloisDef_970 (h_step_hyp_6698 x).1)),
        w.CoreArithmeticNs3442 J (S ^ 3)
          (∑ x, g.β * Real.exp (artinGaloisDef_970 (h_step_hyp_6698 x).1 * g.η) * Real.log (q x) +
            Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3))
          ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨inf_place_fld_8, h_le_hyp_8596, h_eq_hyp_3608⟩ := exp_prime_le_lem_2 hP
  refine ⟨max inf_place_fld_8 31, le_max_of_le_right (by norm_num), ?_⟩
  intro w ω g L m h k Y ℓ S G wd sc iA artinGaloisDef_970 σ _ _ h_step_hyp_6698 q _ hR hE hω hn hlo hY hT hτ he val_fld_6034 hq h_step_hyp_9328 J
  subst hω
  have hκ : 31 ≤ max inf_place_fld_8 31 := le_max_right _ _
  have h_le_hyp_10646 : inf_place_fld_8 ≤ max inf_place_fld_8 31 := le_max_left _ _
  have hR₀ := hR.mono h_le_hyp_8596 h_le_hyp_10646
  obtain ⟨hS1, hw1, hm1, h_le_hyp_13276, h_step_hyp_146, h_le_hyp_1266, h_le_hyp_7418, hN, val_fld_2436, h_eq_hyp_6070⟩ := card_le_lem_272 hR hκ
  obtain ⟨hj₁, hj₁₂, htop⟩ := exp_le_lem_550 hR
  have h_ne_zero_hyp_1368 : 0 < 2 ^ h := by positivity
  have h_step_hyp_34548 : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  let a₀ : Fin (2 ^ h) := ⟨0, h_ne_zero_hyp_1368⟩
  have hqa : ∀ (a α : Fin (2 ^ h)), q (h_step_hyp_6698.symm (α, a)) = q (h_step_hyp_6698.symm (a₀, a)) := fun a α =>
    h_step_hyp_9328 _ _ (by simp)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ μ, convexMeasureDef_352 g L m ℓ wd μ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = g.convexMeasureDef_266 L / 2 * Real.exp (((logDef_74 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
      coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := ⟨_, rfl⟩
  have h_step_hyp_24042 : ∀ a : Fin (2 ^ h), w.ConvexMeasureNs74 sc.ω S 1
      (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) =>
        convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) α (convexMeasureDef_352 g L m ℓ wd μ)).toNNReal)
      (fun α => q (h_step_hyp_6698.symm (α, a)))
      ((2 : ℝ) ^ h * (Real.log (q (h_step_hyp_6698.symm (a₀, a))) * I + t * (200 * ℓ) ^ inf_place_fld_8))
      ((m : ℝ) ^ 30)⁻¹ := by
    intro a
    have hb : ConvexMeasureNs1712 inf_place_fld_8 sc.ω m ℓ S wd 1 (q (h_step_hyp_6698.symm (a₀, a))) :=
      core_arithmetic_prop_lem_1334 hS1 hw1 hm1 h_le_hyp_10646 (val_fld_6034 _)
    have := h_eq_hyp_3608 w sc.ω g L m h k Y (q (h_step_hyp_6698.symm (a₀, a))) ℓ S G wd _ _ hR₀ hb hj₁ hj₁₂ htop
    rw [hI, ht]
    exact convex_measure_prop_of_prime_lem_46 (funext fun α => (hqa a α).symm) this
  have h_ne_zero_hyp_34 : ∀ μ, 0 ≤ convexMeasureDef_352 g L m ℓ wd μ := convex_measure_le_lem_3038 g L m h_le_hyp_13276 wd
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg h_ne_zero_hyp_34
  have hAI : ((2 ^ h : ℕ) : ℝ) * I ≤
      ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) := by
    rw [hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := convexMeasureDef_352 g L m ℓ wd) (s := Set.Ioi (0 : ℝ))
      (fun μ hμ => convex_measure_eq_zero_lem_356 g L m ℓ wd (not_lt.mp hμ))]
    exact hE.2.2.1
  have h_le_hyp_6554 : 0 ≤ ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) :=
    Finset.sum_nonneg fun α _ => mul_nonneg g.val_fld_5168.le (Real.exp_pos _).le
  have hU : ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) ≤
      ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := by
    calc ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η)
        ≤ ∑ _α ∈ Finset.range (2 ^ h), 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η :=
          Finset.sum_le_sum fun α hα => ((hE.1 α (Finset.mem_range.mp hα)).2.2.2.2.2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨h_le_hyp_5542, h_step_hyp_34024⟩ := core_arithmetic_le_of_exp_lem_28 hR hκ h_le_hyp_10646 h_le_hyp_6554 hU
  have val_fld_5594 : 0 ≤ (200 * ℓ) ^ inf_place_fld_8 := by positivity
  have h_step_hyp_32630 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_hyp_6698.symm (a₀, a))) * I + t * (200 * ℓ) ^ inf_place_fld_8) ≤
      (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ inf_place_fld_8 := by
    intro a
    obtain ⟨hl, h_ne_zero_hyp_608, -, -⟩ := h_eq_hyp_6070 _ (val_fld_6034 (h_step_hyp_6698.symm (a₀, a)))
    have h1 : Real.log (q (h_step_hyp_6698.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) :=
      mul_le_mul hl hAI (by positivity) (h_ne_zero_hyp_608.trans hl)
    have h2 : ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ inf_place_fld_8) ≤
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ inf_place_fld_8 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht ▸ htop) val_fld_5594) (by positivity)
    rw [← h_step_hyp_34548]
    nlinarith [h1, h2]
  have h_step_hyp_10414 : ∀ (α : ℕ), ConvexMeasureNs1910 1 (convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) α (convexMeasureDef_352 g L m ℓ wd μ)).toNNReal) :=
    fun α => convex_measure_eq_lem_396 g L m h ℓ wd α
  have h_step_hyp_56606 : ∀ (α i : ℕ) (μ : ℝ),
      ((convexMeasureDef_644 (fun μ => (absDef_2 (2 ^ h) α (convexMeasureDef_352 g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun α i μ => convex_measure_le_lem_2050 g L m h ℓ wd α i μ
  have h_eq_hyp_5914 : ArtinGaloisNs1154 sc.ω S 1 fun x : Fin (2 ^ h) × Fin (2 ^ h) => q (h_step_hyp_6698.symm (x.1, x.2)) := fun x =>
    ⟨(h_eq_hyp_6070 _ (val_fld_6034 _)).2.2.1, (h_eq_hyp_6070 _ (val_fld_6034 _)).2.2.2⟩
  have h_step_hyp_42998 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_hyp_6698.symm (a₀, a))) * I + t * (200 * ℓ) ^ inf_place_fld_8) ≤ G :=
    fun a => (h_step_hyp_32630 a).trans (le_trans (le_mul_of_one_le_left h_le_hyp_5542 (by exact_mod_cast Nat.one_le_two_pow)) h_step_hyp_34024)
  have hBs : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_hyp_6698.symm (a₀, a))) * I + t * (200 * ℓ) ^ inf_place_fld_8) ≤ G := by
    refine le_trans ?_ h_step_hyp_34024
    calc _ ≤ ∑ _a : Fin (2 ^ h), ((m : ℝ) * ℓ ^ 2 *
            (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
          ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ inf_place_fld_8) := Finset.sum_le_sum fun a _ => h_step_hyp_32630 a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have mvpoly_poly_tot_deg_le_lem_206 := CombinatoricsGraphNs232.ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem (w := w) hR.artin_galois_eq_lem_2404 (n := 1) (A := 2 ^ h) h_step_hyp_146
    (s := fun _ _ α => convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) α (convexMeasureDef_352 g L m ℓ wd μ)).toNNReal)
    (q := fun a α => q (h_step_hyp_6698.symm (α, a)))
    (B := fun a => (2 : ℝ) ^ h * (Real.log (q (h_step_hyp_6698.symm (a₀, a))) * I + t * (200 * ℓ) ^ inf_place_fld_8))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) h_step_hyp_42998 hBs (fun _ => h_le_hyp_7418) (fun _ _ _ α => h_step_hyp_10414 α)
    (fun _ _ α i μ => h_step_hyp_56606 α i μ) h_eq_hyp_5914 h_step_hyp_24042
  have h_step_hyp_61386 : ConvexMeasureShapesNs sc.ω S 1 fun (_ : Nat.Primes) (p : Fin (2 ^ h) × Fin (2 ^ h)) =>
      convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) p.1 (convexMeasureDef_352 g L m ℓ wd μ)).toNNReal := by
    refine ⟨fun P _ => ⟨fun p => h_step_hyp_10414 _, fun p i μ => (h_step_hyp_56606 _ i μ).trans hS1⟩, ?_, fun P hP => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      have : ((2 ^ h * 2 ^ h : ℕ) : ℝ) = ((2 ^ h : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [this]; exact h_step_hyp_146
    · have h1 : 200 * ℓ ≤ (200 * ℓ) ^ (max inf_place_fld_8 31) := le_self_pow₀ h_le_hyp_13276 (by omega)
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ (40 * max inf_place_fld_8 31) := le_self_pow₀ hm1 (by omega)
      have h_mem_hyp_1914 : ℓ ≤ S := by linarith [hR.prop_fld_428, hR.prop_fld_1016, hR.prop_fld_920]
      simp only [Nat.cast_one, one_mul]
      exact (hR.log_le_fld_20 P hP).trans h_mem_hyp_1914
  have hσ := convex_measure_eq_of_prime_lem_18 h_step_hyp_6698 h_step_hyp_61386 (q := q) mvpoly_poly_tot_deg_le_lem_206
  intro X hX
  have : Nonempty σ := ⟨h_step_hyp_6698.symm (a₀, a₀)⟩
  have hcard : (Fintype.card σ : ℝ) = ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
    rw [Fintype.card_congr h_step_hyp_6698, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_lt_hyp_1032 := g.val_fld_6058
  have hd : ∀ P ∈ sc.ω.S, ∑ x, Cone.finrankSubmoduleLogDef (P : ℕ) sc.n
      (convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) (h_step_hyp_6698 x).1 (convexMeasureDef_352 g L m ℓ wd μ)).toNNReal)
      (g.sumDef_520 (iA (h_step_hyp_6698 x).1) (artinGaloisDef_970 (h_step_hyp_6698 x).1)) ≤
      Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η)) ^ 2 := by
    intro P _
    rw [hn, Real.sq_sqrt (by positivity)]
    calc _ = ∑ p : Fin (2 ^ h) × Fin (2 ^ h), Cone.finrankSubmoduleLogDef (P : ℕ) 1
          (convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) p.1 (convexMeasureDef_352 g L m ℓ wd μ)).toNNReal)
          (g.sumDef_520 (iA p.1) (artinGaloisDef_970 p.1)) := Fintype.sum_equiv h_step_hyp_6698 _ _ (fun x => rfl)
      _ = ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * Cone.finrankSubmoduleLogDef (P : ℕ) 1
          (convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) α (convexMeasureDef_352 g L m ℓ wd μ)).toNNReal)
          (g.sumDef_520 (iA α) (artinGaloisDef_970 α)) := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ),
          (absDef_2 (2 ^ h) α (convexMeasureDef_352 g L m ℓ wd μ) - g.sumDef_520 (iA α) (artinGaloisDef_970 α) 0 μ) ^ 2 / μ := by
        gcongr with α
        exact integral_le_of_prime_lem (P : ℕ) g L m h wd (by exact_mod_cast hm1) h_le_hyp_13276 α _ _
      _ = ((2 ^ h : ℕ) : ℝ) * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
          (absDef_2 (2 ^ h) α (convexMeasureDef_352 g L m ℓ wd μ) - g.sumDef_520 (iA α) (artinGaloisDef_970 α) 0 μ) ^ 2 / μ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (0 : ℝ),
          (absDef_2 (2 ^ h) α (convexMeasureDef_352 g L m ℓ wd μ) - g.sumDef_520 (iA α) (artinGaloisDef_970 α) 0 μ) ^ 2 / μ) (2 ^ h)
      _ ≤ _ := mul_le_mul_of_nonneg_left hE.2.1 (by positivity)
  have hz : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ ℓ := by
    intro P hP
    rw [hn]; simp only [Nat.cast_one, one_mul]
    exact hR.log_le_fld_20 P hP
  have h_le_hyp_12852 : S ^ 3 ≤ sc.G := hT.trans sc.polynomial_rings_le_lem_1844
  have key := w.convex_measure_prop_of_log_prime_lem_8 (sc := sc) (S := S)
    (s := fun _ x => convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) (h_step_hyp_6698 x).1 (convexMeasureDef_352 g L m ℓ wd μ)).toNNReal)
    (r := Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η))) (z := ℓ)
    (by rw [hn]; exact hσ) J (fun P _ x => by rw [hn]; exact h_step_hyp_10414 _) (fun P x i μ => h_step_hyp_56606 _ i μ)
    (Real.sqrt_nonneg _) hd hz hτ hS1 h_le_hyp_12852 ?_ ?_ ?_ X hX
  rotate_left
  · have hj0 : 0 < g.convexMeasureDef_266 L := mul_pos g.val_fld_5168 (Real.exp_pos _)
    have matrix_linear_exists_lem_1318 : 0 ≤ t := by rw [ht]; positivity
    refine val_fld_2436 _ (Finset.sum_nonneg fun a _ => ?_) hBs
    have h_ne_zero_hyp_608 := (h_eq_hyp_6070 _ (val_fld_6034 (h_step_hyp_6698.symm (a₀, a)))).2.1
    positivity
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h_le_hyp_1266
  · rw [hcard]; exact hN.trans hT
  have h_le_hyp_4022 : ∀ a : Fin (2 ^ h), 0 ≤ Real.log (q (h_step_hyp_6698.symm (a₀, a))) := fun a =>
    (h_eq_hyp_6070 _ (val_fld_6034 (h_step_hyp_6698.symm (a₀, a)))).2.1
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∑ x, g.β * Real.exp (artinGaloisDef_970 (h_step_hyp_6698 x).1 * g.η) * Real.log (q x) =
      ∑ a : Fin (2 ^ h), Real.log (q (h_step_hyp_6698.symm (a₀, a))) *
        ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) := by
    rw [← Equiv.sum_comp h_step_hyp_6698.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun α => g.β * Real.exp (artinGaloisDef_970 α * g.η)) (2 ^ h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Equiv.apply_symm_apply, hqa a α]
    ring
  have hD : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_hyp_6698.symm (a₀, a))) * I + t * (200 * ℓ) ^ inf_place_fld_8) +
      S ^ 31 ≤ ∑ x, g.β * Real.exp (artinGaloisDef_970 (h_step_hyp_6698 x).1 * g.η) * Real.log (q x) +
        Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (max inf_place_fld_8 31 + 3) := by
    have e1 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (h_step_hyp_6698.symm (a₀, a))) * I + t * (200 * ℓ) ^ inf_place_fld_8) =
        Real.log (q (h_step_hyp_6698.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) + ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ inf_place_fld_8) :=
      fun a => by rw [h_step_hyp_34548]; ring
    have h2 : ∑ a : Fin (2 ^ h), Real.log (q (h_step_hyp_6698.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        ∑ a : Fin (2 ^ h), Real.log (q (h_step_hyp_6698.symm (a₀, a))) *
          ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) +
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := by
      calc _ ≤ ∑ a : Fin (2 ^ h), (Real.log (q (h_step_hyp_6698.symm (a₀, a))) *
            ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (artinGaloisDef_970 α * g.η) +
              (m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := Finset.sum_le_sum fun a _ => by
            have hl := (h_eq_hyp_6070 _ (val_fld_6034 (h_step_hyp_6698.symm (a₀, a)))).1
            have h_step_hyp_34306 : 0 ≤ 2 * ((m : ℝ) ^ 2 * wd) := by positivity
            have hx := mul_le_mul_of_nonneg_left hAI (h_le_hyp_4022 a)
            rw [mul_add] at hx
            nlinarith [mul_le_mul_of_nonneg_right hl h_step_hyp_34306]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 := core_arithmetic_le_lem_4912 hR hκ h_le_hyp_10646 (ht ▸ htop)
    rw [core_arithmetic_eq_of_has_deriv_lem_2, hcard, Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [h2, h3]
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w key le_rfl hD ?_
  rw [hcard, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sqrt_le_lem_10 hR hκ he

end AnalyticZeroFree
