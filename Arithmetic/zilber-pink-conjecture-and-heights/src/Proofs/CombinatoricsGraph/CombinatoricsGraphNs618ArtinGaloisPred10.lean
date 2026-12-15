module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGaloisNs2076
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CombinatoricsGraphPred4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ArtinGaloisLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpMem20
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3052

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → WittSubspaceNs8 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

def IsArtinGaloisPropPred10 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) (V₀ : towerBound → ∀ _ : σ, ZMod (ST.h ^ 2))
    (H : towerBound → ∀ _ : σ, ZMod ST.h) (L : towerBound → ∀ α, ZMod (ST.D α)) : towerBound → ∀ α, ZMod (ST.D α * ST.h ^ 2) :=
  fun ω α => (((V₀ ω α + (((H ω α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (L ω α).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def artinGaloisDef_1214 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) (s₀ : ℝ≥0) (G : towerBound → ST.CoreArithmeticNs2822) : w.A.M.F :=
  (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal)
        (fun α ω => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 G

def artinGaloisDef_178 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) : ℝ :=
  coreArithmeticDef_620 (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.val_fld_3164.τ) ST.val_fld_3164.T

private theorem combinatorics_graph_le_lem_520 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_7224 x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

private theorem convex_measure_eq_of_zmod_lem_488 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) {G : towerBound → ST.CoreArithmeticNs2822} (hG : MatrixLinearNs1134 G) :
    (MatrixLinearNs1134 fun ω α => (G ω).1 α) ∧
      MatrixLinearNs1134 fun ω α => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.CoreArithmeticNs2822 → (∀ α, ZMod (ST.val_fld_1148 α)) × ((∀ α, ZMod (ST.D α * ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h)) :=
    fun p => (p.1, fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, h_step_hyp_32114⟩ := he
      subst hu h_step_hyp_32114
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have log_height_le_lem_26 := congrArg (· / ST.D α) e1
        have absDef_164 := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α).val_lt, zero_add] at log_height_le_lem_26
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α).val_lt] at absDef_164
        have core_arithmetic_eq_lem_15176 := ZMod.val_injective _ log_height_le_lem_26
        exact ⟨add_right_cancel core_arithmetic_eq_lem_15176, ZMod.val_injective _ absDef_164⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => (key α).1) (Prod.ext rfl (funext fun α => (key α).2)))
    · simp only [ArtinGaloisNs2076.CoreArithmeticNs2822, Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have hf := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hG (Equiv.ofBijective f hfb)
  exact ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hf, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hf)⟩

private theorem card_le_lem_628 {sc₁ : CoreArithmeticNs3364} {qq : σ → ℕ} [∀ α, NeZero (qq α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (CombinatoricsGraphNs80 : ∀ α, w.ConvexMeasureNs1206 sc₁ (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) {z : ℝ}
    (hg : ∀ α, sumIntegralDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z) (Y : ∀ α, towerBound → ZMod (qq α))
    (hY : MatrixLinearNs1134 fun ω α => Y α ω) : norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 CombinatoricsGraphNs80 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := CombinatoricsGraphNs232.sum_le_of_zmod_lem_24 w CombinatoricsGraphNs80 hs hY
  have hsum : ∑ α, (sumIntegralDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (sumIntegralDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 CombinatoricsGraphNs80 s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 CombinatoricsGraphNs80 s' Y) = √(norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 CombinatoricsGraphNs80 s' Y) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

private theorem log_le_lem_1428 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hP2 : (2 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.two_le
  have h_step_hyp_26740 : (1 : ℝ) ≤ ST.h := by
    have h_eq_hyp_5498 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    exact h_eq_hyp_5498.trans ST.prop_fld_1688
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have h_eq_hyp_2530 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (200 : ℝ) ≤ q α := by
    have := ST.prop_fld_600 α
    have mvpoly_poly_tot_deg_le_lem_206 : (2 : ℝ) * 1 * 1 * 100 ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem log_le_lem_680 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    sumIntegralDef ST.val_fld_3164.n (sumDef_524 g (S α) (hi α) (s α) P (s α) k)
        (sumDef_524 g (S α) (hi α) (s α) P (s α) k) + 100 * ST.val_fld_3164.e * ST.val_fld_3164.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hspec := convex_measure_le_of_prime_lem_16 sc.n g P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.val_fld_3164.n = sc.n := ST.val_fld_3396.2.1
  have hg : sumIntegralDef ST.val_fld_3164.n (sumDef_524 g (S α) (hi α) (s α) P (s α) k)
      (sumDef_524 g (S α) (hi α) (s α) P (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.val_fld_3164.n * (g.K * g.η) := convex_measure_le_of_measurable_lem_44 hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.log_le_fld_22 α
  have he : 100 * ST.val_fld_3164.e * ST.val_fld_3164.T ≤ 1 := by
    rw [ST.e'', ST.val_fld_3396.2.2.2.2]
    have val_fld_5644 : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact val_fld_5644
  have := log_le_lem_1428 ST α
  linarith

private theorem card_le_of_log_lem_8 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) {G : towerBound → ST.CoreArithmeticNs2822} (hG : Loc G) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hcard : (Fintype.card ST.CoreArithmeticNs2822 : ℝ) ≤ ∏ α, (q α : ℝ) ^ 4 := by
    simp only [ArtinGaloisNs2076.CoreArithmeticNs2822, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun α _ => by positivity) fun α _ => ?_
    have h_lt_hyp_1052 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have h_eq_hyp_2530 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have h_le_hyp_6554 : (0 : ℝ) ≤ ST.val_fld_1148 α := Nat.cast_nonneg _
    have h_mem_hyp_3974 : (ST.val_fld_1148 α : ℝ) ≤ q α := by nlinarith [ST.prop_fld_2316 α]
    have h_diff_hyp_40 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.prop_fld_600 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ (P : ℕ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    calc (ST.val_fld_1148 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
          gcongr
      _ = (q α : ℝ) ^ 4 := by ring
  have polynomial_rings_eq_lem_1442 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.CoreArithmeticNs2822) := log_card_sum_le_lem_20 hG
      _ ≤ Real.log (∏ α, (q α : ℝ) ^ 4) :=
          Real.log_le_log (by exact_mod_cast Fintype.card_pos) hcard
      _ = ∑ α, 4 * Real.log (q α) := by
          rw [Real.log_prod fun α _ => (pow_pos (polynomial_rings_eq_lem_1442 α) 4).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by linarith [hq α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [convex_measure_eq_lem_5852 hG]; exact hH
  calc norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 G) = √(norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 G) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem artin_galois_prop_of_log_card_lem_10 {z : ℝ} {v : σ → ℕ} [∀ α, NeZero (v α)] (hq : ∀ α, Real.log (q α) ≤ z)
    (core_arithmetic_eq_lem_15176 : ∀ α, Real.log (v α) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) (A : MatrixLinearNs110)
    {Γ : σ → Type} (F : ∀ α, ZMod (q α) × Fin (v α) → Γ α) (X : towerBound → ∀ α, ZMod (q α))
    (Rx : towerBound → ∀ α, Fin (v α)) (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Rx)) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => s' α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, towerBound → ZMod (q α) × Fin (v α) := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) ≃ (∀ α, ZMod (q α) × Fin (v α)) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_step_hyp_21332 : MatrixLinearNs1134 fun ω α => Z α ω := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e
  have hI : CombinatoricsGraphNs454 Z := (convex_measure_iff_lem_316.mp h_step_hyp_21332).2
  have hL : ∀ α, Loc (Z α) := fun α => ((convex_measure_iff_lem_316.mp h_step_hyp_21332).1 α).1
  have h_eq_hyp_9734 : ∀ α, IsConvexMeasureEqPred184 (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have h_step_hyp_57816 : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.convex_measure_eq_lem_7476 (hL α) (h_eq_hyp_9734 α)
  have hc : ∀ α, (s' α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (Z α) (s' α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))) := fun α => by
    have hm : (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))).integrable_integral_eq_of_tendsto_lem = 0 :=
      (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (h_step_hyp_57816 α))).1
    exact ⟨by rw [FilteredRingGrading.integral_le_lem_12, hm, mul_zero], (closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 (h_step_hyp_57816 α)).mono (h_eq_hyp_9734 α))⟩
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hI hc hc
  have hper : ∀ α, norm_integral_eq_of_measurable_lem (s' α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have h_le_hyp_1782 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := log_card_sum_le_lem_82 (hL α) (h_eq_hyp_9734 α)
    have h_step_hyp_49376 : H (Z α) ≤ Real.log (Fintype.card (ZMod (q α) × Fin (v α))) := log_card_sum_le_lem_20 (hL α)
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have abs_sum_le_lem_246 : (0 : ℝ) < v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
    have norm_le_lem_26 : Real.log (Fintype.card (ZMod (q α) × Fin (v α))) = Real.log (q α) + Real.log (v α) := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.cast_mul, Real.log_mul polynomial_rings_eq_lem_1442.ne' abs_sum_le_lem_246.ne']
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have det_eq_lem_132 : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have h_step_hyp_24646 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [convex_measure_eq_lem_5852 (h_step_hyp_57816 α)]; linarith [hq α, core_arithmetic_eq_lem_15176 α]
    rw [convex_measure_eq_lem_6884, mul_pow]
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right det_eq_lem_132 h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left h_step_hyp_24646 (sq_nonneg _)
  have h2 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => s' α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => s' α • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem artin_galois_prop_lem_1414 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) (s₀ : ℝ≥0) :
    Eqv (artinGaloisDef_1214 ST s₀) ∧ ∀ G : towerBound → ST.CoreArithmeticNs2822, MatrixLinearNs1134 G → (artinGaloisDef_1214 ST s₀ G).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 G (artinGaloisDef_1214 ST s₀ G) := by
  refine ⟨fun matrixLinearDef_1292 G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := convex_measure_eq_of_zmod_lem_488 ST hG
    have e1 := CombinatoricsGraphNs232.zmod_eq_lem_346 w ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) matrixLinearDef_1292 (fun ω α => (G ω).1 α) hu
    have e2 := CombinatoricsGraphNs232.zmod_eq_lem_346 w ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) matrixLinearDef_1292
      (fun ω α => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold artinGaloisDef_1214
    rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm matrixLinearDef_1292 s₀, convex_measure_eq_lem_5350 matrixLinearDef_1292 hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := convex_measure_eq_of_zmod_lem_488 ST hG
    refine ⟨?_, ?_⟩
    · unfold artinGaloisDef_1214
      have hm : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 G).integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hG.1)).1
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, CombinatoricsGraphNs232.combinatorics_graph_eq_zero_of_zmod_lem_8 w _ _ hu, CombinatoricsGraphNs232.combinatorics_graph_eq_zero_of_zmod_lem_8 w _ _ hy, hm]
      simp
    · unfold artinGaloisDef_1214
      have h1 : ConvexMeasureConeNs2 G (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (CombinatoricsGraphNs232.combinatorics_graph_eq_of_zmod_lem_94 w ST.CoreArithmeticNs896 _ hu).mono fun ω ω' h => by dsimp only; rw [h]
      have h2 : ConvexMeasureConeNs2 G (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) fun α ω =>
          IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (CombinatoricsGraphNs232.combinatorics_graph_eq_of_zmod_lem_94 w ST.CoreArithmeticNs684 _ hy).mono fun ω ω' h => by simp only [IsArtinGaloisPropPred10, h]
      have h3 : ConvexMeasureConeNs2 G (s₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 G) := (closed_abs_eq_lem_2 G).1.smul _ _ (convex_measure_eq_lem_6708 hG.1)
      exact (closed_abs_eq_lem_2 G).1.box _ ((closed_abs_eq_lem_2 G).1.box _ h1 _ h2) _ h3

theorem artin_galois_prop_of_log_card_lem_4 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (X : ∀ α, towerBound → ZMod (q α)) (hX : MatrixLinearNs1134 fun ω α => X α ω) :
    norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) ≤ 3 * sc.T := by
  have hI : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp hX).2
  have hc : ∀ α, ((J α).Y (X α)).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).mean (X α) ((convex_measure_iff_lem_316.mp hX).1 α), (J α).fix (X α) ((convex_measure_iff_lem_316.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hsq : norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold CombinatoricsGraphNs232.IsZmodEqPred2
    rw [hn]
    calc ∑ α, norm_integral_eq_of_measurable_lem ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w (J α) ((convex_measure_iff_lem_316.mp hX).1 α)
          have h0 := convex_measure_eq_zero_lem_728 ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := convex_measure_eq_zero_lem_728 (w.IsZmodEqPred2 J X)
  nlinarith

theorem artin_galois_prop_of_log_card_lem_30 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, towerBound → ZMod (ST.val_fld_1148 α)) (hU : MatrixLinearNs1134 fun ω α => U α ω)
    (Y : ∀ α, towerBound → ZMod (ST.D α * ST.h ^ 2)) (hY : MatrixLinearNs1134 fun ω α => Y α ω) :
    norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      norm_integral_eq_of_measurable_lem (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hg : ∀ α (k : ℕ), sumIntegralDef ST.val_fld_3164.n (sumDef_524 g (S α) (hi α) (s α) P (s α) k)
      (sumDef_524 g (S α) (hi α) (s α) P (s α) k) + 100 * ST.val_fld_3164.e * ST.val_fld_3164.T ≤ 2 * z := fun α k =>
    (log_le_lem_680 ST hf hs0 α k).trans (by linarith [hq α])
  exact ⟨card_le_lem_628 ST.CoreArithmeticNs896 hs' (fun α => hg α 0) U hU, card_le_lem_628 ST.CoreArithmeticNs684 hs' (fun α => hg α 1) Y hY⟩

theorem artin_galois_prop_of_ideal_log_lem (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS)
    (h_step_hyp_30200 : ∀ α, (S α).Below (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Ω : σ → ℕ) (h_step_hyp_14296 : ∀ α, 1 ≤ Ω α) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (core_arithmetic_eq_lem_15176 : ∀ α, Real.log (v α) ≤ z) (X : towerBound → ∀ α, ZMod (q α)) (Rx : towerBound → ∀ α, Fin (v α)) (G : towerBound → ST.CoreArithmeticNs2822)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G)) :
    norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
              (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ artinGaloisDef_1214 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      norm_integral_eq_of_measurable_lem (artinGaloisDef_1214 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : MatrixLinearNs1134 G := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hU
  have hXR : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Rx) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hU
  obtain ⟨hu, hy⟩ := convex_measure_eq_of_zmod_lem_488 ST hG
  obtain ⟨ha, hb⟩ := artin_galois_prop_of_log_card_lem_30 ST h_step_hyp_30200 hf hP hσ hs hs₀ h_eq_hyp_9780 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := card_le_of_log_lem_8 ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB := artin_galois_prop_of_log_card_lem_10 hq core_arithmetic_eq_lem_15176 hs' w.A
    (fun α p => (((p.1.val : ℕ) : ZMod (P : ℕ)), p.1.val / Ω α, p.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have h_step_hyp_56404 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h_le_hyp_10484 : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : norm_integral_eq_of_measurable_lem (artinGaloisDef_1214 ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold artinGaloisDef_1214
    have e1 := combinatorics_graph_le_lem_520
      (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal)
        (fun α ω => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 G)
    have e2 := combinatorics_graph_le_lem_520 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal)
        (fun α ω => IsArtinGaloisPropPred10 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [convex_measure_eq_lem_6884] at e1
    rw [h2] at ha hb
    have matrix_linear_eq_lem_9940 : (s₀ : ℝ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF h_le_hyp_10484
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg h_le_hyp_10484 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have matrix_linear_eq_lem_662 := combinatorics_graph_le_lem_520 (core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
    (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) (artinGaloisDef_1214 ST s₀ G)
  linarith

end AnalyticZeroFree
