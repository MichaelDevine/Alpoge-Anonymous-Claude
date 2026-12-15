module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1508Log12
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs298

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs52

private theorem convex_measure_le_lem_4132 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem convex_measure_le_lem_3920 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun ω => A ω ∨ B ω) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact measureReal_union_le _ _

private theorem convex_measure_eq_of_zmod_lem_614 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : towerBound → ∀ α, ZMod (q α)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (α : τ) : MatrixLinearNs1134 fun o => Z o α := by
  have hb : CoreArithmeticNs118 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    convex_measure_prop_of_surj_lem_8 _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact IsConvexMeasureExistsPred82.comp hb

private theorem card_le_of_zmod_lem_36 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : ComplexAnalyticNs196.card_abs_prod_le_lem P ≤ (s.card : ℝ) / n := by
  classical
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

private theorem convex_measure_le_lem_2800 {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    artinGaloisDef_72 (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have prop_fld_1538 : 0 < M := by linarith
  unfold artinGaloisDef_72
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul prop_fld_1538.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have matrix_linear_eq_lem_9940 : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one prop_fld_1538]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have matrix_linear_eq_lem_662 : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [matrix_linear_eq_lem_662]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem convex_measure_eq_lem_4492 {σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Unit Empty σ) {Q : σ → ℕ}
    (u : ℤ) (X : Box Q) : e.wittSubspaceDef_454 u X (e.lo ()) = X (e.lo ()) := by
  have polynomial_rings_eq_lem_5442 : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  simp [CombinatoricsGraphPairNs.wittSubspaceDef_454, CombinatoricsGraphPairNs.absZmodDef, polynomial_rings_eq_lem_5442]

private theorem convex_measure_ne_of_abs_lem {σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo ()) ≤ Q (e.up ())) {B : towerBound → Box Q} (hB : MatrixLinearNs1134 B) :
    card_abs_prod_le_lem (fun o => ((e.wittSubspaceDef_454 u (B o) (e.up ())).val : ℤ) ≠
      ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) ≤ K⁻¹ := by
  classical
  have h_mem_hyp_1758 : MatrixLinearNs1134 fun o => B o (e.up ()) := convex_measure_eq_of_zmod_lem_614 hB _
  have h_eq_hyp_3954 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) ≤ K⁻¹ := by
    push_cast
    have h_eq_hyp_1326 : (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ Q (e.up ()) := by
      calc (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ H * Q (e.lo ()) * K := by gcongr
        _ = H * K * Q (e.lo ()) := by ring
        _ ≤ Q (e.up ()) := hQ
    rw [div_le_iff₀ h_eq_hyp_3954]
    have := mul_le_mul_of_nonneg_right h_eq_hyp_1326 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.wittSubspaceDef_454 (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z IsConvexMeasureExistsPred82
      rw [not_le] at IsConvexMeasureExistsPred82
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_step_hyp_62116 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.zmod_eq_lem_522]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ card_abs_prod_le_lem (fun o => Q (e.up ()) ≤ (B o (e.up ())).val + m * Q (e.lo ())) :=
          convex_measure_le_lem_4132 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ComplexAnalyticNs196.card_abs_prod_le_lem (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h_mem_hyp_1758 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          card_le_of_zmod_lem_36 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up ())).val < m * Q (e.lo ())) →
        ((e.wittSubspaceDef_454 u Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
      intro Z IsConvexMeasureExistsPred82
      rw [not_lt] at IsConvexMeasureExistsPred82
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_step_hyp_62116 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have polynomial_rings_eq_lem_3176 : (Z (e.up ())).val < Q (e.up ()) := ZMod.val_lt _
      rw [e.zmod_eq_lem_522]
      have hc : Z (e.up ()) + (((u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo ())).val : ℕ) : ℤ) ≤ ((Z (e.up ())).val : ℤ) := by exact_mod_cast h_step_hyp_62116.trans IsConvexMeasureExistsPred82
        push_cast at this
        linarith
      have hhi : ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) < (Q (e.up ()) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by positivity
        have h2 : ((Z (e.up ())).val : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast polynomial_rings_eq_lem_3176
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have h_eq_hyp_9392 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ card_abs_prod_le_lem (fun o => (B o (e.up ())).val < m * Q (e.lo ())) :=
          convex_measure_le_lem_4132 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ComplexAnalyticNs196.card_abs_prod_le_lem (fun y : ZMod (Q (e.up ())) => y.val < m * Q (e.lo ())) :=
          CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h_mem_hyp_1758 (fun y => y.val < m * Q (e.lo ()))
      _ ≤ ((Finset.range (m * Q (e.lo ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          card_le_of_zmod_lem_36 _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Finset.card_range, h_eq_hyp_9392]
      _ ≤ K⁻¹ := hfin

open Classical in
theorem core_arithmetic_ne_of_prime_zmod_lem (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (e : CombinatoricsGraphPairNs Unit Empty σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {u : ℤ} {H : ℝ},
    1 ≤ H → (|u| : ℝ) ≤ H → H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : towerBound → Box Q, MatrixLinearNs1134 B →
      (∀ R₁ D₁ : ℝ, 2 * sc.G + 1 ≤ R₁ → 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 ≤ D₁ →
        w.ConvexMeasureNs14 ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y B) R₁ D₁ (sc.T ^ c₁)⁻¹) ∧
      sc.ω.ConvexMeasureNs2124 (sc.T ^ c₁)⁻¹ (fun P =>
        ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => B o α) →
          dist (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y B))
              (w.cone_2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ (sc.T ^ c₁)⁻¹ ∧
            |(w.cone_2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ()))).integrable_integral_eq_of_tendsto_lem| ≤ (sc.T ^ c₁)⁻¹) := by
  refine ⟨4 * (c₁ + 2), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J u H hH hu val_fld_2332 he B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_step_hyp_14776 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844; have he0 := sc.polynomial_rings_lt_lem_40
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  set M : ℝ := sc.T ^ (c₁ + 2) with h_step_hyp_22732
  have hM1 : sc.T ≤ M := by rw [h_step_hyp_22732]; exact le_self_pow₀ val_fld_5822 (by omega)
  have prop_fld_1538 : 0 < M := by linarith
  have h_mem_hyp_1064 : M ^ 4 ≤ sc.T ^ c := by
    rw [h_step_hyp_22732, ← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_lt_hyp_112 : 0 < sc.T ^ c := by positivity
  have h_mem_hyp_2276 : sc.e ≤ (M ^ 4)⁻¹ := he.trans (inv_anti₀ (by positivity) h_mem_hyp_1064)
  have h_le_hyp_9894 : (M ^ 4)⁻¹ ≤ M⁻¹ / 100 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : 100 ≤ M ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (hT.trans hM1) 3]
    have : M⁻¹ / 100 * M ^ 4 = M ^ 3 / 100 := by field_simp
    rw [this, le_div_iff₀ (by norm_num)]; linarith
  have h_step_hyp_15548 : M⁻¹ ≤ t / 10000 := by
    have h2 : M = sc.T ^ c₁ * sc.T ^ 2 := by rw [h_step_hyp_22732, pow_add]
    have h3 : 10000 ≤ sc.T ^ 2 := by nlinarith
    rw [h2, mul_inv, ht]
    have h4 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using h3
    nlinarith [(by positivity : 0 ≤ (sc.T ^ c₁)⁻¹)]
  have h_lt_hyp_1330 : 0 < M⁻¹ := by positivity
  have h_step_hyp_1286 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le val_fld_5822
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]; linarith [sc.tot_deg_le_lem_36, (div_le_one val_fld_2864).mpr (show (1:ℝ) ≤ sc.T from val_fld_5822)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.prop_fld_2020]
  set h_step_hyp_15692 : towerBound → ZMod (Q (e.up ())) := fun o => e.wittSubspaceDef_454 u (B o) (e.up ()) with h_step_hyp_22244
  set prop_fld_274 : towerBound → ZMod (Q (e.lo ())) := fun o => B o (e.lo ()) with h_step_hyp_49520
  have hSU : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (B o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) _ hB
  have h_det_hyp_82 : MatrixLinearNs1134 h_step_hyp_15692 := convex_measure_eq_of_zmod_lem_614 hSU (e.up ())
  have h_poly_hyp_12 : MatrixLinearNs1134 prop_fld_274 := convex_measure_eq_of_zmod_lem_614 hB (e.lo ())
  have hY : (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y B = (J (e.up ())).Y h_step_hyp_15692 ⊞₂ (J (e.lo ())).Y prop_fld_274 := by
    have h : (fun o => e.wittSubspaceDef_454 u (B o) (e.lo ())) = prop_fld_274 := funext fun o => convex_measure_eq_lem_4492 e u (B o)
    rw [← h]
    exact ConvexMeasureNs1508.convex_measure_eq_lem_5282 e _ _
  obtain ⟨yx, hyx, hdx⟩ := (J (e.up ())).approx h_step_hyp_15692 h_det_hyp_82
  obtain ⟨polynomialRingsDef_766, h_step_hyp_19990, hdy⟩ := (J (e.lo ())).approx prop_fld_274 h_poly_hyp_12
  set S : ℝ := sc.G * M with h_step_hyp_43226
  have val_fld_2938 : 1 ≤ sc.G := by linarith
  have h_step_hyp_45194 : sc.G ≤ S := by rw [h_step_hyp_43226]; nlinarith
  have h_le_hyp_1344 : 100 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h_le_hyp_1362 : sc.e * M ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (h_mem_hyp_2276.trans (h_le_hyp_9894.trans (by linarith)) : sc.e ≤ M⁻¹) prop_fld_1538.le
      rwa [inv_mul_cancel₀ prop_fld_1538.ne'] at this
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, h_step_hyp_43226]; nlinarith
    have h_step_hyp_26470 : 1 ≤ sc.G / sc.e := h_step_hyp_45194.trans (h1.trans le_rfl) |>.trans' val_fld_2938
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_right₀ h_step_hyp_26470 (by norm_num)
    linarith [sc.prop_fld_1558]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hδ : 1 / S ≤ M⁻¹ / 100 := by
    rw [div_le_iff₀ hS0, h_step_hyp_43226]
    have : M⁻¹ * M = 1 := inv_mul_cancel₀ prop_fld_1538.ne'
    nlinarith
  obtain ⟨z, h_mem_hyp_2100, hz, h_step_hyp_56812⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 sc.ω h_le_hyp_1344 le_rfl hδ1 h_step_hyp_45194 h_step_hyp_45194 h_step_hyp_45194 h_step_hyp_45194 hΛ hyx h_step_hyp_19990
  have h_norm_lt_hyp_44 : dist z ((J (e.up ())).Y h_step_hyp_15692 ⊞₂ (J (e.lo ())).Y prop_fld_274) ≤ sc.e + sc.e + 1 / S := by
    calc dist z ((J (e.up ())).Y h_step_hyp_15692 ⊞₂ (J (e.lo ())).Y prop_fld_274) ≤
          dist z (yx ⊞₂ polynomialRingsDef_766) + dist (yx ⊞₂ polynomialRingsDef_766) ((J (e.up ())).Y h_step_hyp_15692 ⊞₂ (J (e.lo ())).Y prop_fld_274) := dist_triangle _ _ _
      _ ≤ 1 / S + (dist yx ((J (e.up ())).Y h_step_hyp_15692) + dist polynomialRingsDef_766 ((J (e.lo ())).Y prop_fld_274)) :=
          add_le_add hz (convex_measure_eq_lem_7224 _ _ _ _)
      _ ≤ sc.e + sc.e + 1 / S := by linarith
  refine ⟨fun R₁ D₁ hR₁ h_le_hyp_11480 => ?_, ?_⟩
  · rw [hY]
    refine ⟨z, h_mem_hyp_2100.mono ?_ ?_, ?_⟩
    · linarith
    · have h_log_le_hyp_990 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h_log_height_hyp_12 : Real.log sc.T ≤ sc.G := (Real.log_le_sub_one_of_pos val_fld_2864).trans (by linarith)
      have h_log_hyp_372 : Real.log S ≤ ((c₁ : ℝ) + 3) * sc.G := by
        rw [h_step_hyp_43226, Real.log_mul (by linarith) prop_fld_1538.ne', h_step_hyp_22732, Real.log_pow]
        push_cast
        have h1 : ((c₁ : ℝ) + 2) * Real.log sc.T ≤ ((c₁ : ℝ) + 2) * sc.G :=
          mul_le_mul_of_nonneg_left h_log_height_hyp_12 (by positivity)
        linarith
      have h_ne_zero_hyp_608 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hc3 : (0 : ℝ) ≤ (c₁ : ℝ) + 3 := by positivity
      have linear_recurrence_eq_lem_486 : 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S ≤ 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) := by
        apply mul_le_mul _ h_log_hyp_372 h_ne_zero_hyp_608 (by positivity)
        linarith
      have linear_recurrence_eq_lem_500 : sc.G + sc.G ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by
        have h1 : sc.G ≤ sc.G ^ 2 := by nlinarith
        have h2 : 3 * sc.G ^ 2 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hc3, (Nat.cast_nonneg c₁ : (0 : ℝ) ≤ c₁)]) (by positivity)
        linarith
      have linear_recurrence_eq_lem_320 : 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) = 3 * 10 ^ 4 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have linear_recurrence_eq_lem_844 : 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 = 10 ^ 6 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have linear_recurrence_eq_lem_372 : 0 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by positivity
      linarith
    · linarith
  ·
    set τ' : ℝ := 3 * (M ^ 4)⁻¹ with h_step_hyp_7552
    have hττ' : sc.τ ≤ τ' := by
      rw [h_step_hyp_7552]
      have : 0 ≤ (M ^ 4)⁻¹ := by positivity
      linarith
    have h_le_hyp_6914 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hτ2 : 2 * τ' ≤ 1 := by rw [h_step_hyp_7552]; linarith
    have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
    have h_step_hyp_49020 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
      pow_le_pow_left₀ (hP0 P hP).le (sc.computable_exists_lem_38 P hP).2 _
    have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
        ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
      intro Q _ hQ P hP
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q))]
      linarith [h_step_hyp_49020 P hP, pow_nonneg (hP0 P hP).le sc.n]
    have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
      intro P hP
      have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.computable_exists_lem_38 P hP).2
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.log_le_fld_60
    obtain ⟨h_matrix_hyp_68, h_supp_ne_hyp⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_le_lem_586 w (J (e.up ())).toArtinGaloisNs814 (J (e.up ())).convex_measure_eq_lem_2594 (J (e.up ())).le_one
      hττ' hτ2 (hq _ (J (e.up ())).hat) hh
    obtain ⟨idealDef_86, h_eq_hyp_502⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_le_lem_586 w (J (e.lo ())).toArtinGaloisNs814 (J (e.lo ())).convex_measure_eq_lem_2594 (J (e.lo ())).le_one
      hττ' hτ2 (hq _ (J (e.lo ())).hat) hh
    have h_le_hyp_1094 := h_matrix_hyp_68.names h_step_hyp_15692 h_det_hyp_82
    have h_eq_hyp_2344 := idealDef_86.names prop_fld_274 h_poly_hyp_12
    rw [h_supp_ne_hyp] at h_le_hyp_1094
    rw [h_eq_hyp_502] at h_eq_hyp_2344
    have hk := convex_measure_le_lem_2800 hT hM1
    have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h_le_hyp_1094 h_eq_hyp_2344) h_step_hyp_56812
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω core_arithmetic_eq_lem_7230 (by linarith) ?_
    rintro P - ⟨⟨hx, hy⟩, matrix_linear_eq_lem_13028, -⟩ E ⟨h_step_hyp_57612, h_step_hyp_29080⟩
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    set core_arithmetic_eq_lem_20154 : towerBound → ZMod ((P : ℕ) ^ sc.n) := fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
      E (e.lo ()) ω with h_step_hyp_54120
    have coeff_ne_zero_of_val_lem : e.up () ≠ e.lo () := fun h => by simpa using e.injective h
    have h_step_hyp_44606 : MatrixLinearNs1134 core_arithmetic_eq_lem_20154 := by
      let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →+ ZMod ((P : ℕ) ^ sc.n) :=
        { toFun := fun X => X (e.up ()) + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * X (e.lo ())
          map_zero' := by simp
          map_add' := fun X X' => by simp only [Pi.add_apply]; ring }
      have hf : CoreArithmeticNs118 f := convex_measure_prop_of_surj_lem_8 f (fun y => ⟨Function.update 0 (e.up ()) y, by simp [f, Function.update_of_ne coeff_ne_zero_of_val_lem.symm]⟩)
      exact h_step_hyp_57612.comp hf
    have h_step_hyp_2908 : MatrixLinearNs1134 (E (e.lo ())) := convex_measure_eq_of_zmod_lem_614 h_step_hyp_57612 (e.lo ())
    have h_step_hyp_50244 : card_abs_prod_le_lem (fun o => core_arithmetic_eq_lem_20154 o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 h_step_hyp_15692) o) ≤ τ' := by
      calc card_abs_prod_le_lem (fun o => core_arithmetic_eq_lem_20154 o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 h_step_hyp_15692) o) ≤
            card_abs_prod_le_lem (fun o => (E (e.up ()) o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => B o (e.up ())) o ∨
              E (e.lo ()) o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => B o (e.lo ())) o) ∨
              ((e.wittSubspaceDef_454 u (B o) (e.up ())).val : ℤ) ≠
                ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) := by
            refine convex_measure_le_lem_4132 fun o h => ?_
            by_contra hn
            simp only [not_or, not_not] at hn
            obtain ⟨⟨h1, h2⟩, h3⟩ := hn
            apply h
            simp only [h_step_hyp_54120, h_step_hyp_22244, matrixLinearDef_666, core_arithmetic_iff_lem_206] at h1 h2 ⊢
            rw [h1, h2, h3]
            push_cast
            ring
        _ ≤ (sc.τ + sc.τ) + (sc.T ^ c)⁻¹ :=
            (convex_measure_le_lem_3920 _ _).trans (add_le_add ((convex_measure_le_lem_3920 _ _).trans (add_le_add (h_step_hyp_29080 _) (h_step_hyp_29080 _)))
              (convex_measure_ne_of_abs_lem e h_lt_hyp_112 hu val_fld_2332 hB))
        _ ≤ τ' := by
            have : (sc.T ^ c)⁻¹ ≤ (M ^ 4)⁻¹ := inv_anti₀ (by positivity) h_mem_hyp_1064
            rw [h_step_hyp_7552]; linarith
    have hxE := hx core_arithmetic_eq_lem_20154 ⟨h_step_hyp_44606, h_step_hyp_50244⟩
    have polynomial_rings_eq_lem_5492 := hy (E (e.lo ())) ⟨h_step_hyp_2908, (h_step_hyp_29080 (e.lo ())).trans hττ'⟩
    have d1 : dist (w.A.primeDef_126 P ((J (e.up ())).Y h_step_hyp_15692 ⊞₂ (J (e.lo ())).Y prop_fld_274)) (w.A.primeDef_126 P z) ≤
        sc.e + sc.e + 1 / S := by
      refine (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans ?_
      rw [dist_comm]; exact h_norm_lt_hyp_44
    have d3 : dist (w.A.primeDef_126 P yx ⊞₂ w.A.primeDef_126 P polynomialRingsDef_766)
        (w.A.primeDef_126 P ((J (e.up ())).Y h_step_hyp_15692) ⊞₂ w.A.primeDef_126 P ((J (e.lo ())).Y prop_fld_274)) ≤ sc.e + sc.e :=
      (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ((w.core_arithmetic_le_of_prime_lem_46 P _ _).trans hdx) ((w.core_arithmetic_le_of_prime_lem_46 P _ _).trans hdy))
    have core_arithmetic_le_lem_3474 : dist (w.A.primeDef_126 P ((J (e.up ())).Y h_step_hyp_15692) ⊞₂ w.A.primeDef_126 P ((J (e.lo ())).Y prop_fld_274))
        (w.cone_2 P sc.n (st (e.up ())) core_arithmetic_eq_lem_20154 ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤
        (sc.e + 4 * artinGaloisDef_72 (2 * τ') sc.T) + (sc.e + 4 * artinGaloisDef_72 (2 * τ') sc.T) :=
      (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add hxE polynomial_rings_eq_lem_5492)
    have d := dist_triangle4 (w.A.primeDef_126 P ((J (e.up ())).Y h_step_hyp_15692 ⊞₂ (J (e.lo ())).Y prop_fld_274)) (w.A.primeDef_126 P z)
      (w.A.primeDef_126 P yx ⊞₂ w.A.primeDef_126 P polynomialRingsDef_766) (w.cone_2 P sc.n (st (e.up ())) core_arithmetic_eq_lem_20154 ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ())))
    have h_eq_hyp_284 := dist_triangle (w.A.primeDef_126 P yx ⊞₂ w.A.primeDef_126 P polynomialRingsDef_766)
      (w.A.primeDef_126 P ((J (e.up ())).Y h_step_hyp_15692) ⊞₂ w.A.primeDef_126 P ((J (e.lo ())).Y prop_fld_274))
      (w.cone_2 P sc.n (st (e.up ())) core_arithmetic_eq_lem_20154 ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ())))
    have h_step_hyp_41374 : artinGaloisDef_72 (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [h_step_hyp_7552]; exact hk
    have hdist : dist (w.A.primeDef_126 P ((J (e.up ())).Y h_step_hyp_15692 ⊞₂ (J (e.lo ())).Y prop_fld_274))
        (w.cone_2 P sc.n (st (e.up ())) core_arithmetic_eq_lem_20154 ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ t := by
      linarith
    rw [hY]
    refine ⟨hdist, ?_⟩
    have h_step_hyp_8962 : mass_2 ((w.A.res P).M.Sub Unit) = 1 := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.convex_measure_eq_lem_1214 (w.A.res P)
    have hm := PlacedTensorLiouville.FilteredRingGrading.abs_le_lem_2170 h_step_hyp_8962 (w.A.primeDef_126 P ((J (e.up ())).Y h_step_hyp_15692 ⊞₂ (J (e.lo ())).Y prop_fld_274))
      (w.cone_2 P sc.n (st (e.up ())) core_arithmetic_eq_lem_20154 ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ())))
    rw [(convex_measure_eq_lem_1674 P _).1, PlacedTensorLiouville.FilteredRingGrading.convex_measure_eq_lem_1062, (J (e.up ())).mean h_step_hyp_15692 h_det_hyp_82, (J (e.lo ())).mean prop_fld_274 h_poly_hyp_12, add_zero,
      zero_sub, abs_neg] at hm
    exact hm.trans hdist

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs298
