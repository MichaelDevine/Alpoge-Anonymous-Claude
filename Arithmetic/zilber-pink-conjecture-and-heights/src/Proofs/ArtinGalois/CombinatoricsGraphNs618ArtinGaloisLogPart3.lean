module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart43
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodEq952
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_prop_of_log_card_lem_22 {sc : CoreArithmeticNs3364} (hω : w.ArtinGaloisNs846 sc.ω) (hc : w.artinGaloisDef_1328 ≤ sc.T) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, ConvexMeasureNs1910 sc.n (a i))
    (ha : ∀ i k μ, a i k μ ≤ 1) {V V' : ν → towerBound → 𝓞 L} {x x' : w.W.M.F}
    (hx : w.ArtinGaloisNs2986 sc a V x) (hx' : w.ArtinGaloisNs2986 sc a V' x') {Δ : Type} [Fintype Δ] {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Loc Z) (h_step_hyp_21332 : MatrixLinearNs1134 Z) (hH : Real.log (Fintype.card Δ) ≤ sc.G) (κ : ν → Δ → 𝓞 L) {m : ℕ}
    (hm : 0 < m) (hml : (m : ℝ) < sc.lo)
    (hV' : ∀ α, card_abs_prod_le_lem (fun t => V' α t ≠ (m : 𝓞 L) * V α t + κ α (Z t)) ≤ sc.τ / 4)
    (hE : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E V ∧ Indep (fun t i => E i t) Z) :
    dist (x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 50 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have he : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_step_hyp_56812 : sc.ω.ConvexMeasureNs2124 (1 / 2) fun P =>
      dist (w.zmodZmodDef P x' ⊞₂ w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) (w.zmodZmodDef P x ⊞₂ w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤ 2 * sc.e := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hx'.2.2 hx.2.2) (by norm_num) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    have h_le_hyp_84 : sc.lo ≤ (P : ℝ) := (sc.computable_exists_lem_38 P hP).1
    obtain ⟨E, ⟨h_step_hyp_57612, h_le_hyp_11556⟩, h_step_hyp_30520⟩ := hE P hP
    have h_eq_hyp_7688 : m < (P : ℕ) := by exact_mod_cast hml.trans_le h_le_hyp_84
    have hcop : Nat.Coprime m ((P : ℕ) ^ sc.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
        ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hm h_eq_hyp_7688)))
    set u : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ sc.n))ˣ := fun _ => ZMod.unitOfCoprime m hcop with hu
    have hu' : ∀ i, ((u i : (ZMod ((P : ℕ) ^ sc.n))ˣ) : ZMod ((P : ℕ) ^ sc.n)) = (m : ZMod ((P : ℕ) ^ sc.n)) :=
      fun i => ZMod.coe_unitOfCoprime m hcop
    set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ sc.n) := fun i c => w.matrix_linear_exists_lem_470 P sc.n (i.2 • κ i.1 c) with hκ'
    set E' : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n) :=
      fun i o => (u i : ZMod ((P : ℕ) ^ sc.n)) * E i o + κ' i (Z o) with h_exp_le_hyp_114
    have hs₁ := Indep.wittSubspaceDef_454 h_step_hyp_57612 h_step_hyp_30520 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (u i)
    have hs₂ := Indep.wittSubspaceDef_454 hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
    have h_step_hyp_49948 : MatrixLinearNs1134 (fun o i => E' i o) := hs₂.1
    have h_step_hyp_38644 : ∀ α τ', card_abs_prod_le_lem (fun o => E' (α, τ') o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • V' α o)) ≤ sc.τ := by
      intro α τ'
      have hb := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_le_lem_1206 (h_le_hyp_11556 α τ') (hV' α) (A := fun o =>
        E' (α, τ') o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • V' α o)) (fun o h1 h2 => by
          simp only [not_not, ne_eq] at h1 h2 ⊢
          have core_arithmetic_eq_lem_15176 : τ' • ((m : 𝓞 L)) = (m : 𝓞 L) := by
            first
              | (rw [← nsmul_one, smul_comm, smul_one])
              | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ') m
          rw [h2, smul_add, smul_mul', map_add, w.matrix_eq_lem_990 hSp, core_arithmetic_eq_lem_15176, w.zmod_le_lem_70 hSp, ← h1]
          simp only [h_exp_le_hyp_114, hκ', hu'])
      linarith
    have d₁ := h₁ E' ⟨h_step_hyp_49948, h_step_hyp_38644⟩
    have d₂ := h₂ E ⟨h_step_hyp_57612, fun α τ' => (h_le_hyp_11556 α τ').trans (by linarith)⟩
    have hcone : (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E' i)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z =
        (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
      have key := zmod_eq_lem_952 (w.sys P h7) hs (fun i μ _ => ha i 0 μ) u κ' h_step_hyp_57612 h_step_hyp_30520
      have artin_galois_eq_lem_4406 := congrArg (w.core P).convexMeasureDef_4 key
      erw [(w.core P).convex_measure_eq_lem_510, (w.core P).convex_measure_eq_lem_510, (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82] at artin_galois_eq_lem_4406
      simp only [Cone.ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.convex_measure_eq_lem_4208] at artin_galois_eq_lem_4406
      simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
      exact artin_galois_eq_lem_4406
    rw [w.artin_galois_eq_lem_9932 hSp IsConvexMeasureExistsPred82]
    calc dist (w.zmodZmodDef P x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (w.zmodZmodDef P x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
        ≤ dist (w.zmodZmodDef P x' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E' i)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) +
          dist ((core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E' i)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
            (w.zmodZmodDef P x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 sc.polynomial_rings_le_lem_1844
  have he1 : sc.e ≤ 1 := le_trans sc.tot_deg_le_lem_36 (by rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := le_trans (by norm_num) (le_trans core_arithmetic_eq_lem_3242 w.finrank_card_le_lem_22)
  have hF0 : (IsMvpolyPolyIdealEqZeroPred12 w.W Z).integrable_integral_eq_of_tendsto_lem = 0 := (w.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have h_eq_hyp_9090 : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have h_mem_hyp_2262 : H Z ≤ √sc.G ^ 2 := by rw [h_eq_hyp_9090]; exact (AnalyticZeroFree.log_card_sum_le_lem_20 IsConvexMeasureExistsPred82).trans hH
  have hFa := artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 hsq he he1 h_mem_hyp_2262
  rw [h_eq_hyp_9090] at hFa
  have hsG : √sc.G ≤ sc.G := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have key := w.core_arithmetic_prop_lem_2284 sc hω hc hx'.2.1 hx.2.1 hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (mul_nonneg h_step_hyp_40126 (by linarith)) (by nlinarith [mul_le_mul_of_nonneg_left (show √sc.G + 1 ≤ 3000 * sc.G by linarith) h_step_hyp_40126]) h_step_hyp_56812
  linarith

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
