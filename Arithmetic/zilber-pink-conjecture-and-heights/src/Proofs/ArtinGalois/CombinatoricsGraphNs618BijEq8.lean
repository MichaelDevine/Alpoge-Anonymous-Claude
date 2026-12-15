module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart35
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs2052

theorem bij_eq_lem_8 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0]
    [NeZero M] [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : convexMeasureDef_696 D q => (zmodDef_256 m0 M x, zmodDef_220 m0 M v x)) := by
  subst hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_hyp_61992 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => Nat.div_lt_of_lt_mul (Nat.mod_lt a h_step_hyp_61992)
  have hc : ∀ z : ZMod (m0 * M * v), z.val / (m0 * M) < v := fun z => Nat.div_lt_of_lt_mul (ZMod.val_lt z)
  have key : ∀ a : ℕ, a = m0 * M * (a / (m0 * M)) + (m0 * (a % (m0 * M) / m0) + a % m0) := by
    intro a
    have h1 := Nat.div_add_mod a (m0 * M)
    have h2 := Nat.div_add_mod (a % (m0 * M)) m0
    rw [Nat.mod_mul_right_mod] at h2
    linarith
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    have e1 := congrFun (congrArg Prod.fst h) j
    have e2 := congrFun (congrArg (fun r => r.2.1) h) j
    have matrix_linear_eq_lem_9940 := congrFun (congrArg (fun r => r.2.2) h) j
    simp only [zmodDef_256, zmodDef_220] at e1 e2 matrix_linear_eq_lem_9940
    rw [ZMod.natCast_eq_natCast_iff'] at e1 e2 matrix_linear_eq_lem_9940
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    apply ZMod.val_injective
    rw [key (x j).val, key (y j).val, e1, e2, matrix_linear_eq_lem_9940]
  · simp only [convexMeasureDef_696, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    ring

end ArtinGaloisNs2052

namespace ArtinGaloisNs2016

open Classical in
theorem core_arithmetic_exists_lem_218 (h_step_hyp_19436 : IsCardGaloisExistsPred L) :
    ∃ mvpoly_poly_coeff_le_lem_92 : ℕ, ∀ {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {sumDef_204 : κ → ℕ}
      [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] [NeZero w.m0] (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364), mvpoly_poly_coeff_le_lem_92 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : CoreArithmeticNs3364, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.val_fld_3164.T → w.ArtinGaloisNs1530 mvpoly_poly_coeff_le_lem_92 s D.g →
    ∀ (J : ∀ α, w.PolynomialRingsNs1196 s (D.M α) (fun τ' => (artinGaloisDef_316 D.σ (D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)) ((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)) τ').convex_measure_eq_lem_2594)) (X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364), MatrixLinearNs1134 (fun o i => X i o) →
    ∃ (witt_fld : Type) (_ : Fintype witt_fld) (Z : towerBound → witt_fld) (MatrixLinearNs1282 : w.W.M.F),
      MatrixLinearNs1134 (fun o => ((fun i => X i o), Z o)) ∧ MatrixLinearNs1134 (fun o i => (artinGaloisDef_1618 D X i o, D.artinGaloisDef_352 X i o)) ∧
      Indep (fun o i => (artinGaloisDef_1618 D X i o, D.artinGaloisDef_352 X i o)) Z ∧
      ConvexMeasureConeNs14 MatrixLinearNs1282 ∧ MatrixLinearNs1282.integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 Z MatrixLinearNs1282 ∧ norm_integral_eq_of_measurable_lem MatrixLinearNs1282 ≤ D.val_fld_3164.T ^ 4 ∧
      (∀ c', mvpoly_poly_coeff_le_lem_92 ≤ c' → w.ConvexMeasureNs14 MatrixLinearNs1282 (D.val_fld_3164.T ^ c') (D.g.β * D.val_fld_3164.T ^ c') (D.val_fld_3164.T ^ 20)⁻¹) ∧
      ∀ p ∈ D.Ps, (w.norm_iff_lem p).b ((w.artinGaloisDef_958 (fun i : κ × Fin D.N => J i.1) (artinGaloisDef_1618 D X) ⊞₂ MatrixLinearNs1282) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o i => D.artinGaloisDef_352 X i o)) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.val_fld_3164.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.val_fld_3164.T := by
  obtain ⟨cc, hcap⟩ := h_step_hyp_19436
  refine ⟨cc, ?_⟩
  intro w c c₁ k κ _ _ sumDef_204 _ matrix_linear_exists_lem_1364 _ _ D h_eq_zero_hyp_128 hk hc s hsn hsY h_sum_hyp_338 h_card_lt_hyp J X hX
  have h_le_hyp_13692 : 100 ≤ D.sc.T := D.sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 ≤ D.sc.T := by linarith
  have val_fld_5822 : 1 ≤ D.sc.T := by linarith
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by omega
  have h_eq_hyp_2854 : s.T = D.sc.T ^ k := h_sum_hyp_338.trans D.val_fld_4912.2.2.2.2.1
  have hTs : D.sc.T ≤ s.T := by rw [h_eq_hyp_2854]; exact le_self_pow₀ val_fld_5822 core_arithmetic_exists_lem_758
  have h_le_hyp_12494 : 1 ≤ s.T := val_fld_5822.trans hTs
  have h_ne_zero_hyp_1696 : 0 < D.g.β := D.g.val_fld_5168
  have h_le_hyp_2972 : 1 ≤ D.g.β := (one_le_pow₀ val_fld_5822).trans D.exp_eventually_lem_18.1.2.2.2.1
  have hη : s.T⁻¹ ≤ D.g.η := (inv_anti₀ (by linarith) hTs).trans D.prop_fld_2004
  have h_mem_hyp_2608 : 0 ≤ D.sc.Y := by
    obtain ⟨P, hP⟩ : D.sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [D.sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    exact (by positivity : (0 : ℝ) ≤ (P : ℝ)).trans (D.sc.computable_exists_lem_38 P hP).2
  have hcard : ((Fintype.card (κ × Fin D.N) : ℕ) : ℝ) ≤ s.T := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, h_eq_hyp_2854]
    have h1 := D.card_le
    have h2 := D.exp_le_lem_612
    rw [D.inner'.2.2.2.2.1, ← pow_mul] at h2
    have h3 : D.sc.T ^ (20 * c₁) + 1 ≤ D.sc.T * D.sc.T ^ (20 * c₁) := by
      have := one_le_pow₀ val_fld_5822 (n := 20 * c₁)
      nlinarith
    calc (Fintype.card κ : ℝ) * D.N ≤ D.sc.T * (D.sc.T * D.sc.T ^ (20 * c₁)) :=
          mul_le_mul h1 (h2.trans h3) (Nat.cast_nonneg _) val_fld_2864
      _ = D.sc.T ^ (20 * c₁ + 2) := by ring
      _ ≤ D.sc.T ^ k := pow_le_pow_right₀ val_fld_5822 hk
  have h_eq_hyp_9116 : ∀ a : κ × Fin D.N, D.iA a.1 ≤ D.artinGaloisDef_970 a.1 ∧ D.artinGaloisDef_970 a.1 ≤ D.g.K :=
    fun a => ⟨(D.tiles a.1).2.1, (D.tiles a.1).2.2⟩
  have hf : ∀ (a : κ × Fin D.N) i, ((D.scheme_eq_lem_284 a.1).convexMeasureDef_840 (D.iA a.1)).f i ≤ s.n := by
    intro a i
    show (if i < D.iA a.1 then (D.scheme_eq_lem_284 a.1).card_le_lem_910 i else 0) ≤ s.n
    split_ifs
    · rw [hsn]
      unfold TowerConstants.card_le_lem_910
      exact (Nat.sub_le _ _).trans (((D.scheme_eq_lem_284 a.1).anti (Nat.zero_le i)).trans (D.prop_fld_262 a.1))
    · exact Nat.zero_le _
  have core_arithmetic_eq_zero_lem_46 : ∀ (a : κ × Fin D.N) i, D.iA a.1 ≤ i → ((D.scheme_eq_lem_284 a.1).convexMeasureDef_840 (D.iA a.1)).f i = 0 := by
    intro a i h
    show (if i < D.iA a.1 then (D.scheme_eq_lem_284 a.1).card_le_lem_910 i else 0) = 0
    rw [if_neg (not_lt.mpr h)]
  have hM1 : ∀ α : κ, 1 ≤ (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α := fun α =>
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne (D.M α))
  have hq : ∀ a : κ × Fin D.N, s.Y ^ s.n * (D.g.β * s.T) ^ (cc * (s.n + 1)) ≤ (D.M a.1 : ℝ) := by
    intro a
    rw [hsY, hsn, h_eq_hyp_2854]
    have h_mem_hyp_3552 : 1 ≤ D.g.β * D.sc.T := by nlinarith
    have h1 : D.g.β * D.sc.T ^ k ≤ (D.g.β * D.sc.T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 core_arithmetic_exists_lem_758) (pow_nonneg val_fld_2864 _)
    have matrix_linear_eq_lem_5150 : k * (cc * (D.sc.n + 1)) ≤ c * (D.sc.n + 2) := by
      have h : k * cc ≤ k * c₁ := Nat.mul_le_mul_left _ h_eq_zero_hyp_128
      calc k * (cc * (D.sc.n + 1)) = (k * cc) * (D.sc.n + 1) := by ring
        _ ≤ (k * c₁ + 1) * (D.sc.n + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ c * (D.sc.n + 2) := Nat.mul_le_mul hc (by omega)
    have h2 : (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      calc (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ ((D.g.β * D.sc.T) ^ k) ^ (cc * (D.sc.n + 1)) :=
            pow_le_pow_left₀ (mul_nonneg h_ne_zero_hyp_1696.le (pow_nonneg val_fld_2864 _)) h1 _
        _ = (D.g.β * D.sc.T) ^ (k * (cc * (D.sc.n + 1))) := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_right₀ h_mem_hyp_3552 matrix_linear_eq_lem_5150
    calc D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1))
        ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg h_mem_hyp_2608 _)
      _ ≤ ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := D.prop_fld_2150
      _ ≤ (((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => by
            have := hM1 a.1; rw [h0, mul_zero] at this; omega))
  have hΘ : ∀ a : κ × Fin D.N, Real.log (Fintype.card (D.CoreArithmeticNs706 a.1)) ≤ s.T := by
    intro a
    have h_card_le_hyp_260 : Fintype.card (D.CoreArithmeticNs706 a.1) = (D.v₁ * D.v' a.1 * w.m0) ^ Fintype.card w.D := by
      simp only [ArtinGaloisNs2172.CoreArithmeticNs706, convexMeasureDef_696, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    have hle : D.v₁ * D.v' a.1 * w.m0 ≤ matrix_linear_exists_lem_1364 := by
      calc D.v₁ * D.v' a.1 * w.m0 = D.v₁ * D.v' a.1 * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' a.1 * w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1) := Nat.mul_le_mul_left _ (hM1 a.1)
        _ = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 * D.v₁ * D.v' a.1 := by ring
        _ = sumDef_204 a.1 * D.v' a.1 := congrArg (· * D.v' a.1) (D.prop_fld_952 a.1).symm
        _ = matrix_linear_exists_lem_1364 := (D.prop_fld_516 a.1).symm
    have hpos : (0 : ℝ) < ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero
        (mul_ne_zero (mul_ne_zero (NeZero.ne D.v₁) (NeZero.ne (D.v' a.1))) (NeZero.ne w.m0))
    rw [h_card_le_hyp_260, Nat.cast_pow, Real.log_pow]
    calc (Fintype.card w.D : ℝ) * Real.log ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log matrix_linear_exists_lem_1364 :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (Nat.cast_nonneg _)
      _ ≤ D.z := D.val_fld_4556
      _ ≤ D.sc.T := D.core_arithmetic_le_lem_4808
      _ ≤ s.T := hTs
  have hPs : ∀ p ∈ D.Ps, (∀ a : 𝓞 L, p.1.ι (D.σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧ w.artinGaloisDef_1328 < ((p.1.P : ℕ) : ℝ) ∧
      (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ s.T ∧
      ∀ a : κ × Fin D.N, 16 * Real.exp (((D.artinGaloisDef_970 a.1 : ℝ) - D.iA a.1) * D.g.η) ≤ (p.1.P : ℕ) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, -⟩ := D.prop_fld_2152 p hp
    refine ⟨h1, h2, h3.trans hTs, fun a => ?_⟩
    have hpos : 0 < D.g.β * Real.exp (D.iA a.1 * D.g.η) := mul_pos h_ne_zero_hyp_1696 (Real.exp_pos _)
    have he : Real.exp (D.artinGaloisDef_970 a.1 * D.g.η) = Real.exp (((D.artinGaloisDef_970 a.1 : ℝ) - D.iA a.1) * D.g.η) *
        Real.exp (D.iA a.1 * D.g.η) := by
      rw [← Real.exp_add]; ring_nf
    have key : 16 * Real.exp (((D.artinGaloisDef_970 a.1 : ℝ) - D.iA a.1) * D.g.η) * (D.g.β * Real.exp (D.iA a.1 * D.g.η)) =
        16 * (D.g.β * Real.exp (D.artinGaloisDef_970 a.1 * D.g.η)) := by
      rw [he]; ring
    exact le_of_mul_le_mul_right (by rw [key]; exact h4 a.1) hpos
  have hs : ∀ (a : κ × Fin D.N) (p : CoreArithmeticNs226 L), 0 ≤ D.s a.1 p ∧ D.s a.1 p ≤ D.g.β * s.T := by
    intro a p
    rcases D.prop_fld_460 a.1 p with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨le_rfl, mul_nonneg h_ne_zero_hyp_1696.le (by linarith)⟩
    · exact ⟨(div_nonneg h_ne_zero_hyp_1696.le val_fld_2864).trans h1, h2.trans (mul_le_mul_of_nonneg_left hTs h_ne_zero_hyp_1696.le)⟩
  let e : (κ × Fin D.N → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) ≃ (∀ i : κ × Fin D.N, convexMeasureDef_696 w.D (D.M i.1) × D.CoreArithmeticNs706 i.1) :=
    Equiv.piCongrRight fun i => Equiv.ofBijective _
      (ArtinGaloisNs2052.bij_eq_lem_8 w.D w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (q := matrix_linear_exists_lem_1364)
        ((D.prop_fld_516 i.1).trans ((congrArg (· * D.v' i.1) (D.prop_fld_952 i.1)).trans
          (by simp only [ArtinGaloisNs2172.M, ArtinGaloisNs2172.N₀]; ring))))
  have h_step_hyp_20638 : MatrixLinearNs1134 (fun o (i : κ × Fin D.N) => (artinGaloisDef_1618 D X i o, D.artinGaloisDef_352 X i o)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e
  obtain ⟨witt_fld, h_ne_zero_hyp_1552, h_le_hyp_2786, Z, MatrixLinearNs1282, hU, h_step_hyp_29020, h_step_hyp_43650, h_step_hyp_16176, h_step_hyp_40702, hb⟩ :=
    hcap w s D.g h_card_lt_hyp hη D.σ (κ × Fin D.N) hcard (fun i => D.iA i.1) (fun i => D.artinGaloisDef_970 i.1) h_eq_hyp_9116
      (fun i => (D.scheme_eq_lem_284 i.1).convexMeasureDef_840 (D.iA i.1)) (fun _ _ => rfl) hf core_arithmetic_eq_zero_lem_46 (fun i => D.M i.1) hq
      (fun i => J i.1) (fun i => D.CoreArithmeticNs706 i.1) hΘ (artinGaloisDef_1618 D X) (D.artinGaloisDef_352 X) h_step_hyp_20638 D.Ps hPs
      (fun i p => D.s i.1 p) hs
  have hUX : MatrixLinearNs1134 (fun o => ((fun i => X i o), Z o)) := by
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU ((e.symm).prodCongr (Equiv.refl witt_fld))
    have hE : ∀ o, e.symm (fun i => (artinGaloisDef_1618 D X i o, D.artinGaloisDef_352 X i o)) = fun i => X i o :=
      fun o => e.symm_apply_eq.mpr rfl
    simpa only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hE] using h
  refine ⟨witt_fld, h_ne_zero_hyp_1552, Z, MatrixLinearNs1282, hUX, h_step_hyp_20638, (convex_measure_iff_lem_102.mp hU).2.2, h_step_hyp_29020, ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem h_step_hyp_29020, h_step_hyp_43650,
    by rw [← h_sum_hyp_338]; exact h_step_hyp_16176, ?_, ?_⟩
  · intro c' hc'
    rw [← h_sum_hyp_338]
    exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h_step_hyp_40702 (pow_le_pow_right₀ h_le_hyp_12494 hc')
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_12494 hc') h_ne_zero_hyp_1696.le) le_rfl
  · intro p hp
    have hn : (D.ν X).n p = (w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W
        (fun (i : κ × Fin D.N) o => (p.1.ι (w.artinGaloisDef_1058 1 (artinGaloisDef_1618 D X i) o), D.artinGaloisDef_352 X i o))
        (fun i => (D.s i.1 p).toNNReal)) := by
      rw [ArtinGaloisNs2172.ν, artin_galois_eq_lem_8168 _ (Finset.mem_union_left _ hp), ArtinGaloisNs2172.artinGaloisDef_1078, if_pos hp]
      rfl
    rw [hn]
    refine (hb p hp).trans (le_of_eq ?_)
    rw [hsn, h_sum_hyp_338]
    simp only [Nat.card_eq_fintype_card, mul_assoc]

end ArtinGaloisNs2016
end AnalyticZeroFree.Field.Quantitative
