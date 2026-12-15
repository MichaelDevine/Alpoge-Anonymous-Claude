module
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticNs884
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodEqInj
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLtPart2

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

theorem abs_le_lem_1140 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) (ω : towerBound) :
    |(((L.q₀ : ℤ) * L.small (L.coreArithmeticDef_1846 c) (k + 1) ω : ℤ) : ℝ)| ≤ (L.CoreArithmeticNs3984 k : ℝ) / L.u := by
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  obtain ⟨B, hB, h_mem_hyp_1420⟩ : ∃ B : ℕ, (L.q₀ : ℕ) * B * L.u ≤ L.CoreArithmeticNs3984 k ∧
      0 ≤ L.small (L.coreArithmeticDef_1846 c) (k + 1) ω ∧ L.small (L.coreArithmeticDef_1846 c) (k + 1) ω < B := by
    rcases Nat.lt_or_ge (k + 1) L.n with h | h
    · refine ⟨L.CoreArithmeticNs3984 (k + 1), ?_, L.core_arithmetic_le_lem_5022 _ h ω⟩
      simp only [CoreArithmeticNs3984, u]
      obtain ⟨t, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ : ∃ t, L.n - (k + 1) - 1 = t ∧ L.n - k - 1 = t + 1 := ⟨_, rfl, by omega⟩
      rw [core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624]
      calc (L.q₀ : ℕ) * (L.q₀ : ℕ) ^ (L.b + 2 * L.b * t + L.b₀) * (L.q₀ : ℕ) ^ L.b =
            (L.q₀ : ℕ) ^ (1 + (L.b + 2 * L.b * t + L.b₀) + L.b) := by ring
        _ ≤ (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (t + 1) + L.b₀) :=
          Nat.pow_le_pow_right L.q₀.2.pos (by have := L.artin_galois_le_lem_2964; nlinarith)
    · have matrix_linear_eq_lem_14132 : k + 1 = L.n := by omega
      refine ⟨(L.q₀ : ℕ) ^ L.b₁, ?_,    ?_⟩
      · simp only [CoreArithmeticNs3984, u]
        have h0 : L.n - k - 1 = 0 :=    by omega
        rw [h0]
        calc (L.q₀ : ℕ) * (L.q₀ : ℕ)    ^ L.b₁ * (L.q₀ : ℕ) ^ L.b = (L.q₀ : ℕ) ^ (1 + L.b₁ + L.b) := by ring
          _ ≤ (L.q₀ : ℕ) ^ (L.b + 2     * L.b * 0 + L.b₀) :=
            Nat.pow_le_pow_right L.q₀.2.pos (by have := L.prop_fld_2184; have := L.artin_galois_le_lem_2964; nlinarith)
      · rw [matrix_linear_eq_lem_14132, L.core_arithmetic_lt_lem_198]
        exact_mod_cast L.core_arithmetic_le_lem_2892 hc     ω
  obtain ⟨hy0, h_mem_hyp_2998⟩ := h_mem_hyp_1420
  have hB' : ((L.q₀ : ℕ) : ℝ) * B ≤ (L.CoreArithmeticNs3984 k : ℝ) / L.u := by
    rw [le_div_iff₀ hu]; exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ (((L.q₀ : ℤ) * L.small (L.coreArithmeticDef_1846 c) (k + 1) ω : ℤ) : ℝ) := by
    exact_mod_cast mul_nonneg (by positivity) hy0
  rw [abs_of_nonneg hnn]
  calc (((L.q₀ : ℤ) * L.small (L.coreArithmeticDef_1846 c) (k + 1) ω : ℤ) : ℝ) =
        ((L.q₀ : ℕ) : ℝ) * (L.small (L.coreArithmeticDef_1846 c) (k + 1) ω : ℝ) := by push_cast; ring
    _ ≤ ((L.q₀ : ℕ) : ℝ) * B := by gcongr; exact_mod_cast h_mem_hyp_2998.le
    _ ≤ _ := hB'

theorem abs_le_lem_208 : ∀ d k, L.n - k = d → k ≤ L.n → MatrixLinearNs1134 (matrixLinearDef_666 (L.M k) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = L.n := by omega
    subst hk'
    have hM : (L.q₀ : ℕ) ^ L.b₀ = L.M L.n := by simp [M]
    have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 L.core_arithmetic_eq_lem_2504 (ZMod.ringEquivCongr hM).toEquiv
    convert h using 1
    funext ω
    rw [L.core_arithmetic_lt_lem_890]
    apply ZMod.val_injective
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206, Int.cast_natCast, RingEquiv.coe_toEquiv, ZMod.ringEquivCongr_val]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    · exact (ZMod.ringEquivCongr_val hM (L.Z ω)).symm
    · rw [← hM]; exact ZMod.val_lt _
  | succ d ih =>
    intro k hd hk
    have matrix_linear_eq_lem_14132 : k < L.n := by omega
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk := L.norm_sum_le_lem_102 matrix_linear_eq_lem_14132
    have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 hY (L.core_arithmetic_eq_lem_11698 matrix_linear_eq_lem_14132).symm
      (fun x => Equiv.addRight (((x.val / L.s : ℕ) : ZMod (L.M (k + 1)))))
    have hA : MatrixLinearNs1134 (fun ω => (((L.X k ω).val : ℕ) : ZMod L.s)) := by
      have h := MatrixLinearNs1134.comp (L.core_arithmetic_lt_lem_724 matrix_linear_eq_lem_14132) (f := ⇑(ZMod.castHom (L.core_arithmetic_lt_lem_14 k) (ZMod L.s)).toAddMonoidHom)
        (convex_measure_prop_of_surj_lem_8 _ (ZMod.ringHom_surjective (ZMod.castHom (L.core_arithmetic_lt_lem_14 k) (ZMod L.s))))
      convert h using 1
      funext ω
      exact (ZMod.cast_eq_val (L.X k ω)).symm
    have h_le_hyp_12510 := h_coeff_eq_hyp_48.2.symm.mono
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (L.X k) fun x => ((x.val : ℕ) : ZMod L.s)) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    have hP := convex_measure_iff_lem_102.2 ⟨hA, h_coeff_eq_hyp_48.1, h_le_hyp_12510⟩
    have hR := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP (bijCardZmodDef_2 L.s (L.M (k + 1))))
      (ZMod.ringEquivCongr hMk).symm.toEquiv
    convert hR using 1
    funext ω
    apply (ZMod.ringEquivCongr hMk).injective
    simp only [RingEquiv.coe_toEquiv, RingEquiv.apply_symm_apply, zmod_eq_lem_986]
    obtain ⟨B, hB⟩ : ∃ B : ℕ, L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω = B :=
      ⟨_, (Int.toNat_of_nonneg (L.core_arithmetic_le_lem_472 (by omega) ω).1).symm⟩
    have e1 : ((L.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω : ℤ) : ZMod (L.M k)) =
        ((((L.X k ω).val + L.s * B : ℕ) : ℤ) : ZMod (L.M k)) := by
      rw [L.core_arithmetic_eq_lem_18042 matrix_linear_eq_lem_14132 ω, hB]
      simp [core_arithmetic_iff_lem_206, ZMod.natCast_zmod_val]
    have hAv : ((((L.X k ω).val : ℕ) : ZMod L.s)).val = (L.X k ω).val % L.s := ZMod.val_natCast L.s _
    have h_step_hyp_5208 : (Equiv.addRight (((L.X k ω).val / L.s : ℕ) : ZMod (L.M (k + 1)))
        (matrixLinearDef_666 (L.M (k + 1)) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1)) ω)).val = (B + (L.X k ω).val / L.s) % L.M (k + 1) := by
      simp only [Equiv.coe_addRight, matrixLinearDef_666, hB, Int.cast_natCast, ← Nat.cast_add, ZMod.val_natCast]
    rw [hAv, h_step_hyp_5208]
    erw [RingEquiv.apply_symm_apply]
    simp only [matrixLinearDef_666]
    rw [e1, map_intCast, Int.cast_natCast, zmod_eq_lem_870]

theorem core_arithmetic_le_lem_5482 {k : ℕ} (hk : k ≤ L.n) : MatrixLinearNs1134 (matrixLinearDef_666 (L.M k) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k)) := by
  exact L.abs_le_lem_208 _ k rfl hk

theorem core_arithmetic_le_lem_558 {k : ℕ} (hk : k ≤ L.n) : core_arithmetic_iff_lem_206 (matrixLinearDef_666 (L.M k) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k)) = L.matrix_linear_mem_of_mvpoly_poly_lem_134 k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.core_arithmetic_le_lem_472 hk ω
  simp only [core_arithmetic_iff_lem_206, matrixLinearDef_666]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem core_arithmetic_le_lem_1174 {k : ℕ} (hk : k ≤ L.n) :
    IsConvexMeasureEqPred184 (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  exact L.core_arithmetic_le_lem_502 hk

theorem card_ne_lem_30 {k : ℕ} (hk : k < L.n) :
    card_abs_prod_le_lem (fun ω => L.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω ≠ core_arithmetic_iff_lem_206 (L.X k) ω + (L.s : ℤ) * L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω) ≤ 1 / (L.u : ℝ) := by
  obtain hY := L.core_arithmetic_le_lem_5482 (k := k + 1) (by omega)
  have hV : Indep (matrixLinearDef_666 (L.M (k + 1)) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1))) (fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) :=
    (L.core_arithmetic_eq_lem_11698 hk).symm.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (L.X k) fun x => ((x.val / L.s : ℕ) : ℤ))
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  have prop_fld_1538 : (0 : ℝ) < (L.M (k + 1) : ℕ) := by simp only [M]; exact_mod_cast pow_pos L.q₀.2.pos _
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ ω, |((((L.X k ω).val / L.s : ℕ) : ℤ) : ℝ)| ≤ (L.M (k + 1) : ℝ) / L.u := by
    intro ω
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), le_div_iff₀ hu]
    have hx : (L.X k ω).val < L.u * L.M (k + 1) := by rw [← L.core_arithmetic_lt_lem_46 k]; exact ZMod.val_lt (L.X k ω)
    have hs : L.s = L.u * L.u := by simp only [s, u]; ring
    have hu' : 0 < L.u := by simp only [u]; exact pow_pos L.q₀.2.pos _
    have : (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) := by
      have h1 : (L.X k ω).val / L.s < L.M (k + 1) / L.u + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by rw [hs]; positivity)]
        calc (L.X k ω).val < L.u * L.M (k + 1) := hx
          _ ≤ (L.M (k + 1) / L.u + 1) * L.s := by
            rw [hs]
            have := Nat.lt_div_mul_add (a := L.M (k + 1)) hu'
            nlinarith
      have hdvd : L.u ∣ L.M (k + 1) := by
        simp only [u, M]
        exact Nat.pow_dvd_pow _ (le_trans (le_trans (Nat.le_add_left _ _) L.prop_fld_2184) (Nat.le_add_left _ _))
      have h2 : (L.X k ω).val / L.s ≤ L.M (k + 1) / L.u := by omega
      calc (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) / L.u * L.u := Nat.mul_le_mul_right _ h2
        _ = L.M (k + 1) := Nat.div_mul_cancel hdvd
    exact_mod_cast this
  have h := convex_measure_ne_lem_50 hY hV supp_coeff_le_of_mvpoly_poly_lem_80
  rw [show ((L.M (k + 1) : ℝ) / L.u) / ((L.M (k + 1) : ℕ) : ℝ) = 1 / L.u by rw [div_right_comm, div_self prop_fld_1538.ne']] at h
  refine (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ?_).trans_le h
  obtain ⟨B, hB⟩ : ∃ B : ℕ, L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω = B :=
    ⟨_, (Int.toNat_of_nonneg (L.core_arithmetic_le_lem_472 (by omega) ω).1).symm⟩
  have h_lt_hyp_64 : B < L.M (k + 1) := by have := (L.core_arithmetic_le_lem_472 (k := k + 1) (by omega) ω).2; omega
  have hs0 : 0 < L.s := by simp only [s]; exact pow_pos L.q₀.2.pos _
  have hM1 : 0 < L.M (k + 1) := by simp only [M]; exact pow_pos L.q₀.2.pos _
  have e1 : L.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω = ((((L.X k ω).val + L.s * B) % L.M k : ℕ) : ℤ) := by
    rw [L.core_arithmetic_eq_lem_18042 hk ω, hB]
    have : core_arithmetic_iff_lem_206 (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [core_arithmetic_iff_lem_206]; push_cast; ring
    rw [this, Int.cast_natCast, ZMod.val_natCast]
  have e2 : core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (matrixLinearDef_666 (L.M (k + 1)) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω =
      (((B + (L.X k ω).val / L.s) % L.M (k + 1) : ℕ) : ℤ) := by
    simp only [core_arithmetic_iff_lem_206, mvpolyPolyDef_12, matrixLinearDef_666, hB, Int.cast_natCast]
    rw [← Nat.cast_add, ZMod.val_natCast]
  have matrix_linear_eq_lem_9940 : core_arithmetic_iff_lem_206 (matrixLinearDef_666 (L.M (k + 1)) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1))) ω = B := by
    rw [L.core_arithmetic_le_lem_558 (by omega)]; exact hB
  have hl : L.matrix_linear_mem_of_mvpoly_poly_lem_134 k ω ≠ core_arithmetic_iff_lem_206 (L.X k) ω + (L.s : ℤ) * L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1) ω ↔
      L.M k ≤ (L.X k ω).val + L.s * B := by
    rw [e1, hB]
    have h' : core_arithmetic_iff_lem_206 (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [core_arithmetic_iff_lem_206]; push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact core_arithmetic_iff_lem_360 _ _ (by rw [L.norm_sum_le_lem_102 hk]; exact Nat.mul_pos hs0 hM1)
  have hr : core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (matrixLinearDef_666 (L.M (k + 1)) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω ≠
      core_arithmetic_iff_lem_206 (matrixLinearDef_666 (L.M (k + 1)) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 (k + 1))) ω + (((L.X k ω).val / L.s : ℕ) : ℤ) ↔
      L.M (k + 1) ≤ B + (L.X k ω).val / L.s := by
    rw [e2, matrix_linear_eq_lem_9940]
    have h' : (B : ℤ) + (((L.X k ω).val / L.s : ℕ) : ℤ) = ((B + (L.X k ω).val / L.s : ℕ) : ℤ) := by
      push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact core_arithmetic_iff_lem_360 _ _ hM1
  refine hl.trans (Iff.trans ?_ hr.symm)
  rw [L.norm_sum_le_lem_102 hk]
  exact abs_iff_lem_58 _ _ _ _ hs0

theorem core_arithmetic_eq_lem_3608 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    MatrixLinearNs1134 (matrixLinearDef_666 (L.CoreArithmeticNs3984 k) (L.small (L.coreArithmeticDef_1846 c) k)) := by
  have h := (Indep.wittSubspaceDef_454 (L.core_arithmetic_lt_lem_724 hk) (L.core_arithmetic_eq_lem_11054 c hk)
    fun y : ℤ => Equiv.addRight ((((L.q₀ : ℤ) * y : ℤ)) : ZMod (L.CoreArithmeticNs3984 k))).1
  convert h using 1
  funext ω
  simp only [matrixLinearDef_666, Equiv.coe_addRight]
  rw [L.core_arithmetic_eq_lem_214 _ hk ω]
  simp [core_arithmetic_iff_lem_206, ZMod.natCast_zmod_val]

theorem core_arithmetic_eq_lem_14672 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    core_arithmetic_iff_lem_206 (matrixLinearDef_666 (L.CoreArithmeticNs3984 k) (L.small (L.coreArithmeticDef_1846 c) k)) = L.small (L.coreArithmeticDef_1846 c) k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.core_arithmetic_le_lem_5022 (L.coreArithmeticDef_1846 c) hk ω
  simp only [core_arithmetic_iff_lem_206, matrixLinearDef_666]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem core_arithmetic_le_lem_1280 (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    IsConvexMeasureEqPred184 (L.small (L.coreArithmeticDef_1846 c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  exact L.core_arithmetic_le_lem_4774 c hk

theorem core_arithmetic_ne_lem_140 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    card_abs_prod_le_lem (fun ω => L.small (L.coreArithmeticDef_1846 c) k ω ≠ core_arithmetic_iff_lem_206 (L.X k) ω + (L.q₀ : ℤ) * L.small (L.coreArithmeticDef_1846 c) (k + 1) ω) ≤
      1 / (L.u : ℝ) := by
  have hind := (L.core_arithmetic_eq_lem_11054 c hk).mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
    (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (L.small (L.coreArithmeticDef_1846 c) (k + 1)) fun y : ℤ => (L.q₀ : ℤ) * y)
  have h := convex_measure_ne_lem_50 (L.core_arithmetic_lt_lem_724 hk) hind (L.abs_le_lem_1140 hc hk)
  have hN : ((L.CoreArithmeticNs3984 k : ℝ) / L.u) / (L.CoreArithmeticNs3984 k : ℕ) = 1 / L.u := by
    have : (0 : ℝ) < (L.CoreArithmeticNs3984 k : ℕ) := by simp only [CoreArithmeticNs3984]; exact_mod_cast pow_pos L.q₀.2.pos _
    field_simp
  rw [hN] at h
  have e : ∀ ω, L.small (L.coreArithmeticDef_1846 c) k ω =
      core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (L.X k) fun ω => (L.q₀ : ℤ) * L.small (L.coreArithmeticDef_1846 c) (k + 1) ω) ω := by
    intro ω
    rw [L.core_arithmetic_eq_lem_214 _ hk ω]
    simp [core_arithmetic_iff_lem_206, mvpolyPolyDef_12, ZMod.natCast_zmod_val]
  simp only [e]
  exact h

end CoreArithmeticNs884
end AnalyticZeroFree
