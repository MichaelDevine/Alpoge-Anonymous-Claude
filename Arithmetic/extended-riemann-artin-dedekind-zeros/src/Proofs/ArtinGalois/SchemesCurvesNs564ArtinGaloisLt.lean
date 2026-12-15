module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart8
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart14
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGalois2038
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2398CombinatoricsGraphLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs3050
variable {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050)

theorem artin_galois_lt_lem_834 : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.prop_fld_324
  have hi := F.finrank_lt_of_prime_lem_2
  have hq : 1 ≤ (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ := (Nat.one_le_div_iff hm).2 (by omega)
  show F.i < F.i + (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁
  have : 0 < (E.CoreArithmeticNs2718 - 1 - F.i) / E.m₁ * E.m₁ := Nat.mul_pos (by omega) hm
  omega

theorem combinatorics_graph_lt_lem_578 : (0 : ℝ) < E.A := by
  have hβ := E.g.val_fld_5168
  have IsConvexMeasureExistsPred82 : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
  show (0 : ℝ) < ((E.g.β * E.Z).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (mul_pos hβ IsConvexMeasureExistsPred82).le]
  exact mul_pos hβ IsConvexMeasureExistsPred82

theorem artin_galois_lt_lem_784 : E.ArtinGaloisNs1154 F.m F.y F.q :=
  ⟨F.prop_fld_1336, F.m_le_n, F.prop_fld_72, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => by
    unfold artinGaloisDef_1080; split_ifs <;> [exact F.val_le_lem_24.trans F.r_le; exact Nat.zero_le _]), F.adm⟩

theorem artin_galois_eq_lem_404 : E.ArtinGaloisNs1154 F.m F.s F.q :=
  ⟨F.prop_fld_1336, F.m_le_n, F.prop_fld_72, ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => by
    have h := F.artin_galois_lt_lem_834
    simp only [artinGaloisDef_1080, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.val_le_lem_24.trans F.r_le
    · simpa using F.r_le
    · simp), F.adm⟩

theorem artin_galois_lt_lem_186 : E.ArtinGaloisNs1154 F.m F.mvpolyPolyDef_720 F.q := by
  refine ⟨F.prop_fld_1336, F.m_le_n, F.prop_fld_72, ArtinGaloisNs2494.ConvexMeasureNs1238.convex_measure_prop_lem_1750 E ?_ ?_ ?_, F.adm⟩
  · intro τ j k
    unfold IsArtinGaloisLtPred86
    split_ifs
    · have hA : (0 : ℝ) < E.A := combinatorics_graph_lt_lem_578
      refine Real.toNNReal_le_one.2 ?_
      exact (div_le_one hA).2 (F.prop_fld_866 k)
    · exact zero_le_one
  · intro τ j k
    unfold IsArtinGaloisLtPred86
    split_ifs with h1 h2 h2
    · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.val_fld_1466 (Nat.le_succ k)) combinatorics_graph_lt_lem_578.le)
    · exact absurd ⟨h1.1, by omega⟩ h2
    · exact bot_le
    · exact le_rfl
  · intro τ j k hk
    unfold IsArtinGaloisLtPred86
    have := F.r_le
    exact if_neg fun h => absurd h.2 (by omega)

theorem artin_galois_le_lem_3284 : 1 ≤ E.Υ := by
  have h5 := E.core_arithmetic_le_lem_6742
  have hP : 0 < E.P := by unfold SchemesCurvesNs564.P; omega
  exact Nat.one_le_pow _ _ hP

theorem abs_le_lem_886 : F.q ≤ E.top := by
  rcases F.side.2.2 with h | h
  · exact le_trans (Nat.le_mul_of_pos_right _ (artin_galois_le_lem_3284 (E := E))) h
  · exact h.le

theorem artin_galois_eq_lem_5574 : E.SchemesCurvesNs40 F.m 0 F.q₁ := by
  have hU := artin_galois_le_lem_3284 (E := E)
  have h4 := F.side.1
  have h_step_hyp_23492 := F.side.2.1
  have h_le_hyp_5302 : E.Υ ^ 3 ≤ F.q₁ := by
    rw [F.q₁_eq, Nat.le_div_iff_mul_le (by omega)]
    calc E.Υ ^ 3 * E.Υ = 1 * E.Υ ^ 4 := by ring
      _ ≤ E.P ^ (2 * F.r) * E.Υ ^ 4 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by
          have h5 := E.core_arithmetic_le_lem_6742; unfold SchemesCurvesNs564.P; omega))
      _ ≤ F.q := h_step_hyp_23492
  refine ⟨?_, ?_, Or.inl ?_⟩
  · have hlt : F.q < (F.q₁ + 1) * E.Υ := by
      rw [F.q₁_eq, add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have h_lt_hyp_646 : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast hlt
    have h_le_hyp_10754 : ((E.Υ : ℝ)) ^ 3 ≤ (F.q₁ : ℝ) := by exact_mod_cast h_le_hyp_5302
    have h_ideal_hyp_70 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hU
    set u := E.sc.Y ^ F.m
    set U : ℝ := (E.Υ : ℝ)
    rcases le_or_gt (u * U ^ 2) 1 with h1 | h1
    · nlinarith [pow_le_pow_left₀ zero_le_one h_ideal_hyp_70 3]
    · rcases Nat.eq_or_lt_of_le hU with val_fld_4958 | polynomial_rings_le_lem_644
      · have hq : F.q₁ = F.q := by rw [F.q₁_eq, ← val_fld_4958, Nat.div_one]
        have : U = 1 := by simp [U, ← val_fld_4958]
        rw [hq, this]; rw [this] at h4; simpa using h4
      · have h_eq_hyp_8710 : 2 ≤ E.Υ := polynomial_rings_le_lem_644
        have h_le_hyp_2922 : (2 : ℝ) ≤ U := by show (2 : ℝ) ≤ (E.Υ : ℝ); exact_mod_cast h_eq_hyp_8710
        have hu : 0 < u * U ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_2922 hu.le]
  · rw [pow_zero, one_mul]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) h_le_hyp_5302
  · rw [F.q₁_eq]; exact (Nat.div_mul_le_self _ _).trans F.abs_le_lem_886

theorem artin_galois_exists_lem_758 : F.q₁ ≤ E.top := by
  rw [F.q₁_eq]; exact (Nat.div_le_self _ _).trans F.abs_le_lem_886

end ArtinGaloisNs3050

section
open ArtinGaloisNs3050

theorem artin_galois_le_lem_3050 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.artinGaloisDef_548 F.p) - E.S.b F.artinGaloisDef_1116 (E.artinGaloisDef_548 F.p) ≤
        E.S.b F.artinGaloisDef_632 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := card_le_lem_46 (L := L) κ
  obtain ⟨c2, h2⟩ := ArtinGaloisNs2074.artin_galois_le_lem_528 (L := L)
  refine ⟨max (max c1 c2) (k + 2), fun E hE F hM => ?_⟩
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c1 := hE.mono (by omega)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c2 := hE.mono (by omega)
  have hy₁ : E.ArtinGaloisNs1154 F.m F.y F.q₁ := h2 E val_fld_1674 F.m 0 F.q F.q₁ F.y F.artin_galois_lt_lem_784 F.artin_galois_eq_lem_5574 F.artin_galois_exists_lem_758
  have hs₁ : E.ArtinGaloisNs1154 F.m F.s F.q₁ := h2 E val_fld_1674 F.m 0 F.q F.q₁ F.s F.artin_galois_eq_lem_404 F.artin_galois_eq_lem_5574 F.artin_galois_exists_lem_758
  obtain ⟨hX, hXs, -⟩ := (convex_measure_iff_lem_102 (E := F.X) (E' := fun ω k => F.CombinatoricsGraphNs270 k ω)).1 F.deriv_norm_eventually_lem
  obtain ⟨h_step_hyp_7792, -⟩ := (convex_measure_iff_lem_316 (E := F.CombinatoricsGraphNs270)).1 hXs
  have core_arithmetic_prop_of_prime_lem_8 : ∀ {a : ConvexMeasureNs884 L} {q : ℕ}, E.ArtinGaloisNs1154 F.m a q → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h.2.2.2.1⟩
  have h_step_hyp_47216 : ∀ a : ConvexMeasureNs884 L, E.ArtinGaloisNs1154 F.m a F.q₁ →
      ConvexMeasurePermNs E.w.toExt E.sc.T (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 a F.q₁ (F.CombinatoricsGraphNs270 j)) := by
    intro a ha
    have h_diff_hyp : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (by linarith [E.prop_fld_1142]) _
    have := (h1 E val_fld_2826 (ν := Fin F.M) (μ := Empty) F.m (fun _ => a) (fun _ => F.q₁) F.CombinatoricsGraphNs270 (fun _ => Unit)
      (fun _ _ => ()) (fun _ => 1) (fun _ => 1) (by simpa using hM) (by simpa using h_diff_hyp) (fun _ => ha) h_step_hyp_7792
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)).1
    simpa [Finset.univ_eq_empty, AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2398.ArtinGaloisNs2282.artin_galois_eq_zero_lem_398, one_smul] using this
  have hfix : ∀ a : ConvexMeasureNs884 L, E.ArtinGaloisNs1154 F.m a F.q₁ →
      ConvexMeasureConeNs2 (fun ω j => F.CombinatoricsGraphNs270 j ω) (core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 a F.q₁ (F.CombinatoricsGraphNs270 j)) := fun a ha =>
    ArtinGaloisNs36.artin_galois_eq_lem_2052 hXs _ (fun j => E.ℛ.coreArithmeticDef_824 (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 ha) ha.2.2.2.2 (h_step_hyp_7792 j))
      (fun j => E.ℛ.fix (F.CombinatoricsGraphNs270 j) (core_arithmetic_prop_of_prime_lem_8 ha) ha.2.2.2.2 (h_step_hyp_7792 j))
  have hmem : (F.artinGaloisDef_632, E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X) ∈ artinGaloisDef_328 E.ℛ E.g :=
    ⟨F.m, F.q, inferInstance, F.y, F.mvpolyPolyDef_720, F.X, F.prop_fld_1336, F.m_le_n, F.artin_galois_lt_lem_784.2.2.2.1, F.artin_galois_lt_lem_186.2.2.2.1, F.adm, hX,
      rfl⟩
  have hap : CoreArithmeticNs1634 E.w.toConvexMeasureReductionNs.toExt {F.artinGaloisDef_632, E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X}
      {F.artinGaloisDef_1116, core_arithmetic_prop_lem_1546 Finset.univ fun j => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 j)} := by
    refine ConvexMeasureIncNs.artin_galois_prop_lem_2038 F.deriv_norm_eventually_lem ?_ ?_
    · intro y hy
      rcases hy with rfl | hy
      · exact E.ℛ.fix F.X (core_arithmetic_prop_of_prime_lem_8 F.artin_galois_lt_lem_784) F.adm hX
      · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix F.X (core_arithmetic_prop_of_prime_lem_8 F.artin_galois_lt_lem_186) F.adm hX
    · intro z hz
      rcases hz with rfl | hz
      · exact hfix F.y hy₁
      · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁
  have key : E.S.b F.Y (E.artinGaloisDef_548 F.p) ≤ E.S.b F.artinGaloisDef_632 (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X)) +
      E.S.b F.artinGaloisDef_1116 (E.artinGaloisDef_548 F.p) + E.A * E.γ :=
    E.indep.sub _ _ hmem _ _ (h_step_hyp_47216 F.y hy₁) (h_step_hyp_47216 F.s hs₁) hap
  have hγ : (E.A : ℝ) * E.γ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    obtain ⟨-, hZT, h_tendsto_hyp_62⟩ := hE.mono (show k + 1 ≤ max (max c1 c2) (k + 2) by omega)
    have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
    have h_step_hyp_16092 : 0 < E.Z := by linarith
    have hβ := E.g.val_fld_5168
    have h_lt_hyp_1880 : 1 ≤ E.Z ^ (k + 1) := one_le_pow₀ IsConvexMeasureExistsPred82
    have val_fld_5822 : 1 ≤ E.sc.T := h_lt_hyp_1880.trans hZT
    have h_step_hyp_26376 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := hZT.trans (le_self_pow₀ val_fld_5822 (by omega))
    have hγ' : E.γ ≤ (E.Z ^ (k + 1))⁻¹ := h_tendsto_hyp_62.trans (inv_anti₀ (pow_pos h_step_hyp_16092 _) h_step_hyp_26376)
    have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_step_hyp_16092).le
    rw [hA]
    calc E.g.β * E.Z * E.γ ≤ E.g.β * E.Z * (E.Z ^ (k + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hγ' (mul_pos hβ h_step_hyp_16092).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := by rw [pow_succ]; field_simp
  linarith

end

end ArtinDedekindLSeries.SchemesCurvesNs564

end
