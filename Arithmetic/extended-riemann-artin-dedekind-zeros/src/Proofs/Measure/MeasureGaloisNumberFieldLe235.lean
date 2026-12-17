module

public import Proofs.Measure.MeasureGaloisNumberFieldLe263
public import Proofs.Measure.MeasureGaloisNumberFieldEq73
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Metric.DistSqrtNnreal2
public import Proofs.Measure.MeasureGaloisNumberFieldLe183
public import Proofs.Measure.MeasureGaloisNumberFieldLe147
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs27

theorem aux_sym_2541 {E : AuxNs3964 L} (y : E.w.W.M.F) {n n' : E.S.X} (hn : E.S.aux_sym_10069 n = 0) (hn' : E.S.aux_sym_10069 n' = 0) :
    |E.S.b y n - E.S.b y n'| ≤ aux_sym_2804 y * dist n n' := by
  have hz : ((0 : ℝ≥0) • y) = 0 := by
    have h := aux_eq_lem_14871 (0 : ℝ≥0) y
    rw [NNReal.coe_zero, zero_mul] at h
    have h' : dist ((0 : ℝ≥0) • y) 0 = 0 := h
    exact dist_eq_zero.1 h'
  have hb : ∀ m : E.S.X, E.S.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have h := E.S.aux_sym_195.aux_sym_1544 (0 : ℝ≥0) 0 y m
    rw [aux_sym_6440.aux_eq_lem_6083, NNReal.coe_zero, zero_mul] at h
    exact h
  have h := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  have h2 : dist y.aux_sym_2728 ((0 : ℝ≥0) • y).aux_sym_2728 ≤ aux_sym_2804 y := by
    refine (aux_sym_6440.dist_le_lem_184 E.S.aux_sym_195.aux_sym_1852 _ _).trans (le_of_eq ?_)
    rw [hz]; rfl
  calc |E.S.b y n - E.S.b y n'|
        = |(E.S.b y n - E.S.b ((0 : ℝ≥0) • y) n) - (E.S.b y n' - E.S.b ((0 : ℝ≥0) • y) n')| := by
          rw [hb n, hb n', sub_zero, sub_zero]
    _ ≤ dist y.aux_sym_2728 ((0 : ℝ≥0) • y).aux_sym_2728 * dist n n' := h
    _ ≤ aux_sym_2804 y * dist n n' := mul_le_mul_of_nonneg_right h2 dist_nonneg

theorem aux_le_lem_2853 {E : AuxNs3964 L} (w : E.w.W.M.F) : aux_sym_2804 w.aux_sym_2728 ≤ aux_sym_2804 w := by
  have h2 := aux_sym_6440.aux_eq_lem_10909 (by rw [aux_sym_3844.aux_sym_10508]; exact E.w.W.mass) w
  have h3 := aux_sym_6881 w.aux_sym_2728
  have h4 := aux_sym_6881 w
  nlinarith [sq_nonneg w.aux_sym_181]

theorem aux_le_lem_18 {Z : ℝ} (aux_sym_5944 : 1 ≤ Z) {a b : ℕ} (h : a ≤ b) : (Z ^ b)⁻¹ ≤ (Z ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ aux_sym_5944 h)

theorem aux_le_lem_10585 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

open AuxNs6642 in
theorem dist_eq_zero_lem_10 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ K : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (F.M : ℝ) ≤ E.Z ^ κ → dist F.aux_sym_2528 F.x' ≤ E.g.β * (E.Z ^ K)⁻¹ ∧ E.S.aux_sym_10069 F.aux_sym_2528 = 0 := by
  intro κ K
  obtain ⟨aux_sym_4544, h5⟩ := aux_le_lem_9208 hH κ (2 * K + 3)
  obtain ⟨aux_sym_6327, aux_sym_10106⟩ := dist_sum_eq_zero_lem hH (κ + 2) (2 * K + 3)
  obtain ⟨aux_sym_6317, h7⟩ := dist_le_lem_10 hH κ (2 * K + 3)
  obtain ⟨aux_sym_4986, h_step_21241⟩ := aux_le_lem_4152 hH κ (2 * K + 3)
  obtain ⟨aux_sym_9575, h_step_256⟩ := AuxNs2230.aux_exists_lem_138 (L := L)
  obtain ⟨aux_sym_6475, h_step_42554⟩ := aux_le_lem_8427 (L := L)
  obtain ⟨aux_sym_7589, h_step_11541⟩ := card_le_lem_311 (L := L) κ
  refine ⟨aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + aux_sym_4986 + aux_sym_9575 + aux_sym_6475 + aux_sym_7589, fun E hE F h_step_17919 => ?_⟩
  have hO : ∀ c', c' ≤ aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + aux_sym_4986 + aux_sym_9575 + aux_sym_6475 + aux_sym_7589 → E.AuxNs149 c' := fun c' h => hE.mono h
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_14199 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_step_14199.ne'
  have h_step_45489 : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos h_step_14199 n
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ h_step_14199).le
  have h_step_47676 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.aux_sym_4649
  have h_step_42352 : (F.M : ℝ) ≤ E.Z ^ (κ + 2) := h_step_17919.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  obtain ⟨hX, hXs, -⟩ := (aux_sym_3104 (E := F.X) (E' := fun ω k => F.aux_sym_2741 k ω)).1 F.aux_sym_4795
  obtain ⟨h_step_6856, -⟩ := (aux_iff_lem_1763 (E := F.aux_sym_2741)).1 hXs
  obtain ⟨-, -, aux_sym_8673, h_step_29264, aux_sym_3081⟩ := h_step_256 E (hO aux_sym_9575 (by omega)) F
  have h_step_7003 : aux_sym_2804 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X) ≤ E.Z :=
    aux_le_lem_10585 (aux_sym_6881 _) h_step_14199.le (h_step_42554 E (hO aux_sym_6475 (by omega)) F.m F.q F.aux_sym_5344 F.X aux_sym_8673 hX)
  have h_step_52317 : F.aux_decl_458 ^ 2 ≤ E.Z ^ 2 := h_step_42554 E (hO aux_sym_6475 (by omega)) F.m F.q F.c F.X aux_sym_3081 hX
  have hsS : aux_sym_2804 (aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) ≤ E.Z ^ (κ + 1) :=
    h_step_11541 E (hO aux_sym_7589 (by omega)) (ν := Fin F.M) F.m (fun _ => F.s) (fun _ => F.q₁) F.aux_sym_2741
      (by simpa using h_step_17919) (fun _ => h_step_29264) h_step_6856
  have hδ : 0 < (E.Z ^ (2 * K + 3))⁻¹ := inv_pos.2 (h_step_45489 _)
  have hδ1 : (E.Z ^ (2 * K + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_1266)
  have hρ : F.auxDef_2214 ≤ F.aux_decl_458 ^ 2 := by
    have h0 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    show F.aux_decl_458 ^ 2 * (1 - (F.M : ℝ)⁻¹) ≤ F.aux_decl_458 ^ 2
    nlinarith [mul_nonneg (sq_nonneg F.aux_decl_458) h0]
  have h_step_18967 : ∀ j, dist (F.aux_sym_3549 j) F.aux_sym_1951 ^ 2 ≤ F.auxDef_2214 + (E.Z ^ (2 * K + 3))⁻¹ :=
    fun j => h7 E (hO aux_sym_6317 (by omega)) F h_step_17919 j
  have hc : ∀ j, dist (F.aux_sym_3549 j) F.aux_sym_1951 ≤ Real.sqrt (F.auxDef_2214 + (E.Z ^ (2 * K + 3))⁻¹) :=
    fun j => (le_abs_self _).trans (Real.abs_le_sqrt (h_step_18967 j))
  have h_step_11499 : aux_sym_2804 F.aux_sym_1951 ^ 2 ≤ F.aux_decl_458 ^ 2 / F.M + (E.Z ^ (2 * K + 3))⁻¹ := h_step_21241 E (hO aux_sym_4986 (by omega)) F h_step_17919
  have h_step_11575 : F.aux_decl_458 ^ 2 / F.M ≤ E.Z ^ 2 := (div_le_self (sq_nonneg _) h_step_47676).trans h_step_52317
  have h_step_7087 : aux_sym_2804 F.aux_sym_1951 ≤ E.Z + 1 := aux_le_lem_10585 (aux_sym_6881 _) (by linarith) (by nlinarith)
  have h_step_22117 : ∀ j, dist (F.aux_sym_3549 j) F.aux_sym_1951 ≤ E.Z + 1 := fun j =>
    aux_le_lem_10585 dist_nonneg (by linarith) (by nlinarith [h_step_18967 j])
  have hxo : ∀ j, dist (F.aux_sym_9900 j) AuxNs423.o ≤ E.A * E.Z ^ (κ + 2) := fun j => by
    have hb1 : aux_sym_2804 (F.p ⊞₂ F.aux_sym_3549 j) ≤ aux_sym_2804 F.p + aux_sym_2804 (F.aux_sym_3549 j) := by
      have h := dist_lem_19 F.p (F.aux_sym_3549 j) 0 0
      rw [aux_sym_4274] at h
      exact h
    have hp : aux_sym_2804 F.p ≤ aux_sym_2804 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X) + aux_sym_2804 (aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) := by
      have h := dist_lem_19 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X) (aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j)) 0 0
      rw [aux_sym_4274] at h
      exact h
    have h_step_54076 : aux_sym_2804 (F.aux_sym_3549 j) ≤ dist (F.aux_sym_3549 j) F.aux_sym_1951 + aux_sym_2804 F.aux_sym_1951 := dist_triangle _ _ _
    have aux_sym_5406 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ aux_sym_1266 (by omega)
    have hpow2 : E.Z ^ (κ + 2) = E.Z * E.Z ^ (κ + 1) := by ring
    have hw : aux_sym_2804 (F.p ⊞₂ F.aux_sym_3549 j) ≤ E.Z ^ (κ + 2) := by
      rw [hpow2]
      nlinarith [h_step_22117 j, mul_le_mul_of_nonneg_right aux_sym_5944 (h_step_45489 (κ + 1)).le]
    calc dist (F.aux_sym_9900 j) AuxNs423.o = aux_sym_2804 (E.A • (F.p ⊞₂ F.aux_sym_3549 j)).aux_sym_2728 :=
          E.S.aux_sym_195.dist_eq_lem_21 (E.A • (F.p ⊞₂ F.aux_sym_3549 j))
      _ = E.A * aux_sym_2804 (F.p ⊞₂ F.aux_sym_3549 j).aux_sym_2728 := by rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871]
      _ ≤ E.A * aux_sym_2804 (F.p ⊞₂ F.aux_sym_3549 j) := mul_le_mul_of_nonneg_left (aux_le_lem_2853 _) E.A.2
      _ ≤ E.A * E.Z ^ (κ + 2) := mul_le_mul_of_nonneg_left hw E.A.2
  haveI : Nonempty E.S.aux_sym_195.T.toAuxStruct262.X := ⟨E.S.aux_sym_344 0⟩
  have hR : 0 ≤ (E.A : ℝ) * E.Z ^ (κ + 2) := mul_nonneg E.A.2 (h_step_45489 _).le
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.aux_sym_4649⟩, Finset.mem_univ _⟩
  have hxK : ∀ j, F.aux_sym_9900 j ∈ {n ∈ E.S.aux_sym_195.B | E.S.aux_sym_195.aux_sym_10069 n = 0} ∩
      Metric.closedBall AuxNs423.o ((E.A : ℝ) * E.Z ^ (κ + 2)) :=
    fun j => ⟨⟨E.S.aux_sym_195.aux_sym_9694 _, aux_eq_zero_lem_954 _⟩, Metric.mem_closedBall.2 (hxo j)⟩
  have hKc := E.S.aux_sym_195.aux_lem_15692.aux_lem_4 (aux_sym_141.AuxNs3382.dist_lem_4 AuxNs423.o hR)
    ⟨F.aux_sym_9900 ⟨0, F.aux_sym_4649⟩, hxK _⟩
  have h_step_36098 := aux_sym_141.AuxNs3382.mem_of_finset_lem_106 hKc hs (fun j _ => hxK j)
  have h_step_51305 : E.S.aux_sym_10069 F.aux_sym_2528 = 0 := h_step_36098.1.2
  have h_step_38546 : dist F.aux_sym_2528 AuxNs423.o ≤ E.A * E.Z ^ (κ + 2) := Metric.mem_closedBall.1 h_step_36098.2
  have h_step_30172 := aux_sym_10106 E (hO aux_sym_6327 (by omega)) F h_step_42352 F.aux_sym_2528 h_step_51305 h_step_38546
  have h_step_47938 : ∑ j, (E.S.b (F.aux_sym_3549 j) F.aux_sym_2528 - E.S.b F.aux_sym_1951 F.aux_sym_2528) ≤
      (F.M : ℝ) * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, F.aux_eq_lem_11830 F.aux_sym_2528,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have h_step_25874 : 0 ≤ E.g.β * (E.Z ^ (2 * K + 3))⁻¹ := (mul_pos hβ hδ).le
    nlinarith [mul_le_mul_of_nonneg_right h_step_47676 h_step_25874]
  have h_step_51655 : ∀ j, (E.A : ℝ) * F.auxDef_2214 - E.g.β * (E.Z ^ (2 * K + 3))⁻¹ ≤
      E.S.b (F.aux_sym_3549 j) (F.aux_sym_9900 j) - E.S.b F.aux_sym_1951 (F.aux_sym_9900 j) := fun j => h5 E (hO aux_sym_4544 (by omega)) F h_step_17919 j
  have aux_sym_8433 := F.dist_le_of_sqrt_sum_lem hδ (mul_pos hβ hδ).le hc h_step_47938 h_step_51655
  have hW : (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 = ((E.Z ^ K)⁻¹) ^ 2 := by
    rw [show 2 * K + 3 = K * 2 + 3 by ring, pow_add, pow_mul]
    field_simp
  have aux_sym_8159 : 3 * E.Z ^ 2 + 4 * E.Z ≤ E.Z ^ 3 := by nlinarith
  refine ⟨aux_le_lem_10585 dist_nonneg (mul_pos hβ (inv_pos.2 (h_step_45489 K))).le (aux_sym_8433.trans ?_), h_step_51305⟩
  calc 3 * (E.A : ℝ) ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ + 4 * E.A * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹)
        = E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * (3 * E.Z ^ 2 + 4 * E.Z) := by rw [hA]; ring
    _ ≤ E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left aux_sym_8159 (mul_nonneg (sq_nonneg _) hδ.le)
    _ = (E.g.β * (E.Z ^ K)⁻¹) ^ 2 := by rw [mul_assoc, hW]; ring

end MeasureGaloisNs27

end aux_sym_10207.AuxNs3964

end
