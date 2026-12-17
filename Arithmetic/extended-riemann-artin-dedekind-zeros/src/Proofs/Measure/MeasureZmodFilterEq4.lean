module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Polynomial.PolyMatrixDet56
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureFilterExpLe5
public import Proofs.Measure.MeasureFilterExpLe8
public import Proofs.Measure.MeasureZmodFilterLe7
public import Proofs.Measure.MeasureFilterDistLe26
public import Proofs.Measure.MeasureZmodFilterInjective
public import Proofs.Measure.MeasureFilterLogLe7
public import Proofs.Measure.MeasureFilterNnrealLe6
public import Proofs.Finset.NnrealFinsetLe
public import Proofs.Measure.MeasureZmodFilterLe41
public import Proofs.Measure.MeasureFilterNnrealLe11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace aux_sym_10207.Filter.AuxNs6281

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} [Fintype Γ]

theorem aux_eq_lem_15032 {X : aux_sym_1797 → Γ} {B : aux_sym_788} (hB : B.Is X) : aux_sym_9505 W X = B.top W := by
  unfold aux_sym_9505 aux_sym_788.top
  rw [show Setoid.ker X = B.aux_sym_353 from hB]

theorem eq_zero_of_nnreal_lem_19 (B : aux_sym_788) (θ : ℝ≥0) : θ • B.top W ⊞₂ θ • B.aux_sym_191 W = 0 := by
  rw [← aux_sym_7451, aux_sym_7494, AuxNs2796.aux_eq_zero_lem_9, aux_sym_10020.eq_zero_of_nnreal_lem]

theorem aux_lem_26832 {n n' z : W.M.F} (h : aux_sym_10020.aux_sym_5591 n n' z) (θ : ℝ≥0) : aux_sym_10020.aux_sym_5591 (θ • n) (θ • n') z := by
  unfold aux_sym_10020.aux_sym_5591 at *
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add, h, mul_zero]

theorem of_nnreal_lem_75 {n n' z : W.M.F} (h : aux_sym_10020.aux_sym_5591 n n' z) (a : ℝ≥0) : aux_sym_5591 n n' (a • z) := by
  unfold aux_sym_10020.aux_sym_5591 at *
  rw [aux_sym_1725, aux_sym_1725, ← mul_add, h, mul_zero]

theorem aux_lem_19567 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : AuxNs3837 K Q) (hK' : 0 ≤ K') (hK : K' ≤ K) :
    AuxNs3837 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

variable [W.IsDense]

theorem eq_of_nnreal_lem_281 {X : aux_sym_1797 → Γ} {B : aux_sym_788} (hB : B.Is X) {y : W.M.F} (hy : aux_sym_34 X y) (θ : ℝ≥0) :
    (y ⊞₂ θ • B.aux_sym_191 W) ⊞₂ θ • aux_sym_9505 W X = y := by
  have h_step_23016 : B.aux_sym_7508 y := aux_sym_34.on hy (show B.aux_sym_353 ≤ Setoid.ker X from le_of_eq (show Setoid.ker X = B.aux_sym_353 from hB).symm)
  have h0 : θ • B.top W ⊞₂ θ • B.aux_sym_191 W = 0 := eq_zero_of_nnreal_lem_19 B θ
  have hy' : aux_sym_10020.aux_sym_5591 (θ • B.top W) (θ • B.aux_sym_191 W) y := aux_lem_26832 (AuxNs2796.aux_lem_2025 h_step_23016) θ
  have hn : aux_sym_10020.aux_sym_5591 (θ • B.top W) (θ • B.aux_sym_191 W) (θ • B.aux_sym_191 W) :=
    of_nnreal_lem_75 (aux_lem_26832 (AuxNs2796.aux_lem_2025 (aux_sym_788.aux_lem_7423 (W := W) B).2) θ) θ
  rw [aux_eq_lem_15032 hB, aux_sym_10020.aux_sym_5591.aux_lem_58 h0 hy' hn, ← aux_sym_7451, AuxNs2796.aux_eq_zero_lem_9, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_10020.aux_sym_4274]

theorem dist_le_of_nnreal_lem_57 {X : aux_sym_1797 → Γ} {B : aux_sym_788} (hB : B.Is X) {y : W.M.F} (hy : aux_sym_34 X y) (θ : ℝ≥0) :
    dist y (aux_decl_921 X (y ⊞₂ θ • B.aux_sym_191 W) ⊞₂ θ • aux_sym_9505 W X) ≤
      dist (y ⊞₂ θ • B.aux_sym_191 W) (aux_decl_921 X (y ⊞₂ θ • B.aux_sym_191 W)) := by
  calc dist y (aux_decl_921 X (y ⊞₂ θ • B.aux_sym_191 W) ⊞₂ θ • aux_sym_9505 W X)
      = dist ((y ⊞₂ θ • B.aux_sym_191 W) ⊞₂ θ • aux_sym_9505 W X) (aux_decl_921 X (y ⊞₂ θ • B.aux_sym_191 W) ⊞₂ θ • aux_sym_9505 W X) := by
        rw [eq_of_nnreal_lem_281 hB hy θ]
    _ ≤ dist (y ⊞₂ θ • B.aux_sym_191 W) (aux_decl_921 X (y ⊞₂ θ • B.aux_sym_191 W)) + dist (θ • aux_sym_9505 W X) (θ • aux_sym_9505 W X) :=
        dist_lem_19 _ _ _ _
    _ = _ := by rw [dist_self, add_zero]

theorem dist_sqrt_le_of_nnreal_lem_2 {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) {B : aux_sym_788} (hB : B.Is X) (y : W.M.F) (θ : ℝ≥0) :
    aux_sym_6129 (aux_decl_921 X (y ⊞₂ θ • B.aux_sym_191 W)) (aux_sym_9505 W X) ≤
      -aux_sym_6129 y (B.aux_sym_191 W) - θ * H X +
        Real.sqrt (H X) * dist (y ⊞₂ θ • B.aux_sym_191 W) (aux_decl_921 X (y ⊞₂ θ • B.aux_sym_191 W)) := by
  set u := y ⊞₂ θ • B.aux_sym_191 W with hu
  have hF : aux_sym_9505 W X = B.top W := aux_eq_lem_15032 hB
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 W X) = Real.sqrt (H X) := by
    rw [← aux_eq_lem_12804 (W := W) hX.1, Real.sqrt_sq (aux_sym_6881 _)]
  have e0 : B.top W ⊞₂ B.aux_sym_191 W = 0 := by rw [aux_sym_7494]; exact AuxNs2796.aux_eq_zero_lem_9 B
  have h1 : aux_sym_6129 u (aux_sym_9505 W X) + aux_sym_6129 u (B.aux_sym_191 W) ≤ 0 := by
    have := aux_lem_27896 u (B.top W) (B.aux_sym_191 W)
    rw [e0, aux_eq_zero_lem_235, ← hF] at this
    exact this
  have p1 := AuxNs2796.aux_lem_2025 (aux_sym_788.aux_lem_7423 (W := W) B).2
  have p2 := AuxNs2796.aux_lem_2025 (aux_sym_788.aux_lem_7423 (W := W) B).1
  unfold aux_sym_10020.aux_sym_5591 at p1 p2
  have d : aux_sym_6129 (B.top W) (B.top W) = H X := by rw [aux_sym_2604, ← hF, aux_eq_lem_12804 hX.1]
  have c : aux_sym_6129 (B.aux_sym_191 W) (B.top W) = aux_sym_6129 (B.top W) (B.aux_sym_191 W) := aux_sym_876 _ _
  have hnn : aux_sym_6129 (B.aux_sym_191 W) (B.aux_sym_191 W) = H X := by linarith
  have h2 : aux_sym_6129 (B.aux_sym_191 W) y + θ * H X ≤ aux_sym_6129 (B.aux_sym_191 W) u := by
    have := aux_lem_27896 (B.aux_sym_191 W) y (θ • B.aux_sym_191 W)
    rw [eq_of_nnreal_lem_359, hnn] at this
    exact this
  have h3 : aux_sym_6129 (aux_sym_9505 W X) (aux_decl_921 X u) - aux_sym_6129 (aux_sym_9505 W X) u ≤ aux_sym_2804 (aux_sym_9505 W X) * dist (aux_decl_921 X u) u := dist_le_lem_5 _ _ _
  rw [aux_sym_876 (aux_sym_9505 W X) (aux_decl_921 X u), aux_sym_876 (aux_sym_9505 W X) u, h_step_27243, dist_comm] at h3
  rw [aux_sym_876 (B.aux_sym_191 W) y, aux_sym_876 (B.aux_sym_191 W) u] at h2
  linarith

end aux_sym_10207.Filter.AuxNs6281

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem zmod_exp_le_lem_3 (hH : expNnrealDef_4) (hR : zmodDistExpDef) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503),
    aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, aux_decl_274 v * ∑ i : Fin m,
          aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              aux_decl_460 v (aux_sym_10369 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * aux_sym_4249.aux_sym_10343.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (aux_sym_7106 m : ℝ) * aux_sym_9676 + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
      Function.Injective (finsetDef_400 (finsetDef_78 E) N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 (finsetDef_78 E) N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      AuxNs207.aux_sym_7087 (aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R)
          (AuxNs207.nnreal_aux ((5 * m : ℕ) : ℝ≥0) id (aux_sym_2578 (finsetDef_78 E) N ϖ R)) (aux_sym_7357.aux_decl_302 sc 6) ∧
        ∀ X : aux_sym_1797 → aux_sym_8954 (finsetDef_78 E) N, AuxNs2909 X →
          aux_sym_6129 ((aux_sym_2578 (w := w) (finsetDef_78 E) N ϖ R).Y X) (aux_sym_9505 w.A.toAuxStruct53 X) ≤
            5 * κ * (aux_sym_7106 m : ℝ) * aux_sym_9676 + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
              aux_sym_7357.aux_decl_302 sc 6 := by
  obtain ⟨aux_sym_5273, aux_sym_519, hB⟩ := exp_log_le_lem_113 hH
  obtain ⟨CP, aux_sym_6792, hP⟩ := zmod_exp_le_lem_9 hH hR
  obtain ⟨h_step_2373, aux_sym_2016, hI⟩ := exp_log_le_lem_108 hH (aux_sym_519 + aux_sym_6792)
  obtain ⟨aux_sym_3590, aux_sym_3979, hM⟩ := aux_sym_1658
  obtain ⟨c₀, hc₀⟩ := MeasureFilterNs28.aux_le_lem_7237 CP
  refine ⟨aux_sym_5273 + CP + h_step_2373 + aux_sym_3590, aux_sym_519 + aux_sym_6792 + aux_sym_2016 + aux_sym_3979 + c₀ + 1, ?_⟩
  intro w sc g hE ε Θ r κ m N hN ϖ i₀ kl aux_sym_2565 hS E hreg h_step_8288 hinj aux_sym_2776 h_step_15686 h_step_33487 R hR1 h_step_2433
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith [hS.aux_sym_1209]
  have h_step_16104 : ∀ C' : ℕ, C' ≤ aux_sym_5273 + CP + h_step_2373 + aux_sym_3590 → (ϖ : ℝ) * Θ ^ C' ≤ R :=
    fun C' h => le_trans (le_of_nnreal_lem_144 ϖ h_step_36657 h) hR1
  set h_step_51032 : ℝ := max aux_sym_2776 1 with h_step_16310
  have h_step_37462 : ∀ x α, |(finsetDef_400 (finsetDef_78 E) N x α : ℝ)| ≤ h_step_51032 := fun x α => le_trans (h_step_15686 x α) (le_max_left _ _)
  have h_step_31688 : Real.log h_step_51032 ≤ Θ ^ 2 := by
    rcases le_total aux_sym_2776 1 with h | h
    · rw [h_step_16310, max_eq_right h, Real.log_one]; positivity
    · rw [h_step_16310, max_eq_left h]; exact h_step_33487
  have h_step_46211 : 1 ≤ h_step_51032 := le_max_right _ _
  obtain ⟨sc', g', k, h_step_42058, hω, hT, hG, -, -, hn', hβ', h_step_34010, h_step_19585, aux_sym_11025, h_step_24271, h_step_53081, h_step_51685, h_step_47088, h_step_41141, ⟨J⟩⟩ :=
    hI w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) h_step_51032 h_step_46211 h_step_31688
  have aux_sym_9572 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.aux_sym_5686]
  have hTs : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_10953 : 1 ≤ g'.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_42058.aux_sym_7415.2.2.2.1
  have h_step_45884 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_5406 : ∀ a : ℕ, a ≤ aux_sym_519 + aux_sym_6792 → (g'.β * sc'.T) ^ a ≤ (g'.β * sc'.T) ^ (aux_sym_519 + aux_sym_6792) :=
    fun a h => pow_le_pow_right₀ h_step_45884 h
  have h_step_5905 : ∀ a : ℕ, a ≤ aux_sym_519 + aux_sym_6792 → AuxNs3837 ((g'.β * sc'.T) ^ a) (fun i => 2 ^ k i) :=
    fun a h => AuxNs6281.aux_lem_19567 h_step_24271 (by positivity) (aux_sym_5406 a h)
  have h_step_25013 : ∀ a : ℕ, a ≤ aux_sym_519 + aux_sym_6792 → ∀ i, h_step_51032 * (g'.β * sc'.T) ^ a ≤ (2 : ℝ) ^ k i :=
    fun a h i => le_trans (mul_le_mul_of_nonneg_left (aux_sym_5406 a h) (by positivity)) (h_step_53081 i)
  have h_step_43907 : ∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (aux_sym_6792 * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 (Nat.mul_le_mul_right _ (by omega)))
      (pow_nonneg sc'.aux_sym_7105 _)) (h_step_51685 i)
  have hbelow := hB w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega))
    (finsetDef_78 E) hinj h_step_51032 h_step_37462 h_step_31688 R (h_step_16104 aux_sym_5273 (by omega)) h_step_2433 sc' g' (h_step_42058.mono (by omega)) hω hT hG hβ'
    h_step_34010 h_step_19585 k (h_step_5905 aux_sym_519 (by omega)) h_step_47088 (h_step_25013 aux_sym_519 (by omega)) aux_sym_11025 J
  have h_step_10874 := hP w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega))
    (finsetDef_78 E) hinj h_step_51032 h_step_37462 h_step_31688 R (h_step_16104 CP (by omega)) h_step_2433 sc' g' hn' (h_step_42058.mono (by omega)) hω hT hG hβ'
    h_step_34010 h_step_19585 k (h_step_5905 aux_sym_6792 (by omega)) h_step_47088 (h_step_25013 aux_sym_6792 (by omega)) aux_sym_11025 h_step_43907 h_step_41141 J _ hbelow
  have h_step_7402 : 2 * h_step_51032 < (2 : ℝ) ^ sc'.n := by
    have h_step_41701 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ hTs
    have : 2 * h_step_51032 < 4 * h_step_51032 * sc.T ^ 20 := by nlinarith
    exact lt_of_lt_of_le this hn'
  have hι := MeasureZmodNs30.zmod_injective_of_finset_lem (n := sc'.n) hinj h_step_37462 h_step_7402
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc' 5 = aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; rw [hT]
  obtain ⟨h_step_194, h_step_4734⟩ := hc₀ _ (by omega) sc Θ hS.aux_sym_1209 hS.fld_748
  have hθ : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by push_cast; ring
  have key : ∀ X : aux_sym_1797 → aux_sym_8954 (finsetDef_78 E) N, AuxNs2909 X → ∃ B : aux_sym_788, B.Is X ∧
      (aux_sym_2578 (w := w) (finsetDef_78 E) N ϖ R).Y X =
        aux_decl_921 X ((aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.aux_sym_191 w.A.toAuxStruct53) ∧
      dist ((aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.aux_sym_191 w.A.toAuxStruct53)
        (aux_decl_921 X ((aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).Y X ⊞₂ (5 * m : ℝ≥0) • B.aux_sym_191 w.A.toAuxStruct53)) ≤
        4 * (20 * aux_sym_7357.aux_decl_302 sc 5 + Θ ^ CP * sc.T ^ (-(1 / 81 : ℝ))) := by
    intro X hX
    obtain ⟨B, hBX, hd⟩ := MeasureFilterNs19.dist_le_of_nnreal_lem_74 (w := w) hι h_step_10874 X hX
    rw [h_step_1806] at hd
    exact ⟨B, hBX, aux_eq_lem_11924 hBX ((aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).fix X hX) _, hd⟩
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨B, hBX, h_step_26491, hd⟩ := key X hX
    show dist ((aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).Y X)
      ((aux_sym_2578 (w := w) (finsetDef_78 E) N ϖ R).Y X ⊞₂ ((5 * m : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X) ≤ aux_sym_7357.aux_decl_302 sc 6
    rw [hθ, h_step_26491]
    exact le_trans (AuxNs6281.dist_le_of_nnreal_lem_57 hBX ((aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).fix X hX) _)
      (hd.trans h_step_194)
  · obtain ⟨B, hBX, h_step_26491, hd⟩ := key X hX
    rw [h_step_26491]
    have h1 := AuxNs6281.dist_sqrt_le_of_nnreal_lem_2 hX hBX ((aux_sym_10576 (w := w) (finsetDef_78 E) N ϖ R).Y X) (5 * m : ℝ≥0)
    have h2 := hM w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega)) E hreg h_step_8288
      R (h_step_16104 aux_sym_3590 (by omega)) h_step_2433 X hX B hBX
    have h_step_8519 : 0 ≤ H X := aux_le_lem_8290 X
    have h_step_37984 : H X ≤ κ * (m + 1) * Real.log (3 * h_step_51032) := MeasureFilterNs8.log_le_of_finset_lem_2 hinj h_step_46211 h_step_37462 X hX
    have h_step_17757 : Real.log (3 * h_step_51032) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hκ : (κ : ℝ) ≤ Θ := hS.fld_2473
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
    have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
    have h_step_31351 : 0 ≤ Real.log (3 * h_step_51032) := Real.log_nonneg (by linarith)
    have h_step_28446 : H X ≤ (2 * Θ ^ 2) ^ 2 := by
      have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by positivity)
      have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_51032) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
        mul_le_mul e1 h_step_17757 h_step_31351 (by positivity)
      nlinarith
    have hsq : Real.sqrt (H X) ≤ 2 * Θ ^ 2 := by
      rw [show 2 * Θ ^ 2 = Real.sqrt ((2 * Θ ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt h_step_28446
    have h3 := h_step_4734 (Real.sqrt (H X)) (Real.sqrt_nonneg _) hsq
    have h4 := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (H X))
    push_cast at h1
    linarith

end aux_sym_10207.Filter
