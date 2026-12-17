module

public import Proofs.Measure.MeasureZmodPrime35

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : AuxStruct14 W n lam η} {yh : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : distDef_23 δ₁ yh fun E => lam.toNNReal • aux_sym_9505 W E)
    (aux_sym_5201 : ∀ E E', AuxNs2909 (aux_sym_352 E E') → dist (c • T.G j E' ⊞₂ yh (aux_decl_292 E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → AuxNs2909 E' → aux_sym_2804 (lam.toNNReal • aux_sym_9505 W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (yh E)) ≤ ν) :
    distDef_23 (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨aux_sym_1326, h_step_26637, h_step_38355⟩ := aux_sym_3104.1 hu
  obtain ⟨h_step_21666, h_step_4303, h_step_834⟩ := aux_lem_9289 (ZMod (p ^ n)) hu.1
  obtain ⟨E', h_step_8013, h_step_47024⟩ := aux_lem_9289 (ZMod (p ^ n)) (hu.1.aux_sym_352 h_step_4303.1)
  have i₀ : Indep E₀ h_step_21666 := (aux_lem_22720 h_step_834 (aux_sym_2975 _ _)).symm
  have fL : ∀ A B : aux_sym_1797 → ZMod (p ^ n), auxDef_10189 (aux_decl_292 A B p) (aux_sym_352 A B) := fun A B => by unfold aux_decl_292; aux_lem_18450
  obtain ⟨h_step_52476, h_step_49180⟩ : AuxNs2909 (aux_decl_292 E₀ h_step_21666 p) ∧ Indep (aux_decl_292 E₀ h_step_21666 p) h_step_21666 := shift h_step_26637 i₀ (by aux_lem_18450)
  set l := lam.toNNReal
  have aux_sym_2841 := T.aux_sym_10068 j hj.le
  have h_step_2443 : ∀ {L}, AuxNs2909 L → AuxNs3846 (c • T.G j L) := fun hL => (aux_sym_2841.aux_sym_3123 _ hL).smul c
  have aux_sym_6904 : ∀ {L}, AuxNs2909 L → aux_sym_34 L (c • T.G j L) := fun hL => of_nnreal_lem_320 aux_sym_2841.eqv hL (aux_lem_22342 _) c
  have aux_sym_5389 : aux_sym_34 (aux_decl_292 E₀ h_step_21666 p) (l • aux_sym_9505 W (aux_decl_292 E₀ h_step_21666 p)) := of_nnreal_lem_478 (aux_sym_9660 h_step_52476.1) l
  set x := l • aux_sym_9505 W (aux_decl_292 E₀ h_step_21666 p) ⊞₂ c • T.G j h_step_21666 with hx
  have fx : aux_sym_34 (aux_sym_352 E₀ h_step_21666) x := aux_sym_459 (aux_sym_5389.mono (fL _ _)) ((aux_sym_6904 h_step_4303).mono (aux_sym_2975 _ _))
  have aux_sym_8270 : AuxNs3846 x := (aux_eq_lem_716 h_step_49180 ((aux_lem_13361 h_step_52476.1).smul l) aux_sym_5389 (aux_sym_6904 h_step_4303)).2 (h_step_2443 h_step_4303)
  have aux_sym_3765 : aux_decl_921 E₀ x = l • T.f j E₀ := T.nnreal_fld_7 j hj c hc E₀ h_step_21666 (aux_lem_10183 h_step_26637 h_step_4303 i₀)
  have step : ∀ {A A' : aux_sym_1797 → ZMod (p ^ n)}, AuxNs2909 A → AuxNs2909 A' → Indep A (aux_sym_352 E₀ h_step_21666) →
      Indep A' (aux_sym_352 (aux_sym_352 A E₀) h_step_21666) →
      dist (aux_decl_921 (aux_sym_352 E₀ A) ((c • T.G j A' ⊞₂ yh A) ⊞₂ x)) (yh A ⊞₂ l • T.f j E₀) ≤ √(2 * D * ν) ∧
      (c • T.G j A' ⊞₂ yh (aux_decl_292 A A' p)) ⊞₂ x =
        (c • T.G j A' ⊞₂ c • T.G j h_step_21666) ⊞₂ (yh (aux_decl_292 A A' p) ⊞₂ l • aux_sym_9505 W (aux_decl_292 E₀ h_step_21666 p)) ∧
      AuxNs2909 (aux_sym_352 (aux_decl_292 A A' p) (aux_decl_292 E₀ h_step_21666 p)) := fun {A A'} aux_sym_9707 h_step_17841 iA h_step_46060 => by
    have aux_sym_10730 : aux_sym_34 (aux_sym_352 (aux_sym_352 A E₀) h_step_21666) (yh A) := (hy.aux_sym_35 aux_sym_9707).mono (by aux_lem_18450)
    have fx' : aux_sym_34 (aux_sym_352 (aux_sym_352 A E₀) h_step_21666) x := fx.mono (by aux_lem_18450)
    obtain ⟨h_step_54936, iL⟩ : AuxNs2909 (aux_sym_352 (aux_decl_292 A A' p) (aux_decl_292 E₀ h_step_21666 p)) ∧ Indep (aux_sym_352 (aux_decl_292 A A' p) (aux_decl_292 E₀ h_step_21666 p)) (aux_sym_352 A' h_step_21666) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * h_step_21666 ω))
        (aux_lem_10183 aux_sym_9707 h_step_26637 (aux_lem_22720 iA (aux_sym_10186 _ _))) (h_step_46060.aux_lem_58 (iA.aux_lem_58 i₀).1).2 (by aux_lem_18450)
    refine ⟨?_, ?_, h_step_54936⟩
    · rw [← (dist_eq_lem_62 h_step_46060 (h_step_2443 h_step_17841) (aux_sym_6904 h_step_17841) aux_sym_10730 fx').2,
        aux_eq_lem_2134 h_step_46060 (by aux_lem_18450) (h_step_2443 h_step_17841) (aux_sym_6904 h_step_17841) (aux_sym_459 aux_sym_10730 fx'), aux_sym_7494 (yh A), aux_sym_7494 (yh A), ← aux_sym_3765]
      have := dist_le_lem_344 iA.symm (aux_sym_10186 _ _) (aux_lem_22342 A) fx (hy.aux_sym_35 aux_sym_9707) aux_sym_8270
        (aux_sym_3765 ▸ ((T.aux_sym_7143 j hj).aux_sym_3123 _ h_step_26637).smul l) (hD _ _ h_step_52476 h_step_4303) ((aux_eq_lem_14152 (hy.aux_sym_35 aux_sym_9707)).symm ▸ hν A aux_sym_9707)
      rwa [aux_eq_lem_14152 (hy.aux_sym_35 aux_sym_9707)] at this
    · rw [hx, aux_sym_7494 (l • aux_sym_9505 W _)]
      exact (dist_eq_lem_155 iL.symm (h_step_2443 h_step_17841) (h_step_2443 h_step_4303)
        ((aux_eq_lem_716 (aux_lem_22720 h_step_46060 (aux_sym_2975 _ _)) (h_step_2443 h_step_17841) (aux_sym_6904 h_step_17841) (aux_sym_6904 h_step_4303)).2 (h_step_2443 h_step_4303))
        ((aux_sym_6904 h_step_17841).mono (aux_sym_10186 _ _)) ((aux_sym_6904 h_step_4303).mono (aux_sym_2975 _ _))
        ((hy.aux_sym_35 (aux_sym_3104.1 h_step_54936).1).mono (aux_sym_10186 _ _)) (aux_sym_5389.mono (aux_sym_2975 _ _))).2.2
  have h_step_3936 : Indep E (aux_sym_352 E₀ h_step_21666) := ((aux_lem_22720 h_step_834 (by aux_lem_18450 : auxDef_10189 (aux_sym_352 E₀ E) (aux_sym_352 E E₀))).aux_lem_58
    h_step_38355.symm).1.symm.mono (aux_lem_22342 _) (by aux_lem_18450)
  obtain ⟨aux_sym_9707, iA⟩ := shift aux_sym_1326 h_step_3936 (aux_sym_10186 _ _)
  obtain ⟨h_step_17841, h_step_46060⟩ := shift h_step_8013 h_step_47024 (aux_sym_2975 _ _)
  obtain ⟨a₀, b₀, h_step_54936⟩ := step aux_sym_1326 h_step_8013 h_step_3936 h_step_47024
  obtain ⟨a₁, b₁, -⟩ := step aux_sym_9707 h_step_17841 iA (aux_lem_22720 h_step_46060 (by aux_lem_18450))
  have h_step_30883 := (dist_lem_17 _ _ x).trans (aux_sym_5201 E E' (aux_lem_10183 aux_sym_1326 h_step_8013 (aux_lem_22720 h_step_47024 (by aux_lem_18450)).symm))
  have h_step_51496 := (dist_lem_17 _ _ x).trans (aux_sym_5201 _ _ (aux_lem_10183 aux_sym_9707 h_step_17841 (aux_lem_22720 h_step_46060 (by aux_lem_18450)).symm))
  have flat := T.fld_1174 j hj.le _ _ (aux_lem_10183 h_step_8013 h_step_4303 (aux_lem_22720 h_step_47024 (aux_sym_2975 _ _)))
  rw [b₀] at h_step_30883
  rw [b₁, ← aux_sym_7451, flat, aux_sym_7451, show aux_decl_292 (fun ω => E ω + E₀ ω) (fun ω => E' ω + h_step_21666 ω) p =
    fun ω => aux_decl_292 E E' p ω + aux_decl_292 E₀ h_step_21666 p ω from funext fun ω => by simp only [aux_decl_292]; ring] at h_step_51496
  have mid := (dist_le_lem_191 (c • T.G j E' ⊞₂ c • T.G j h_step_21666) _ _).trans (up _ _ h_step_54936)
  have aux_sym_864 := (dist_le_lem_83 (aux_sym_352 E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le h_step_51496) mid) h_step_30883))
  have part : auxDef_10189 (aux_sym_352 E₀ E) (aux_sym_352 E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [aux_eq_lem_9214 (Z' := aux_sym_352 E₀ E) (by aux_lem_18450) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ aux_sym_864) a₀).trans_eq (by ring))

variable {s : Sc} {C₀ : ℕ} (h : aux_sym_25 s n C₀ p) {T : AuxStruct14 W n s.lam s.aux_sym_36} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (aux_sym_1797 → ZMod q) → W.M.F} (hS : AuxStruct242 T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (h_step_8840 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → AuxNs2909 E' → aux_sym_2804 (ρ • T.q j E ⊞₂ s.aux_sym_9989 • aux_sym_9505 W E') ≤ D)
    (hν : ∀ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (auxDef_9476 s.aux_sym_9989 ρ yo E)) ≤ ν) :
    distDef_23 (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.aux_sym_9989 • T.G (j + 1) E) (auxDef_9476 s.aux_sym_9989 ρ yo) :=
    fun E' E hu => by
  obtain ⟨h_step_8013, aux_sym_1326, h_step_38355⟩ := aux_sym_3104.1 hu
  obtain ⟨X, h_step_15480, iX⟩ := aux_lem_9289 (ZMod q) hu.1
  have h_step_31247 := aux_lem_10183 h_step_15480 aux_sym_1326 (aux_lem_22720 iX (aux_sym_2975 _ _))
  obtain ⟨B, h_step_51756, aux_sym_6562⟩ := aux_lem_9289 (ZMod (p ^ n)) (h_step_8013.1.aux_sym_352 h_step_31247.1)
  have aux_sym_2841 := T.fld_474 j hj
  have h_step_22887 := aux_lem_4598 h_step_31247
  set aux_sym_9454 := aux_sym_76 X fun ω => -aux_sym_1850 E ω with h_step_7449
  have h_step_11895 : auxDef_10189 aux_sym_9454 (aux_sym_352 X E) := by rw [h_step_7449]; aux_lem_18450
  have step : ∀ {B₁ A : aux_sym_1797 → ZMod (p ^ n)}, AuxNs2909 (aux_sym_352 B₁ A) → Indep (aux_sym_352 B₁ A) (aux_sym_352 X E) →
      dist (aux_decl_921 (aux_sym_352 A E) ((ρ • T.q j B₁ ⊞₂ s.aux_sym_9989 • aux_sym_9505 W fun ω => A ω + B₁ ω) ⊞₂ aux_sym_10153 s.aux_sym_9989 ρ yo X E))
        (s.aux_sym_9989 • T.G (j + 1) A ⊞₂ auxDef_9476 s.aux_sym_9989 ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.aux_sym_9989 • aux_sym_9505 W fun ω => A ω + B₁ ω) ⊞₂ aux_sym_10153 s.aux_sym_9989 ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo aux_sym_9454) ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B₁ ω) X) := fun {B₁ A} h_step_42801 h_step_11821 => by
    obtain ⟨h_step_9544, aux_sym_9707, i₁⟩ := aux_sym_3104.1 h_step_42801
    obtain ⟨uS, aux_sym_6936⟩ := shift aux_sym_9707 i₁.symm (aux_lem_22342 B₁)
    have aux_sym_8639 := (aux_sym_2841.aux_sym_3123 _ h_step_9544).smul ρ
    have h_step_46425 := (aux_lem_13361 (W := W) uS.1).smul s.aux_sym_9989
    have aux_sym_8277 : aux_sym_34 (aux_sym_352 B₁ A) (ρ • T.q j B₁) := of_nnreal_lem_320 aux_sym_2841.eqv h_step_9544 (aux_sym_10186 _ _) ρ
    have aux_sym_5389 : aux_sym_34 (aux_sym_352 B₁ A) (s.aux_sym_9989 • aux_sym_9505 W fun ω => A ω + B₁ ω) := of_nnreal_lem_320 aux_lem_13833 uS (by aux_lem_18450) _
    have aux_sym_8270 := (aux_eq_lem_716 aux_sym_6936.symm aux_sym_8639 (of_nnreal_lem_320 aux_sym_2841.eqv h_step_9544 (aux_lem_22342 _) ρ) (of_nnreal_lem_478 (aux_sym_9660 uS.1) s.aux_sym_9989)).2 h_step_46425
    constructor
    · have e := eq_of_nnreal_lem_159 (of_nnreal_lem_157 aux_sym_2841.eqv ρ) s.aux_sym_9989 (aux_lem_10183 aux_sym_9707 h_step_9544 i₁.symm)
      obtain ⟨n₄, h_step_25487⟩ := T.nnreal_fld_2 j hj ρ hρ A aux_sym_9707
      have e' := aux_eq_lem_5361 s.aux_sym_9989 ρ hS.eqv h_step_31247
      have := dist_le_lem_344 h_step_11821 (aux_sym_2975 _ _) (aux_sym_2975 _ _) (aux_sym_459 aux_sym_8277 aux_sym_5389) (aux_lem_20144 s.aux_sym_9989 ρ hS.eqv h_step_31247) aux_sym_8270 (e ▸ n₄)
        (hD _ _ h_step_9544 uS) (e' ▸ hν E aux_sym_1326)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((dist_lem_17 _ _ _).trans (Real.le_sqrt_of_sq_le h_step_25487)))
    · rw [aux_sym_10153, ← (dist_eq_lem_155 h_step_11821 aux_sym_8639 h_step_46425 aux_sym_8270 aux_sym_8277 aux_sym_5389 (of_nnreal_lem_320 hS.eqv h_step_22887 h_step_11895 ρ)
        (of_nnreal_lem_320 aux_lem_13833 h_step_15480 (aux_sym_10186 _ _) _)).2.2, (aux_sym_9780 (h_step_11821.mono (by aux_lem_18450) (aux_sym_10186 _ _))).1, aux_sym_7451,
        aux_sym_7451]
  have i₀ : Indep (aux_sym_352 B E') (aux_sym_352 X E) := (aux_sym_6562.aux_lem_58 (iX.aux_lem_58 h_step_38355).2).1
  have u₀ := aux_lem_10183 h_step_51756 h_step_8013 (aux_lem_22720 aux_sym_6562 (aux_sym_10186 _ _))
  obtain ⟨u₁, i₁⟩ : AuxNs2909 (aux_sym_352 (fun ω => B ω + (aux_sym_4713 _ (aux_sym_1850 X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (aux_sym_352 (fun ω => B ω + (aux_sym_4713 _ (aux_sym_1850 X) ω - E ω)) fun ω => E' ω + E ω) (aux_sym_352 X E) :=
    shift (f := fun ω => (aux_sym_4713 _ (aux_sym_1850 X) ω - E ω, E ω)) u₀ i₀ (by aux_lem_18450)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have aux_sym_1626 : aux_sym_9505 W (aux_sym_352 (fun ω => (E' ω + E ω) + (B ω + (aux_sym_4713 _ (aux_sym_1850 X) ω - E ω))) X) =
      aux_sym_9505 W (aux_sym_352 (fun ω => E' ω + B ω) X) := by
    refine aux_eq_lem_12077 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [aux_sym_352, Prod.mk.injEq, aux_sym_4713, aux_sym_1850] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : auxDef_10189 (aux_sym_352 E' E) (aux_sym_352 (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have h_step_10898 : Indep B aux_sym_9454 := aux_lem_22720 aux_sym_6562 (aux_lem_5839 h_step_11895 (aux_sym_2975 _ _))
  have aux_sym_9054 := hS.aux_sym_9054 aux_sym_9454 h_step_22887 B h_step_51756 h_step_10898
  have wrap := (aux_le_lem_4354 h_step_15480 (V := fun ω => -aux_sym_1850 E ω) (aux_lem_22720 iX (by aux_lem_18450)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using le_of_zmod_lem_42 E ω).trans h_step_8840
  have dq := aux_sym_3679 h.aux_le_lem_2037 h.zmod_log_le_lem_15 aux_sym_2841.eqv (aux_sym_85.1 (T.aux_sym_2672 j hj)) (aux_sym_3104.1 u₁).1
    (shift (f := fun ω => ((aux_sym_9454 ω).val : ZMod (p ^ n))) h_step_51756 h_step_10898 (by aux_lem_18450)).1
    ((aux_le_lem_3747 fun ω aux_sym_8036 hw => aux_sym_8036 (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, zmod_eq_lem_6] at this
      rw [aux_sym_4713, sub_eq_add_neg, ← this, aux_sym_1850, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.aux_sym_182 3, h.aux_sym_182 4])))
  have aux_sym_864 : dist (ρ • (T.q j (fun ω => B ω + (aux_sym_4713 _ (aux_sym_1850 X) ω - E ω)) ⊞₂ yo aux_sym_9454) ⊞₂
      s.aux_sym_9989 • aux_sym_9505 W (aux_sym_352 (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo aux_sym_9454) ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_352 (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (dist_lem_17 _ _ _).trans ?_
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((dist_lem_17 _ _ _).trans dq) aux_sym_9054).trans ?_)) ρ.coe_nonneg
    linarith [h.aux_le_lem_2674 h.aux_le_lem_9615.2]
  rw [b₀] at a₀
  rw [b₁, aux_sym_1626, aux_eq_lem_9214 (Z' := aux_sym_352 E' E) (by aux_lem_18450) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((dist_le_lem_83 _ _ _).trans aux_sym_864)) a₀).trans_eq (by ring))

theorem dist_le_of_zmod_log_lem_14 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : AuxNs2375 T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} {E : aux_sym_1797 → ZMod (p ^ n)}
    (h_step_15480 : AuxNs2909 X) (aux_sym_1326 : AuxNs2909 E) (hi : Indep X (aux_sym_352 E X')) (hat : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (aux_decl_921 X' (ρ • yo X ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X (aux_sym_1850 X')))) (auxDef_9476 s.aux_sym_9989 ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨h_step_22887, aux_sym_10936⟩ := of_zmod_lem_109 (V := aux_sym_1850 X') h_step_15480 hi (by aux_lem_18450)
  have h_step_3331 := aux_lem_10183 h_step_22887 aux_sym_1326 (aux_lem_22720 aux_sym_10936 (aux_sym_10186 _ _))
  have aux_sym_6232 : auxDef_10189 X (aux_sym_352 (aux_sym_76 X (aux_sym_1850 X')) X') := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq, aux_sym_76, aux_sym_1850] at e
    simpa [e.2] using e.1
  rw [aux_eq_lem_5361 s.aux_sym_9989 ρ hS.eqv h_step_3331, ← aux_eq_lem_3573 aux_sym_10936 (aux_sym_10186 _ _) (aux_lem_20144 s.aux_sym_9989 ρ hS.eqv h_step_3331),
    ← aux_eq_lem_3573 aux_sym_10936 (aux_sym_2975 _ _) (aux_sym_459 (of_nnreal_lem_320 hS.eqv h_step_15480 aux_sym_6232 ρ) (of_nnreal_lem_320 aux_lem_13833 h_step_22887 (aux_sym_10186 _ _) _))]
  refine (dist_le_lem_83 _ _ _).trans ((dist_lem_17 _ _ _).trans ?_)
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : aux_sym_1797 → ℤ := fun ω => if E ω = aux_sym_4713 _ (aux_sym_1850 X') ω then aux_sym_1850 X' ω - aux_sym_1850 E ω else 0 with hV
  have aux_sym_3082 : auxDef_10189 V (aux_sym_352 E X') := by rw [hV]; aux_lem_18450
  have one := hP.one X V h_step_15480 (aux_lem_22720 hi aux_sym_3082) fun ω => by
    have h₁ : (aux_sym_1850 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast le_of_zmod_lem_32 E ω
    have h₂ := le_of_zmod_lem_32 X' ω
    have h₃ := le_of_zmod_lem_53 E ω
    have h₄ := le_of_zmod_lem_53 X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zmod_eq_lem_6, e, aux_sym_4713, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := aux_sym_3679 h.aux_le_lem_2037 hq hS.eqv hS.up (of_zmod_lem_109 h_step_15480 hi aux_sym_3082).1 (aux_lem_4598 h_step_3331)
    ((aux_le_lem_3747 fun ω aux_sym_8036 e => aux_sym_8036 (by simp only [aux_sym_76, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (aux_sym_76 (aux_sym_76 X (aux_sym_1850 X')) fun ω => -aux_sym_1850 E ω)) (yo (aux_sym_76 X V)),
    h.aux_le_lem_2674 h.aux_le_lem_9615.2]

end aux_sym_4249.aux_sym_1256.AuxNs1721
