import Proofs.Metric.ZmodPrimeDist9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

theorem aux_lem_17615 : zmodPrimeNnrealDef_8 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, h_step_36518, h_step_20903⟩ := aux_lem_9289 (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : aux_sym_1797 → ZMod (p ^ j) := fun ω => (P ω).1
  set E : aux_sym_1797 → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : aux_sym_352 A E = P := rfl
  rw [← hP] at h_step_36518 h_step_20903
  refine of_dist_lem_5 hr.eqv hY.1 h_step_36518 ?_
  obtain ⟨aux_sym_9707, aux_sym_1326, h_step_23649⟩ := aux_sym_3104.1 h_step_36518
  have iA : Indep A (aux_sym_352 E Z) := aux_lem_14674 h_step_23649 h_step_20903
  have aux_sym_9634 : auxDef_10189 E (aux_sym_352 E Z) := AuxNs1721.aux_sym_10186 _ _
  have h_step_6602 : auxDef_10189 Z (aux_sym_352 E Z) := AuxNs1721.aux_sym_2975 _ _
  set X : aux_sym_1797 → ZMod Q := x ∘ Z with hX
  set aux_sym_9454 : aux_sym_1797 → ZMod Q := aux_sym_76 X (aux_sym_1850 E) with h_step_7449
  set F : W.M.F := l • aux_sym_9505 W aux_sym_9454 with hF
  have h_step_27223 : auxDef_10189 aux_sym_9454 (aux_sym_352 E Z) := fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    simp [h_step_7449, hX, aux_sym_76, aux_sym_1850, h.1, h.2]
  have fa : aux_sym_34 (aux_sym_352 E Z) a := hS.fix.mono h_step_6602
  have aux_sym_5389 : aux_sym_34 (aux_sym_352 E Z) F := of_nnreal_lem_478 ((aux_sym_9660 ((aux_sym_1326.1.aux_sym_352 hS.loc).aux_decl_1006 h_step_27223)).mono h_step_27223) l
  have aux_sym_4002 : aux_sym_34 (aux_sym_352 E Z) (a ⊞₂ F) := aux_sym_459 fa aux_sym_5389
  have hYE : Y E = aux_decl_921 E (a ⊞₂ F) := by
    rw [hY.2 E aux_sym_1326 (AuxNs1721.aux_lem_28188 h_step_20903 (AuxNs1721.aux_sym_2975 A E)), nnrealDef_212]
    refine aux_eq_lem_9214 (fun ω ω' h => by simp [aux_sym_1850, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [AuxNs1721.zmod_eq_lem_6, AuxNs1721.zmod_eq_lem_6] at this
  have proj : ∀ S : aux_sym_1797 → ZMod (p ^ j), AuxNs2909 S → Indep S (aux_sym_352 E Z) →
      aux_decl_921 (aux_sym_352 S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS aux_sym_6936 => by
    rw [hYE]
    exact aux_eq_lem_11515 aux_sym_6936 aux_sym_9634 (hr.aux_sym_3123 S uS) (hr.eqv.aux_sym_35 uS) aux_sym_4002
  obtain ⟨-, -, -, ⟨aux_sym_5417, ht, htJ⟩, h_step_26612⟩ := hN
  have aux_sym_5952 : 16 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) aux_sym_5952
  have h_step_6343 : 0 ≤ J⁻¹ := inv_nonneg.2 h_step_35628.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one h_step_6343 (by linarith) (by norm_num)
  have h_step_23336 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one h_step_6343 (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨h_step_54976, h_step_40456⟩ := AuxNs1721.shift aux_sym_9707 iA aux_sym_9634
  set Rx : aux_sym_1797 → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with h_step_33415
  obtain ⟨uD, aux_sym_10537⟩ := AuxNs1721.shift (f := fun ω => -Rx ω) aux_sym_9707 iA fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    simp [h_step_33415, h.2]
  set D : aux_sym_1797 → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨h_step_29758, h_step_28031⟩ := AuxNs1721.shift (f := fun ω => κ (aux_sym_9454 ω)) uD aux_sym_10537 fun ω ω' h => congrArg κ (h_step_27223 ω ω' h)
  have wrap : aux_sym_297 (fun ω => A ω + E ω ≠ D ω + κ (aux_sym_9454 ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, aux_sym_1850 (aux_sym_76 X (aux_sym_1850 E)) ω = aux_sym_1850 X ω + aux_sym_1850 E ω → A ω + E ω = D ω + κ (aux_sym_9454 ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [aux_sym_1850, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h_step_33415, h_step_7449, hX]
      rw [show ((aux_sym_76 (x ∘ Z) (aux_sym_1850 E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (AuxNs1721.aux_le_lem_3747 (B := fun ω => aux_sym_1850 (aux_sym_76 X (aux_sym_1850 E)) ω ≠ aux_sym_1850 X ω + aux_sym_1850 E ω)
      fun ω aux_sym_8036 hw => aux_sym_8036 (sub ω hw)).trans ?_
    have iX : Indep X (aux_sym_1850 E) := AuxNs1721.aux_lem_22720 (AuxNs1721.aux_lem_28188 h_step_20903.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [aux_sym_352, aux_sym_1850] at h ⊢; rw [h.2]
    refine (aux_le_lem_4354 hS.aux_sym_4795 iX (m := m) fun ω => (AuxNs1721.le_of_zmod_lem_42 E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h_step_35628.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg h_step_6343 5, pow_nonneg h_step_6343 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (aux_sym_9454 ω)) ≤ 1 := by
    refine (dist_log_le_of_nnreal_lem_6 hr.eqv (aux_sym_85.1 hle) h_step_54976 h_step_29758 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := aux_sym_5417.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have aux_sym_7933 : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have aux_sym_4206 := hr.aux_sym_3123 D uD
  have c2 : r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ (F ⊞₂ a) := by rw [aux_sym_7494 a F]
      _ = (r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ F) ⊞₂ a :=
          (dist_eq_lem_62 h_step_28031 (hr.aux_sym_3123 _ h_step_29758) (hr.eqv.aux_sym_35 h_step_29758) aux_sym_5389 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, eq_of_nnreal_lem_301 hr.eqv hle uD (AuxNs1721.aux_lem_22720 aux_sym_10537 h_step_27223)             κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (dist_eq_lem_62 aux_sym_10537 aux_sym_4206 (hr.eqv.aux_sym_35 uD) aux_sym_5389 fa).2, aux_sym_7494 F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (dist_eq_lem_62 aux_sym_10537 aux_sym_4206 (hr.eqv.aux_sym_35 uD) fa aux_sym_5389).2
  have aux_sym_10146 : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(dist_eq_lem_62 iA (hr.aux_sym_3123 A aux_sym_9707) (hr.eqv.aux_sym_35 aux_sym_9707) fa aux_sym_5389).2]
    refine (dist_le_lem_191 _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, h_step_33415]
    have := hlo D uD (AuxNs1721.aux_lem_22720 aux_sym_10537 h_step_6602)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h_step_54976 h_step_40456, ← proj _ aux_sym_9707 iA, aux_eq_lem_9214 (Z' := aux_sym_352 A E) (fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (dist_le_lem_83 _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h_step_17152 := (dist_le_lem_191 _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h_step_17152 ⊢
  linarith

end aux_sym_5167.E.AuxNs6906
