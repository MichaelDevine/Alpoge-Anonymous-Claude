import Proofs.Metric.ZmodPrimeDist21
import Proofs.Measure.MeasurePrimeFilterLe4

section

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
  obtain ⟨h_step_29758, h_step_28031⟩ := AuxNs1721.shift (f := fun ω => κ (aux_sym_9454 ω)) uD aux_sym_10537 fun ω ω' h =>
      congrArg κ (h_step_27223 ω ω' h)
  have wrap : aux_sym_297 (fun ω => A ω + E ω ≠ D ω + κ (aux_sym_9454 ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, aux_sym_1850 (aux_sym_76 X (aux_sym_1850 E)) ω = aux_sym_1850 X ω + aux_sym_1850 E ω → A ω + E ω = D ω + κ (aux_sym_9454 ω) :=
        fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [aux_sym_1850, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, h_step_33415, h_step_7449, hX]
      rw [show ((aux_sym_76 (x ∘ Z) (aux_sym_1850 E) ω).val : ZMod (p ^ j)) =
          ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (AuxNs1721.aux_le_lem_3747 (B := fun ω => aux_sym_1850 (aux_sym_76 X (aux_sym_1850 E)) ω ≠ aux_sym_1850 X ω + aux_sym_1850 E ω)
      fun ω aux_sym_8036 hw => aux_sym_8036 (sub ω hw)).trans ?_
    have iX : Indep X (aux_sym_1850 E) := AuxNs1721.aux_lem_22720
        (AuxNs1721.aux_lem_28188 h_step_20903.symm fun ω ω' h => by simp [hX, h])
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
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
        (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have aux_sym_7933 : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have aux_sym_4206 := hr.aux_sym_3123 D uD
  have c2 : r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ (F ⊞₂ a) := by
          rw [aux_sym_7494 a F]
      _ = (r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ F) ⊞₂ a :=
          (dist_eq_lem_62 h_step_28031 (hr.aux_sym_3123 _ h_step_29758) (hr.eqv.aux_sym_35 h_step_29758) aux_sym_5389 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, eq_of_nnreal_lem_301 hr.eqv hle uD
                                  (AuxNs1721.aux_lem_22720 aux_sym_10537 h_step_27223) κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (dist_eq_lem_62 aux_sym_10537 aux_sym_4206 (hr.eqv.aux_sym_35 uD) aux_sym_5389 fa).2, aux_sym_7494 F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (dist_eq_lem_62 aux_sym_10537 aux_sym_4206 (hr.eqv.aux_sym_35 uD) fa aux_sym_5389).2
  have aux_sym_10146 : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(dist_eq_lem_62 iA (hr.aux_sym_3123 A aux_sym_9707) (hr.eqv.aux_sym_35 aux_sym_9707) fa aux_sym_5389).2]
    refine (dist_le_lem_191 _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by
      simp [hD, h_step_33415]
    have := hlo D uD (AuxNs1721.aux_lem_22720 aux_sym_10537 h_step_6602)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ h_step_54976 h_step_40456, ← proj _ aux_sym_9707 iA, aux_eq_lem_9214 (Z' := aux_sym_352 A E) (fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (dist_le_lem_83 _ _ _).trans ((dist_triangle _
      (r (fun ω => D ω + κ (aux_sym_9454 ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have h_step_17152 := (dist_le_lem_191 _ _ (a ⊞₂ F)).trans c1
  rw [c2] at h_step_17152 ⊢
  linarith

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]

private theorem aux_le_lem_6676 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : AuxNs4519 p n l θ R t J)
    (hj : j ≤ n)
    {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : aux_sym_2804 (aux_sym_9505 W E) ≤ t := by
  refine (log_card_le_lem_110 aux_lem_8376 aux_lem_10197 hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.aux_sym_6188.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.aux_sym_6188.1)

private theorem dist_le_of_zmod_log_lem_7 {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ}
    (hN : AuxNs4519 p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : aux_sym_1797 → ZMod (p ^ j) × ZMod Q} (hU : AuxNs2909 U)
    (hU' : AuxNs2909 U')
    (hpr : aux_sym_297 (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (aux_sym_9505 W U) (aux_sym_9505 W U') ≤ 1 := by
  obtain ⟨h_step_1308, h4, htJ⟩ := hN.aux_sym_6188
  have aux_sym_5952 : 16 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith
  have h_step_31128 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) aux_sym_5952
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have aux_sym_3679 := dist_log_le_of_nnreal_lem_6 (x := aux_sym_9505 W) aux_lem_13833 (AuxNs1721.aux_lem_29449 aux_lem_10197) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have aux_sym_6188 : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_step_31128, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card h_step_31128])
  have aux_sym_2300 := hN.aux_sym_2300
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (aux_sym_9505 W U) (aux_sym_9505 W U') ≤
        l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (aux_sym_3679.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem aux_sym_2044 {j : ℕ} {Δ Γ : Type} {q : aux_sym_6687 W j} (hq : AuxStruct273 q) (l : ℝ≥0)
    {A B : aux_sym_1797 → ZMod (p ^ j)}
    {K : aux_sym_1797 → Δ} {V : aux_sym_1797 → Γ} (hAB : AuxNs2909 (aux_sym_352 A B)) (hK : Indep (aux_sym_352 A B) K) (hV : auxDef_10189 V K)
    {a : W.M.F}
    (ha : aux_sym_34 K a) : (q B ⊞₂ l • aux_sym_9505 W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • aux_sym_9505 W V) =
      (q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) V) := by
  obtain ⟨aux_sym_9707, h_step_51756, h_step_43612⟩ := aux_sym_3104.1 hAB
  obtain ⟨uS, aux_sym_6936⟩ := AuxNs1721.shift aux_sym_9707 h_step_43612 (AuxNs1721.aux_lem_22342 B)
  have hK' : Indep (aux_sym_352 (fun ω => A ω + B ω) B) K := hK.mono (by aux_lem_18450) (AuxNs1721.aux_lem_22342 K)
  have h_step_12565 : Loc V := hK.2.1.aux_decl_1006 hV
  rw [aux_sym_7494 (q B) (l • aux_sym_9505 W _), aux_sym_7494 a (l • aux_sym_9505 W V),
    aux_eq_lem_14527 aux_sym_6936 hK' ((aux_lem_13361 uS.1).smul l) (of_nnreal_lem_478 (aux_sym_9660 uS.1) l) (hq.aux_sym_3123 B h_step_51756) (hq.eqv.aux_sym_35 h_step_51756)
      (of_nnreal_lem_478 ((aux_sym_9660 h_step_12565).mono hV) l) ha, ← aux_sym_7451,
          ← (aux_sym_9780 (hK'.mono (AuxNs1721.aux_sym_10186 _ _) hV)).1]

theorem aux_lem_11773 : zmodPrimeNnrealDef_9 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ aux_sym_5980 hm hH hν
  have aux_sym_5944 : Loc Z := hS.loc
  obtain ⟨E, aux_sym_1326, h_step_38355⟩ := aux_lem_9289 (ZMod (p ^ j)) aux_sym_5944
  obtain ⟨U, aux_sym_5034, iU⟩ := aux_lem_9289 (ZMod (p ^ j) × ZMod (p ^ j)) (aux_sym_1326.1.aux_sym_352 aux_sym_5944)
  obtain ⟨A, B, rfl⟩ : ∃ A B : aux_sym_1797 → ZMod (p ^ j), U = aux_sym_352 A B :=
      ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨aux_sym_9707, h_step_51756, h_step_43612⟩ := aux_sym_3104.1 aux_sym_5034
  obtain ⟨aux_sym_3191, h_step_2791⟩ := AuxNs1721.shift aux_sym_9707 h_step_43612 (AuxNs1721.aux_lem_22342 B)
  obtain ⟨h_step_20892, h_step_47024⟩ := iU.aux_lem_58 h_step_38355
  have h_step_49747 : Indep (aux_sym_352 A B) Z := iU.mono (AuxNs1721.aux_lem_22342 _) (AuxNs1721.aux_sym_2975 E Z)
  obtain ⟨aux_sym_6147, h_step_43354⟩ := AuxNs1721.shift (f := A) aux_sym_1326 h_step_47024 (by aux_lem_18450)
  have h_step_54694 : Indep (aux_sym_352 A B) (aux_sym_352 Z fun ω => E ω + A ω) :=
    (h_step_43354.aux_lem_58 h_step_49747).2.mono (AuxNs1721.aux_lem_22342 _) (by aux_lem_18450)
  have h_step_12428 : Indep (aux_sym_352 A B) (aux_sym_352 Z E) := iU.mono (AuxNs1721.aux_lem_22342 _) (by aux_lem_18450)
  have h_step_38376 : Indep (fun ω => E ω + A ω) Z :=
      h_step_43354.mono (AuxNs1721.aux_lem_22342 _) (AuxNs1721.aux_sym_2975 _ _)
  have h_step_13359 : AuxNs2909 (aux_sym_352 E A) :=
    aux_sym_3104.2 ⟨aux_sym_1326, aux_sym_9707, (iU.mono (AuxNs1721.aux_sym_10186 A B) (AuxNs1721.aux_sym_10186 E Z)).symm⟩
  have h_step_39170 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.aux_sym_6188.2.1]
  set aux_sym_4166 := q B ⊞₂ l • aux_sym_9505 W (fun ω => A ω + B ω)
  have fx : aux_sym_34 (aux_sym_352 A B) aux_sym_4166 :=
    aux_sym_459 ((hq.eqv.aux_sym_35 h_step_51756).mono (AuxNs1721.aux_sym_2975 _ _))
        (of_nnreal_lem_478 ((aux_sym_9660 aux_sym_3191.1).mono (by aux_lem_18450)) l)
  have aux_sym_8270 : AuxNs3846 aux_sym_4166 :=
    (aux_eq_lem_716 h_step_2791.symm (hq.aux_sym_3123 B h_step_51756) (hq.eqv.aux_sym_35 h_step_51756) (of_nnreal_lem_478 (aux_sym_9660 aux_sym_3191.1) l)).2
        ((aux_lem_13361 aux_sym_3191.1).smul l)
  have hD : aux_sym_2804 aux_sym_4166 ≤ 3 * ρ * l * t := by
    have h₁ := aux_sym_5980 B h_step_51756
    have h₂ := aux_le_lem_6676 (W := W) hN hj aux_sym_3191
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (aux_le_lem_3726 _ _).trans ?_
    rw [aux_eq_lem_14871]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right h_step_39170 (mul_nonneg hl ht)]
  have aux_sym_5495 : aux_decl_243 W l q A = aux_decl_921 A aux_sym_4166 := eq_of_nnreal_lem_159 hq.eqv l aux_sym_5034
  have key : ∀ {E' : aux_sym_1797 → ZMod (p ^ j)}, AuxNs2909 E' → Indep E' Z → Indep (aux_sym_352 A B) (aux_sym_352 Z E') →
      dist (aux_decl_921 (aux_sym_352 A E') (aux_sym_4166 ⊞₂ (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E'))))) (aux_decl_243 W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have aux_sym_3082 : auxDef_10189 (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')) (aux_sym_352 Z E') := by aux_lem_18450
    have hy : aux_sym_34 (aux_sym_352 Z E') (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E'))) :=
      aux_sym_459 (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _))
          (of_nnreal_lem_478 ((aux_sym_9660 ((aux_sym_5944.aux_sym_352 u'.1).aux_decl_1006 aux_sym_3082)).mono aux_sym_3082) l)
    have ye : Y E' = aux_decl_921 E' (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E'))) := by
      rw [hY.2 E' u' i', nnrealDef_212, aux_eq_lem_9214 (fun ω ω' e => by simp [aux_sym_1850, e])
          (AuxNs1721.of_zmod_lem_250 E')]
    have := AuxNs1721.dist_le_lem_344 h' (AuxNs1721.aux_sym_10186 A B)
        (AuxNs1721.aux_sym_2975 Z E') fx hy aux_sym_8270 (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← aux_sym_5495]; exact hm.aux_sym_3123 A aux_sym_9707) hD (by rw [← ye]; exact hν E' u')
    rwa [← aux_sym_5495, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have h_step_50624 : ∀ ω, |(S ((aux_sym_352 (aux_sym_352 A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := AuxNs1721.le_of_zmod_lem_32 (fun ω => A ω + B ω) ω
    have h₂ := AuxNs1721.le_of_zmod_lem_32 E ω
    have h₃ := AuxNs1721.le_of_zmod_lem_32 (fun ω => E ω + A ω) ω
    have h₄ := AuxNs1721.le_of_zmod_lem_53 (fun ω => A ω + B ω) ω
    have h₅ := AuxNs1721.le_of_zmod_lem_53 E ω
    have h₆ := AuxNs1721.le_of_zmod_lem_53 (fun ω => E ω + A ω) ω
    have e : (S ((aux_sym_352 (aux_sym_352 A B) E) ω) : ℝ) =
        aux_sym_1850 (fun ω => A ω + B ω) ω + aux_sym_1850 E ω - aux_sym_1850 (fun ω => E ω + A ω) ω := by
      simp [S, aux_sym_352, aux_sym_1850]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : aux_sym_4713 (p ^ j) (S ∘ (aux_sym_352 (aux_sym_352 A B) E)) = B := funext fun ω => by
    simp only [aux_sym_4713, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨aux_sym_7642, aux_sym_3776⟩, aux_sym_1573⟩ := hH (aux_sym_352 (aux_sym_352 A B) E) S h_step_20892 h_step_50624 (by rw [hrs]; exact h_step_51756)
  rw [hrs] at aux_sym_1573
  have h_step_48097 : ∀ {Γ' : Type} {V : aux_sym_1797 → Γ'}, auxDef_10189 V (aux_sym_352 (aux_sym_352 A B) E) → aux_decl_574 g V = V :=
      fun hV => aux_eq_lem_16666 aux_sym_7642 hV
  have aux_sym_1756 : aux_decl_574 g A = A := h_step_48097 (by aux_lem_18450)
  have aux_sym_9892 : aux_decl_574 g B = B := h_step_48097 (by aux_lem_18450)
  have aux_sym_3303 : aux_decl_574 g E = E := h_step_48097 (by aux_lem_18450)
  have h_step_55385 : Indep (x ∘ Z) (aux_sym_352 (aux_sym_352 A B) E) :=
      h_step_20892.symm.mono (fun ω ω' e => by simp [e]) (AuxNs1721.aux_lem_22342 _)
  obtain ⟨u₁, i₁⟩ := AuxNs1721.of_zmod_lem_109 (V := aux_sym_1850 fun ω => E ω + A ω) hS.aux_sym_4795 h_step_55385 (by aux_lem_18450)
  obtain ⟨u₃, i₃⟩ :=
    AuxNs1721.of_zmod_lem_109 (V := fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω)
        hS.aux_sym_4795 h_step_55385 (by aux_lem_18450)
  have hC : auxDef_10189 (fun ω => A ω + B ω) (aux_sym_352 (aux_sym_352 A B) E) := by aux_lem_18450
  have h_step_28422 : AuxNs2909 (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω))) :=
    aux_sym_3104.2 ⟨aux_sym_3191, u₁, (i₁.mono (AuxNs1721.aux_lem_22342 _) hC).symm⟩
  have h_step_15284 : AuxNs2909 (aux_sym_352 (fun ω => A ω + B ω)
      (aux_sym_76 (x ∘ Z) fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω)) :=
    aux_sym_3104.2 ⟨aux_sym_3191, u₃, (i₃.mono (AuxNs1721.aux_lem_22342 _) hC).symm⟩
  have hg₁ : aux_decl_574 g (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω))) =
      aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 fun ω => E ω + A ω)) := by
    show aux_sym_352 (fun ω => aux_decl_574 g A ω + aux_decl_574 g B ω)
        (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 fun ω => aux_decl_574 g E ω + aux_decl_574 g A ω)) = _
    rw [aux_sym_1756, aux_sym_9892, aux_sym_3303]
  have aux_sym_3399 : (l : ℝ) * dist (aux_sym_9505 W (aux_decl_574 g
      (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))))
      (aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) fun ω =>
               S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine dist_le_of_zmod_log_lem_7 hN hj hS.size.2.2 (h_step_28422.aux_decl_574 g) h_step_15284 ?_
    rw [hg₁]
    refine (AuxNs1721.aux_le_lem_3747 fun ω aux_sym_8036 e => aux_sym_8036 (Prod.ext rfl ?_)).trans aux_sym_3776
    show aux_decl_574 g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [aux_sym_76, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, aux_sym_76 (x ∘ Z) (fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω =
      aux_sym_76 (x ∘ Z) (aux_sym_1850 E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [aux_sym_76, S, aux_sym_352, aux_sym_1850]
    push_cast
    ring
  have aux_sym_8653 : aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω)
      (aux_sym_76 (x ∘ Z) fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω)) =
      aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 E))) := by
    refine aux_eq_lem_12077 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : aux_sym_76 (x ∘ Z) (aux_sym_1850 E) ω = aux_sym_76 (x ∘ Z) (aux_sym_1850 E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show aux_sym_76 (x ∘ Z) (fun ω => S (aux_sym_352 (aux_sym_352 A B) E ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω =
          aux_sym_76 (x ∘ Z) (fun ω => S (aux_sym_352 (aux_sym_352 A B) E ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : aux_sym_76 (x ∘ Z) (fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω =
          aux_sym_76 (x ∘ Z) (fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω' :=
                   congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have aux_sym_10449 : g • ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω)
      (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • aux_sym_9505 W (aux_decl_574 g (aux_sym_352 (fun ω => A ω + B ω)
          (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))) := by
    rw [aux_sym_5795, aux_sym_5795, (hq.eqv.aux_sym_35 h_step_51756) g aux_sym_9892, smul_comm, aux_sym_7913 g h_step_28422.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W
      (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)))) ≤ d + 1 := by
    rw [aux_sym_10449, ← aux_sym_8653]
    refine (dist_lem_19 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [aux_sym_7494 (q B), aux_sym_7494 (q B)]
      exact aux_sym_1573
    · rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      exact aux_sym_3399
  have k₁ := key aux_sym_6147 h_step_38376 h_step_54694
  have k₂ := key aux_sym_1326 h_step_38355 h_step_12428
  rw [aux_sym_2044 hq l aux_sym_5034 h_step_54694 (by aux_lem_18450) (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _)),
    aux_eq_lem_9214 (Z' := aux_sym_352 A E) (fun ω ω' e => by
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [aux_sym_2044 hq l aux_sym_5034 h_step_12428 (by aux_lem_18450) (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _))] at k₂
  have aux_sym_7366 := aux_lem_12094 (aux_sym_352 A E)
    ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))) g
        (h_step_48097 (by aux_lem_18450))
  rw [aux_eq_lem_10587, h_step_48097 (by aux_lem_18450)] at aux_sym_7366
  have mid := (dist_le_lem_83 (aux_sym_352 A E) _ _).trans move
  rw [aux_sym_7366] at mid
  refine of_dist_lem_5 hY.1 (of_nnreal_lem_163 hq.eqv l) h_step_13359 ?_
  rw [aux_sym_7494 (Y _), aux_sym_7494 (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (aux_decl_243 W l q A ⊞₂ Y fun ω => E ω + A ω)
    (aux_decl_921 (aux_sym_352 A E) ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W
        (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))))
    (aux_decl_921 (aux_sym_352 A E) ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)))))
    (aux_decl_243 W l q A ⊞₂ Y E)]

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs4020

theorem zmod_eq_lem_119 {N n : ℕ} [NeZero N] {Δ : Type} {E : aux_sym_1797 → Fin n → ZMod N} {Z : aux_sym_1797 → Δ}
    (hE : AuxNs2909 E)
    (hi : Indep E Z) : ∃ E' : aux_sym_1797 → Fin (n + 1) → ZMod N, AuxNs2909 E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := aux_lem_9289 (ZMod N) (hE.1.aux_sym_352 hi.2.1)
  have hFE : Indep F E := hFi.mono (aux_sym_1069.aux_lem_22342 F) (aux_sym_1069.aux_sym_10186 E Z)
  have hu : AuxNs2909 (aux_sym_352 E F) := aux_sym_3104.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (aux_sym_352 E F) Z := (hFi.aux_lem_58 hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (aux_sym_1069.aux_lem_22342 Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (aux_sym_352 E F ω), aux_sym_1069.aux_lem_17925 hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (aux_sym_1069.aux_lem_22342 Z), fun ω a => ?_⟩
  simp [e, aux_sym_352]

end AuxNs4020

theorem aux_lem_5683 (h_step_16495 : AuxNs6703) (h_step_7667 : AuxNs4986) : AuxNs4020 := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq aux_sym_5010 hη hI hu hA hk hlk aux_sym_6589 hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.aux_sym_1207 i).1]
      exact hI i (by omega)
    · rw [(c.aux_sym_1207 i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, aux_sym_34 (aux_sym_9859 I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).aux_sym_9758 (v a)).mono hsub).aux_decl_130).2 ω ω' e
  have h_step_48520 : Function.Injective fun a => ((v a : ℤ) : ZMod p) :=
      fun a b h => hinj (by simpa using h)
  have h_step_55273 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    h_step_48520 ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
            (by simpa only [map_intCast] using h))
  refine ⟨of_nnreal_lem_478 (of_zmod_lem_33 h_step_55273 label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', h_step_42058, hi', h_step_5807⟩ := AuxNs4020.zmod_eq_lem_119 hE hi
  have hf : auxDef_10189 (fun ω (a : Fin (n + 1)) => aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) (aux_sym_9859 I) :=
      fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [aux_sym_4713, aux_sym_1850, AuxNs423.X, aux_sym_271, aux_sym_9859] at h ⊢
    rw [h]
  have h_step_311 : AuxNs2909 (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) :=
      (AuxNs1721.shift h_step_42058 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) (aux_sym_9859 I) :=
      (AuxNs1721.shift h_step_42058 hi' hf).2
  have s0 : aux_decl_979 E' i 0 = E := by
    funext ω a
    simp [aux_decl_979, h_step_5807]
  have h_step_51066 : aux_decl_979 (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) i 0 =
      fun ω a => E ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω := by
    funext ω a
    simp [aux_decl_979, h_step_5807]
  have ht : 0 < t := by linarith [hN.aux_sym_6188.2.1]
  have one := h_step_16495 L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_step_48520 h_step_42058 hi' label
  have two := h_step_16495 L (c := fun a => (v a : ℤ))
      (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_step_48520 h_step_311 hi'' label
  rw [s0] at one
  rw [h_step_51066] at two
  have aux_sym_10973 := dist_sum_le_lem_22 p h_step_55273
    (fun a => aux_sym_1233 L n (aux_decl_979 (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) i (v a)) ⊞₂
        (c.box i).g (v a) • u)
    (fun a => aux_sym_1233 L n (aux_decl_979 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    h_step_7667 L c i (v a) hN hP hq aux_sym_5010 hI hu hA (aux_sym_6589 a) h_step_42058 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • aux_sym_5944 p (fun a => (v a : ℤ)) (fun a =>
        aux_sym_1233 L n (aux_decl_979 (fun ω a => E' ω a + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g
            (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • aux_sym_5944 p (fun a => (v a : ℤ)) (fun a =>
        aux_sym_1233 L n (aux_decl_979 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ aux_sym_6142]
    exact aux_sym_10973.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.aux_sym_6188.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add
        (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end aux_sym_5167.E.AuxNs6906

end

end
