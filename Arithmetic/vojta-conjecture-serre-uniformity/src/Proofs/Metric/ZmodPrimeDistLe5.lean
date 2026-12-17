import Proofs.Metric.ZmodPrimeDist9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs1405

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

theorem dist_le_of_zmod_log_lem_20 {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : AuxNs4519 p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : aux_sym_1797 → ZMod Q} (hA : AuxNs2909 A) (hB : AuxNs2909 B)
    (hAB : aux_sym_297 (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • aux_sym_9505 W A) (l • aux_sym_9505 W B) ≤ 1 := by
  have aux_sym_5952 : 16 ≤ J := by nlinarith [hN.aux_sym_6188.2.1, hN.aux_sym_6188.2.2]
  have aux_sym_9446 : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) aux_sym_5952 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have h_step_31128 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := dist_log_le_of_nnreal_lem_6 (x := fun E : aux_sym_1797 → ZMod Q => l • aux_sym_9505 W E) (of_nnreal_lem_157 aux_lem_13833 l) (aux_sym_85.1 (aux_lem_10197.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.aux_sym_2300, mul_le_mul_of_nonneg_left hs hl]

end AuxNs1405

open AuxNs1405 in
theorem aux_lem_2871 (h_step_22599 : auxDef_7960) : AuxNs1405 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V aux_sym_7007 hV E aux_sym_1326 hat
  obtain ⟨g, h_step_43406, h_step_43384⟩ := h_step_22599 aux_sym_7007 aux_sym_1326.1
  have h_step_8013 : AuxNs2909 (aux_decl_574 g E) := aux_sym_1326.aux_decl_574 g
  have h_step_41739 : aux_sym_297 (fun ω => aux_decl_574 g E ω ≠ aux_sym_4713 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ aux_sym_4713 (p ^ j) V ω := (aux_sym_1326.1.aux_sym_352 aux_sym_7007.1).aux_decl_1006 (by aux_lem_18450)
    rw [← h_step_43406]
    exact (aux_eq_lem_7317 g loc).trans_le hat
  have red : dist (nnrealDef_212 Z x a l V) (Y E) = dist (nnrealDef_212 Z x a l V) (Y (aux_decl_574 g E)) := by
    have aux_sym_6060 : g • nnrealDef_212 Z x a l V = nnrealDef_212 Z x a l V := aux_lem_12094 V _ g h_step_43406
    rw [← hY.1 g E aux_sym_1326, ← _root_.dist_smul g, aux_sym_6060]
  rw [red, hY.2 _ h_step_8013 (AuxNs1721.aux_lem_28188 h_step_43384 (AuxNs1721.aux_sym_10186 _ _))]
  clear red hat
  generalize aux_decl_574 g E = E' at h_step_8013 h_step_41739 h_step_43384
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = aux_sym_4713 _ V ω → S (aux_sym_352 E' V ω) = V ω - aux_sym_1850 E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, h_step_45126⟩, ha⟩ := hP (aux_sym_352 E' V) S h_step_43384 fun ω => by
    have hm := hS.size.1
    have aux_sym_6589 := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = aux_sym_4713 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [aux_sym_1850]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - aux_sym_1850 E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, AuxNs1721.zmod_eq_lem_6, e, aux_sym_4713, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (aux_sym_352 E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have h_step_42058 : aux_decl_574 h E' = E' := aux_eq_lem_16666 hT (AuxNs1721.aux_sym_10186 _ _)
  have iX : Indep (x ∘ Z) (aux_sym_352 E' V) := AuxNs1721.aux_lem_28188 h_step_43384.symm fun _ _ e => congrArg x e
  obtain ⟨aux_sym_9707, -⟩ := AuxNs1721.of_zmod_lem_109 (V := aux_sym_1850 E') hS.aux_sym_4795 iX (by aux_lem_18450)
  obtain ⟨h_step_51756, -⟩ := AuxNs1721.of_zmod_lem_109 (V := V) hS.aux_sym_4795 iX (by aux_lem_18450)
  have aux_sym_4717 : aux_decl_574 h (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')) = aux_sym_76 (aux_decl_574 h (x ∘ Z)) (aux_sym_1850 E') := by
    conv_rhs => rw [← h_step_42058]
    rfl
  have aux_sym_3399 : aux_sym_297 (fun ω => aux_sym_76 (aux_decl_574 h (x ∘ Z)) (aux_sym_1850 E') ω ≠ aux_sym_76 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have aux_sym_5952 : 1 ≤ J := by nlinarith [hN.aux_sym_6188.2.1, hN.aux_sym_6188.2.2]
    have h_step_53731 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ aux_sym_5952) (by norm_num)
    refine (AuxNs1721.aux_le_lem_2945 h_step_45126 h_step_41739 fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [aux_sym_76] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')))) (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) V)) ≤ d + 1 := by
    rw [aux_sym_5795, smul_comm h l, aux_lem_13833 h _ aux_sym_9707, aux_sym_4717]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add ha
      (dist_le_of_zmod_log_lem_20 hN hS.size.2.2 (aux_sym_4717 ▸ aux_sym_9707.aux_decl_574 h) h_step_51756 aux_sym_3399))
  have f₁ : aux_sym_34 (aux_sym_352 Z E') (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E'))) :=
    aux_sym_459 (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _)) (of_nnreal_lem_478 ((aux_lem_13833.aux_sym_35 aux_sym_9707).mono (by aux_lem_18450)) l)
  have f₂ : aux_sym_34 (aux_sym_352 Z V) (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) V)) :=
    aux_sym_459 (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _)) (of_nnreal_lem_478 ((aux_lem_13833.aux_sym_35 h_step_51756).mono (by aux_lem_18450)) l)
  have p₁ := aux_eq_lem_8637 h_step_43384.symm (AuxNs1721.aux_sym_10186 _ _) f₁
  rw [aux_eq_lem_9214 (AuxNs1721.of_zmod_lem_250 E') (by aux_lem_18450)] at p₁
  have p₂ := aux_eq_lem_8637 h_step_43384.symm (AuxNs1721.aux_sym_2975 _ _) f₂
  have p₃ := aux_eq_lem_10587 h (aux_sym_352 E' V) (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')))
  rw [hT, aux_lem_12094 _ _ h hT] at p₃
  unfold nnrealDef_212
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (dist_le_lem_83 _ _ _).trans hu

end aux_sym_5167.E.AuxNs6906
