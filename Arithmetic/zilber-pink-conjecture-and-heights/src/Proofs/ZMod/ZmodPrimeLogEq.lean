import Proofs.Metric.ZmodPrimeDist9

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.AuxNs1721 aux_sym_10020

namespace AuxNs997

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem of_nnreal_lem_422 {D : aux_sym_1797 → Γ} {T : aux_sym_1797 → Θ} {V : aux_sym_1797 → Δ} (h : Indep D T) (hV : auxDef_10189 V T) {a : W.M.F}
    (ha : aux_sym_1256.aux_sym_34 T a) (l : ℝ≥0) : l • aux_sym_9505 W D ⊞₂ (a ⊞₂ l • aux_sym_9505 W V) = a ⊞₂ l • aux_sym_9505 W (aux_sym_352 D V) := by
  have aux_sym_4206 := (aux_lem_13361 (W := W) h.1).smul l
  have aux_sym_9992 : aux_sym_1256.aux_sym_34 D (l • aux_sym_9505 W D) := of_nnreal_lem_478 (aux_sym_9660 h.1) l
  have aux_sym_3082 : aux_sym_1256.aux_sym_34 T (l • aux_sym_9505 W V) := (of_nnreal_lem_478 (aux_sym_9660 (h.2.1.aux_decl_1006 hV)) l).mono hV
  rw [(aux_sym_9780 (aux_lem_22720 h hV)).1, aux_sym_7451, aux_sym_7494 a, (dist_eq_lem_62 h aux_sym_4206 aux_sym_9992 aux_sym_3082 ha).2]
  exact aux_sym_7494 _ _

omit [NeZero Q] in
theorem eq_of_zmod_nnreal_lem_82 {j : ℕ} {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : aux_sym_6687 W j}
    (hY : nnrealDef_100 Z x a l Y) (ha : aux_sym_1256.aux_sym_34 Z a) {D E : aux_sym_1797 → ZMod (p ^ j)} (hu : AuxNs2909 (aux_sym_352 D E))
    (hi : Indep (aux_sym_352 D E) Z) :
    l • aux_sym_9505 W D ⊞₂ Y E = aux_decl_921 (aux_sym_352 D E) (a ⊞₂ l • aux_sym_9505 W (aux_sym_352 D (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)))) := by
  obtain ⟨-, aux_sym_1326, h_step_1060⟩ := aux_sym_3104.1 hu
  have aux_sym_10537 : Indep D (aux_sym_352 Z E) := aux_lem_22720 (aux_lem_14674 h_step_1060 hi) (aux_lem_27302 (aux_sym_2975 _ _) (aux_sym_10186 _ _))
  have aux_sym_3082 : auxDef_10189 (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)) (aux_sym_352 Z E) := by aux_lem_18450
  have aux_sym_4002 : aux_sym_1256.aux_sym_34 (aux_sym_352 Z E) (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E))) :=
    aux_sym_459 (ha.mono (aux_sym_10186 _ _)) (of_nnreal_lem_478 (aux_sym_9660 ((aux_sym_10537.2.1).aux_decl_1006 aux_sym_3082)) l |>.mono aux_sym_3082)
  rw [hY.2 E aux_sym_1326 (aux_lem_28188 hi (aux_sym_2975 _ _)), nnrealDef_212, aux_eq_lem_9214 (by aux_lem_18450) (of_zmod_lem_250 E),
    ← aux_eq_lem_11515 aux_sym_10537 (aux_sym_2975 _ _) ((aux_lem_13361 (W := W) aux_sym_10537.1).smul l) (of_nnreal_lem_478 (aux_sym_9660 aux_sym_10537.1) l) aux_sym_4002,
    of_nnreal_lem_422 aux_sym_10537 aux_sym_3082 (ha.mono (aux_sym_10186 _ _))]

theorem aux_le_lem_3715 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : AuxNs4519 p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.aux_sym_6188
  have aux_sym_5952 : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have h_step_23458 : 0 < J⁻¹ ^ 3 := by positivity
  have h_step_31902 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) aux_sym_5952
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_step_23458.le, by linarith⟩ ⟨by linarith, h_step_31902⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.aux_sym_2300
  have aux_sym_7933 : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root aux_sym_7933]⟩

end AuxNs997

open AuxNs997 in
theorem aux_lem_29093 : AuxNs997 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, aux_sym_1326, h_step_38355⟩ := aux_lem_9289 (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, aux_sym_10537⟩ := aux_lem_9289 (ZMod (p ^ j)) (aux_sym_1326.1.aux_sym_352 hs.loc)
  have h_step_1060 : Indep D E := aux_lem_22720 aux_sym_10537 (aux_sym_10186 _ _)
  have h_step_43384 : Indep (aux_sym_352 D E) Z := (aux_lem_9066 aux_sym_10537 h_step_38355).symm
  set E' : aux_sym_1797 → ZMod (p ^ j) := fun ω => E ω + D ω with h_step_42058
  have h_step_43305 : auxDef_10189 E' (aux_sym_352 D E) := by rw [h_step_42058]; aux_lem_18450
  obtain ⟨h_step_8013, h_step_44207⟩ := shift aux_sym_1326 h_step_1060.symm (aux_lem_22342 D)
  have part : auxDef_10189 (aux_sym_352 D E) (aux_sym_352 D E') := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq, h_step_42058] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have h_step_22559 : Indep (aux_sym_352 D E') Z := aux_lem_28188 h_step_43384 (aux_lem_27302 (aux_sym_10186 _ _) h_step_43305)
  refine of_dist_lem_5 hY.1 (of_nnreal_lem_157 aux_lem_13833 l) (aux_lem_10183 aux_sym_1326 uD h_step_1060.symm) ?_
  rw [aux_sym_7494 (Y _), aux_sym_7494 (Y E), eq_of_zmod_nnreal_lem_82 hY hs.fix (aux_lem_10183 uD h_step_8013 h_step_44207.symm) h_step_22559,
    eq_of_zmod_nnreal_lem_82 hY hs.fix (aux_lem_10183 uD aux_sym_1326 h_step_1060) h_step_43384, aux_eq_lem_9214 (aux_lem_27302 (aux_sym_10186 _ _) h_step_43305) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (aux_sym_352 D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (aux_sym_352 D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, aux_sym_352]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, aux_sym_352]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨aux_sym_7642, aux_sym_3776⟩, ga⟩ := hP (aux_sym_352 D E) S h_step_43384 size
  have aux_sym_10916 : aux_decl_574 g D = D := aux_eq_lem_16666 aux_sym_7642 (aux_sym_10186 _ _)
  have h_step_27899 : aux_decl_574 g E' = E' := aux_eq_lem_16666 aux_sym_7642 h_step_43305
  set V := aux_sym_352 D (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')) with hV
  have aux_sym_3082 : auxDef_10189 V (aux_sym_352 Z (aux_sym_352 D E)) := by rw [hV, h_step_42058]; aux_lem_18450
  have h_step_12565 : Loc V := (hs.loc.aux_sym_352 h_step_43384.1).aux_decl_1006 aux_sym_3082
  rw [← aux_lem_12094 (aux_sym_352 D E) _ g aux_sym_7642, aux_eq_lem_10587, aux_sym_7642]
  refine (dist_le_lem_83 _ _ _).trans ?_
  have h_step_43406 : aux_decl_574 g V = aux_sym_352 D (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 E')) := by
    show aux_sym_352 (aux_decl_574 g D) (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 (aux_decl_574 g E'))) = _
    rw [aux_sym_10916, h_step_27899]
  rw [aux_sym_5795, smul_comm, aux_sym_7913 g h_step_12565, h_step_43406]
  refine (dist_lem_19 _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (aux_sym_352 D E) := aux_lem_28188 h_step_43384.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := of_zmod_lem_109 (V := aux_sym_1850 E') hs.aux_sym_4795 iX (by rw [h_step_42058]; aux_lem_18450)
  obtain ⟨aux_sym_2424, i₂⟩ := of_zmod_lem_109 (V := aux_sym_1850 E) hs.aux_sym_4795 iX (by aux_lem_18450)
  obtain ⟨u₃, i₃⟩ := of_zmod_lem_109 (V := aux_sym_1850 D) aux_sym_2424 i₂ (by aux_lem_18450)
  have h_step_20920 : AuxNs2909 V := aux_lem_10183 uD u₁ (aux_lem_22720 i₁ (aux_sym_10186 _ _)).symm
  have h_step_6388 := h_step_20920.aux_decl_574 g
  rw [h_step_43406] at h_step_6388
  have h_step_22887 := aux_lem_10183 uD u₃ (aux_lem_22720 i₃ (aux_sym_10186 _ _)).symm
  have aux_sym_1626 : aux_sym_9505 W (aux_sym_352 D (aux_sym_76 (x ∘ Z) (aux_sym_1850 E))) = aux_sym_9505 W (aux_sym_352 D (aux_sym_76 (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)) (aux_sym_1850 D))) := by
    refine aux_eq_lem_12077 (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [aux_sym_352, aux_sym_76, aux_sym_1850, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : aux_sym_297 (fun ω => aux_sym_352 D (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 E')) ω ≠ aux_sym_352 D (aux_sym_76 (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)) (aux_sym_1850 D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (aux_le_lem_3747 fun ω aux_sym_8036 => ?_).trans aux_sym_3776
    intro heq
    apply aux_sym_8036
    simp only [aux_sym_352, aux_sym_76, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [aux_sym_76, hS, aux_sym_1850, h_step_42058, aux_sym_352, Function.comp]
    push_cast
    ring
  obtain ⟨aux_sym_8482, aux_sym_4185⟩ := aux_le_lem_3715 hN hj hs.size.2.2
  have aux_sym_3679 := dist_log_le_of_nnreal_lem_6 (of_nnreal_lem_157 (aux_lem_13833 (W := W)) l) (aux_sym_85.1 ((aux_lem_10197 (W := W)).smul l)) h_step_6388 h_step_22887 hpr aux_sym_8482
  rw [aux_sym_1626]
  linarith

end aux_sym_5167.E.AuxNs6906
