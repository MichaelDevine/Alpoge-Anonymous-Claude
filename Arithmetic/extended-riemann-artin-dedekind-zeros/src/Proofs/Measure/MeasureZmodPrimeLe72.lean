module

public import Proofs.Measure.MeasureZmodPrime111

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : AuxStruct14 W n lam η} {yh : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh)
    {c : ℝ≥0} (hc : lam ≤ c)
    {δ₁ δ₂ D ν : ℝ} (up : distDef_23 δ₁ yh fun E => lam.toNNReal • aux_sym_9505 W E)
    (aux_sym_5201 : ∀ E E', AuxNs2909 (aux_sym_352 E E') →
      dist (c • T.G j E' ⊞₂ yh (aux_decl_292 E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → AuxNs2909 E' →
      aux_sym_2804 (lam.toNNReal • aux_sym_9505 W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (yh E)) ≤ ν) :
    distDef_23 (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := by
  intro E E' hu
  beta_reduce
  obtain ⟨aux_sym_1326, h_step_8013, h_step_30314⟩ := aux_sym_3104.1 hu
  obtain ⟨E'', h_step_31384, i''⟩ := aux_lem_9289 (ZMod (p ^ n)) hu.1
  have i₁ := aux_lem_9066 i'' h_step_30314
  have h_step_17092 := aux_lem_22720 i'' (aux_sym_10186 _ _)
  obtain ⟨h_step_54936, iL⟩ : AuxNs2909 (aux_decl_292 E' E'' p) ∧ Indep (aux_decl_292 E' E'' p) (aux_sym_352 E'' E) :=
    shift (f := fun ω => ((p : ℤ) : ZMod (p ^ n)) * E'' ω) h_step_8013 i₁ (by aux_lem_18450)
  have h_step_37303 := aux_lem_22720 iL (aux_sym_10186 _ _)
  have i₂ := aux_lem_9066 i₁ h_step_17092
  have i₃ := aux_lem_9066 iL h_step_17092
  obtain ⟨aux_sym_9707, iA⟩ := shift aux_sym_1326 i₂ (aux_sym_10186 E' E'')
  obtain ⟨h_step_51756, aux_sym_6562⟩ := shift aux_sym_1326 i₃ (aux_sym_10186 (aux_decl_292 E' E'' p) E'')
  have h_step_9249 : auxDef_10189 (aux_sym_352 (aux_decl_292 E' E'' p) E'') (aux_sym_352 E' E'') := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    simp [aux_decl_292, e.1, e.2]
  have h_step_46060 := aux_lem_22720 iA h_step_9249
  have aux_sym_4330 := aux_lem_9066 (aux_lem_9066 h_step_46060 h_step_37303) (aux_lem_22720 h_step_46060 (aux_sym_10186 _ _))
  have aux_sym_8628 := aux_lem_9066 (aux_lem_9066 aux_sym_6562 h_step_37303) (aux_lem_22720 aux_sym_6562 (aux_sym_10186 _ _))
  have aux_sym_1795 := aux_lem_22720 (aux_lem_9066 aux_sym_6562 h_step_37303) (aux_lem_27302 (aux_sym_2975 _ _) (aux_sym_10186 _ _))
  have aux_sym_4639 := aux_lem_22720 (aux_lem_9066 i₃ h_step_37303) (aux_lem_27302 (aux_sym_2975 _ _) (aux_sym_10186 _ _))
  have h_step_46425 := (aux_lem_13361 (W := W) h_step_54936.1).smul lam.toNNReal
  have aux_sym_2841 := T.aux_sym_10068 j hj.le
  have h_step_2443 := (aux_sym_2841.aux_sym_3123 _ h_step_31384).smul c
  have aux_sym_6736 : ∀ A, AuxNs2909 A → Indep (aux_decl_292 E' E'' p) (aux_sym_352 E'' A) →
      lam.toNNReal • aux_sym_9505 W (aux_decl_292 E' E'' p) ⊞₂ (c • T.G j E'' ⊞₂ yh A) =
        (lam.toNNReal • aux_sym_9505 W (aux_decl_292 E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A aux_sym_9707 hi =>
    (dist_eq_lem_62 hi h_step_46425 (of_nnreal_lem_478 (aux_sym_9660 h_step_54936.1) _) (of_nnreal_lem_320 aux_sym_2841.eqv h_step_31384 (aux_sym_10186 _ _) c)
      ((hy.aux_sym_35 aux_sym_9707).mono (aux_sym_2975 _ _))).2
  have aux_sym_7689 : ∀ A, AuxNs2909 A → Indep E'' (aux_sym_352 (aux_decl_292 E' E'' p) A) →
      c • T.G j E'' ⊞₂ (yh A ⊞₂ lam.toNNReal • aux_sym_9505 W (aux_decl_292 E' E'' p)) =
        (lam.toNNReal • aux_sym_9505 W (aux_decl_292 E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A := fun A aux_sym_9707 hi => by
    rw [aux_sym_7494 (yh A), (dist_eq_lem_62 hi h_step_2443 (of_nnreal_lem_320 aux_sym_2841.eqv h_step_31384 (aux_lem_22342 _) c)
      (of_nnreal_lem_478 ((aux_sym_9660 h_step_54936.1).mono (aux_sym_10186 _ _)) _) ((hy.aux_sym_35 aux_sym_9707).mono (aux_sym_2975 _ _))).2,
      aux_sym_7494 (c • T.G j E'')]
  have line := T.nnreal_fld_7 j hj c hc E' E'' (aux_lem_10183 h_step_8013 h_step_31384 (aux_lem_22720 i₁ (aux_sym_10186 _ _)))
  have fx := aux_sym_459 (of_nnreal_lem_478 ((aux_sym_9660 h_step_54936.1).mono (aux_lem_5839 (aux_sym_10186 _ _) h_step_9249)) lam.toNNReal)
      (of_nnreal_lem_320 aux_sym_2841.eqv h_step_31384 (aux_sym_2975 _ _) c)
  have aux_sym_8270 := (aux_eq_lem_716 h_step_37303 h_step_46425 (of_nnreal_lem_478 (aux_sym_9660 h_step_54936.1) _)
    (of_nnreal_lem_320 aux_sym_2841.eqv h_step_31384 (aux_lem_22342 _) c)).2 h_step_2443
  have aux_sym_1319 : AuxNs3846 (aux_decl_921 E' (lam.toNNReal • aux_sym_9505 W (aux_decl_292 E' E'' p) ⊞₂ c • T.G j E'')) := by
    rw [line]; exact ((T.aux_sym_7143 j hj).aux_sym_3123 _ h_step_8013).smul _
  have proj : ∀ A, AuxNs2909 A → Indep (aux_sym_352 E' E'') A →
      dist (aux_decl_921 (aux_sym_352 E' A) ((lam.toNNReal • aux_sym_9505 W (aux_decl_292 E' E'' p) ⊞₂ c • T.G j E'') ⊞₂ yh A))
        (lam.toNNReal • T.f j E' ⊞₂ yh A) ≤ √(2 * D * ν) := fun A aux_sym_9707 hi => by
    have := dist_le_lem_344 (D := D) (ν := ν) hi (aux_sym_10186 E' E'') (aux_lem_22342 A) fx
      (hy.aux_sym_35 aux_sym_9707) aux_sym_8270 aux_sym_1319
      (hD _ _ h_step_54936 h_step_31384) (by rw [aux_eq_lem_14152 (hy.aux_sym_35 aux_sym_9707)]; exact hν A aux_sym_9707)
    rwa [line, aux_eq_lem_14152 (hy.aux_sym_35 aux_sym_9707)] at this
  have part : auxDef_10189 (aux_sym_352 E' E) (aux_sym_352 E' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have d₁ := proj _ aux_sym_9707 iA.symm
  rw [aux_eq_lem_9214 (by aux_lem_18450) part] at d₁
  have d₂ := proj E aux_sym_1326 i₂.symm
  have hδ₂ := dist_nonneg.trans (aux_sym_5201 E E'' (aux_lem_10183 aux_sym_1326 h_step_31384 h_step_17092.symm))
  rw [aux_sym_7494 (yh _), aux_sym_7494 (yh E)]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_comm _ _).trans_le d₁)
    ((dist_le_lem_83 (aux_sym_352 E' E) _ _).trans (?_ : _ ≤ δ₁ + δ₂))) d₂).trans (by linarith))
  have h_step_21814 : aux_decl_292 (fun ω => E ω + E' ω) E'' p = fun ω => E ω + aux_decl_292 E' E'' p ω :=
    funext fun ω => by simp only [aux_decl_292]; ring
  have aux_sym_2443 := aux_sym_5201 _ _ (aux_lem_10183 aux_sym_9707 h_step_31384 (aux_lem_22720 iA (aux_sym_2975 _ _)))
  rw [h_step_21814] at aux_sym_2443
  have aux_sym_9600 := up E (aux_decl_292 E' E'' p) (aux_lem_10183 aux_sym_1326 h_step_54936 (aux_lem_22720 i₃ (aux_sym_10186 _ _)))
  rw [← aux_sym_6736 _ aux_sym_9707 aux_sym_4330, ← aux_sym_7689 E aux_sym_1326 aux_sym_4639]
  exact (dist_triangle _ _ _).trans ((add_le_add
    ((dist_le_lem_191 _ _ _).trans ((dist_comm _ _).trans_le aux_sym_2443))
    (show _ ≤ δ₁ by rw [aux_sym_6736 _ h_step_51756 aux_sym_8628, ← aux_sym_7689 _ h_step_51756 aux_sym_1795]; exact (dist_le_lem_191 _ _ _).trans aux_sym_9600)).trans
      (by linarith))

variable {s : Sc} {C₀ : ℕ} (h : aux_sym_25 s n C₀ p) {T : AuxStruct14 W n s.lam s.aux_sym_36} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (aux_sym_1797 → ZMod q) → W.M.F} (hS : AuxStruct242 T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (h_step_8840 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → AuxNs2909 E' → aux_sym_2804 (ρ • T.q j E ⊞₂ s.aux_sym_9989 • aux_sym_9505 W E') ≤ D)
    (hν : ∀ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (auxDef_9476 s.aux_sym_9989 ρ yo E)) ≤ ν) :
    distDef_23 (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ)))
      (fun E => s.aux_sym_9989 • T.G (j + 1) E) (auxDef_9476 s.aux_sym_9989 ρ yo) := by
  intro A B hu
  simp only [Sc.aux_sym_9989] at hD hν ⊢
  obtain ⟨aux_sym_9707, h_step_51756, h_step_43612⟩ := aux_sym_3104.1 hu
  obtain ⟨W', h_step_22887, aux_sym_10936⟩ := aux_lem_9289 (ZMod q) hu.1
  obtain ⟨C₀, aux_sym_3191, iC⟩ := aux_lem_9289 (ZMod (p ^ n)) (h_step_22887.1.aux_sym_352 hu.1)
  have h_step_14874 : Indep W' B := aux_lem_22720 aux_sym_10936 (aux_sym_2975 _ _)
  have h_step_15480 := of_zmod_lem_109 (V := aux_sym_1850 B) h_step_22887 h_step_14874 (by aux_lem_18450)
  have h_step_19091 := aux_lem_10183 h_step_15480.1 h_step_51756 h_step_15480.2
  have h_step_46060 := aux_lem_9066 (aux_lem_22720 aux_sym_10936 (aux_lem_27302 (aux_sym_2975 _ _) (aux_sym_10186 _ _))) h_step_43612.symm
  obtain ⟨uS, aux_sym_6936⟩ := shift aux_sym_9707 h_step_46060 (aux_sym_2975 W' B)
  obtain ⟨h_step_21654, h_step_14168⟩ := shift (f := fun ω => ((aux_sym_76 W' (aux_sym_1850 B) ω).val - B ω : ZMod (p ^ n))) aux_sym_3191 iC
    fun ω ω' e => by simp only [aux_sym_352, Prod.mk.injEq] at e; simp only [aux_sym_76, aux_sym_1850, e.1, e.2.2]
  obtain ⟨aux_sym_7431, -⟩ := shift (f := fun ω => ((W' ω).val : ZMod (p ^ n))) aux_sym_3191
    (aux_lem_22720 iC (aux_sym_10186 _ _)) fun ω ω' e => by simp only [e]
  have base : ∀ {A' C' : aux_sym_1797 → ZMod (p ^ n)}, Indep C' (aux_sym_352 A' (aux_sym_352 W' B)) → Indep A' (aux_sym_352 W' B) →
      Indep (aux_sym_352 A' C') (aux_sym_352 W' B) := fun h h' =>
    aux_lem_28188 (h.aux_lem_58 h').1 (aux_lem_27302 (aux_sym_2975 _ _) (aux_sym_10186 _ _))
  have b₀ := base (aux_lem_22720 iC (by aux_lem_18450)) h_step_46060
  have b₁ := base (aux_lem_22720 h_step_14168 (by aux_lem_18450)) aux_sym_6936
  have aux_sym_6281 := T.nnreal_fld_2 j hj ρ hρ
  have aux_sym_8398 := T.fld_474 j hj
  have side : ∀ A' C', AuxNs2909 A' → AuxNs2909 C' → Indep A' C' → Indep (aux_sym_352 A' C') (aux_sym_352 W' B) →
      dist (aux_decl_243 W s.lam.toNNReal (fun E' => ρ • T.q j E') A' ⊞₂ auxDef_9476 s.lam.toNNReal ρ yo B)
        (aux_decl_921 (aux_sym_352 A' B) ((ρ • T.q j C' ⊞₂ s.lam.toNNReal • aux_sym_9505 W fun ω => A' ω + C' ω) ⊞₂
          aux_sym_10153 s.lam.toNNReal ρ yo (aux_sym_76 W' (aux_sym_1850 B)) B)) ≤
          √(2 * D * ν) := fun A' C' h_step_17841 h_step_33113 h_step_50792 b => by
    obtain ⟨h_step_16915, h_step_19075⟩ := shift h_step_17841 h_step_50792 (aux_lem_22342 C')
    have aux_sym_3042 := eq_of_nnreal_lem_159 (of_nnreal_lem_157 aux_sym_8398.eqv ρ) s.lam.toNNReal (aux_lem_10183 h_step_17841 h_step_33113 h_step_50792)
    have := dist_le_lem_344 (D := D) (ν := ν) (aux_lem_22720 b (by aux_lem_18450))
      (aux_sym_10186 A' C') (aux_sym_2975 _ B)
      (aux_sym_459 (of_nnreal_lem_320 aux_sym_8398.eqv h_step_33113 (aux_sym_2975 _ _) ρ) (of_nnreal_lem_320 aux_lem_13833 h_step_16915 (by aux_lem_18450) _))
      (aux_lem_20144 _ ρ hS.eqv h_step_19091) ((aux_eq_lem_716 h_step_19075.symm ((aux_sym_8398.aux_sym_3123 _ h_step_33113).smul ρ)
        (of_nnreal_lem_320 aux_sym_8398.eqv h_step_33113 (aux_lem_22342 _) ρ) (of_nnreal_lem_320 aux_lem_13833 h_step_16915 (aux_lem_22342 _) _)).2
          ((aux_lem_13361 h_step_16915.1).smul _))
      (by have := (aux_sym_6281 A' h_step_17841).1; rwa [aux_sym_3042] at this) (hD _ _ h_step_33113 h_step_16915)
      (by have := hν B h_step_51756; rwa [aux_eq_lem_5361 _ ρ hS.eqv h_step_19091] at this)
    rw [dist_comm, aux_sym_3042, aux_eq_lem_5361 _ ρ hS.eqv h_step_19091]
    exact this
  have d₀ := side A C₀ aux_sym_9707 aux_sym_3191 (aux_lem_22720 iC (by aux_lem_18450)).symm b₀
  have d₁ := side _ _ uS h_step_21654 (aux_lem_22720 h_step_14168 (by aux_lem_18450)).symm b₁
  rw [aux_eq_lem_9214 (Z := aux_sym_352 (fun ω => A ω + B ω) B) (Z' := aux_sym_352 A B) (by aux_lem_18450) (fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩)] at d₁
  have aux_sym_2044 : ∀ A' C', AuxNs2909 A' → AuxNs2909 C' → Indep A' C' →
      Indep (aux_sym_352 A' C') (aux_sym_352 W' B) →
      (ρ • T.q j C' ⊞₂ s.lam.toNNReal • aux_sym_9505 W fun ω => A' ω + C' ω) ⊞₂
          aux_sym_10153 s.lam.toNNReal ρ yo (aux_sym_76 W' (aux_sym_1850 B)) B =
        ρ • (T.q j C' ⊞₂ yo W') ⊞₂
          s.lam.toNNReal • aux_sym_9505 W (aux_sym_352 (fun ω => A' ω + C' ω) (aux_sym_76 W' (aux_sym_1850 B))) :=
      fun A' C' h_step_17841 h_step_33113 h_step_50792 b => by
    obtain ⟨h_step_16915, h_step_19075⟩ := shift h_step_17841 h_step_50792 (aux_lem_22342 C')
    have i := aux_lem_22720 (aux_lem_28188 b
      (by aux_lem_18450 : auxDef_10189 (aux_sym_352 C' fun ω => A' ω + C' ω) (aux_sym_352 A' C')))
      (by aux_lem_18450 : auxDef_10189 (aux_sym_352 W' (aux_sym_76 W' (aux_sym_1850 B))) (aux_sym_352 W' B))
    have hW : aux_sym_76 (aux_sym_76 W' (aux_sym_1850 B)) (fun ω => -aux_sym_1850 B ω) = W' :=
      funext fun ω => by simp only [aux_sym_76]; push_cast; ring
    rw [aux_sym_10153, hW, ← (dist_eq_lem_155 i ((aux_sym_8398.aux_sym_3123 _ h_step_33113).smul ρ) ((aux_lem_13361 h_step_16915.1).smul _)
      ((aux_eq_lem_716 h_step_19075.symm ((aux_sym_8398.aux_sym_3123 _ h_step_33113).smul ρ) (of_nnreal_lem_320 aux_sym_8398.eqv h_step_33113 (aux_lem_22342 _) ρ)
        (of_nnreal_lem_320 aux_lem_13833 h_step_16915 (aux_lem_22342 _) _)).2 ((aux_lem_13361 h_step_16915.1).smul _))
      (of_nnreal_lem_320 aux_sym_8398.eqv h_step_33113 (aux_sym_10186 _ _) ρ) (of_nnreal_lem_320 aux_lem_13833 h_step_16915 (aux_sym_2975 _ _) _)
      (of_nnreal_lem_320 hS.eqv h_step_22887 (aux_sym_10186 _ _) ρ) (of_nnreal_lem_320 aux_lem_13833 h_step_15480.1 (aux_sym_2975 _ _) _)).2.2,
      ← aux_sym_7451, ← aux_sym_7451,
      ← (aux_sym_9780 (aux_lem_22720 (aux_lem_28188 i (aux_sym_2975 _ _)) (aux_sym_2975 _ _))).1]
  have hF : aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω + (C₀ ω + ((aux_sym_76 W' (aux_sym_1850 B) ω).val - B ω : ZMod (p ^ n))))
      (aux_sym_76 W' (aux_sym_1850 B))) =
      aux_sym_9505 W (aux_sym_352 (fun ω => A ω + C₀ ω) (aux_sym_76 W' (aux_sym_1850 B))) := by
    refine aux_eq_lem_12077 (fun ω ω' e => ?_) (fun ω ω' e => ?_) <;>
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢ <;> refine ⟨?_, e.2⟩
    · linear_combination e.1 + congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
    · linear_combination e.1 - congrArg (fun x : ZMod q => (x.val : ZMod (p ^ n))) e.2
  have core := (dist_le_lem_83 (aux_sym_352 A B) _ _).trans_eq (congrArg₂ dist
    (aux_sym_2044 _ _ uS h_step_21654 (aux_lem_22720 h_step_14168 (by aux_lem_18450)).symm b₁)
    (aux_sym_2044 A C₀ aux_sym_9707 aux_sym_3191 (aux_lem_22720 iC (by aux_lem_18450)).symm b₀))
  rw [hF] at core
  have aux_sym_10648 := aux_sym_3679 (by linarith [h.aux_sym_1946]) h.zmod_log_le_lem_15 aux_sym_8398.eqv (aux_sym_85.1 (T.aux_sym_2672 j hj)) h_step_21654 aux_sym_7431
    ((aux_le_lem_3747 (B := fun ω => aux_sym_1850 (aux_sym_76 W' (aux_sym_1850 B)) ω ≠ aux_sym_1850 W' ω + aux_sym_1850 B ω) fun ω aux_sym_8036 heq => aux_sym_8036 (by
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) heq
      simp only [aux_sym_1850, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
      beta_reduce
      linear_combination this)).trans
      ((aux_le_lem_4354 (V := aux_sym_1850 B) h_step_22887 (aux_lem_22720 h_step_14874 (by aux_lem_18450)) (m := (p : ℝ) ^ n)
        fun ω => by exact_mod_cast le_of_zmod_lem_42 B ω).trans (h_step_8840.trans
        (pow_le_pow_of_le_one (inv_nonneg.2 (by linarith [h.aux_sym_1946]))
          (inv_le_one_of_one_le₀ (by linarith [h.aux_sym_1946])) (by norm_num)))))
  have kw := h.aux_le_lem_2674 h.aux_le_lem_9615.2
  have aux_sym_6895 : _ ≤ δ + 1 := ((dist_triangle _ _ _).trans (add_le_add
    ((dist_lem_17 _ _ (yo W')).trans aux_sym_10648)
    (hS.aux_sym_9054 W' h_step_22887 C₀ aux_sym_3191 (aux_lem_22720 iC (aux_sym_10186 _ _))))).trans (by linarith)
  have g₁ := Real.le_sqrt_of_sq_le (aux_sym_6281 _ uS).2
  have g₀ := Real.le_sqrt_of_sq_le (aux_sym_6281 A aux_sym_9707).2
  rw [dist_comm] at g₁ d₀
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((dist_lem_17 _ _ _).trans g₁)
    ((dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add d₁
      (core.trans ((dist_lem_17 _ _ _).trans
      ((aux_sym_10020.dist_eq_of_nnreal_lem _ _ _).trans_le (mul_le_mul_of_nonneg_left aux_sym_6895 ρ.coe_nonneg))))) d₀)))
        ((dist_lem_17 _ _ _).trans g₀)).trans_eq (by ring))

theorem dist_le_of_zmod_log_lem_14 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ}
    (hP : AuxNs2375 T j δ m yo)
    {q' : ℕ} [NeZero q'] (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m)
    {X : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} {E : aux_sym_1797 → ZMod (p ^ n)}
    (h_step_15480 : AuxNs2909 X) (aux_sym_1326 : AuxNs2909 E) (hi : Indep X (aux_sym_352 E X'))
    (hat : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (aux_decl_921 X' (ρ • yo X ⊞₂ s.aux_sym_9989 • aux_sym_9505 W (aux_sym_76 X (aux_sym_1850 X')))) (auxDef_9476 s.aux_sym_9989 ρ yo E) ≤
      ρ * (3 * δ + 1) := by
  obtain ⟨h_step_16412, iY⟩ := of_zmod_lem_109 (V := aux_sym_1850 X') h_step_15480 hi (by aux_lem_18450)
  have h_step_26390 := aux_lem_10183 h_step_16412 aux_sym_1326 (aux_lem_22720 iY (aux_sym_10186 _ _))
  rw [aux_eq_lem_5361 s.aux_sym_9989 ρ hS.eqv h_step_26390, ← aux_eq_lem_3573 iY (aux_sym_10186 E X') (aux_lem_20144 s.aux_sym_9989 ρ hS.eqv h_step_26390), aux_sym_10153,
    ← aux_eq_lem_3573 hi (aux_sym_2975 E X') (aux_sym_459 (of_nnreal_lem_320 hS.eqv h_step_15480 (aux_sym_10186 _ _) ρ)
      (of_nnreal_lem_320 aux_lem_13833 h_step_16412 (by aux_lem_18450) s.aux_sym_9989))]
  refine (dist_le_lem_83 _ _ _).trans ((dist_lem_17 _ _ _).trans ?_)
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  rw [show aux_sym_76 (aux_sym_76 X (aux_sym_1850 X')) (fun ω => -aux_sym_1850 E ω) =
    aux_sym_76 X (fun ω => aux_sym_1850 X' ω - aux_sym_1850 E ω) from funext fun ω => by simp only [aux_sym_76]; push_cast; ring]
  have aux_sym_5201 := hP.one X (fun ω => aux_sym_1850 X' ω - aux_sym_1850 (aux_sym_4713 (p ^ n) (aux_sym_1850 X')) ω) h_step_15480
    (aux_lem_22720 hi (by aux_lem_18450)) fun ω => by
    have h₁ : (aux_sym_1850 (aux_sym_4713 (p ^ n) (aux_sym_1850 X')) ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast le_of_zmod_lem_32 _ ω
    refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zmod_eq_lem_6]
      simp [aux_sym_4713]
    · rw [Int.cast_sub, abs_le]
      constructor <;> linarith [le_of_zmod_lem_32 X' ω, le_of_zmod_lem_53 (aux_sym_4713 (p ^ n) (aux_sym_1850 X')) ω, le_of_zmod_lem_53 X' ω]
  have aux_sym_10648 := aux_sym_3679 (by linarith [h.aux_sym_1946]) hq hS.eqv hS.up
    (of_zmod_lem_109 (V := (fun ω => aux_sym_1850 X' ω - aux_sym_1850 (aux_sym_4713 (p ^ n) (aux_sym_1850 X')) ω)) h_step_15480 hi (by aux_lem_18450)).1
    (of_zmod_lem_109 (V := (fun ω => aux_sym_1850 X' ω - aux_sym_1850 E ω)) h_step_15480 hi (by aux_lem_18450)).1
    ((aux_le_lem_3747 fun ω aux_sym_8036 heq => aux_sym_8036 (by simp only [aux_sym_76, aux_sym_1850, heq])).trans hat)
  have kw := h.aux_le_lem_2674 h.aux_le_lem_9615.2
  have := dist_triangle (yo X) (yo (aux_sym_76 X (fun ω => aux_sym_1850 X' ω - aux_sym_1850 (aux_sym_4713 (p ^ n) (aux_sym_1850 X')) ω)))
    (yo (aux_sym_76 X (fun ω => aux_sym_1850 X' ω - aux_sym_1850 E ω)))
  rw [dist_comm] at aux_sym_5201
  linarith

end aux_sym_4249.aux_sym_1256.AuxNs1721
