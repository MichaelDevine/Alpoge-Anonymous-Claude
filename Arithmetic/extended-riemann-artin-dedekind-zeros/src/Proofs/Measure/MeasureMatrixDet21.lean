module

public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Padic.PadicMatrixLocalRing
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Metric.DistNnrealFinsetEq10
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Metric.DistSqrtNnrealLe
public import Proofs.Measure.MeasurableMeasureZmod22
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.Measure.MeasureZmodDistLe38
public import Proofs.Measure.MeasureZmodDistLe44
public import Proofs.Measure.MeasureMatrixZmodLe7

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

section CharP

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem of_zmod_lem_45 {F : aux_sym_1797 → σ → ZMod (p ^ n)} (hF : AuxNs2909 F) (α : σ) : AuxNs2909 fun ω => F ω α :=
  ((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 α

private theorem le_of_zmod_nnreal_lem_16 {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α))
    (hB : ∀ α, AuxNs5949 n (B α)) (hle : ∀ α m μ, A α m μ ≤ B α m μ) {F : aux_sym_1797 → σ → ZMod (p ^ n)}
    (hF : AuxNs2909 F) {Γ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V) :
    aux_sym_6129 (aux_decl_413 S n A F) (aux_sym_9505 W V) ≤ aux_sym_6129 (aux_decl_413 S n B F) (aux_sym_9505 W V) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ α m μ, B α m μ ≤ ρ := by
    choose b hb using fun α => (hB α).2.1
    exact ⟨∑ α, b α, fun α m μ =>
      (hb α m μ).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ α))⟩
  obtain ⟨I₁, hI₁⟩ := hF.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_step_44367 : DependsOn (aux_sym_352 F V) ((I₁ ∪ I₂ : Finset aux_sym_247) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_1273 hI₁ hI₂
  obtain ⟨C, J, h_step_11957, hC, h_step_23322⟩ := aux_lem_31689 (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_47312 : DependsOn C (J : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 h_step_23322
  have h_step_45164 : Indep C (aux_sym_352 F V) := of_finset_lem_76 h_step_47312 h_step_44367 h_step_11957.symm
  have hCF : Indep C F :=
    h_step_45164.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_10186 F V)
  have h_step_35719 : Indep C V :=
    h_step_45164.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_2975 F V)
  have h_step_12361 : AuxNs2909 (aux_sym_352 C F) := aux_sym_3104.2 ⟨hC, hF, hCF⟩
  obtain ⟨G, h_step_15761⟩ : ∃ G : aux_sym_1797 → σ → ZMod (p ^ n), G = fun ω => F ω - C ω := ⟨_, rfl⟩
  have aux_sym_1388 : AuxNs2909 (aux_sym_352 G C) := by
    have h := AuxNs2909.aux_lem_5600 h_step_12361.swap (fun c => -c)
    rw [h_step_15761]
    simpa only [sub_eq_add_neg] using h
  have h_step_48981 : AuxNs2909 (aux_sym_352 C G) := aux_sym_1388.swap
  have hG : AuxNs2909 G := aux_sym_1388.aux_decl_90
  have h_step_19708 : Indep G C := aux_sym_1388.aux_lem_150
  have h_step_34914 : Indep F C := hCF.symm
  have h_step_42212 : (fun ω => G ω + C ω) = F := by
    funext ω
    rw [h_step_15761]
    exact sub_add_cancel (F ω) (C ω)
  have h_step_49892 : (fun ω => C ω + G ω) = F := by
    funext ω
    rw [h_step_15761]
    exact add_sub_cancel (C ω) (F ω)
  have h_step_35558 := aux_lem_11819 S hA
  have hNB := aux_lem_11819 S hB
  have h_step_31223 : AuxNs3846 (aux_decl_413 S n B G) := hNB.aux_sym_3123 G hG
  have h_step_55303 : aux_sym_34 G (aux_decl_413 S n B G) := aux_lem_11205 S hB hG
  have h_step_17929 : AuxNs3846 (aux_decl_413 S n B F) := hNB.aux_sym_3123 F hF
  have h_step_41665 : aux_sym_34 F (aux_decl_413 S n B F) := aux_lem_11205 S hB hF
  have h_step_41594 : aux_sym_34 V (aux_sym_9505 W V) := aux_sym_9660 ⟨I₂, hI₂⟩
  have h_step_23429 : AuxNs3846 (aux_decl_413 S n A C) := h_step_35558.aux_sym_3123 C hC
  have hfC : aux_sym_34 C (aux_decl_413 S n A C) := aux_lem_11205 S hA hC
  have h_step_45528 : aux_sym_34 C (ρ • aux_sym_9505 W C) := AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 hC.1) ρ
  have hpos : 0 ≤ aux_sym_6129 (aux_decl_413 S n B G) (aux_sym_9505 W V) := by
    rw [aux_sym_10020.aux_sym_876]
    show 0 ≤ aux_sym_6129 (aux_sym_9505 W V) (aux_sym_4518 Finset.univ fun α => zmodPrimeNnrealDef_6 S n (B α) fun ω => G ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (sum_lem_175 (aux_sym_9505 W V) Finset.univ _)
    rw [aux_sym_10020.aux_sym_876]
    exact aux_lem_3482 S (hB α) (of_zmod_lem_45 hG α) (h_step_41594.aux_lem_32935 ⟨I₂, hI₂⟩)
  have h1 : aux_sym_6129 (aux_decl_413 S n A F) (aux_sym_9505 W V) ≤ aux_sym_6129 (aux_decl_413 S n A F ⊞₂ aux_decl_413 S n B G) (aux_sym_9505 W V) := by
    have hb := aux_sym_10020.aux_lem_27896 (aux_sym_9505 W V) (aux_decl_413 S n A F) (aux_decl_413 S n B G)
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (aux_decl_413 S n A F), aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (aux_decl_413 S n B G),
      aux_sym_10020.aux_sym_876 (aux_sym_9505 W V)] at hb
    linarith
  have h2 : aux_decl_413 S n A F ⊞₂ aux_decl_413 S n B G = aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B G := by
    have h := aux_lem_3503 S hA hB (fun α i μ _ => hle α i μ) C G h_step_48981
    rw [h_step_49892] at h
    exact h
  have h0 : aux_sym_6129 (ρ • aux_sym_9505 W C) (aux_sym_9505 W V) = 0 :=
    aux_eq_zero_lem_338 h_step_35719 (AuxNs3846.smul (aux_lem_13361 hC.1) ρ) h_step_45528 h_step_41594
  have h3 : aux_sym_6129 (aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B G) (aux_sym_9505 W V) ≤
      aux_sym_6129 ((aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B G) ⊞₂ ρ • aux_sym_9505 W C) (aux_sym_9505 W V) := by
    have hb := aux_sym_10020.aux_lem_27896 (aux_sym_9505 W V) (aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B G) (ρ • aux_sym_9505 W C)
    rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B G), aux_sym_10020.aux_sym_876 (aux_sym_9505 W V) (ρ • aux_sym_9505 W C),
      aux_sym_10020.aux_sym_876 (aux_sym_9505 W V)] at hb
    linarith
  have e1 : (aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B G) ⊞₂ ρ • aux_sym_9505 W C =
      aux_decl_413 S n A C ⊞₂ (aux_decl_413 S n B G ⊞₂ ρ • aux_sym_9505 W C) := by
    rw [aux_sym_10020.aux_sym_7494 (aux_decl_413 S n A C) (aux_decl_413 S n B G), ← (dist_eq_lem_62 h_step_19708 h_step_31223 h_step_55303 hfC h_step_45528).2]
    exact AuxNs1721.aux_eq_lem_14527 h_step_19708 h_step_31223 h_step_55303 hfC h_step_45528
  have e2 : aux_decl_413 S n B G ⊞₂ ρ • aux_sym_9505 W C = aux_decl_413 S n B F ⊞₂ ρ • aux_sym_9505 W C := by
    have h := of_nnreal_lem_357 S hB (fun α μ _ => hρ α 0 μ) G C aux_sym_1388
    rw [h_step_42212] at h
    exact h.symm
  have aux_sym_7858 : aux_decl_413 S n A C ⊞₂ (aux_decl_413 S n B F ⊞₂ ρ • aux_sym_9505 W C) =
      aux_decl_413 S n B F ⊞₂ (aux_decl_413 S n A C ⊞₂ ρ • aux_sym_9505 W C) :=
    (AuxNs1721.aux_eq_lem_14527 h_step_34914 h_step_17929 h_step_41665 hfC h_step_45528).symm
  have h_step_33908 : aux_sym_9505 W C = aux_sym_9505 W (aux_sym_9859 J) :=
    (aux_sym_788.Is.top h_step_23322).symm.trans
      (aux_sym_788.Is.top ((aux_sym_1069.iff_of_finset_lem_31).2 (eq_of_finset_lem_348 J)))
  have hX : AuxNs3846 (aux_decl_413 S n A C ⊞₂ ρ • aux_sym_9505 W C) := by
    have hk := AuxNs6681.aux_sym_10934 (W := W) (hfC.aux_sym_7447 h_step_47312)
    have h_step_10977 : auxDef_10762 (aux_sym_9505 W (aux_sym_9859 J)) :=
      ⟨J, (aux_sym_9660 (aux_sym_1069.of_finset_lem_390 J)).aux_sym_7447 (aux_sym_1069.of_finset_lem_354 J)⟩
    have h := (of_nnreal_lem_262 (of_finset_lem_244 J) ⟨aux_lem_13361 (aux_sym_1069.of_finset_lem_390 J), h_step_10977⟩
      ⟨DistNnrealNs3.of_finset_lem_215 J, ⟨J, DistNnrealNs3.of_finset_lem_296 J⟩⟩ h_step_23429 hk ρ).1
    rw [h_step_33908]
    exact h
  have h_step_40098 : aux_sym_34 C (aux_decl_413 S n A C ⊞₂ ρ • aux_sym_9505 W C) := AuxNs1721.aux_sym_459 hfC h_step_45528
  have h5 : aux_sym_6129 (aux_decl_413 S n B F ⊞₂ (aux_decl_413 S n A C ⊞₂ ρ • aux_sym_9505 W C)) (aux_sym_9505 W V) = aux_sym_6129 (aux_decl_413 S n B F) (aux_sym_9505 W V) := by
    rw [aux_sym_10020.aux_sym_7494]
    exact AuxNs2796.aux_eq_lem_7479 h_step_45164 hX h_step_40098 (h_step_41665.mono (aux_sym_1069.aux_sym_10186 F V))
      (h_step_41594.mono (aux_sym_1069.aux_sym_2975 F V))
  rw [e1, e2, aux_sym_7858, h5] at h3
  rw [h2] at h1
  linarith

theorem zmod_le_of_matrix_det_lem {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α))
    (hs : AuxNs5949 n s) (hle : ∀ α m μ, a α m μ ≤ s m μ) (g : Matrix σ σ ℤ)
    (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) {Γ : Type}
    {V : aux_sym_1797 → Γ} (hV : Loc V) :
    aux_sym_6129 (aux_decl_413 S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (aux_sym_9505 W V) ≤
      aux_sym_6129 (aux_decl_413 S n (fun _ => s) E) (aux_sym_9505 W V) := by
  have aux_sym_6395 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have h_step_43057 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [aux_sym_6395, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  have h_step_19339 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))) := (Matrix.isUnit_iff_isUnit_det _).2 h_step_43057
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_step_43057]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_step_43057] }
  have h_step_5022 : AuxNs2909 fun ω => e (E ω) := hE.comp (aux_lem_18682 e)
  have h_step_33496 : ∀ v : σ → ZMod (p ^ n),
      aux_sym_10207.AuxNs214.matrixSumDef_13 (fun x : Unit × σ => x.2) (h_step_19339.unit : Matrix σ σ (ZMod (p ^ n))) v =
        g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v := by
    intro v
    funext t
    simp only [aux_sym_10207.AuxNs214.matrixSumDef_13]
    split_ifs with h
    · have hc : h.choose.2 = t := h.choose_spec
      simp only [hc, IsUnit.unit_spec, Matrix.mulVec, dotProduct]
    · exact absurd ⟨((), t), rfl⟩ h
  have hgl := aux_sym_10207.AuxNs214.matrix_zmod_eq_of_nnreal_lem S (κ := Unit) (e := fun x : Unit × σ => x.2)
    (fun x y h => Prod.ext (Subsingleton.elim _ _) h) (A := fun _ => s) (fun _ => hs)
    (fun _ _ _ => rfl) h_step_19339.unit hE
  simp only [h_step_33496] at hgl
  calc aux_sym_6129 (aux_decl_413 S n a fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (aux_sym_9505 W V)
      ≤ aux_sym_6129 (aux_decl_413 S n (fun _ => s) fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω) (aux_sym_9505 W V) :=
        le_of_zmod_nnreal_lem_16 S ha (fun _ => hs) hle h_step_5022 hV
    _ = aux_sym_6129 (aux_decl_413 S n (fun _ => s) E) (aux_sym_9505 W V) := by rw [hgl]

end CharP

section Frame

private theorem zmod_of_matrix_det_lem_3 {p : ℕ} [Fact p.Prime] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (g : Matrix σ σ ℤ) (hg : IsUnit ((g.det : ℤ) : ZMod p)) {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    AuxNs2909 fun ω => (g.map (Int.cast : ℤ → ZMod (p ^ n))) *ᵥ E ω := by
  have aux_sym_6395 : (g.map (Int.cast : ℤ → ZMod (p ^ n))).det = ((g.det : ℤ) : ZMod (p ^ n)) :=
    (RingHom.map_det (Int.castRingHom (ZMod (p ^ n))) g).symm
  have h_step_43057 : IsUnit (g.map (Int.cast : ℤ → ZMod (p ^ n))).det := by
    rw [aux_sym_6395, ZMod.coe_int_isUnit_iff_isCoprime]
    rw [ZMod.coe_int_isUnit_iff_isCoprime] at hg
    push_cast
    first | exact hg.pow_left | exact hg.pow_right
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun v => g.map (Int.cast : ℤ → ZMod (p ^ n)) *ᵥ v
      invFun := fun v => (g.map (Int.cast : ℤ → ZMod (p ^ n)))⁻¹ *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_step_43057]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_step_43057] }
  exact hE.comp (aux_lem_18682 e)

end Frame

section Rat

variable (w : aux_sym_9833.AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ]

theorem card_le_of_matrix_det_lem_3 {sc : AuxStruct286} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {s : ℕ → ℝ → ℝ≥0} (hle : ∀ α m μ, a α m μ ≤ s m μ)
    (J : ∀ α, w.AuxNs3805 sc (q' α) (a α)) (J' : ∀ α, w.AuxNs3805 sc (q α) s) (g : Matrix σ σ ℤ)
    (h_step_12339 : ∀ P ∈ sc.ω.S, IsUnit ((g.det : ℤ) : ZMod (P : ℕ))) {X : ∀ α, aux_sym_1797 → ZMod (q α)}
    {X' : ∀ α, aux_sym_1797 → ZMod (q' α)} (hX : AuxNs2909 fun ω α => X α ω) (hX' : AuxNs2909 fun ω α => X' α ω)
    (h_step_26865 : ∀ α, aux_sym_297 (fun ω => aux_sym_1850 (X' α) ω ≠ ∑ β, g α β * aux_sym_1850 (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : aux_sym_1797 → Γ}
    (hV : Loc V) (aux_sym_8532 : H V ≤ sc.T) :
    aux_sym_6129 (w.nnrealFinsetDef J X') (aux_sym_9505 w.A.toAuxStruct53 V) ≤
      aux_sym_6129 (w.nnrealFinsetDef J' X) (aux_sym_9505 w.A.toAuxStruct53 V) + 1000 * sc.e * sc.T * Fintype.card σ := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h1 : w.nnrealFinsetDef J X' = 0 := by
      unfold AuxNs1686.nnrealFinsetDef aux_sym_4518
      simp [Finset.univ_eq_empty]
    have h2 : w.nnrealFinsetDef J' X = 0 := by
      unfold AuxNs1686.nnrealFinsetDef aux_sym_4518
      simp [Finset.univ_eq_empty]
    rw [h1, h2]
    simp
  obtain ⟨α₀⟩ := hσ
  have hs : AuxNs5949 sc.n s := (J' α₀).aux_sym_3831
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have he : 0 < sc.e := sc.aux_sym_1729
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have h_step_3028 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_step_13103 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_step_53037 : 1 ≤ √sc.T := by nlinarith only [h_step_3028, h_step_13103, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_step_53037, h_step_13103, h_step_3028]
  have h_step_39838 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 V) ^ 2 = H V := aux_eq_lem_12804 hV
  have aux_sym_9988 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 V) := aux_sym_6881 _
  have aux_sym_6672 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 V) ≤ √sc.T := by nlinarith only [h_step_39838, aux_sym_8532, h_step_3028, aux_sym_9988, h_step_13103]
  have aux_sym_6804 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨δ, h_step_15496⟩ : ∃ d : ℝ, d = 66 * (Fintype.card σ : ℝ) * sc.e * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 V) :=
    ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [h_step_15496]; positivity
  have hA := aux_sym_10207.AuxNs204.AuxNs4919.zmod_dist_le_of_nnreal_lem_3 w J hX' hN
  have hB := aux_sym_10207.AuxNs204.AuxNs4919.zmod_dist_le_of_nnreal_lem_3 w J' hX hN
  have hP : sc.ω.AuxNs6603 (1 / 4) fun P =>
      ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω α => E α ω) →
        (∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (aux_sym_1850 (X α)) ω) ≤ sc.τ) →
        aux_sym_6129 (w.A.auxDef_6224 P (w.nnrealFinsetDef J X')) (aux_sym_9505 (w.A.res P) V) ≤
          1 * aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n s (E α)) (aux_sym_9505 (w.A.res P) V) + δ := by
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hA hB) (by norm_num) ?_
    rintro P h_step_32314 ⟨h_step_13420, h_step_55255⟩ E h_step_50981 h_step_42209
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P h_step_32314
    obtain ⟨Ê, h_step_49914, h_step_368, h_step_3233⟩ := aux_sym_10207.AuxNs204.AuxNs4919.zmod_le_of_matrix_card_lem g h_step_32314 hX h_step_26865 hq
    obtain ⟨G, hG⟩ : ∃ G : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
        G = fun α ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) α := ⟨_, rfl⟩
    have h_step_38913 : AuxNs2909 fun ω α => G α ω := by
      rw [hG]
      exact zmod_of_matrix_det_lem_3 g (h_step_12339 P h_step_32314) h_step_49914
    have h_step_23409 : ∀ α, aux_sym_297 (fun ω => G α ω ≠ aux_sym_4713 _ (aux_sym_1850 (X' α)) ω) ≤ sc.τ := by
      rw [hG]
      exact h_step_3233
    have h_step_10492 : ∀ α, aux_sym_297 (fun ω => Ê α ω ≠ aux_sym_4713 _ (aux_sym_1850 (X α)) ω) ≤ sc.τ := fun α =>
      (h_step_368 α).trans (by linarith)
    have d1 := h_step_13420 G h_step_38913 h_step_23409
    have d2 := h_step_55255 Ê h_step_49914 h_step_10492
    have d3 := h_step_55255 E h_step_50981 h_step_42209
    have hrf : w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 V) = aux_sym_9505 (w.A.res P) V := aux_eq_lem_6944 P hV
    have h_step_43878 : aux_sym_2804 (aux_sym_9505 (w.A.res P) V) = aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 V) := by
      rw [← hrf, aux_sym_279.aux_eq_lem_7953]
    have h_step_54585 : (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (G α)) =
        (w.core P).aux_decl_62 (aux_decl_413 (w.sys P h7) sc.n a fun ω =>
          g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => Ê β ω) := by
      rw [hG]
      simp only [AuxNs1686.aux_decl_194, dif_pos h7, aux_decl_413, aux_sym_9833.eq_of_finset_lem_235]
    have h_step_13127 : (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n s (Ê α)) =
        (w.core P).aux_decl_62 (aux_decl_413 (w.sys P h7) sc.n (fun _ => s) fun ω β => Ê β ω) := by
      simp only [AuxNs1686.aux_decl_194, dif_pos h7, aux_decl_413, aux_sym_9833.eq_of_finset_lem_235]
    have hmono := zmod_le_of_matrix_det_lem (w.sys P h7) (fun α => (J α).aux_sym_3831) hs hle g (h_step_12339 P h_step_32314) h_step_49914 hV
    have h_step_26193 : aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (G α)) (aux_sym_9505 (w.A.res P) V) ≤
        aux_sym_6129 (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n s (Ê α)) (aux_sym_9505 (w.A.res P) V) := by
      rw [h_step_54585, h_step_13127, ← (w.core P).aux_eq_lem_12468 hV, ((w.core P).aux_eq_lem_14581 _ _).1, ((w.core P).aux_eq_lem_14581 _ _).1]
      exact hmono
    have L : ∀ x y : (w.A.res P).M.F, aux_sym_6129 x (aux_sym_9505 (w.A.res P) V) ≤
        aux_sym_6129 y (aux_sym_9505 (w.A.res P) V) + aux_sym_2804 (aux_sym_9505 (w.A.res P) V) * dist x y := fun x y => by
      have h1 := dist_le_lem_5 (aux_sym_9505 (w.A.res P) V) x y
      rw [aux_sym_10020.aux_sym_876 (aux_sym_9505 (w.A.res P) V), aux_sym_10020.aux_sym_876 (aux_sym_9505 (w.A.res P) V)] at h1
      exact sub_le_iff_le_add'.mp h1
    have l1 := L (w.A.auxDef_6224 P (w.nnrealFinsetDef J X')) (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (G α))
    have aux_sym_1247 := L (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n s (Ê α)) (w.A.auxDef_6224 P (w.nnrealFinsetDef J' X))
    have aux_sym_2187 := L (w.A.auxDef_6224 P (w.nnrealFinsetDef J' X)) (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n s (E α))
    rw [h_step_43878] at l1 aux_sym_1247 aux_sym_2187
    rw [dist_comm] at aux_sym_1247
    have m1 := mul_le_mul_of_nonneg_left d1 aux_sym_9988
    have aux_sym_1112 := mul_le_mul_of_nonneg_left d2 aux_sym_9988
    have aux_sym_9946 := mul_le_mul_of_nonneg_left d3 aux_sym_9988
    rw [h_step_15496]
    nlinarith only [l1, aux_sym_1247, aux_sym_2187, m1, aux_sym_1112, aux_sym_9946, h_step_26193]
  have key := aux_sym_10207.AuxNs204.AuxNs4919.card_le_of_zmod_nnreal_lem_8 w J' hX hq hN hV aux_sym_8532 (w.nnrealFinsetDef J X') zero_le_one hδ hP
  have hb : (Fintype.card σ : ℝ) * sc.e * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 V) ≤ (Fintype.card σ : ℝ) * sc.e * sc.T :=
    mul_le_mul_of_nonneg_left (aux_sym_6672.trans hsq) (by positivity)
  have hp : 0 ≤ sc.e * sc.T * (Fintype.card σ : ℝ) := by positivity
  rw [h_step_15496] at key
  nlinarith only [key, hb, hp]

end Rat

end aux_sym_10207.AuxNs204
