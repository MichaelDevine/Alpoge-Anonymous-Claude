module
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasureZmodPrime101
public import Proofs.Metric.DistNnrealFinsetEq12
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Metric.DistNnrealFinsetEq10
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs857

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r κ : ℕ}


private theorem of_nnreal_lem_191 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (hb : aux_sym_9833.AuxNs5949 n b) :
    aux_sym_9833.AuxNs5949 n (a + b) := by
  obtain ⟨aux_sym_9440, ⟨A, hA⟩, aux_sym_572, aux_sym_3384⟩ := ha
  obtain ⟨aux_sym_9404, ⟨B, hB⟩, aux_sym_3338, aux_sym_10669⟩ := hb
  refine ⟨fun m => (aux_sym_9440 m).add (aux_sym_9404 m), ⟨A + B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact add_le_add (hA m μ) (hB m μ)
  · exact add_le_add (aux_sym_572 m μ) (aux_sym_3338 m μ)
  · rw [Pi.add_apply, aux_sym_3384 m hm, aux_sym_10669 m hm, add_zero]

private theorem aux_lem_26925 (n : ℕ) : aux_sym_9833.AuxNs5949 n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem sum_mem_of_nnreal_finset_lem_8 {n : ℕ} {ι : Type} (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, aux_sym_9833.AuxNs5949 n (a i)) : aux_sym_9833.AuxNs5949 n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_26925 n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact of_nnreal_lem_191 (ha j (Finset.mem_insert_self j s))
      (ih fun i hi => ha i (Finset.mem_insert_of_mem hi))

private theorem nnreal_eq_zero_of_zmod_lem {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (G : aux_sym_1797 → σ → ZMod (p ^ n))
    (hG : AuxNs2909 G) : aux_sym_9833.Cone.aux_decl_413 S n (0 : σ → ℕ → ℝ → ℝ≥0) G = 0 := by
  have h := aux_sym_9833.Cone.eq_of_nnreal_lem_142 S (A := (0 : σ → ℕ → ℝ → ℝ≥0)) (fun _ => aux_lem_26925 n) 0 hG
  rw [zero_smul, aux_sym_10020.zero_smul'] at h
  exact h

private theorem sum_le_of_zmod_nnreal_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {ι : Type} (s : Finset ι)
    {A : ι → σ → ℕ → ℝ → ℝ≥0} (hA : ∀ i ∈ s, ∀ q, aux_sym_9833.AuxNs5949 n (A i q)) {G : aux_sym_1797 → σ → ZMod (p ^ n)}
    (hG : AuxNs2909 G) (x : W.M.F) :
    ∑ i ∈ s, aux_sym_6129 x (aux_sym_9833.Cone.aux_decl_413 S n (A i) G) ≤ aux_sym_6129 x (aux_sym_9833.Cone.aux_decl_413 S n (∑ i ∈ s, A i) G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nnreal_eq_zero_of_zmod_lem S G hG]
  | insert j s hj ih =>
    have hs : ∀ q, aux_sym_9833.AuxNs5949 n ((∑ i ∈ s, A i) q) := fun q => by
      rw [Finset.sum_apply q s A]
      exact sum_mem_of_nnreal_finset_lem_8 s fun i hi => hA i (Finset.mem_insert_of_mem hi) q
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      aux_sym_9833.Cone.aux_eq_lem_7198 S (hA j (Finset.mem_insert_self j s)) hs hG]
    have h1 := aux_sym_10020.aux_lem_27896 x (aux_sym_9833.Cone.aux_decl_413 S n (A j) G) (aux_sym_9833.Cone.aux_decl_413 S n (∑ i ∈ s, A i) G)
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    linarith

open aux_sym_9833.Cone AuxNs355 in
private theorem le_of_zmod_nnreal_lem_8 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ q, aux_sym_9833.AuxNs5949 n (A q)) (hB : ∀ q, aux_sym_9833.AuxNs5949 n (B q))
    (hAB : ∀ q m, ∀ μ ∈ aux_decl_165 p, A q m μ ≤ B q m μ) {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) {Γ : Type}
    {V : aux_sym_1797 → Γ} (hV : Loc V) {Y : W.M.F} (hY : aux_sym_34 V Y) :
    aux_sym_6129 (aux_decl_413 S n A E) Y ≤ aux_sym_6129 (aux_decl_413 S n B E) Y := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ q, ∀ μ ∈ aux_decl_165 p, B q 0 μ ≤ ρ := by
    choose c hc using fun q => (hB q).2.1
    exact ⟨∑ q, c q, fun q μ _ => (hc q 0 μ).trans
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ q))⟩
  have hu := aux_lem_11819 S hA
  have hy := aux_lem_11819 S hB
  have hle : Le (aux_decl_413 S n A) (aux_decl_413 S n B) := aux_lem_3503 S hA hB hAB
  have aux_sym_8175 : Le (aux_decl_413 S n B) fun F => ρ • aux_sym_9505 W F := of_nnreal_lem_357 S hB hρ
  have h_step_17688 : Le (aux_decl_413 S n B) (aux_decl_413 S n B) := aux_lem_3503 S hB hB fun _ _ _ _ => le_rfl
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have h_step_41553 : DependsOn (aux_sym_352 E V) ((I₁ ∪ I₂ : Finset aux_sym_247) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_1273 hI₁ hI₂
  obtain ⟨C, J, h_step_11957, hC, h_step_23322⟩ := aux_lem_31689 (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have h_step_47312 : DependsOn C (J : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 h_step_23322
  have h_step_28219 : Indep C (aux_sym_352 E V) := of_finset_lem_76 h_step_47312 h_step_41553 h_step_11957.symm
  have hCE : Indep C E :=
    h_step_28219.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_10186 E V)
  have h_step_35719 : Indep C V :=
    h_step_28219.mono (aux_sym_1069.aux_lem_22342 C) (aux_sym_1069.aux_sym_2975 E V)
  have h_step_18098 : AuxNs2909 (aux_sym_352 C E) := aux_sym_3104.2 ⟨hC, hE, hCE⟩
  obtain ⟨A', h_step_53407⟩ : ∃ A' : aux_sym_1797 → σ → ZMod (p ^ n), A' = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : AuxNs2909 (aux_sym_352 A' C) := by
    have h := AuxNs2909.aux_lem_5600 h_step_18098.swap (fun c => -c)
    rw [h_step_53407]
    simpa only [sub_eq_add_neg] using h
  have hA' : AuxNs2909 A' := hAC.aux_decl_90
  have h_step_3160 : Indep A' C := hAC.aux_lem_150
  have h_step_26488 : Indep E C := hCE.symm
  have h_step_55581 : (fun ω => C ω + A' ω) = E := by
    funext ω
    rw [h_step_53407]
    exact add_sub_cancel (C ω) (E ω)
  have h_step_21388 : (fun ω => A' ω + id (C ω)) = E := by
    funext ω
    rw [h_step_53407]
    exact sub_add_cancel (E ω) (C ω)
  have h_step_33243 : AuxNs3846 (aux_decl_413 S n B A') := hy.aux_sym_3123 A' hA'
  have h_step_3727 : aux_sym_34 A' (aux_decl_413 S n B A') := hy.eqv.aux_sym_35 hA'
  have h_step_120 : AuxNs3846 (aux_decl_413 S n B E) := hy.aux_sym_3123 E hE
  have h_step_45468 : aux_sym_34 E (aux_decl_413 S n B E) := hy.eqv.aux_sym_35 hE
  have h_step_23429 : AuxNs3846 (aux_decl_413 S n A C) := hu.aux_sym_3123 C hC
  have hfC : aux_sym_34 C (aux_decl_413 S n A C) := hu.eqv.aux_sym_35 hC
  have h_step_45528 : aux_sym_34 C (ρ • aux_sym_9505 W C) := AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 hC.1) ρ
  have h1 : aux_sym_6129 (aux_decl_413 S n A E) Y ≤ aux_sym_6129 (aux_decl_413 S n A E ⊞₂ aux_decl_413 S n B A') Y := by
    have hb := aux_sym_10020.aux_lem_27896 Y (aux_decl_413 S n A E) (aux_decl_413 S n B A')
    have hp := aux_le_lem_4315 hy h_step_17688 hA' (hY.aux_lem_32935 ⟨I₂, hI₂⟩)
    rw [aux_sym_10020.aux_sym_876 Y (aux_decl_413 S n A E), aux_sym_10020.aux_sym_876 Y (aux_decl_413 S n B A'), aux_sym_10020.aux_sym_876 Y] at hb
    linarith
  have h2 : aux_decl_413 S n A E ⊞₂ aux_decl_413 S n B A' = aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B A' := by
    have h := hle C A' hAC.swap
    rw [h_step_55581] at h
    exact h
  have h0 : aux_sym_6129 (ρ • aux_sym_9505 W C) Y = 0 :=
    aux_eq_zero_lem_338 h_step_35719 (AuxNs3846.smul (aux_lem_13361 hC.1) ρ) h_step_45528 hY
  have h3 : aux_sym_6129 (aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B A') Y ≤
      aux_sym_6129 ((aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B A') ⊞₂ ρ • aux_sym_9505 W C) Y := by
    have hb := aux_sym_10020.aux_lem_27896 Y (aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B A') (ρ • aux_sym_9505 W C)
    rw [aux_sym_10020.aux_sym_876 Y (aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B A'), aux_sym_10020.aux_sym_876 Y (ρ • aux_sym_9505 W C),
      aux_sym_10020.aux_sym_876 Y] at hb
    linarith
  have e1 : (aux_decl_413 S n A C ⊞₂ aux_decl_413 S n B A') ⊞₂ ρ • aux_sym_9505 W C =
      aux_decl_413 S n A C ⊞₂ (aux_decl_413 S n B A' ⊞₂ ρ • aux_sym_9505 W C) := by
    rw [aux_sym_10020.aux_sym_7494 (aux_decl_413 S n A C) (aux_decl_413 S n B A'), ← (dist_eq_lem_62 h_step_3160 h_step_33243 h_step_3727 hfC h_step_45528).2]
    exact AuxNs1721.aux_eq_lem_14527 h_step_3160 h_step_33243 h_step_3727 hfC h_step_45528
  have e2 : aux_decl_413 S n B A' ⊞₂ ρ • aux_sym_9505 W C = aux_decl_413 S n B E ⊞₂ ρ • aux_sym_9505 W C := by
    have h := eq_of_nnreal_lem_301 hy.eqv aux_sym_8175 hA' h_step_3160 id
    rw [h_step_21388] at h
    exact h.symm
  have aux_sym_7858 : aux_decl_413 S n A C ⊞₂ (aux_decl_413 S n B E ⊞₂ ρ • aux_sym_9505 W C) =
      aux_decl_413 S n B E ⊞₂ (aux_decl_413 S n A C ⊞₂ ρ • aux_sym_9505 W C) :=
    (AuxNs1721.aux_eq_lem_14527 h_step_26488 h_step_120 h_step_45468 hfC h_step_45528).symm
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
  have h5 : aux_sym_6129 (aux_decl_413 S n B E ⊞₂ (aux_decl_413 S n A C ⊞₂ ρ • aux_sym_9505 W C)) Y = aux_sym_6129 (aux_decl_413 S n B E) Y := by
    rw [aux_sym_10020.aux_sym_7494]
    exact AuxNs2796.aux_eq_lem_7479 h_step_28219 hX h_step_40098 (h_step_45468.mono (aux_sym_1069.aux_sym_10186 E V))
      (hY.mono (aux_sym_1069.aux_sym_2975 E V))
  rw [h2] at h1
  rw [e1, e2, aux_sym_7858, h5] at h3
  linarith

def zmodFinsetDef_9 (n : ℕ) (t : aux_decl_584 r) (Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)) (u : AuxNs269) : W.M.F :=
  aux_sym_4518 Finset.univ fun k : Fin κ => zmodDef_159 S n t (fun ω => Z ω k) u

def auxDef_13024 (r : ℕ) (U : Set ℝ) : aux_decl_584 r := fun i => aux_sym_9833.aux_sym_55 (r - (i : ℕ)) U

def auxDef_8358 (r : ℕ) (U : Set ℝ) : aux_decl_584 r := fun _ => aux_sym_9833.aux_sym_55 r U


private def auxDef_4185 (u : AuxNs269) (t : aux_decl_584 r) : Fin κ × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  match u with
  | none => fun q => t (Fin.rev q.2)
  | some _ => fun q => t q.2

private def zmodDef_285 {n : ℕ} (u : AuxNs269) (Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)) :
    aux_sym_1797 → Fin κ × Fin (r + 1) → ZMod (p ^ n) :=
  match u with
  | none => fun ω q => Z ω q.1 q.2
  | some v => fun ω q => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω q.1) q.2

private def auxDef_12074 {R : Type} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun := aux_sym_8814 s
  invFun := aux_sym_8814 (-s)
  left_inv z := by
    simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, neg_add_cancel, aux_eq_lem_9915, Matrix.one_mulVec]
  right_inv z := by
    simp only [aux_sym_8814, Matrix.mulVec_mulVec, aux_eq_lem_11843, add_neg_cancel, aux_eq_lem_9915, Matrix.one_mulVec]

private theorem of_zmod_lem_244 {n : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (u : AuxNs269) :
    AuxNs2909 (zmodDef_285 u Z) := by
  cases u with
  | none =>
    exact aux_sym_1069.aux_lem_17925 aux_sym_5944 (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  | some v =>
    have h := aux_sym_1069.aux_lem_17925 aux_sym_5944 (Equiv.piCongrRight fun _ : Fin κ => auxDef_12074 r (v : ZMod (p ^ n)))
    exact aux_sym_1069.aux_lem_17925 h (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm

private theorem aux_lem_30005 {n : ℕ} {t : aux_decl_584 r} (ht : auxDef_3059 n t) (u : AuxNs269) (q : Fin κ × Fin (r + 1)) :
    aux_sym_9833.AuxNs5949 n (auxDef_4185 u t q) := by
  cases u <;> exact ht _

private theorem eq_of_zmod_lem_96 {n : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {t : aux_decl_584 r}
    (ht : auxDef_3059 n t) (u : AuxNs269) :
    zmodFinsetDef_9 S n t Z u = aux_sym_9833.Cone.aux_decl_413 S n (auxDef_4185 u t) (zmodDef_285 u Z) := by
  classical
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun q ω => zmodDef_285 u Z ω q) (of_zmod_lem_244 aux_sym_5944 u)
  unfold aux_sym_9833.Cone.aux_decl_413
  rw [AuxNs938.finset_eq_lem_2 h_step_50765 fun q => hmem q _ (aux_sym_9833.Cone.aux_sym_6999 S (aux_lem_30005 ht u q))]
  cases u <;> rfl

theorem aux_lem_710 {m n : ℕ} (hmn : m ≤ n) {U : Set ℝ} (hU : MeasurableSet U) :
    aux_sym_9833.AuxNs5949 n (aux_sym_9833.aux_sym_55 m U) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_9833.aux_sym_55
    split_ifs
    · exact measurable_one.indicator hU
    · exact measurable_const
  · unfold aux_sym_9833.aux_sym_55
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    · exact zero_le_one
  · unfold aux_sym_9833.aux_sym_55
    by_cases h : j + 1 < m
    · simp [h, show j < m by omega]
    · simp only [h, ↓reduceIte]
      positivity
  · unfold aux_sym_9833.aux_sym_55
    simp [show ¬ j < m by omega]

theorem aux_le_lem_7582 (m : ℕ) (U : Set ℝ) (j : ℕ) (μ : ℝ) : aux_sym_9833.aux_sym_55 m U j μ ≤ 1 := by
  unfold aux_sym_9833.aux_sym_55
  split_ifs
  · by_cases hμ : μ ∈ U
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  · exact zero_le_one

theorem sum_mem_of_finset_lem_50 {n : ℕ} {ι : Type} (s : Finset ι) {t : ι → aux_decl_584 r} (ht : ∀ i ∈ s, auxDef_3059 n (t i)) :
    auxDef_3059 n (∑ i ∈ s, t i) := by
  intro i
  have h : (∑ j ∈ s, t j) i = ∑ j ∈ s, t j i := Finset.sum_apply i s t
  rw [h]
  exact sum_mem_of_nnreal_finset_lem_8 s fun j hj => ht j hj i

theorem sum_le_of_zmod_finset_lem_14 {n : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {ι : Type}
    (s : Finset ι) {t : ι → aux_decl_584 r} (ht : ∀ i ∈ s, auxDef_3059 n (t i)) (u : AuxNs269) (x : W.M.F) :
    ∑ i ∈ s, aux_sym_6129 x (zmodFinsetDef_9 S n (t i) Z u) ≤ aux_sym_6129 x (zmodFinsetDef_9 S n (∑ i ∈ s, t i) Z u) := by
  have hrows : auxDef_4185 u (∑ i ∈ s, t i) = ∑ i ∈ s, auxDef_4185 (κ := κ) u (t i) := by
    funext q
    cases u <;> simp [auxDef_4185, Finset.sum_apply]
  calc ∑ i ∈ s, aux_sym_6129 x (zmodFinsetDef_9 S n (t i) Z u)
      = ∑ i ∈ s, aux_sym_6129 x (aux_sym_9833.Cone.aux_decl_413 S n (auxDef_4185 u (t i)) (zmodDef_285 u Z)) :=
        Finset.sum_congr rfl fun i hi => by rw [eq_of_zmod_lem_96 S aux_sym_5944 (ht i hi) u]
    _ ≤ aux_sym_6129 x (aux_sym_9833.Cone.aux_decl_413 S n (∑ i ∈ s, auxDef_4185 u (t i)) (zmodDef_285 u Z)) :=
        sum_le_of_zmod_nnreal_lem_2 S s (fun i hi q => aux_lem_30005 (ht i hi) u q) (of_zmod_lem_244 aux_sym_5944 u) x
    _ = aux_sym_6129 x (zmodFinsetDef_9 S n (∑ i ∈ s, t i) Z u) := by
        rw [eq_of_zmod_lem_96 S aux_sym_5944 (sum_mem_of_finset_lem_50 s ht) u, hrows]

theorem le_of_zmod_lem_25 {n : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {a b : aux_decl_584 r}
    (ha : auxDef_3059 n a) (hb : auxDef_3059 n b) (hab : ∀ i j, ∀ μ ∈ aux_decl_165 p, a i j μ ≤ b i j μ) {Γ : Type} {V : aux_sym_1797 → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : aux_sym_34 V Y) :
    aux_sym_6129 Y (zmodFinsetDef_9 S n a Z (some 0)) ≤ aux_sym_6129 Y (zmodFinsetDef_9 S n b Z (some 0)) := by
  rw [eq_of_zmod_lem_96 S aux_sym_5944 ha, eq_of_zmod_lem_96 S aux_sym_5944 hb, aux_sym_876 Y, aux_sym_876 Y]
  exact le_of_zmod_nnreal_lem_8 S (aux_lem_30005 ha (some 0)) (aux_lem_30005 hb (some 0)) (fun q m μ hμ => hab q.2 m μ hμ)
    (of_zmod_lem_244 aux_sym_5944 _) hV hY

theorem le_of_zmod_nnreal_lem_3 {n : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {t : aux_decl_584 r}
    (ht : auxDef_3059 n t) {η : ℕ → ℝ → ℝ≥0} (hη : aux_sym_9833.AuxNs5949 n η) (hle : ∀ i j μ, t i j μ ≤ η j μ) (u : AuxNs269)
    {Γ : Type} {V : aux_sym_1797 → Γ} (hV : Loc V) {Y : W.M.F} (hY : aux_sym_34 V Y) :
    aux_sym_6129 Y (zmodFinsetDef_9 S n t Z u) ≤ aux_sym_6129 Y (zmodFinsetDef_9 S n (fun _ => η) Z (some 0)) := by
  have hc : auxDef_3059 n (fun _ : Fin (r + 1) => η) := fun _ => hη
  have h_step_45489 : ∀ k, AuxNs2909 fun ω => Z ω k := fun k =>
    aux_sym_5944.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have aux_sym_10268 : zmodFinsetDef_9 S n (fun _ => η) Z u = zmodFinsetDef_9 S n (fun _ => η) Z (some 0) := by
    unfold zmodFinsetDef_9
    congr 1
    funext k
    rw [aux_eq_lem_16253 S hc (fun _ => rfl) (h_step_45489 k) u, aux_eq_lem_16253 S hc (fun _ => rfl) (h_step_45489 k) (some 0)]
  rw [← aux_sym_10268, eq_of_zmod_lem_96 S aux_sym_5944 ht, eq_of_zmod_lem_96 S aux_sym_5944 hc, aux_sym_876 Y, aux_sym_876 Y]
  refine le_of_zmod_nnreal_lem_8 S (aux_lem_30005 ht _) (aux_lem_30005 hc _) (fun q m μ _ => ?_) (of_zmod_lem_244 aux_sym_5944 _) hV hY
  cases u <;> exact hle _ _ _

end aux_sym_10207.Filter.AuxNs857
