module
public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasureDistLog5
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureFilterDistLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem of_nnreal_lem_310 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (hb : aux_sym_9833.AuxNs5949 n b) :
    aux_sym_9833.AuxNs5949 n (a + b) := by
  obtain ⟨aux_sym_10627, ⟨A, hA⟩, h_step_40918, hza⟩ := ha
  obtain ⟨hmb, ⟨B, hB⟩, h_step_6796, hzb⟩ := hb
  refine ⟨fun j => (aux_sym_10627 j).add (hmb j), ⟨A + B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hA j μ) (hB j μ)
  · simp only [Pi.add_apply]; exact add_le_add (h_step_40918 j μ) (h_step_6796 j μ)
  · funext μ; simp [hza j hj, hzb j hj]

private theorem of_nnreal_lem_206 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem of_nnreal_lem_287 {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_8744.AuxNs4445 a) (hb : aux_sym_8744.AuxNs4445 b) :
    aux_sym_8744.AuxNs4445 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

private theorem of_nnreal_lem_156 {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_8744.AuxNs4445 a) (t : ℝ≥0) :
    aux_sym_8744.AuxNs4445 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

private theorem nnreal_le_lem_53 {x y t : ℝ≥0} (hx : x ≤ t) (hy : y ≤ t) : (1 / 2 : ℝ≥0) * (x + y) ≤ t := by
  rw [← NNReal.coe_le_coe]
  have hx' : (x : ℝ) ≤ t := NNReal.coe_le_coe.2 hx
  have hy' : (y : ℝ) ≤ t := NNReal.coe_le_coe.2 hy
  push_cast
  linarith

private theorem log_le_lem_84 {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T)
    (hq : Real.log q ≤ T ^ (1 / 2000 : ℝ))
    (aux_sym_7415 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  set s := T ^ (1 / 2000 : ℝ) with hs
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_18917 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have h_step_10141 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set M := max ((q : ℝ) * T ^ 10) (Real.exp s) with hM
  have hM1 : 1 ≤ M := le_trans (by nlinarith) (le_max_left _ _)
  have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  refine ⟨⌈M⌉₊, ?_, le_trans (le_max_left _ _) hceil, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌈M⌉₊ by linarith)
  · have h1 : Real.exp s ≤ (⌈M⌉₊ : ℝ) := le_trans (le_max_right _ _) hceil
    have h2 := Real.log_le_log (Real.exp_pos s) h1
    rwa [Real.log_exp] at h2
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ M)
      linarith
    have hcpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
    have h_step_14570 : Real.log M ≤ s + 10 * Real.log T := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp s) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]
        linarith
      · rw [hM, max_eq_left h, Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by positivity), Real.log_pow]
        push_cast
        linarith
    have h2 : Real.log 2 ≤ 11 * Real.log T := by
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ T ^ (1 / 1000 : ℝ) := by linarith

private theorem finset_eq_lem_168 (u : w.A.M.F) : aux_sym_4518 Finset.univ (fun _ : Unit => u) = u := by
  unfold aux_sym_4518
  simp [aux_sym_4274]

private theorem eq_of_zmod_lem_385 {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (hX' : AuxNs2909 X') (hI : Indep X' Z)
    {b c a d : w.A.M.F} (hb : b ∈ auxDef_11741 w.A X') (hc : c ∈ auxDef_11741 w.A X') (ha : aux_sym_34 Z a)
    (hd : aux_sym_34 Z d) : aux_sym_6129 (b ⊞₂ a) (c ⊞₂ d) = aux_sym_6129 b c + aux_sym_6129 a d := by
  have hF : AuxNs2970 (fun _ : Unit => X') := ⟨fun _ => hX'.1, fun c => by
    simp only [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun h => h (), fun h α => by cases α; exact h⟩⟩
  have hI' : Indep (fun ω (_ : Unit) => X' ω) Z :=
    Indep.mono hI (fun ω ω' h => by funext _; exact h) (fun _ _ h => h)
  obtain ⟨-, -, h, -⟩ := dist_finset_eq_lem_9 (W := w.A.toAuxStruct53) (Z := fun _ : Unit => X') (Z' := Z) hF hI'
    (fun _ => aux_lem_16178 w.A X') (fun _ y hy => ⟨aux_lem_17726 hy.2, hy.1⟩)
    (x := fun _ => b) (x' := fun _ => c) (fun _ => hb) (fun _ => hc) ha hd
  simpa [finset_eq_lem_168] using h


private theorem eq_of_zmod_lem_150 {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (hX' : AuxNs2909 X') (hI : Indep X' Z)
    {A B C D : w.A.M.F} (aux_sym_519 : B ∈ auxDef_11741 w.A X') (aux_sym_6769 : C ∈ auxDef_11741 w.A X') (aux_sym_5055 : aux_sym_34 Z A)
    (aux_sym_9992 : aux_sym_34 Z D) : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := by
  have cN : B ⊞₂ C ∈ auxDef_11741 w.A X' := (aux_lem_16178 w.A X').box _ aux_sym_519 _ aux_sym_6769
  have aux_sym_5059 : aux_sym_34 Z (A ⊞₂ D) := AuxNs5947.aux_sym_459 aux_sym_5055 aux_sym_9992
  rw [aux_sym_7494 A B]
  have h_step_28535 : aux_sym_6129 (B ⊞₂ A) (C ⊞₂ D) = aux_sym_6129 B C + aux_sym_6129 A D := eq_of_zmod_lem_385 hX' hI aux_sym_519 aux_sym_6769 aux_sym_5055 aux_sym_9992
  have h_step_22510 : aux_sym_6129 (B ⊞₂ A) (B ⊞₂ A) = aux_sym_6129 B B + aux_sym_6129 A A := eq_of_zmod_lem_385 hX' hI aux_sym_519 aux_sym_519 aux_sym_5055 aux_sym_5055
  have h_step_31200 : aux_sym_6129 (C ⊞₂ D) (C ⊞₂ D) = aux_sym_6129 C C + aux_sym_6129 D D := eq_of_zmod_lem_385 hX' hI aux_sym_6769 aux_sym_6769 aux_sym_9992 aux_sym_9992
  have h_step_11591 : aux_sym_6129 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) =
      aux_sym_6129 (B ⊞₂ C) (B ⊞₂ C) + aux_sym_6129 (A ⊞₂ D) (A ⊞₂ D) := eq_of_zmod_lem_385 hX' hI cN cN aux_sym_5059 aux_sym_5059
  have h_step_10375 : aux_sym_6129 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) = aux_sym_6129 (B ⊞₂ C) B + aux_sym_6129 (A ⊞₂ D) A :=
    eq_of_zmod_lem_385 hX' hI cN aux_sym_519 aux_sym_5059 aux_sym_5055
  have h_step_31536 : aux_sym_6129 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (C ⊞₂ D) = aux_sym_6129 (B ⊞₂ C) C + aux_sym_6129 (A ⊞₂ D) D :=
    eq_of_zmod_lem_385 hX' hI cN aux_sym_6769 aux_sym_5059 aux_sym_9992
  have hRT := aux_sym_10020.aux_lem_27896 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) (C ⊞₂ D)
  have nN := aux_sym_10020.aux_eq_lem_15214 B C
  have aux_sym_3125 := aux_sym_10020.aux_eq_lem_15214 A D
  have aux_sym_10039 := aux_sym_10020.aux_eq_lem_15214 (B ⊞₂ A) (C ⊞₂ D)
  have aux_sym_7635 := aux_sym_10020.aux_lem_27896 B B C
  have aux_sym_4725 := aux_sym_10020.aux_lem_27896 C B C
  have aux_sym_5959 := aux_sym_10020.aux_lem_27896 A A D
  have aux_sym_6145 := aux_sym_10020.aux_lem_27896 D A D
  have aux_sym_5336 := aux_sym_10020.aux_sym_876 (B ⊞₂ C) B
  have aux_sym_5555 := aux_sym_10020.aux_sym_876 (B ⊞₂ C) C
  have aux_sym_3657 := aux_sym_10020.aux_sym_876 (A ⊞₂ D) A
  have aux_sym_9236 := aux_sym_10020.aux_sym_876 (A ⊞₂ D) D
  have aux_sym_4183 := aux_sym_10020.aux_sym_876 C B
  have aux_sym_7150 := aux_sym_10020.aux_sym_876 D A
  have aux_sym_9378 := aux_sym_10020.aux_sym_876 ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have s1 := aux_sym_10020.aux_sym_2604 (B ⊞₂ A)
  have s2 := aux_sym_10020.aux_sym_2604 (C ⊞₂ D)
  have aux_sym_7098 := aux_sym_10020.aux_sym_2604 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have aux_sym_9858 := aux_sym_10020.aux_sym_2604 (B ⊞₂ C)
  have aux_sym_4813 := aux_sym_10020.aux_sym_2604 (A ⊞₂ D)
  have aux_sym_2697 := aux_sym_10020.aux_sym_2604 A
  have aux_sym_6329 := aux_sym_10020.aux_sym_2604 B
  have h_step_12797 := aux_sym_10020.aux_sym_2604 C
  have h_step_5113 := aux_sym_10020.aux_sym_2604 D
  have hsq : dist ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ^ 2 ≤ 0 := by
    rw [aux_sym_10020.dist_lem]
    linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := (B ⊞₂ A) ⊞₂ (C ⊞₂ D)) (y := (B ⊞₂ C) ⊞₂ (A ⊞₂ D))])


private theorem dist_le_of_zmod_lem_8 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {h_step_50171 : ZmodDistLogStruct2 w sc q p} {h_step_41490 : ZmodDistLogStruct2 w sc q ((1 - lam) • g)} {ζ : ZmodDistLogStruct2 w sc q (p + (1 - lam) • g)}
    (h_step_35904 : aux_sym_7357.ZmodNnrealStruct h_step_50171) (h_step_1747 : aux_sym_7357.ZmodNnrealStruct h_step_41490) (hζ : aux_sym_7357.ZmodNnrealStruct ζ) {Z : aux_sym_1797 → ZMod q} (aux_sym_5944 : AuxNs2909 Z) :
    dist (h_step_50171.Y Z ⊞₂ h_step_41490.Y Z) (ζ.Y Z) ≤ aux_sym_7357.aux_decl_302 sc 2 := by
  obtain ⟨sp, sg, -, -⟩ := H.aux_sym_3831
  obtain ⟨aux_sym_5862, tg, -, -⟩ := H.tiles
  have key : ∀ j μ, p j μ + (1 - lam) * g j μ ≤ top j μ := fun j μ =>
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.aux_sym_1786 j μ) (zero_le : (0 : ℝ≥0) ≤ 1 - lam))) (H.le_top j μ)
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (key j μ)
  have hcg : ∀ j μ, (1 - lam) * g j μ ≤ top j μ := fun j μ => le_trans le_add_self (key j μ)
  have aux_sym_1584 := of_nnreal_lem_206 sg (1 - lam)
  have h_step_40452 := of_nnreal_lem_156 tg (1 - lam)
  have aux_sym_10983 := of_nnreal_lem_310 sp aux_sym_1584
  have tsum := of_nnreal_lem_287 aux_sym_5862 h_step_40452
  have S0 := H.aux_sym_8401 p sp aux_sym_5862 hp
  have S1 := H.aux_sym_8401 ((1 - lam) • g) aux_sym_1584 h_step_40452 (fun j μ => by simpa using hcg j μ)
  have aux_sym_7370 := H.aux_sym_8401 (p + (1 - lam) • g) aux_sym_10983 tsum (fun j μ => by simpa using key j μ)
  have aux_sym_9301 := H.aux_sym_8401 ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) (of_nnreal_lem_206 aux_sym_10983 _)
    (of_nnreal_lem_156 tsum _) (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact nnreal_le_lem_53 (hp j μ) (hcg j μ))
  have aux_sym_448 := H.aux_sym_8401 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + p))
    (of_nnreal_lem_206 (of_nnreal_lem_310 aux_sym_10983 sp) _) (of_nnreal_lem_156 (of_nnreal_lem_287 tsum aux_sym_5862) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact nnreal_le_lem_53 (key j μ) (hp j μ))
  have aux_sym_7618 := H.aux_sym_8401 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + (1 - lam) • g))
    (of_nnreal_lem_206 (of_nnreal_lem_310 aux_sym_10983 aux_sym_1584) _) (of_nnreal_lem_156 (of_nnreal_lem_287 tsum h_step_40452) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact nnreal_le_lem_53 (key j μ) (hcg j μ))
  have h_step_42554 : (2 : ℝ) ≤ 10 ^ 5000 := le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := le_trans h_step_42554 H.aux_sym_4140.1
  obtain ⟨Q, h_step_17208, hQq, h_step_18382, h_step_6071⟩ := log_le_lem_84 (q := q) aux_sym_10464 H.aux_sym_1981 H.aux_sym_7415
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  obtain ⟨h_step_27970, h_step_38144⟩ := aux_sym_9301.2.1
  obtain ⟨h_step_41135, h_step_5834⟩ := aux_sym_448.2.1
  obtain ⟨h_step_13993, h_step_757⟩ := aux_sym_7618.2.1
  have h_step_42453 := aux_sym_10207.aux_sym_7357.of_log_nnreal_lem_19 hQq h_step_6071 H.aux_sym_4140 (S0.1 Q h_step_18382 h_step_6071).some (S1.1 Q h_step_18382 h_step_6071).some
    (aux_sym_7370.1 Q h_step_18382 h_step_6071).some (aux_sym_9301.1 Q h_step_18382 h_step_6071).some h_step_38144 (aux_sym_448.1 Q h_step_18382 h_step_6071).some h_step_5834
    (aux_sym_7618.1 Q h_step_18382 h_step_6071).some h_step_757 h_step_35904 h_step_1747 hζ
  exact h_step_42453 Z aux_sym_5944

theorem eq_zero_of_zmod_lem_42 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {h_step_50171 : ZmodDistLogStruct2 w sc q p} {h_step_47783 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g')} {h_step_41490 : ZmodDistLogStruct2 w sc q ((1 - lam) • g)}
    {ζ : ZmodDistLogStruct2 w sc q (p + (1 - lam) • g)}
    (h_step_35904 : aux_sym_7357.ZmodNnrealStruct h_step_50171) (h_step_8702 : aux_sym_7357.ZmodNnrealStruct h_step_47783) (h_step_1747 : aux_sym_7357.ZmodNnrealStruct h_step_41490) (hζ : aux_sym_7357.ZmodNnrealStruct ζ)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    ∀ v : w.A.M.F, aux_sym_34 Z v → v.aux_sym_181 = 0 →
      aux_sym_6129 (h_step_50171.Y Z ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂ (h_step_47783.Y X' ⊞₂ h_step_41490.Y Z)) v ≤ aux_sym_6129 (ζ.Y Z) v + aux_sym_7357.aux_decl_302 sc 2 * aux_sym_2804 v := by
  classical
  intro v aux_sym_6589 h_step_25050
  have aux_sym_5944 : AuxNs2909 Z := aux_sym_1069.aux_sym_9113 h_step_24688
  have hX' : AuxNs2909 X' := aux_sym_1069.aux_sym_10511 h_step_24688
  have hI : Indep X' Z := (((aux_sym_3104).1 h_step_24688).2.2).symm
  set A := h_step_50171.Y Z with h_step_53407
  set B := lam • aux_sym_9505 w.A.toAuxStruct53 X' with h_step_18648
  set C := h_step_47783.Y X' with h_step_29206
  set D := h_step_41490.Y Z with h_step_7547
  have K := aux_lem_16178 w.A X'
  have aux_sym_519 : B ∈ auxDef_11741 w.A X' := ⟨AuxNs5947.of_nnreal_lem_478 (aux_sym_9660 hX'.1) lam, aux_sym_10207.AuxStruct302.eq_zero_of_nnreal_lem_8 lam X' hX'⟩
  have aux_sym_6769 : C ∈ auxDef_11741 w.A X' := ⟨h_step_47783.fix X' hX', h_step_47783.mean X' hX'⟩
  have cN : B ⊞₂ C ∈ auxDef_11741 w.A X' := K.box _ aux_sym_519 _ aux_sym_6769
  have aux_sym_5055 : aux_sym_34 Z A := h_step_50171.fix Z aux_sym_5944
  have aux_sym_9992 : aux_sym_34 Z D := h_step_41490.fix Z aux_sym_5944
  have aux_sym_5059 : aux_sym_34 Z (A ⊞₂ D) := AuxNs5947.aux_sym_459 aux_sym_5055 aux_sym_9992
  have hT : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := eq_of_zmod_lem_150 hX' hI aux_sym_519 aux_sym_6769 aux_sym_5055 aux_sym_9992
  have aux_sym_8200 : aux_sym_6129 (A ⊞₂ B ⊞₂ (C ⊞₂ D)) v = aux_sym_6129 (A ⊞₂ D) v := by
    rw [hT]
    have h := eq_of_zmod_lem_385 hX' hI cN K.zero aux_sym_5059 aux_sym_6589
    have h0 : aux_sym_6129 (B ⊞₂ C) (0 : w.A.M.F) = 0 := by simp [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_2804]
    rw [aux_sym_7494 (0 : w.A.M.F) v, aux_sym_4274, h0, zero_add] at h
    exact h
  have hd : dist (A ⊞₂ D) (ζ.Y Z) ≤ aux_sym_7357.aux_decl_302 sc 2 := dist_le_of_zmod_lem_8 H h_step_35904 h_step_1747 hζ aux_sym_5944
  have hlip := aux_sym_10020.dist_le_lem_5 v (A ⊞₂ D) (ζ.Y Z)
  have hn := aux_sym_10020.aux_sym_6881 v
  have hm := mul_le_mul_of_nonneg_left hd hn
  rw [aux_sym_8200, aux_sym_10020.aux_sym_876 (A ⊞₂ D) v, aux_sym_10020.aux_sym_876 (ζ.Y Z) v]
  linarith [mul_comm (aux_sym_2804 v) (aux_sym_7357.aux_decl_302 sc 2)]

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
