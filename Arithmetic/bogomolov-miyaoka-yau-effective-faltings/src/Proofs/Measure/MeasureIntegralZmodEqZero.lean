module

public import Proofs.Measure.MeasureIntegralMatrix6
public import Proofs.ZMod.ZmodPrimeNnrealLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {η l : ℝ}

theorem aux_sym_10579 (η l μ : ℝ) : aux_sym_6937 η l μ = 0 ∨ aux_sym_6937 η l μ = 1 := by
  by_cases h : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, h]
theorem aux_lem_32508 (η l : ℝ) : aux_sym_5666 p (1 - aux_sym_6937 η l) := (aux_sym_5666.const 1).aux_sym_60 (aux_sym_9561 (p := p) η l).1
omit [Fact p.Prime] in
theorem aux_sym_5666.aux_lem_591 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : aux_sym_5666 p γ) (c : Prop) [Decidable c] :
    aux_sym_5666 p (if c then γ else 0) := by
  split_ifs
  exacts [h, aux_sym_5666.const 0]
private def nnrealDef_20 (η l : ℝ) (j i : ℕ) : ℝ → ℝ≥0 := if i < j then aux_sym_6937 η l else 0
private def nnrealDef_211 (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ * (1 - aux_sym_6937 η l) else 0) + fun i => if i = j then γ * aux_sym_6937 η l else 0
private theorem aux_lem_30232 (j i : ℕ) : aux_sym_5666 p (nnrealDef_20 η l j i) := (aux_sym_9561 η l).aux_lem_591 _
private theorem aux_lem_3659 {γ} (hγ : aux_sym_5666 p γ) (j i : ℕ) : aux_sym_5666 p (nnrealDef_211 η l j γ i) :=
  ((hγ.mul (aux_lem_32508 η l)).aux_lem_591 _).add ((hγ.mul (aux_sym_9561 η l)).aux_lem_591 _)
private theorem eq_of_nnreal_lem_389 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) :
    aux_sym_7499 η l j ϱ γ = nnrealDef_211 η l j γ + ϱ • nnrealDef_20 η l j := by
  funext i
  simp only [aux_sym_7499, nnrealDef_211, nnrealDef_20, Pi.add_apply, Pi.smul_apply, smul_ite, _root_.smul_zero]
  abel
private theorem eq_of_nnreal_lem_131 (j : ℕ) (ϱ : ℝ≥0) : aux_sym_7499 η l j ϱ 0 = ϱ • nnrealDef_20 η l j := by
  funext i
  simp [eq_of_nnreal_lem_389, nnrealDef_211]
private theorem eq_zero_of_nnreal_lem_35 (j : ℕ) (γ : ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) : nnrealDef_20 η l j i μ * nnrealDef_211 η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [nnrealDef_20, nnrealDef_211, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases aux_sym_10579 η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [nnrealDef_20, h.not_gt]
private theorem aux_eq_lem_10019 (j : ℕ) : (nnrealDef_20 η l j + fun i => 1 - nnrealDef_20 η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [nnrealDef_20]
  split_ifs
  · rcases aux_sym_10579 η l μ with e | e <;> simp [e]
  · exact zero_le_one

variable [W.IsDense]
theorem eq_of_nnreal_lem_133 {n k : ℕ} (hk : k < n) {L : aux_sym_1797 → ZMod (p ^ n)} (hL : AuxNs2909 L) (γ : ℝ → ℝ≥0) :
    nnreal_aux_3 D n (fun i => if i = k then γ else 0) L = D.aux_sym_2265 γ (aux_sym_1611 p k ∘ L) := by
  have := (nnreal_eq_lem_69 (D.aux_sym_2265 γ (aux_sym_1611 p k ∘ L)) 0).aux_eq_lem_3505
    (u := fun i => D.aux_sym_2265 (if i = k then γ else 0) (aux_sym_1611 p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.aux_sym_256 (hL.comp (zmod_lem_154 (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this

variable {j : ℕ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
private def zmodNnrealDef_16 (D : AuxNs413 W) (η l : ℝ) (γ : ℝ → ℝ≥0) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) (v : OnePoint (ZMod p)) :
    W.M.F := nnreal_aux_3 D _ (nnrealDef_211 η l j γ) (zmodDef_204 E₁ E₂ v)
include hE

private theorem aux_lem_29772 {γ} (hγ : aux_sym_5666 p γ) (v) : zmodNnrealDef_16 D η l γ E₁ E₂ v =
    D.aux_sym_2265 (γ * (1 - aux_sym_6937 η l)) (aux_sym_4010 (aux_sym_1611 p 0 ∘ E₁) (aux_sym_1611 p 0 ∘ E₂) v) ⊞₂
      D.aux_sym_2265 (γ * aux_sym_6937 η l) (aux_sym_4010 (aux_sym_1611 p j ∘ E₁) (aux_sym_1611 p j ∘ E₂) v) := by
  have aux_sym_4795 := (aux_sym_3104.1 (aux_lem_13825 v hE)).1
  rw [zmodNnrealDef_16, nnrealDef_211, (integral_finset_eq_of_zmod_lem (fun _ => (hγ.mul (aux_lem_32508 η l)).aux_lem_591 _)
    (fun _ => (hγ.mul (aux_sym_9561 η l)).aux_lem_591 _) 0 aux_sym_4795).1, eq_of_nnreal_lem_133 j.succ_pos aux_sym_4795,
    eq_of_nnreal_lem_133 j.lt_succ_self aux_sym_4795, aux_eq_lem_1304 _ _ _ j.succ_pos, aux_eq_lem_1304 _ _ _ j.lt_succ_self]

private theorem aux_lem_20020 (v) : zmodDef_213 D η l j E₁ E₂ =
    nnreal_aux_3 D _ (nnrealDef_20 η l j) (zmodDef_204 E₁ E₂ v) ⊞₂ nnreal_aux_3 D _ (nnrealDef_20 η l j) (aux_sym_8286 E₁ E₂ v) := by
  obtain ⟨h₁, h₂, -⟩ := aux_sym_3104.1 hE
  rw [of_nnreal_lem_185 v hE (aux_lem_30232 j), zmodDef_213, aux_sym_8376, lt_of_zmod_nnreal_lem_3 j.le_succ (fun _ => aux_sym_9561 η l) h₁,
    lt_of_zmod_nnreal_lem_3 j.le_succ (fun _ => aux_sym_9561 η l) h₂]
  rfl

private theorem aux_eq_zero_lem_869 {γ} (hγ : aux_sym_5666 p γ) : ∃ V', aux_sym_6440.aux_sym_9799 (zmodDef_213 D η l j E₁ E₂) V' ∧
    (AuxNs3846 (zmodDef_213 D η l j E₁ E₂) ∧ auxDef_10762 (zmodDef_213 D η l j E₁ E₂)) ∧ (AuxNs3846 V' ∧ auxDef_10762 V') ∧
    ∀ v, aux_sym_6440.AuxNs5301 (zmodDef_213 D η l j E₁ E₂) V' (zmodNnrealDef_16 D η l γ E₁ E₂ v) ∧
      aux_sym_6129 (zmodDef_213 D η l j E₁ E₂) (zmodNnrealDef_16 D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hE
  have low := aux_lem_30232 (p := p) (η := η) (l := l) j
  have compl : ∀ i, aux_sym_5666 p (1 - nnrealDef_20 η l j i) := fun i => (aux_sym_5666.const 1).aux_sym_60 (low i).1
  choose 𝒦 h_step_11735 using fun v => aux_exists_lem_532 D (aux_lem_21941.2 (aux_lem_13825 v hE))
  have on : ∀ v, ∀ z ∈ 𝒦 v, AuxNs3846 z ∧ B.aux_sym_7508 z := fun v z hz => ⟨(h_step_11735 v).aux_sym_3123 z hz, (((h_step_11735 v).fix z hz).mono
    (Z' := aux_sym_352 E₁ E₂) fun ω ω' e => ((aux_lem_18812 E₁ E₂ v).aux_decl_255 ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have aux_sym_3472 : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (δ i)) → ∀ v, nnreal_aux_3 D _ δ E₁ ⊞₂ nnreal_aux_3 D _ δ E₂ ∈ 𝒦 v :=
    fun hδ v => by
      rw [← of_nnreal_lem_185 v hE hδ]
      exact (h_step_11735 v).flat.box _ ((h_step_11735 v).mem_of_zmod_nnreal_lem_5 hδ).1 _ ((h_step_11735 v).mem_of_zmod_nnreal_lem_5 hδ).2
  have aux_sym_10544 : zmodDef_213 D η l j E₁ E₂ = _ := (aux_lem_20020 hE OnePoint.infty).trans (of_nnreal_lem_185 _ hE low)
  have aux_sym_6617 : ∀ v, zmodDef_213 D η l j E₁ E₂ ∈ 𝒦 v := fun v => aux_sym_10544 ▸ aux_sym_3472 low v
  have sum : zmodDef_213 D η l j E₁ E₂ ⊞₂ (nnreal_aux_3 D _ (fun i => 1 - nnrealDef_20 η l j i) E₁ ⊞₂
      nnreal_aux_3 D _ (fun i => 1 - nnrealDef_20 η l j i) E₂) = B.top W := by
    obtain ⟨h_step_50751, h₀⟩ := aux_exists_lem_532 D (aux_lem_21941.2 hE)
    rw [aux_sym_10544, h₀.flat.aux_eq_lem_10110 (h₀.mem_of_zmod_nnreal_lem_5 low).1 (h₀.mem_of_zmod_nnreal_lem_5 low).2 (h₀.mem_of_zmod_nnreal_lem_5 compl).1
      (h₀.mem_of_zmod_nnreal_lem_5 compl).2,
      hB.top, (aux_sym_9780 h₁₂).1, ← aux_sym_10185 (D := D) h₁, ← aux_sym_10185 (D := D) h₂, ← aux_eq_lem_10019 (η := η) (l := l),
      (integral_finset_eq_of_zmod_lem low compl 0 h₁).1, (integral_finset_eq_of_zmod_lem low compl 0 h₂).1]
  obtain ⟨aux_sym_2786, aux_sym_3123, aux_sym_10396, aux_sym_10934⟩ := aux_sym_158 (on _ _ (aux_sym_6617 OnePoint.infty)) (on _ _ (aux_sym_3472 compl OnePoint.infty)) sum
  refine ⟨_, aux_sym_2786, (on _ _ (aux_sym_6617 OnePoint.infty)).imp_right aux_sym_788.aux_sym_7508.aux_sym_6757, ⟨aux_sym_3123, aux_sym_10396.aux_sym_6757⟩, fun v => ⟨?_, ?_⟩⟩
  · have aux_sym_7331 : zmodNnrealDef_16 D η l γ E₁ E₂ v ∈ 𝒦 v := (h_step_11735 v).nnreal_aux_3 (aux_lem_3659 hγ j) 0
    rw [aux_sym_10934 _ (on v _ aux_sym_7331).2, ← sum, (h_step_11735 v).flat.add _ (aux_sym_6617 v) _ (aux_sym_3472 compl v) _ aux_sym_7331]
  · obtain ⟨u₁, aux_sym_2424, u₁₂⟩ := aux_sym_3104.1 (aux_lem_13825 v hE)
    have zero : ∀ i μ, (nnrealDef_20 η l j i μ * nnrealDef_211 η l j γ i μ : ℝ) = 0 := fun i μ => by
      exact_mod_cast eq_zero_of_nnreal_lem_35 j γ i μ
    rw [aux_lem_20020 hE v, aux_sym_876, zmodNnrealDef_16, (h_step_11735 v).flat.add _ ((h_step_11735 v).mem_of_zmod_nnreal_lem_5 low).1 _ ((h_step_11735 v).mem_of_zmod_nnreal_lem_5 low).2 _
      ((h_step_11735 v).mem_of_zmod_nnreal_lem_5 (aux_lem_3659 hγ j)).1, aux_sym_876]
    refine (congrArg₂ (· + ·) (integral_finset_eq_of_zmod_lem low (aux_lem_3659 hγ j) 0 u₁).2.2 (aux_eq_zero_lem_338 u₁₂
      ((of_nnreal_lem_153 (aux_lem_3659 hγ j)).aux_sym_3123 _ u₁) ((of_nnreal_lem_153 (aux_lem_3659 hγ j)).eqv.aux_sym_35 u₁)
      ((of_nnreal_lem_153 low).eqv.aux_sym_35 aux_sym_2424))).trans ?_
    simp [zero]

private theorem aux_eq_lem_8854 (h : aux_sym_5591 p η l) : aux_sym_2804 (zmodDef_213 D η l j E₁ E₂) ^ 2 = 2 * (j * aux_sym_197 η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := aux_sym_3104.1 hE
  have low := aux_lem_30232 (p := p) (η := η) (l := l) j
  have sq : ∀ L, AuxNs2909 L → aux_sym_2804 (nnreal_aux_3 D (j + 1) (nnrealDef_20 η l j) L) ^ 2 = j * aux_sym_197 η := fun L hL => by
    simpa [aux_sym_92, eq_of_nnreal_lem_131, aux_sym_2604] using
      integral_of_zmod_nnreal_lem_2 (D := D) h (ϱ := 1) (h_step_25787 := 1) (γ := 0) (γ' := 0) (aux_sym_5666.const 0) (aux_sym_5666.const 0) hL
  rw [aux_lem_20020 hE OnePoint.infty, of_nnreal_lem_185 _ hE low, aux_eq_lem_15214, sq _ h₁, sq _ h₂,
    aux_eq_zero_lem_338 h₁₂ ((of_nnreal_lem_153 low).aux_sym_3123 _ h₁) ((of_nnreal_lem_153 low).eqv.aux_sym_35 h₁) ((of_nnreal_lem_153 low).eqv.aux_sym_35 h₂)]
  ring

private theorem integral_eq_of_zmod_finset_lem {γ} (hγ : aux_sym_5666 p γ) (C : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_312 p C (zmodNnrealDef_16 D η l γ E₁ E₂) s = zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s ∧ AuxNs3846 (zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) ∧
      aux_sym_2804 (zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) ^ 2 = ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (aux_sym_9561 η l)
  have hC := hγ.mul (aux_lem_32508 η l)
  have first := aux_lem_1379 hE j.succ_pos
  have last := aux_lem_1379 hE j.lt_succ_self
  rw [aux_eq_lem_16612 (fun v _ => aux_lem_29772 hE hγ v), zmodNnrealFinsetDef_14]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum : γ * (1 - aux_sym_6937 η l) + γ * aux_sym_6937 η l = γ := funext fun μ => by
      rcases aux_sym_10579 η l μ with e | e <;> simp [e]
    rw [← aux_lem_15419 D first hC C s hA fun μ => by rcases aux_sym_10579 η l μ with e | e <;> simp [e],
      aux_eq_lem_16612 fun v _ => (D.add hC hA (aux_sym_3104.1 (aux_lem_14401 first v).1).1).symm, sum]
    exact ⟨rfl, aux_lem_21186 D first hγ C s, integral_lem_23 D first hγ C s⟩
  · have ind : Indep (aux_sym_352 (aux_sym_1611 p 0 ∘ E₁) (aux_sym_1611 p 0 ∘ E₂)) (aux_sym_352 (aux_sym_1611 p j ∘ E₁) (aux_sym_1611 p j ∘ E₂)) :=
      aux_lem_4968 (aux_sym_8692 (aux_lem_21941.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have aux_sym_3123 := aux_lem_21186 D first hC C s
    have fix := aux_lem_32957 D first hC C s
    have fix' := aux_lem_32957 D last hA C s
    obtain ⟨aux_sym_9284, int, -⟩ := (measure_integrable_eq_zero_of_finset_lem C).choose_spec
    refine ⟨D.of_zmod_finset_lem_4 first ind hC C _ (fun v _ => of_zmod_lem_88 D last hA v) s,
      (aux_eq_lem_716 ind aux_sym_3123 fix fix').2 (aux_lem_21186 D last hA C s), ?_⟩
    rw [aux_eq_lem_15214, aux_eq_zero_lem_338 ind aux_sym_3123 fix fix', integral_lem_23 D first hC, integral_lem_23 D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.log_eq_zero_lem_7.1 D.log_eq_zero_lem_7.2.1) (int _ hA _ D.log_eq_zero_lem_7.1 D.log_eq_zero_lem_7.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases aux_sym_10579 η l μ with e | e <;> simp [e, aux_sym_9284]

theorem integral_nnreal_le_of_zmod_lem_2 (h : aux_sym_5591 p η l) {ϱ : ℝ≥0} {γ} (hγ : aux_sym_5666 p γ) {q y : aux_sym_6687 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (aux_sym_8639 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (q L) (aux_sym_92 D η l j ϱ γ L))
    (ny : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (y L) (aux_sym_92 D η l j ϱ 0 L)) (C : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_2804 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p ≤
        aux_sym_2804 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      aux_sym_7087 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • zmodDef_213 D η l j E₁ E₂ ⊞₂ zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, AuxNs3846 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s ⊞₂ t • zmodFinsetDef_2 W (j + 1) ![E₁, E₂])) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.aux_sym_9678
  have low := aux_lem_30232 (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := aux_lem_9289 Unit (aux_lem_21941.2 hE).1
  obtain ⟨B, hB, -⟩ := (aux_lem_21941.2 hE).aux_lem_17258 ind.symm
  obtain ⟨h_step_14826, aux_sym_2786, h_step_29534, h_step_43317, -, keep⟩ := aux_lt_lem_943 (W := W) (aux_lem_21941.2 hE) hB
  obtain ⟨V', h_step_35001, h_step_50721, h_step_7766, aux_sym_4770⟩ := aux_eq_zero_lem_869 (D := D) (η := η) (l := l) hE hγ
  obtain ⟨aux_sym_5632, aux_sym_3123, h_step_34855⟩ := integral_eq_of_zmod_finset_lem (D := D) (η := η) (l := l) hE hγ C s
  have aux_sym_3679 : ∀ v ∈ C, aux_sym_7087 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) (aux_sym_5829 q y E₁ E₂ v)
      (zmodNnrealDef_16 D η l γ E₁ E₂ v ⊞₂ ϱ • zmodDef_213 D η l j E₁ E₂) := fun v _ => by
    obtain ⟨u₁, aux_sym_2424, -⟩ := aux_sym_3104.1 (aux_lem_14401 hE v).1
    obtain ⟨w₁, w₂, -⟩ := aux_sym_3104.1 (aux_lem_13825 v hE)
    obtain ⟨𝒦, h_step_11735⟩ := aux_exists_lem_532 D (aux_lem_21941.2 (aux_lem_13825 v hE))
    have := aux_lem_27523 v hE hp (aux_sym_10382 hγ) (aux_sym_10382 (γ := 0) (aux_sym_5666.const 0)) (hq.aux_sym_35 u₁) (hy.aux_sym_35 aux_sym_2424)
      (aux_sym_8639 _ u₁) (ny _ aux_sym_2424)
    rw [eq_of_nnreal_lem_389, eq_of_nnreal_lem_131,
      (integral_finset_eq_of_zmod_lem (γ' := ϱ • nnrealDef_20 η l j) (aux_lem_3659 hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (integral_finset_eq_of_zmod_lem low low ϱ w₁).2.1, (integral_finset_eq_of_zmod_lem low low ϱ w₂).2.1] at this
    rwa [aux_lem_20020 hE v, aux_sym_7451, ← h_step_11735.flat.aux_lem_58 (x := zmodNnrealDef_16 D η l γ E₁ E₂ v) (h_step_11735.mem_of_zmod_nnreal_lem_5 (aux_lem_3659 hγ j)).1
      (h_step_11735.flat.smul ϱ _ (h_step_11735.mem_of_zmod_nnreal_lem_5 low).1) (h_step_11735.flat.smul ϱ _ (h_step_11735.mem_of_zmod_nnreal_lem_5 low).2)]
  have cone := (aux_lem_1103 W.mass aux_sym_2786).cone
  have aux_sym_4773 : ∀ v ∈ C, aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) h_step_14826 (zmodNnrealDef_16 D η l γ E₁ E₂ v ⊞₂ ϱ • zmodDef_213 D η l j E₁ E₂) := by
    intro v _
    have pr : ∀ i, auxDef_10189 (aux_sym_352 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂)) fun ω α => aux_sym_1611 p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (δ i)) → ∀ v, nnreal_aux_3 D _ δ (zmodDef_204 E₁ E₂ v) ∈
        {x | aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) h_step_14826 x} := fun hδ v => cone.aux_sym_4518 fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [aux_eq_lem_1304 _ _ _ hi]
      exact keep i hi _ ((of_zmod_lem_88 D (aux_lem_1379 hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (aux_lem_3659 hγ j) v) _ (cone.smul _ _ ?_)
    rw [aux_lem_20020 hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.aux_sym_4518 fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).aux_sym_35 ((aux_sym_3104.1 hE).1.comp (zmod_lem_154 (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq : aux_sym_312 p C (fun v => zmodNnrealDef_16 D η l γ E₁ E₂ v ⊞₂ ϱ • zmodDef_213 D η l j E₁ E₂) s =
      zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • zmodDef_213 D η l j E₁ E₂ := by
    rw [aux_eq_lem_8139 h_step_35001 fun v _ => (aux_sym_4770 v).1, aux_sym_5632]
  have sq : aux_sym_2804 (zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • zmodDef_213 D η l j E₁ E₂) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p := by
    have aux_sym_8686 : aux_sym_6129 (zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) (zmodDef_213 D η l j E₁ E₂) = 0 := by
      rw [← aux_sym_5632, aux_sym_876, sum_eq_lem_458 h_step_35001 fun v _ => (aux_sym_4770 v).1]
      exact Finset.sum_eq_zero fun v _ => (aux_sym_4770 v).2
    rw [aux_eq_lem_15214, eq_of_nnreal_lem_359, aux_sym_8686, h_step_34855, aux_eq_lem_14871, mul_pow, aux_eq_lem_8854 hE h, D.aux_sym_3515 hp]
    push_cast
    ring
  obtain ⟨le, aux_sym_827⟩ := card_le_of_zmod_finset_lem_4 aux_sym_2786 C aux_sym_4773 aux_sym_3679 s
  have h_step_47941 := aux_lem_1503 aux_sym_2786 aux_sym_4773 s
  rw [eq] at le aux_sym_827 h_step_47941
  rw [← sq, aux_sym_7494 (_ • _)]
  refine ⟨pow_le_pow_left₀ (aux_sym_6881 _) le 2, fun ge h3 hs => ?_⟩
  have h_step_10437 := aux_sym_827 ((sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 ge) h3 hs
  refine ⟨h_step_10437, h_step_10437.aux_sym_3123 aux_sym_2786 h_step_47941 (of_nnreal_lem_262 h_step_35001 h_step_50721 h_step_7766 aux_sym_3123 (aux_sym_5632 ▸ aux_lem_1503 h_step_35001 (fun v _ => (aux_sym_4770 v).1) s) _).1
    fun u hu => ?_⟩
  exact (aux_eq_zero_lem_277 aux_sym_2786 (h_step_29534.imp_right aux_sym_788.aux_sym_7508.aux_sym_6757) (h_step_43317.imp_right aux_sym_788.aux_sym_7508.aux_sym_6757) hu).imp_right And.left

end aux_sym_4249.aux_sym_1256
