module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureDistNnrealNeZero2
public import Proofs.Measure.MeasureFilterDistLe23
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureDetNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem sum_le_lem_278 {A : aux_sym_279} {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ ∑ v, aux_sym_2804 (D.z v) := by
  let D' : aux_sym_10033.AuxStruct29 A.M k :=
    { g := D.g, det := D.det, aux_sym_6434 := D.aux_sym_6434, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => aux_sym_1256.AuxNs6519.aux_lem_8914 }
  have h_step_10213 : D'.aux_sym_5734 = 0 := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, D']
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := aux_sym_1256.aux_eq_lem_4943 A
  have h_step_46732 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p).aux_sym_2728 ≤ 0 := by
    have h := AuxNs4796.aux_le_lem_2853 (D'.aux_lem_3719 hp)
    rwa [h_step_10213, Nat.cast_zero] at h
  have h_step_47938 : (D'.aux_sym_228.aux_sym_347 p).aux_sym_181 = 0 := by
    rw [D'.sum_eq_lem_765 hp]
    simp [D', aux_sym_6440.aux_sym_8397]
  have hsq := aux_sym_6440.aux_eq_lem_10909 hm (D'.aux_sym_228.aux_sym_347 p)
  have h0 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) = 0 := by
    have hc0 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p).aux_sym_2728 = 0 := le_antisymm h_step_46732 (aux_sym_6881 _)
    rw [hc0, h_step_47938] at hsq
    have h2 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := aux_sym_10033.dist_sum_le_lem_20 D D' rfl p hp
  calc aux_sym_2804 (D.aux_sym_228.aux_sym_347 p) ≤ dist (D.aux_sym_228.aux_sym_347 p) (D'.aux_sym_228.aux_sym_347 p) + aux_sym_2804 (D'.aux_sym_228.aux_sym_347 p) := aux_sym_1256.AuxNs4126.dist_le_lem_343 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, aux_sym_2804 (D.z v) := rfl

theorem sum_le_lem_356 {A : aux_sym_279} {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) (s : ℤ) (x : A.M.F) :
    -((∑ v, aux_sym_2804 (D.z v)) * aux_sym_2804 x) ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) x := by
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp at this
  have h1 := aux_le_lem_2748 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) x
  have h2 := sum_le_lem_278 D hp
  have h3 := aux_sym_6881 x
  have h4 : aux_sym_2804 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) * aux_sym_2804 x ≤ (∑ v, aux_sym_2804 (D.z v)) * aux_sym_2804 x :=
    mul_le_mul_of_nonneg_right h2 h3
  have h5 := neg_abs_le (aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) x)
  linarith

theorem le_of_dist_nnreal_lem_11 {X : Type*} [MetricSpace X] [aux_sym_10020 X] {z y : X} {a : ℝ≥0} {e₀ ε : ℝ}
    (hz : dist z (a • y) ≤ e₀) (hy : aux_sym_2804 y ≤ ε) : aux_sym_2804 z ≤ e₀ + a * ε := by
  have h1 := aux_sym_1256.AuxNs4126.dist_le_lem_343 z (a • y)
  rw [aux_eq_lem_14871] at h1
  have h2 : (a : ℝ) * aux_sym_2804 y ≤ a * ε := mul_le_mul_of_nonneg_left hy a.2
  linarith


theorem eq_zero_of_nnreal_lem_13 {c : ℕ} (hc : 1 ≤ c) {sc : AuxStruct286} {g : aux_sym_6503} (h_step_51115 : AuxNs1240 c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) {Pl h_step_43816 σ : Type} [Fintype σ] {e : aux_sym_6449 Pl h_step_43816 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (hC : AuxNs5511 c sc g e st m l L q₀ N Q H)
    {lo hi : ℝ} (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) {σ' : ℝ}
    (h_step_41347 : σ' ≤ lo) (h_step_34892 : sc.G ^ 3 < (σ' + hi) * sc.G + 3) : ∀ α j μ, st α j μ = 0 := by
  intro α j μ
  by_contra aux_sym_8036
  obtain ⟨i, hi', hμ⟩ := hC.supp α j μ aux_sym_8036
  obtain ⟨hlo, h_step_9441⟩ := hs α j μ aux_sym_8036
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hβ : sc.T ^ c ≤ g.β := h_step_51115.2.2.2.1
  have h_step_2236 : Real.exp (g.K * g.η) ≤ sc.T := h_step_51115.2.2.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
  have h_step_10953 : 1 ≤ g.β := aux_sym_9572.trans hβ
  have h_step_47289 : ((i : ℝ) + 1) ≤ g.K := by
    have h1 := (Finset.mem_Ico.1 hi').2
    have h2 := hC.aux_sym_6851
    have : i + 1 ≤ g.K := by omega
    exact_mod_cast this
  have hμB : μ ≤ g.β * sc.T := by
    have h1 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.2
    have h2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_step_47289 g.fld_2681.le)
    have h3 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T :=
      mul_le_mul_of_nonneg_left (h2.trans h_step_2236) g.fld_2271.le
    linarith
  set B := g.β * sc.T with hB
  have h_step_19943 : 100 ≤ B := by nlinarith
  have h_step_27561 : B ≤ sc.G := (le_self_pow₀ (by linarith) (by omega)).trans hG
  have h_step_298 : 100 ≤ sc.G := by linarith
  have hsum : σ' + hi ≤ 3 * sc.G := by linarith
  have h1 : (σ' + hi) * sc.G ≤ 3 * sc.G * sc.G := mul_le_mul_of_nonneg_right hsum (by linarith)
  have h2 : 3 * sc.G * sc.G + 3 ≤ sc.G ^ 3 := by
    have h_step_35702 : 100 * (sc.G * sc.G) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul_of_nonneg_right h_step_298 (mul_nonneg (by linarith) (by linarith))
    have aux_sym_7803 : 1 ≤ sc.G * sc.G := by nlinarith
    have : sc.G ^ 3 = sc.G * (sc.G * sc.G) := by ring
    rw [this]
    nlinarith
  linarith

theorem eq_zero_of_nnreal_lem_4 {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ]
    (e : aux_sym_6449 Pl h_step_43816 σ) (n : ℕ) {st : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α j μ, st α j μ = 0) :
    nnrealSumDef_5 n st = 0 ∧ nnrealSumDef_3 e n st = 0 ∧ nnrealSumDef_16 e n st = 0 ∧ nnrealSumDef_20 e n st = 0 := by
  have hst : st = fun _ _ _ => 0 := by
    funext α j μ
    exact h α j μ
  subst hst
  simp [nnrealSumDef_5, nnrealSumDef_3, nnrealSumDef_16, nnrealSumDef_20, integralNnrealFinsetDef, integralNnrealFinsetDef_5, integralNnrealFinsetDef_3]

theorem eq_zero_of_zmod_lem_29 {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (e : aux_sym_6449 Pl h_step_43816 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α)))
    (u : ℤ) (Z : aux_sym_1797 → Box N) : (auxDef_11928 e J u N).Y Z = 0 := by
  have hQ : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
  show AuxStruct302.aux_sym_7293 _ Z = 0
  unfold AuxStruct302.aux_sym_7293
  split_ifs with h
  · have h1 : (fun o => (aux_sym_352 h.choose Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
      funext o
      exact Subsingleton.elim _ _
    have hy : (AuxNs207.nnreal_aux 1 Prod.fst (AuxNs207.aux_sym_254 (fun V : Box Q × Box N => zmodDef_292 V.1 V.2) aux_lem_29417
        (zmodDef_145 e J u))).Y (aux_sym_352 h.choose Z) = 0 := by
      show (AuxNs207.aux_sym_254 (fun V : Box Q × Box N => zmodDef_292 V.1 V.2) aux_lem_29417 (zmodDef_145 e J u)).Y (aux_sym_352 h.choose Z) ⊞₂
        (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (aux_sym_352 h.choose Z o).1) = 0
      rw [h1, aux_eq_zero_lem_579, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4274]
      show AuxStruct302.auxDef_6884 J _ = 0
      simp [AuxStruct302.auxDef_6884, aux_sym_4518, Finset.univ_eq_empty]
    rw [hy]
    exact AuxNs4126.aux_eq_lem_10327 (AuxNs207.aux_lem_18798 Z)
  · rfl

theorem le_of_log_card_lem_3 (w : aux_sym_9833.AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Z : aux_sym_1797 → Box N} (aux_sym_5944 : AuxNs2909 Z) {Γ : Type} (f : Box N → Γ) {T : ℝ} (aux_sym_4786 : 0 ≤ T)
    (hT : Real.log (Fintype.card (Box N)) ≤ T ^ 2) : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => f (Z o)) ≤ T := by
  have hL : Loc Z := aux_sym_5944.1
  have h_step_10613 : Loc fun o => f (Z o) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have h_step_55675 : auxDef_10189 (fun o => f (Z o)) Z := fun o o' h => by simp only [h]
  have h2 := aux_eq_lem_981 (W := w.A.toAuxStruct53) hL h_step_55675
  have h1 := aux_eq_lem_12804 (W := w.A.toAuxStruct53) h_step_10613
  have h3 := aux_eq_lem_12804 (W := w.A.toAuxStruct53) hL
  have hcs := aux_le_lem_2748 (aux_sym_9505 w.A.toAuxStruct53 Z) (aux_sym_9505 w.A.toAuxStruct53 fun o => f (Z o))
  have h_step_13948 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => f (Z o)) ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) := by
    rcases (aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 fun o => f (Z o))).eq_or_lt with h | h
    · rw [← h]; exact aux_sym_6881 _
    · nlinarith [le_abs_self (aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 Z) (aux_sym_9505 w.A.toAuxStruct53 fun o => f (Z o))),
        aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 Z)]
  have h4 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) ^ 2 ≤ T ^ 2 := by rw [h3, aux_sym_5944.H]; exact hT
  have h5 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 Z) ≤ T :=
    (pow_le_pow_iff_left₀ (aux_sym_6881 _) aux_sym_4786 two_ne_zero).1 h4
  linarith

theorem aux_le_lem_7892 {k e₀ σ' hi T x ε₀ b S A : ℝ} (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ')
    (hT : 100 ≤ T) (hε : ε₀ * T = A) (aux_sym_3785 : ε₀ ≤ 1) (hx0 : 0 ≤ x) (h_step_7982 : x ≤ ε₀) (hxb : x ≤ b)
    (h_step_5248 : 0 ≤ hi) (h_step_14181 : 4 * hi ≤ k * σ') (hS : S ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    S * x ≤ (k + 1) * e₀ * b + k * σ' * A := by
  have hε0 : 0 ≤ ε₀ := hx0.trans h_step_7982
  have h_step_16452 : 0 ≤ k * σ' := mul_nonneg hk hσ
  have h1 : S * x ≤ (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x := mul_le_mul_of_nonneg_right hS hx0
  have h2 : (k + 1) * e₀ * x ≤ (k + 1) * e₀ * b := mul_le_mul_of_nonneg_left hxb (by positivity)
  have h3 : k * σ' * ε₀ * x ≤ k * σ' * ε₀ * ε₀ := mul_le_mul_of_nonneg_left h_step_7982 (mul_nonneg h_step_16452 hε0)
  have h4 : k * σ' * ε₀ * ε₀ ≤ k * σ' * ε₀ := by
    have := mul_le_mul_of_nonneg_left aux_sym_3785 (mul_nonneg h_step_16452 hε0)
    linarith
  have h5 : 100 * ε₀ ≤ A := by rw [← hε]; nlinarith
  have aux_sym_10106 : k * σ' * ε₀ ≤ k * σ' * A := by
    have := mul_le_mul_of_nonneg_left (show ε₀ ≤ A by linarith) h_step_16452
    linarith
  have h7 : hi * T * x ≤ hi * A := by
    rw [← hε]
    have := mul_le_mul_of_nonneg_left h_step_7982 (mul_nonneg h_step_5248 (by linarith : (0 : ℝ) ≤ T))
    nlinarith
  have h_step_21241 : hi * A ≤ k * σ' * A / 4 := by
    have hA : 0 ≤ A := by rw [← hε]; nlinarith
    nlinarith
  have aux_sym_4200 : (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x =
      (k + 1) * e₀ * x + k * σ' * ε₀ * x + hi * T * x := by ring
  nlinarith

theorem log_nnreal_ne_zero_lem_3 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (σ' : ℝ), σ' ≤ lo →
    sc.G ^ 3 < (σ' + hi) * sc.G + 3 → ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z →
      (∀ α j μ, st α j μ = 0) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ≤ c * Θ ^ 2 * √(Fintype.card σ : ℝ)) ∧
      (∀ {Γ : Type} (f : Box N → Γ), aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => f (Z o)) ≤ sc.T) := by
  obtain ⟨h_step_49064, hL⟩ := dist_nnreal_le_lem_18 hS (2 * c₁ + 2)
  refine ⟨max h_step_49064 1, le_max_right _ _, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi Θ h_step_49063 J σ' h_step_41347 h_step_34892 Z h_step_18853
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : h_step_49064 ≤ c := (le_max_left _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_6647 := eq_zero_of_nnreal_lem_13 hc1 h_step_51115 hG hC hs hhi h_step_41347 h_step_34892
  have hsq := (eq_zero_of_nnreal_lem_4 e sc.n aux_sym_6647).1
  have aux_sym_3785 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hε : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro u hu
    have h2 := (hL c hc0 w sc g h_step_51115 hG e st m l L q₀ N Q H hC J u hu).2.1 Z h_step_18853
    rw [hsq, sub_zero] at h2
    have h3 : aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ^ 2 ≤ ((sc.T ^ (c₁ + 1))⁻¹) ^ 2 := by
      have h4 := (le_abs_self _).trans h2
      rw [inv_pow, ← pow_mul]
      have h5 : (c₁ + 1) * 2 = 2 * c₁ + 2 := by ring
      rw [h5]
      exact h4
    exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).1 h3
  refine ⟨aux_sym_6647, hε, ?_, ?_⟩
  · intro u hu
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [eq_zero_of_zmod_lem_29]
      simp
    · obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α))
      have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
      have hQ : sc.T ≤ Q α := by
        have h1 := hC.fld_374 α
        have h2 : sc.T ^ c ≤ (N α : ℝ) * sc.T ^ c := le_mul_of_one_le_left (by positivity) hN1
        linarith
      have aux_sym_4200 : Real.exp 1 ≤ Q α := by
        have := Real.exp_one_lt_d9
        linarith
      have h_step_36657 : 1 ≤ Θ := by
        have h1 : Real.log (Real.exp 1) ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos 1) aux_sym_4200
        rw [Real.log_exp] at h1
        exact h1.trans (h_step_49063 α)
      have hM1 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hpos)
      have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have h_step_8675 : 1 ≤ Θ ^ 2 := one_le_pow₀ h_step_36657
      have h1 : 1 ≤ (c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcR h_step_8675) hM1
      exact (hε u hu).trans (aux_sym_3785.trans h1)
  · intro Γ f
    refine le_of_log_card_lem_3 w h_step_18853 f (by linarith) ?_
    have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
      simp only [aux_sym_5838.Box, Fintype.card_pi, ZMod.card]
      push_cast
      rfl
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
    have h_step_39800 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h_step_33088 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
      intro α
      have aux_sym_6804 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
      have h1 := hC.fld_374 α
      have h2 : (N α : ℝ) ≤ Q α := by nlinarith
      exact (Real.log_le_log aux_sym_6804 h2).trans (hC.log_fld_21 α)
    have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => h_step_33088 α
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hM : (Fintype.card σ : ℝ) ≤ sc.T := by
      have h1 := hC.card_le
      have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    nlinarith

theorem le_of_sum_lem_17 {A' : aux_sym_279} {n : ℕ} (D : aux_sym_10033.AuxStruct29 A'.M n) (s : ℤ) (y : A'.M.F) {k e₀ σ' hi T ε₀ b A : ℝ}
    (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ') (hT : 100 ≤ T) (hε : ε₀ * T = A) (aux_sym_3785 : ε₀ ≤ 1)
    (h_step_7982 : aux_sym_2804 y ≤ ε₀) (hxb : aux_sym_2804 y ≤ b) (h_step_5248 : 0 ≤ hi) (h_step_14181 : 4 * hi ≤ k * σ')
    (hS : ∑ v, aux_sym_2804 (D.z v) ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    -((k + 1) * e₀ * b + k * σ' * A) ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) y := by
  have h1 := aux_le_lem_7892 hk he₀ hσ hT hε aux_sym_3785 (aux_sym_6881 y) h_step_7982 hxb h_step_5248 h_step_14181 hS
  have h2 := sum_le_lem_356 D s y
  linarith

theorem aux_eq_lem_6109 {T : ℝ} (hT : 0 < T) (c₁ : ℕ) : (T ^ (c₁ + 1))⁻¹ * T = (T ^ c₁)⁻¹ := by
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]

end aux_sym_10207.MeasureDetNs
