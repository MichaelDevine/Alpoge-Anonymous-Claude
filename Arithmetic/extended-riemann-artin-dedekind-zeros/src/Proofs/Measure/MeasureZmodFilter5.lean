module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter40
public import Proofs.Measure.MeasureFilterLog6
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureMatrixFilter22

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.aux_sym_142.MeasureZmodNs14
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_19136 {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {R R' o : ℝ} (h : AuxNs5581 y R o) (hR : R ≤ R') :
    AuxNs5581 y R' o := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, aux_sym_740.mono hu hR, hd⟩

theorem aux_le_lem_5140 (i : Fin 3) : ∀ u : ℤ, aux_sym_1160 i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [aux_sym_1160] at hu <;> subst hu <;> norm_num

theorem aux_le_lem_3907 (v : AuxNs269) : (aux_sym_4323 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [aux_sym_4323]

theorem aux_lem_11541 : auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

theorem aux_le_lem_4929 {a : ℝ} (ha : 2 ≤ a) :
    (∀ v, (|(![0, 1, 2] : Fin 3 → ℤ) v| : ℝ) ≤ a) ∧ (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ a ∧
      (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ a := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · fin_cases v <;> simp <;> linarith
  · simp; linarith
  · simp; linarith

theorem aux_le_lem_1234 {sc : AuxStruct286} (hT : (3600 : ℝ) ≤ sc.T) : 60 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hs0 : 0 < sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos aux_sym_4786 _
  have e : aux_sym_7357.aux_decl_302 sc 5 = (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    exact Real.rpow_neg aux_sym_4786.le _
  have hsr : sc.T ^ ((1 / 3 : ℝ) ^ 5) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_14821 : 60 ≤ Real.sqrt sc.T := by
    have h : Real.sqrt 3600 = 60 := by
      rw [show (3600 : ℝ) = 60 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h]
    exact Real.sqrt_le_sqrt hT
  have h_step_23329 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt aux_sym_4786.le
  rw [e, div_le_iff₀ aux_sym_4786, inv_mul_eq_div, le_div_iff₀ hs0]
  nlinarith [mul_le_mul_of_nonneg_right h_step_14821 (Real.sqrt_nonneg sc.T)]

theorem aux_le_lem_3964 {sc : AuxStruct286} (hT : (3600 : ℝ) ≤ sc.T) :
    3 * (3 * aux_sym_7357.aux_decl_302 sc 5 + 20 / sc.T) ≤ 10 * aux_sym_7357.aux_decl_302 sc 5 := by
  have h := aux_le_lem_1234 hT
  have e : 3 * (20 / sc.T) = 60 / sc.T := by ring
  linarith

theorem aux_le_lem_6362 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) : (3600 : ℝ) ≤ sc.T :=
  calc (3600 : ℝ) ≤ 10 ^ 4 := by norm_num
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := aux_sym_9897.1

theorem aux_le_lem_6729 {sc : AuxStruct286} (hT : (1 : ℝ) ≤ sc.T) (h_step_41943 : sc.T ≤ sc.G) (n : ℕ) : sc.G ^ n ≤ sc.G ^ (n + 1) :=
  pow_le_pow_right₀ (hT.trans h_step_41943) (Nat.le_succ n)

theorem log_prod_le_lem_2 (m q : ℕ) :
    Real.log (∏ _α : Unit × Fin (m + 1), (q : ℝ)) ≤ (m + 1) * Real.log q := by
  simp [Finset.prod_const, Real.log_pow]

theorem of_zmod_log_lem_15 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {q q' : Φ × Fin (m + 1) → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : AuxNs269) (ρ₀ : ℝ≥0) {k : ℝ} (hρ : (ρ₀ : ℝ) ≤ k)
    (Y : AuxStruct302 w (∀ α, ZMod (q α))) {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    AuxNs462 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 q' v ρ₀ Y)) S (8 * (m + k)) 0 := by
  refine aux_lem_4921 (of_nnreal_lem_76 (aux_sym_4323 v) (aux_sym_86.of_zmod_log_lem_3 (q' := q') v ρ₀ Y hS)) ?_ (by simp)
  have h4 := aux_le_lem_3907 v
  have h0 : (0 : ℝ) ≤ aux_sym_4323 v := NNReal.coe_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_22640 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg _
  calc (aux_sym_4323 v : ℝ) * (2 * ((m : ℝ) + ρ₀)) ≤ 4 * (2 * ((m : ℝ) + k)) :=
        mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    _ = 8 * (m + k) := by ring

theorem of_nnreal_lem_398 {Γ : Type} [Fintype Γ] {sc : AuxStruct286} (hT : (1 : ℝ) ≤ sc.T) {ϖ : ℝ≥0} (h_step_3930 : sc.T ≤ ϖ) (R : ℕ)
    {z : Fin 3 → AuxStruct302 w Γ} {S Λ : ℝ} (h : ∀ v, AuxNs462 (z v) S Λ 0) :
    AuxNs462 (AuxStruct302.smul 3 (aux_sym_5632 aux_sym_11033 (1, 0) ϖ R z)) S (3 * Λ) (6 / sc.T) := by
  have hϖ : (0 : ℝ) < ϖ := by linarith
  have h_step_615 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  refine aux_lem_4921 (of_nnreal_lem_76 3 (of_nnreal_lem_179 aux_sym_11033 aux_lem_11541 (by norm_num) h_step_615 R h)) (by norm_num) ?_
  have : (2 : ℝ) / ϖ ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) h_step_3930
  have e : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have aux_sym_8197 : 6 / sc.T = 3 * (2 / sc.T) := by ring
  rw [e, aux_sym_8197]
  linarith

end aux_sym_10207.aux_sym_142.MeasureZmodNs14

namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem log_le_of_nnreal_lem_11 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {m k : ℕ} (aux_sym_1068 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (hst : AuxNs5949 sc.n a) (ha : ∀ j μ, a j μ ≤ 1) {q q' : ℕ} [NeZero q] [NeZero q']
    (J : w.AuxNs3805 sc q a) (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (aux_sym_5417 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (h_step_3930 : sc.T ≤ ϖ) (h_step_27148 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_step_50127 : (R : ℝ) ≤ sc.G ^ 4) :
    AuxNs207.AuxNs243 (zmodNnrealDef m k J q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * aux_sym_7357.aux_decl_302 sc 5) ∧
    AuxNs207.AuxNs462 (zmodNnrealDef m k J q' ϖ R) ((m + 1) * Real.log q) (24 * (m + k)) (6 / sc.T) ∧
    ∀ v : AuxNs269, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') v (aux_sym_8906 k v)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k v) fun _ => J))) (R / ϖ) (aux_sym_7357.aux_decl_302 sc 5) := by
  have hT : (3600 : ℝ) ≤ sc.T := MeasureZmodNs14.aux_le_lem_6362 aux_sym_9897
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_30448 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have h_step_7959 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have h_step_54421 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_step_47700]
    linarith
  have aux_sym_9320 : ∀ v : AuxNs269, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      AuxNs207.AuxNs243 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') v (aux_sym_8906 k v)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k v) fun _ => J))) (sc.G ^ 4) (sc.G ^ 20)
        (1 / sc.T) ∧
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') v (aux_sym_8906 k v)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k v) fun _ => J))) (R / ϖ) (aux_sym_7357.aux_decl_302 sc 5) := by
    intro v aux_sym_6589
    have hρ : (aux_sym_8906 k v : ℝ) ≤ k := by cases v <;> simp [aux_sym_8906]
    have hc : (aux_sym_4323 v : ℝ) + m + aux_sym_8906 k v ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [MeasureZmodNs14.aux_le_lem_3907 v]
    exact ⟨aux_sym_86.AuxNs4733.of_log_nnreal_lem_15 aux_sym_9897 v aux_sym_6589 (aux_sym_4323 v) (aux_sym_8906 k v) hc (fun _ => J) (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_step_7959) hcard,
      MeasureZmodNs14.aux_lem_19136 (aux_sym_86.of_log_nnreal_lem_12 aux_sym_9897 v aux_sym_6589 (aux_sym_8906 k v) (aux_sym_4323 v) hc (fun _ => J) (fun _ => hq')
        (fun _ => aux_sym_5417) hcard) h_step_54421⟩
  refine ⟨?_, ?_, fun v aux_sym_6589 => (aux_sym_9320 v aux_sym_6589).2⟩
  · unfold zmodNnrealDef nnrealDef_221
    refine aux_lem_32701 (MeasureMatrixNs28.of_nnreal_lem_296 (o := aux_sym_7357.aux_decl_302 sc 5) aux_sym_9897 aux_sym_11033 le_rfl (by push_cast; linarith)
      MeasureZmodNs14.aux_lem_11541 (MeasureZmodNs14.aux_le_lem_4929 (by linarith)) ϖ h_step_3930 h_step_27148 R h_step_50127 _
      (fun i => (aux_sym_9320 _ (MeasureZmodNs14.aux_le_lem_5140 i)).2) (fun i => (aux_sym_9320 _ (MeasureZmodNs14.aux_le_lem_5140 i)).1))
      (MeasureZmodNs14.aux_le_lem_6729 aux_sym_9572 sc.aux_sym_10381 4) (MeasureZmodNs14.aux_le_lem_6729 aux_sym_9572 sc.aux_sym_10381 30) (MeasureZmodNs14.aux_le_lem_3964 hT)
  · unfold zmodNnrealDef nnrealDef_221
    refine aux_lem_4921 (MeasureZmodNs14.of_nnreal_lem_398 aux_sym_9572 h_step_3930 R fun i => MeasureZmodNs14.of_zmod_log_lem_15 (aux_sym_1160 i) (aux_sym_8906 k (aux_sym_1160 i))
      (k := k) (by cases aux_sym_1160 i <;> simp [aux_sym_8906]) _ (MeasureZmodNs14.log_prod_le_lem_2 m q)) (by linarith) le_rfl

theorem log_of_nnreal_lem_3 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {g : aux_sym_6503} {f : ℕ → ℕ} (aux_sym_875 : ∀ i, f i ≤ sc.n) {r k m : ℕ}
    (hr : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) {Q q' : ℕ} [NeZero Q] [NeZero q']
    (J₁ : ∀ α, w.AuxNs3805 sc Q (nnrealDef_126 g f r k α)) (aux_sym_1634 : ∀ α, w.AuxNs3805 sc Q (nnrealDef_209 g f r m α))
    (hQ : 3 ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (aux_sym_5417 : Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (h_step_3930 : sc.T ≤ ϖ) (h_step_27148 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_step_50127 : (R : ℝ) ≤ sc.G ^ 4) :
    AuxNs207.AuxNs243 (zmodNnrealDef_25 r k m J₁ aux_sym_1634 q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * aux_sym_7357.aux_decl_302 sc 5) ∧
    AuxNs207.AuxNs462 (zmodNnrealDef_25 r k m J₁ aux_sym_1634 q' ϖ R) ((r + 1) * Real.log Q) (24 * r) (6 / sc.T) := by
  have hT : (3600 : ℝ) ≤ sc.T := MeasureZmodNs14.aux_le_lem_6362 aux_sym_9897
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have h_step_30448 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have h_step_6634 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have h_step_54421 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_step_47700]
    linarith
  have hc : ∀ v : AuxNs269, (aux_sym_4323 v : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun v => by
    have := MeasureZmodNs14.aux_le_lem_3907 v
    push_cast
    linarith
  have h_step_54249 : AuxNs207.AuxNs243 (AuxStruct302.smul (aux_sym_4323 none) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') none 0
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 aux_sym_1634))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 none) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') none 0
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 aux_sym_1634))) (R / ϖ) (aux_sym_7357.aux_decl_302 sc 5) := by
    have aux_sym_6589 : ∀ u : ℤ, (none : AuxNs269) = some u → |u| ≤ 2 := fun u h => by cases h
    exact ⟨aux_sym_86.AuxNs4733.of_log_nnreal_lem_15 aux_sym_9897 none aux_sym_6589 (aux_sym_4323 none) 0 (hc none) aux_sym_1634 (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_step_6634) hcard,
      MeasureZmodNs14.aux_lem_19136 (aux_sym_86.of_log_nnreal_lem_12 aux_sym_9897 none aux_sym_6589 0 (aux_sym_4323 none) (hc none) aux_sym_1634 (fun _ => hq')
        (fun _ => aux_sym_5417) hcard) h_step_54421⟩
  have h_step_13166 : ∀ u : ℤ, |u| ≤ 2 → AuxNs207.AuxNs243 (AuxStruct302.smul (aux_sym_4323 (some u)) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q')
        (some u) 0 (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 J₁))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (some u)) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') (some u) 0
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 J₁))) (R / ϖ) (aux_sym_7357.aux_decl_302 sc 5) := by
    intro u hu
    have aux_sym_6589 : ∀ u' : ℤ, (some u : AuxNs269) = some u' → |u'| ≤ 2 := fun u' h => by
      cases h
      exact hu
    exact ⟨aux_sym_86.AuxNs4733.of_log_nnreal_lem_15 aux_sym_9897 (some u) aux_sym_6589 (aux_sym_4323 (some u)) 0 (hc (some u)) J₁ (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_step_6634) hcard,
      MeasureZmodNs14.aux_lem_19136 (aux_sym_86.of_log_nnreal_lem_12 aux_sym_9897 (some u) aux_sym_6589 0 (aux_sym_4323 (some u)) (hc (some u)) J₁
        (fun _ => hq') (fun _ => aux_sym_5417) hcard) h_step_54421⟩
  have h2 : |(-2 : ℤ)| ≤ 2 := by norm_num
  have h1 : |(-1 : ℤ)| ≤ 2 := by norm_num
  have h_step_18500 : AuxNs462 (AuxStruct302.smul (aux_sym_4323 none) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') none 0
      (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 aux_sym_1634))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 :=
    MeasureZmodNs14.of_zmod_log_lem_15 none 0 (by simp) _ (MeasureZmodNs14.log_prod_le_lem_2 r Q)
  have h_step_1591 : ∀ u : ℤ, AuxNs462 (AuxStruct302.smul (aux_sym_4323 (some u)) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (r + 1) => q') (some u) 0
      (aux_sym_86.zmodNnrealDef_29 (Q := fun _ => Q) 0 J₁))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 := fun u =>
    MeasureZmodNs14.of_zmod_log_lem_15 (some u) 0 (by simp) _ (MeasureZmodNs14.log_prod_le_lem_2 r Q)
  refine ⟨?_, ?_⟩
  · unfold zmodNnrealDef_25 nnrealDef_221
    refine aux_lem_32701 (MeasureMatrixNs28.of_nnreal_lem_296 (o := aux_sym_7357.aux_decl_302 sc 5) aux_sym_9897 aux_sym_11033 le_rfl (by push_cast; linarith)
      MeasureZmodNs14.aux_lem_11541 (MeasureZmodNs14.aux_le_lem_4929 (by linarith)) ϖ h_step_3930 h_step_27148 R h_step_50127 _ ?_ ?_)
      (MeasureZmodNs14.aux_le_lem_6729 aux_sym_9572 sc.aux_sym_10381 4) (MeasureZmodNs14.aux_le_lem_6729 aux_sym_9572 sc.aux_sym_10381 30) (MeasureZmodNs14.aux_le_lem_3964 hT)
    · intro i
      fin_cases i
      exacts [h_step_54249.2, (h_step_13166 _ h2).2, (h_step_13166 _ h1).2]
    · intro i
      fin_cases i
      exacts [h_step_54249.1, (h_step_13166 _ h2).1, (h_step_13166 _ h1).1]
  · unfold zmodNnrealDef_25 nnrealDef_221
    refine aux_lem_4921 (MeasureZmodNs14.of_nnreal_lem_398 (Λ := 8 * ((r : ℝ) + 0)) aux_sym_9572 h_step_3930 R ?_) (by linarith) le_rfl
    intro i
    fin_cases i
    exacts [h_step_18500, h_step_1591 _, h_step_1591 _]

end aux_sym_10207.aux_sym_142
