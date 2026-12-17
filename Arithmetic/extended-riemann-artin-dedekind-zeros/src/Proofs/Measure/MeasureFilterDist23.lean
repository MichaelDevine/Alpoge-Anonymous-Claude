module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter32
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureZmodFilter40
public import Proofs.Measure.MeasureFilterNnrealLe9
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureNnreal4
public import Proofs.Measure.MeasureZmodFilterMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs1618

theorem aux_lem_30807 {Γ : Type} [Fintype Γ] {y y' y'' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e)
    (h' : aux_sym_7087 y' y'' e') : aux_sym_7087 y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem aux_lem_12792 {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} {e e' : ℝ} (h : aux_sym_7087 y y' e) (he : e ≤ e') :
    aux_sym_7087 y y' e' := fun X hX => (h X hX).trans he

theorem eq_of_nnreal_finset_lem_16 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • aux_sym_4518 s x = aux_sym_4518 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [aux_sym_10020.aux_sym_7451, ih]

theorem of_nnreal_lem_100 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : AuxNs234 f) (G : ∀ α, AuxStruct302 w (Γ α)) :
    aux_sym_7087 (AuxStruct302.smul c (aux_sym_254 f hf (AuxStruct302.aux_decl_151 G))) (aux_sym_254 f hf (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul c (G α))) 0 := by
  intro X _
  show dist (c • aux_sym_4518 Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (aux_sym_4518 Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [eq_of_nnreal_finset_lem_16, dist_self]

theorem of_nnreal_lem_342 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : AuxNs234 f) (z : Fin k → AuxStruct302 w Γ) :
    aux_sym_7087 (AuxNs207.aux_sym_5632 hν pt t R fun v => aux_sym_254 f hf (z v)) (aux_sym_254 f hf (AuxNs207.aux_sym_5632 hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

theorem aux_lem_6658 : AuxNs207.auxDef_4804 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem aux_le_lem_2138 (i : Fin 3) : ∀ u : ℤ, aux_sym_1160 i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [aux_sym_1160] at hu <;> subst hu <;> norm_num

end AuxNs1618

open AuxNs1618 in
theorem le_of_log_nnreal_lem_2 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {m k : ℕ}
    {q q' : ℕ} [NeZero q] [NeZero q'] {a : Φ → ℕ → ℝ → ℝ≥0} (hst : ∀ φ, AuxNs5949 sc.n (a φ))
    (ha : ∀ φ j μ, a φ j μ ≤ 1) (J : ∀ φ, w.AuxNs3805 sc q (a φ))
    (aux_sym_1068 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (aux_sym_5417 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q') {ϖ : ℝ≥0} (h_step_3930 : sc.T ≤ ϖ) (h_step_27148 : (ϖ : ℝ) ≤ sc.G)
    {R' R₁ : ℕ} (hR' : (ϖ : ℝ) * sc.G ^ 2 ≤ R') (hR₁ : Fintype.card Φ * R' ≤ R₁) :
    aux_sym_7087 (nnrealDef_221 ϖ R₁ fun v => aux_sym_86.aux_sym_201 (fun _ : Φ × Fin (m + 1) => q') v (aux_sym_8906 k v)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Φ × Fin (m + 1) => q) (aux_sym_8906 k v) fun α => J α.1))
      (aux_sym_254 (aux_sym_86.auxDef_13167 fun _ : Φ × Fin (m + 1) => q')
        (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : Φ × Fin (m + 1) => q'))
        (AuxStruct302.aux_decl_151 fun φ => zmodNnrealDef m k (J φ) q' ϖ R'))
      (aux_sym_7357.aux_decl_302 sc 6) ∧
    ∀ v : AuxNs269, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Φ × Fin (m + 1) => q') v (aux_sym_8906 k v)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Φ × Fin (m + 1) => q) (aux_sym_8906 k v) fun α => J α.1))) (R₁ / ϖ) (aux_sym_7357.aux_decl_302 sc 5) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  have h_step_47700 : (0 : ℝ) < ϖ := by linarith
  have h_step_38219 : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_step_47700
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_19795 : ∀ v : AuxNs269, ((aux_sym_4323 v : ℝ≥0) : ℝ) + m + ((aux_sym_8906 k v : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro v
    cases v <;> simp [aux_sym_4323, aux_sym_8906] <;> linarith
  have h_step_21261 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have h_step_10213 : R' ≤ R₁ := le_trans (Nat.le_mul_of_pos_left R' Fintype.card_pos) hR₁
  have hG' : sc.G ^ 2 ≤ (R' : ℝ) / ϖ := by
    rw [le_div_iff₀ h_step_47700, mul_comm]
    exact hR'
  have hG₁ : sc.G ^ 2 ≤ (R₁ : ℝ) / ϖ :=
    hG'.trans (div_le_div_of_nonneg_right (by exact_mod_cast h_step_10213) h_step_47700.le)
  refine ⟨?_, fun v aux_sym_6589 => AuxNs200.MeasureNnrealNs5.aux_lem_6665
    (aux_sym_86.of_log_nnreal_lem_12 (Q := fun _ : Φ × Fin (m + 1) => q) (Q' := fun _ : Φ × Fin (m + 1) => q') aux_sym_9897 v aux_sym_6589
      (aux_sym_8906 k v) (aux_sym_4323 v) (h_step_19795 v) (fun α => J α.1) (fun _ => hq') (fun _ => aux_sym_5417) hnm) hG₁⟩
  have hz : ∀ (i : Fin 3) (φ : Φ), AuxNs5581 (AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i))
      (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') (aux_sym_1160 i) (aux_sym_8906 k (aux_sym_1160 i))
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k (aux_sym_1160 i)) fun _ => J φ)))
      ((R' : ℝ) / ϖ) (aux_sym_7357.aux_decl_302 sc 5) := fun i φ =>
    AuxNs200.MeasureNnrealNs5.aux_lem_6665
      (aux_sym_86.of_log_nnreal_lem_12 (Q := fun _ : Unit × Fin (m + 1) => q) (Q' := fun _ : Unit × Fin (m + 1) => q') aux_sym_9897
        (aux_sym_1160 i) (aux_le_lem_2138 i) (aux_sym_8906 k (aux_sym_1160 i)) (aux_sym_4323 (aux_sym_1160 i)) (h_step_19795 _) (fun _ => J φ)
        (fun _ => hq') (fun _ => aux_sym_5417) h_step_21261) hG'
  have h1 : ∀ v : AuxNs269, aux_sym_7087
      (AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Φ × Fin (m + 1) => q') v (aux_sym_8906 k v)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Φ × Fin (m + 1) => q) (aux_sym_8906 k v) fun α => J α.1)))
      (aux_sym_254 (aux_sym_86.auxDef_13167 fun _ : Φ × Fin (m + 1) => q')
        (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : Φ × Fin (m + 1) => q'))
        (AuxStruct302.aux_decl_151 fun φ => AuxStruct302.smul (aux_sym_4323 v) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') v (aux_sym_8906 k v)
          (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k v) fun _ => J φ)))) 0 := by
    intro v
    have e1 := aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : Φ × Fin (m + 1) => q') v (aux_sym_8906 k v)
      (of_zmod_lem_51 (q := fun _ : Φ × Fin (m + 1) => q)
        (fun α => AuxStruct302.smul (((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + aux_sym_8906 k v) (J α.1).toAuxStruct96.toAuxStruct302))
    have e2 := aux_sym_86.of_zmod_nnreal_lem_60 (q := fun _ : Φ × Fin (m + 1) => q) (q' := fun _ : Φ × Fin (m + 1) => q') v
      (aux_sym_8906 k v) (fun φ => AuxStruct302.aux_decl_151 fun β : Unit × Fin (m + 1) =>
        AuxStruct302.smul (((m - (β.2 : ℕ) : ℕ) : ℝ≥0) + aux_sym_8906 k v) (J φ).toAuxStruct96.toAuxStruct302)
    have aux_sym_7858 := aux_sym_7087.smul (aux_sym_4323 v) (aux_lem_30807 e1 e2)
    have aux_sym_755 := aux_lem_30807 aux_sym_7858 (of_nnreal_lem_100 (aux_sym_4323 v) _ (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : Φ × Fin (m + 1) => q'))
      (fun φ => aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') v (aux_sym_8906 k v)
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k v) fun _ => J φ)))
    exact aux_lem_12792 aux_sym_755 (by simp)
  have s2 := aux_sym_7087.smul 3 (aux_sym_7087.aux_sym_5632 aux_sym_11033 aux_lem_6658 (by norm_num) h_step_38219 R₁ fun i => h1 (aux_sym_1160 i))
  have aux_sym_7098 := aux_sym_7087.smul 3 (of_nnreal_lem_342 aux_sym_11033 (1, 0) ϖ R₁ _
    (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : Φ × Fin (m + 1) => q'))
    fun i => AuxStruct302.aux_decl_151 fun φ => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') (aux_sym_1160 i)
      (aux_sym_8906 k (aux_sym_1160 i)) (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k (aux_sym_1160 i)) fun _ => J φ)))
  have aux_sym_9858 := aux_sym_7087.smul 3 (aux_sym_7087.aux_sym_254 (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : Φ × Fin (m + 1) => q'))
    (card_of_nnreal_lem_3 aux_sym_11033 aux_lem_6658 (by norm_num) h_step_38219 hR₁ _ fun i φ => hz i φ))
  have aux_sym_4813 := of_nnreal_lem_100 3 _ (AuxNs207.aux_lem_18682 (aux_sym_86.auxDef_13167 fun _ : Φ × Fin (m + 1) => q'))
    (fun φ => AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R' fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i))
      (aux_sym_86.aux_sym_201 (fun _ : Unit × Fin (m + 1) => q') (aux_sym_1160 i) (aux_sym_8906 k (aux_sym_1160 i))
        (aux_sym_86.zmodNnrealDef_29 (Q := fun _ : Unit × Fin (m + 1) => q) (aux_sym_8906 k (aux_sym_1160 i)) fun _ => J φ)))
  refine aux_lem_12792 (aux_lem_30807 (aux_lem_30807 (aux_lem_30807 s2 aux_sym_7098) aux_sym_9858) aux_sym_4813) ?_
  obtain ⟨aux_sym_7089, aux_sym_8407, -, -, -, -⟩ := aux_sym_86.AuxNs4733.aux_le_lem_1936 aux_sym_9897
  have h_step_18935 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by rw [aux_sym_86.AuxNs4733.aux_eq_lem_6541]; exact Real.rpow_nonneg (by linarith) _
  have h_step_7495 : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    rw [aux_sym_86.AuxNs4733.aux_eq_lem_6541, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hinv : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) h_step_3930
  have hC : (Fintype.card Φ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hnm
    exact_mod_cast Fintype.card_le_of_surjective Prod.fst fun φ => ⟨(φ, 0), rfl⟩
  have aux_sym_9176 : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have aux_sym_8999 : 0 ≤ 1 / (ϖ : ℝ) := by positivity
  have m1 : aux_sym_7357.aux_decl_302 sc 5 * Fintype.card Φ ≤ aux_sym_7357.aux_decl_302 sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC h_step_18935]
  have aux_sym_1112 : 1 / (ϖ : ℝ) * Fintype.card Φ ≤ aux_sym_7357.aux_decl_302 sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC aux_sym_8999, mul_le_mul_of_nonneg_right (hinv.trans h_step_7495)
      (le_trans zero_le_one (le_trans (by exact_mod_cast Fintype.card_pos) hC))]
  have aux_sym_8197 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := by rw [aux_sym_86.AuxNs4733.aux_eq_lem_6541]; exact Real.rpow_nonneg (by linarith) _
  have hd : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
  have hd' : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
  push_cast
  rw [hd, hd']
  nlinarith [hinv, aux_sym_8407]

end aux_sym_10207.aux_sym_142
