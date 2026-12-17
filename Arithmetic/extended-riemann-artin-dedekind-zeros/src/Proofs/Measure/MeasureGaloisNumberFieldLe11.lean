module

public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldLe65
public import Proofs.Measure.MeasureGaloisNumberFieldLe275
public import Proofs.Measure.MeasureGaloisNumberFieldLt8
public import Proofs.NumberField.NumberFieldIdealRingHomLe2
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFilterEnnrealLe7
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureEnnreal3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3630
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_alg_hom_finset_lem_3 (E : AuxNs3964 L) (f : AuxNs2220 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    algHomFinsetDef_5 E f A τ j ≤ f τ j := by
  unfold algHomFinsetDef_5
  split_ifs <;> omega

theorem le_of_alg_hom_finset_lem_5 (E : AuxNs3964 L) (f : AuxNs2220 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)}
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.aux_sym_134 (algHomFinsetDef_5 E f A) + E.aux_sym_134 (algHomDef_63 E f V) ≤ E.aux_sym_134 f := by
  unfold AuxNs3964.aux_sym_134 algHomDef_63 algHomFinsetDef_5
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · rw [Finset.mem_singleton] at h2
    exact absurd (h2.2 ▸ h1.2) hV
  all_goals omega

theorem aux_lem_12794 (E : AuxNs3964 L) {m r r' q : ℕ} (hr : r' ≤ r) (h : E.AuxNs421 m r q) : E.AuxNs421 m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem option_lem_6 (E : AuxNs3964 L) {q : ℕ} [NeZero q] {X : aux_sym_1797 → aux_sym_8728 E.w.D q} (hX : AuxNs2909 X) :
    E.auxDef_4480 (q := fun _ : Option Empty => q) (fun _ => X) := by
  let e : aux_sym_8728 E.w.D q ≃ (Option Empty → aux_sym_8728 E.w.D q) :=
    { toFun := fun x _ => x
      invFun := fun g => g none
      left_inv := fun _ => rfl
      right_inv := fun g => funext fun i => by
        cases i with
        | none => rfl
        | some x => exact x.elim }
  exact aux_sym_1069.aux_lem_17925 hX e

theorem finset_option_eq_lem : (Finset.univ : Finset (Option Empty)) = {none} := by
  ext i
  cases i with
  | none => exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
  | some x => exact x.elim

theorem option_eq_lem_11 (E : AuxNs3964 L) (a : aux_sym_4209 L) (q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 E.w.D q) :
    E.finsetDef_88 (fun _ : Option Empty => a) (fun _ => q) (fun _ => X) = E.ℛ.aux_sym_3555 a q X := by
  unfold AuxNs3964.finsetDef_88 aux_sym_4518
  rw [finset_option_eq_lem, Finset.toList_singleton]
  simp [aux_sym_10020.aux_sym_4274]

theorem aux_eq_zero_lem_1769 (E : AuxNs3964 L) {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} {X : aux_sym_1797 → aux_sym_8728 E.w.D q} (h1 : 1 ≤ m)
    (hn : m ≤ E.sc.n) (ha : aux_sym_4209.aux_sym_7508 E.g m a) (hq : aux_sym_7570 E.w E.sc m q) (hX : AuxNs2909 X) :
    (E.ℛ.aux_sym_3555 a q X).aux_sym_181 = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem aux_eq_lem_9842 (E : AuxNs3964 L) {y : E.w.W.M.F} (h : y.aux_sym_181 = 0) : y.aux_sym_2728 = y := by
  unfold aux_sym_6440.aux_sym_2728
  rw [h, neg_zero]
  exact aux_sym_6440.aux_eq_lem_6083 y

open Classical in
theorem dist_le_lem_197 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (v : AuxNs4072 L) (f : AuxNs2220 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q), 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 v) →
      (∀ τ j μ, E.aux_sym_8338 v τ j μ ≤ E.aux_sym_205 f τ j μ) → aux_sym_7570 E.w E.sc m q → E.AuxNs421 m (E.aux_sym_134 f) q → AuxNs2909 X →
      dist (E.aux_sym_74 (E.aux_sym_8338 v) q X) (aux_sym_4518 E.auxDef_252 fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) q X) ≤
        (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, hc₁⟩ := aux_sym_10207.AuxNs3964.matrix_card_le_lem_12 hH 0 (2 * k + 6)
  refine ⟨max c₁ (2 * k + 8), ?_⟩
  intro E hE m q _ v f X h_step_22576 h_step_38147 hmn hf hon hle hadm h_step_51285 hX
  have h_step_20940 : E.AuxNs149 c₁ := AuxNs3964.AuxNs149.mono (le_max_left _ _) hE
  have hcR : 2 * k + 8 ≤ E.aux_sym_2847 := le_trans (le_max_right _ _) hE.1
  have hc1 : 1 ≤ E.aux_sym_2847 := by omega
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ aux_sym_1266 (by omega : 2 * k + 8 ≠ 0))
      (le_trans (pow_le_pow_right₀ aux_sym_1266 (le_max_right c₁ (2 * k + 8))) hE.2.1)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (E.Z ^ (k + 3))⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_1266)
  have hx2 : x ^ 2 = (E.Z ^ (2 * k + 6))⁻¹ := by
    rw [hx, inv_pow, ← pow_mul]
    ring_nf
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ x ^ 2 := by
    rw [hx2]
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.aux_sym_7415.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 6 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
            (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h_step_1054.le hZT _)
  have h_step_32598 : ∀ a : aux_sym_4209 L, aux_sym_4209.aux_sym_7508 E.g m a → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a :=
    fun a ha => ⟨h_step_22576, hmn, E.g, E.aux_sym_7415, E.fld_2971, ha⟩
  have h_step_43329 : ∀ s, aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (algHomFinsetDef_9 E v s)) := fun s => of_alg_hom_finset_lem_7 E hon s
  have h_step_52255 : ∀ V, aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (E.algHomDef_92 v V)) := by
    intro V
    rw [← eq_of_alg_hom_lem_198]
    exact of_alg_hom_finset_lem_7 E hon {V}
  have step : ∀ (s : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ s → ∀ Y : E.S.R.F,
      dist (E.aux_sym_74 (E.aux_sym_8338 (algHomFinsetDef_9 E v (insert V s))) q X) (E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) q X ⊞₂ Y) ≤
        3 * x + dist (E.aux_sym_74 (E.aux_sym_8338 (algHomFinsetDef_9 E v s)) q X) Y := by
    intro s V hV Y
    have hab : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (algHomFinsetDef_9 E v s) + E.aux_sym_8338 (E.algHomDef_92 v V)) := by
      rw [← eq_of_alg_hom_finset_lem_4 E v hV]
      exact h_step_43329 _
    rw [eq_of_alg_hom_finset_lem_4 E v hV]
    set a := E.aux_sym_8338 (algHomFinsetDef_9 E v s) with h_step_6211
    set b := E.aux_sym_8338 (E.algHomDef_92 v V) with h_step_42297
    have hA : aux_sym_4209.aux_sym_7508 E.g m a := h_step_43329 s
    have hB : aux_sym_4209.aux_sym_7508 E.g m b := h_step_52255 V
    set aux_sym_7712 := E.ℛ.aux_sym_3555 a q X with hya
    set yb := E.ℛ.aux_sym_3555 b q X with hyb
    have h1 : dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 (a + b) q X)) (E.S.aux_sym_27 (aux_sym_7712 ⊞₂ yb)) ≤ x := by
      refine le_trans (E.S.res.dist_le_lem_162 _ _) ?_
      refine le_trans (AuxNs205.MeasureGaloisNs60.dist_le_lem_327 E.ℛ hc1 (h_step_32598 a hA) (h_step_32598 b hB) (h_step_32598 _ hab) hadm hX) ?_
      nlinarith
    have hca : aux_sym_7712.aux_sym_2728 = aux_sym_7712 := aux_eq_lem_9842 E (aux_eq_zero_lem_1769 E h_step_22576 hmn hA hadm hX)
    have hcb : yb.aux_sym_2728 = yb := aux_eq_lem_9842 E (aux_eq_zero_lem_1769 E h_step_22576 hmn hB hadm hX)
    have h_step_47745 : (E.S.res.auxDef_6224 aux_sym_7712).aux_sym_2728 = E.S.res.auxDef_6224 aux_sym_7712 := by rw [← E.S.res.aux_eq_lem_12875, hca]
    have h_step_3604 : (E.S.res.auxDef_6224 yb).aux_sym_2728 = E.S.res.auxDef_6224 yb := by rw [← E.S.res.aux_eq_lem_12875, hcb]
    have aux_sym_903 : dist (E.S.aux_sym_27 (aux_sym_7712 ⊞₂ yb)) (E.S.aux_sym_27 aux_sym_7712 ⊞₂ E.S.aux_sym_27 yb) ^ 2 ≤
        2 * (aux_sym_6129 (E.S.aux_sym_27 aux_sym_7712) (E.S.aux_sym_27 yb) - aux_sym_6129 aux_sym_7712 yb) := by
      have h := aux_sym_10207.AuxNs2966.dist_le_lem_94 E.S.res aux_sym_7712 yb
      rw [h_step_47745, h_step_3604, hca, hcb] at h
      exact h
    have hneg : -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 aux_sym_7712 yb :=
      AuxNs205.AuxNs6105.aux_le_lem_4226 E.ℛ hc1 (h_step_32598 a hA) (h_step_32598 b hB) hadm hadm hX hX
    have h_step_25190 := le_of_alg_hom_finset_lem_5 E f hV
    have h_step_52626 : ((E.aux_sym_134 (algHomFinsetDef_5 E f s) + E.aux_sym_134 (algHomDef_63 E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      have h3 := aux_le_lem_8173 E h_step_38147 hf
      have h4 : ((E.aux_sym_134 (algHomFinsetDef_5 E f s) + E.aux_sym_134 (algHomDef_63 E f V) : ℕ) : ℝ) ≤ (E.aux_sym_134 f : ℝ) := by
        exact_mod_cast h_step_25190
      have h5 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
      linarith
    have aux_sym_4289 : E.AuxNs421 m (E.aux_sym_134 (algHomFinsetDef_5 E f s) + E.aux_sym_134 (algHomDef_63 E f V)) q := aux_lem_12794 E h_step_25190 h_step_51285
    have aux_sym_5952 := option_lem_6 E hX
    have hpr : ∀ i : Option Empty,
        aux_sym_297 (fun ω => E.aux_sym_81 (E.aux_sym_134 (algHomFinsetDef_5 E f s) + E.aux_sym_134 (algHomDef_63 E f V)) ((fun _ => X) i) ω ≠
          E.matrixSumDef_18 1 (E.aux_sym_134 (algHomFinsetDef_5 E f s) + E.aux_sym_134 (algHomDef_63 E f V)) (q := fun _ => q) (fun _ => X) i ω) ≤
          E.sc.τ / 16 := by
      intro i
      rw [aux_sym_1069.aux_eq_zero_lem_86]
      · have := E.sc.aux_sym_3445
        positivity
      · intro ω h
        apply h
        cases i with
        | none =>
          simp only [AuxNs3964.matrixSumDef_18, finset_option_eq_lem, Finset.sum_singleton, Matrix.one_apply_eq, one_smul]
        | some x => exact x.elim
    have h_step_1953 : ∀ (i : Option Empty) τ j μ', (fun _ : Option Empty => b) i τ j μ' ≤ E.aux_sym_205 (algHomDef_63 E f V) τ j μ' := by
      intro _ τ j μ'
      simp only [h_step_42297]
      rw [← eq_of_alg_hom_lem_198]
      exact le_of_alg_hom_finset_lem E hle {V} τ j μ'
    have ho := hc₁ E h_step_20940 (μ := Empty) m (algHomFinsetDef_5 E f s) (algHomDef_63 E f V) (fun _ => a) (fun _ => b) 1
      (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) h_step_22576 h_step_38147 hmn
      (fun τ j => (le_of_alg_hom_finset_lem_3 E f s τ j).trans (hf τ j)) (fun τ j => (le_of_alg_hom_finset_lem_3 E f {V} τ j).trans (hf τ j))
      (of_alg_hom_finset_lem_5 E f f hV) h_step_52626 (fun _ => ⟨h_step_22576, hmn, h_step_38147, hA, hadm⟩) (fun _ => ⟨h_step_22576, hmn, h_step_38147, hB, hadm⟩)
      (fun _ => le_of_alg_hom_finset_lem E hle s) h_step_1953 (fun _ => aux_sym_4289) (fun _ => aux_sym_4289) aux_sym_5952 aux_sym_5952 hpr
    rw [option_eq_lem_11, option_eq_lem_11, ← hx2] at ho
    have h2 : dist (E.S.aux_sym_27 (aux_sym_7712 ⊞₂ yb)) (E.S.aux_sym_27 aux_sym_7712 ⊞₂ E.S.aux_sym_27 yb) ≤ 2 * x := by
      have hd := dist_nonneg (x := E.S.aux_sym_27 (aux_sym_7712 ⊞₂ yb)) (y := E.S.aux_sym_27 aux_sym_7712 ⊞₂ E.S.aux_sym_27 yb)
      nlinarith
    have h3 : dist (E.S.aux_sym_27 aux_sym_7712 ⊞₂ E.S.aux_sym_27 yb) (E.S.aux_sym_27 yb ⊞₂ Y) ≤ dist (E.S.aux_sym_27 aux_sym_7712) Y := by
      rw [aux_sym_10020.aux_sym_7494 (E.S.aux_sym_27 yb) Y]
      have h := aux_sym_10020.dist_lem_19 (E.S.aux_sym_27 aux_sym_7712) (E.S.aux_sym_27 yb) Y (E.S.aux_sym_27 yb)
      rw [dist_self, add_zero] at h
      exact h
    have h4 := dist_triangle4 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 (a + b) q X)) (E.S.aux_sym_27 (aux_sym_7712 ⊞₂ yb))
      (E.S.aux_sym_27 aux_sym_7712 ⊞₂ E.S.aux_sym_27 yb) (E.S.aux_sym_27 yb ⊞₂ Y)
    show dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 (a + b) q X)) (E.S.aux_sym_27 yb ⊞₂ Y) ≤ 3 * x + dist (E.S.aux_sym_27 aux_sym_7712) Y
    linarith
  have key : ∀ l : List ((L ≃ₐ[ℚ] L) × ℕ), l.Nodup →
      dist (E.aux_sym_74 (E.aux_sym_8338 (algHomFinsetDef_9 E v l.toFinset)) q X)
          ((l.map fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) q X).foldr (· ⊞₂ ·) 0) ≤
        l.length * (3 * x) := by
    intro l
    induction l with
    | nil =>
      intro _
      have h0 : E.aux_sym_8338 (algHomFinsetDef_9 E v (([] : List ((L ≃ₐ[ℚ] L) × ℕ)).toFinset)) = 0 := by
        funext τ j μ
        simp [AuxNs3964.aux_sym_8338, algHomFinsetDef_9]
      rw [h0]
      show dist (E.S.res.auxDef_6224 (E.ℛ.aux_sym_3555 0 q X)) 0 ≤ _
      rw [E.ℛ.zero q X]
      have h := (E.S.res.aux_eq_lem_3563 0).2
      unfold aux_sym_10020.aux_sym_2804 at h
      rw [h]
      simp
    | cons V t ih =>
      intro hl
      rw [List.nodup_cons] at hl
      have hV : V ∉ t.toFinset := by simpa using hl.1
      have hs := step t.toFinset V hV ((t.map fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) q X).foldr (· ⊞₂ ·) 0)
      have hi := ih hl.2
      simp only [List.toFinset_cons, List.map_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key E.auxDef_252.toList E.auxDef_252.nodup_toList
  rw [Finset.toList_toFinset, aux_eq_lem_12629, Finset.length_toList] at hfin
  have hcard := card_le_lem_215 E
  have h_step_30417 : dist (E.aux_sym_74 (E.aux_sym_8338 v) q X) (aux_sym_4518 E.auxDef_252 fun V => E.aux_sym_74 (E.aux_sym_8338 (E.algHomDef_92 v V)) q X) ≤
      E.Z ^ 2 * (3 * x) :=
    le_trans hfin (mul_le_mul_of_nonneg_right hcard (by positivity))
  refine le_trans h_step_30417 ?_
  have h_step_45489 : 0 < E.Z ^ k := by positivity
  have heq : E.Z ^ 2 * (3 * x) = 3 / E.Z * (E.Z ^ k)⁻¹ := by
    rw [hx, pow_add]
    field_simp
  rw [heq]
  have h_step_41699 : 3 / E.Z ≤ 1 := by
    rw [div_le_one h_step_1054]
    linarith [E.aux_sym_5516]
  calc 3 / E.Z * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h_step_41699 (by positivity)
    _ = (E.Z ^ k)⁻¹ := one_mul _

end aux_sym_10207.AuxNs3964.AuxNs3630

end

