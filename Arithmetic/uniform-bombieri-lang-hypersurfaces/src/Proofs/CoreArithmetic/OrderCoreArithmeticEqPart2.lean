import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

open Equiv

variable {d : ℕ}

private lemma core_arithmetic_eq_lem_5416 (i : Fin d) : gen i * gen i = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma core_arithmetic_mem_lem_820 (i : Fin d) (g : CoreArithmeticNs212 d) : gen i * (gen i * g) = g := by
  rw [← mul_assoc, core_arithmetic_eq_lem_5416, one_mul]

private lemma core_arithmetic_eq_lem_11158 (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (core_arithmetic_eq_lem_5416 i)

private lemma core_arithmetic_ne_lem_70 : abs_sum_exists_of_deg_lem ([] : List (Fin d)) = 1 := rfl

private lemma matrix_linear_prop_lem_332 (x : Fin d) (l : List (Fin d)) : abs_sum_exists_of_deg_lem (x :: l) = gen x * abs_sum_exists_of_deg_lem l := by
  simp [abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_eq_lem_20256 (l l' : List (Fin d)) : abs_sum_exists_of_deg_lem (l ++ l') = abs_sum_exists_of_deg_lem l * abs_sum_exists_of_deg_lem l' := by
  simp [abs_sum_exists_of_deg_lem]

private def coreArithmeticDef_2736 (f : Fin d → CoreArithmeticNs212 d) (hf : ∀ i, f i * f i = 1) : CoreArithmeticNs212 d →* CoreArithmeticNs212 d :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private lemma core_arithmetic_eq_lem_14498 (f : Fin d → CoreArithmeticNs212 d) (hf : ∀ i, f i * f i = 1) (i : Fin d) :
    coreArithmeticDef_2736 f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private lemma inj_eq_of_mvpoly_poly_lem {φ ψ : CoreArithmeticNs212 d →* CoreArithmeticNs212 d} (h : ∀ i, φ (gen i) = ψ (gen i)) : φ = ψ :=
  PresentedGroup.ext h

private lemma core_arithmetic_eq_lem_7902 (φ : MulAut (CoreArithmeticNs212 d)) (l : List (Fin d)) (h : ∀ x ∈ l, φ (gen x) = gen x) :
    φ (abs_sum_exists_of_deg_lem l) = abs_sum_exists_of_deg_lem l := by
  induction l with
  | nil => simp [core_arithmetic_ne_lem_70]
  | cons x l ih =>
    rw [matrix_linear_prop_lem_332, map_mul, h x (by simp), ih fun y hy => h y (by simp [hy])]

private lemma core_arithmetic_lt_lem_588 {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∃ l₁ l₂ : List (Fin d), List.finRange d = l₁ ++ a :: b :: l₂ ∧ (∀ x ∈ l₁, x < a) ∧
      ∀ y ∈ l₂, b < y := by
  have hb := b.isLt
  obtain ⟨l₁, l₂, e⟩ : ∃ l₁ l₂, List.finRange d = l₁ ++ a :: b :: l₂ := by
    have e := (List.take_append_drop a (List.finRange d)).symm
    rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega),
      List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega)] at e
    have h₁ : (List.finRange d)[(a : ℕ)]'(by simp only [List.length_finRange]; omega) = a :=
      Fin.ext (by simp)
    have h₂ : (List.finRange d)[(a : ℕ) + 1]'(by simp only [List.length_finRange]; omega) = b :=
      Fin.ext (by simp [hab])
    simp only [h₁, h₂] at e
    exact ⟨_, _, e⟩
  have hp := List.pairwise_lt_finRange d
  rw [e] at hp
  simp only [List.pairwise_append, List.pairwise_cons] at hp
  exact ⟨l₁, l₂, e, fun x hx => hp.2.2 x hx a (by simp), fun y hy => hp.2.1.2.1 y hy⟩

private def coreArithmeticDef_2706 (a b i : Fin d) : CoreArithmeticNs212 d :=
  if i = a then gen b else if i = b then gen b * gen a * gen b else gen i

private def coreArithmeticDef_1252 (a b i : Fin d) : CoreArithmeticNs212 d :=
  if i = a then gen a * gen b * gen a else if i = b then gen a else gen i

private lemma core_arithmetic_eq_lem_17224 (x y : Fin d) : gen x * gen y * gen x * (gen x * gen y * gen x) = 1 := by
  simp only [mul_assoc, core_arithmetic_mem_lem_820, core_arithmetic_eq_lem_5416]

private lemma core_arithmetic_eq_lem_24880 (a b i : Fin d) :
    coreArithmeticDef_2706 a b i * coreArithmeticDef_2706 a b i = 1 := by
  unfold coreArithmeticDef_2706; split_ifs <;> simp only [core_arithmetic_eq_lem_5416, core_arithmetic_eq_lem_17224]

private lemma core_arithmetic_eq_lem_14414 (a b i : Fin d) :
    coreArithmeticDef_1252 a b i * coreArithmeticDef_1252 a b i = 1 := by
  unfold coreArithmeticDef_1252; split_ifs <;> simp only [core_arithmetic_eq_lem_5416, core_arithmetic_eq_lem_17224]

private lemma core_arithmetic_ne_lem_234 {a b : Fin d} (hab : (b : ℕ) = a + 1) : a ≠ b := fun h => by
  rw [h] at hab; omega

private lemma core_arithmetic_exists_lem_1306 {a b : Fin d} (hab : (b : ℕ) = a + 1) : a < b :=
  Fin.lt_def.2 (by omega)

private lemma core_arithmetic_exists_lem_1120 {a b : Fin d} (hab : (b : ℕ) = a + 1) : ∃ φ, IsCoreArithmeticEqPred504 a b φ := by
  have coeff_ne_zero_of_val_lem := core_arithmetic_ne_lem_234 hab
  let f := coreArithmeticDef_2736 (coreArithmeticDef_2706 a b) (core_arithmetic_eq_lem_24880 a b)
  let g := coreArithmeticDef_2736 (coreArithmeticDef_1252 a b) (core_arithmetic_eq_lem_14414 a b)
  have hf : ∀ i, f (gen i) = coreArithmeticDef_2706 a b i := core_arithmetic_eq_lem_14498 _ _
  have hg : ∀ i, g (gen i) = coreArithmeticDef_1252 a b i := core_arithmetic_eq_lem_14498 _ _
  have hgf : g.comp f = MonoidHom.id _ := inj_eq_of_mvpoly_poly_lem fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hf, coreArithmeticDef_2706]
    split_ifs with h₁ h₂
    · simp [hg, coreArithmeticDef_1252, coeff_ne_zero_of_val_lem.symm, h₁]
    · simp [hg, coreArithmeticDef_1252, coeff_ne_zero_of_val_lem.symm, h₂, mul_assoc, core_arithmetic_mem_lem_820, core_arithmetic_eq_lem_5416]
    · simp [hg, coreArithmeticDef_1252, h₁, h₂]
  have hfg : f.comp g = MonoidHom.id _ := inj_eq_of_mvpoly_poly_lem fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hg, coreArithmeticDef_1252]
    split_ifs with h₁ h₂
    · simp [hf, coreArithmeticDef_2706, coeff_ne_zero_of_val_lem.symm, h₁, mul_assoc, core_arithmetic_mem_lem_820, core_arithmetic_eq_lem_5416]
    · simp [hf, coreArithmeticDef_2706, h₂]
    · simp [hf, coreArithmeticDef_2706, h₁, h₂]
  refine ⟨f.toMulEquiv g hgf hfg, hab, ?_, ?_, ?_⟩
  · show f (gen a) = _
    simp [hf, coreArithmeticDef_2706]
  · show f (gen b) = _
    simp [hf, coreArithmeticDef_2706, coeff_ne_zero_of_val_lem.symm]
  · intro i h₁ h₂
    show f (gen i) = _
    simp [hf, coreArithmeticDef_2706, h₁, h₂]

private lemma core_arithmetic_mem_lem_288 {l₁ l₂ : List (Fin d)} {a b : Fin d}
    (e : List.finRange d = l₁ ++ a :: b :: l₂) (P : Finset (Fin d)) :
    coreArithmeticDef_36 P = abs_sum_exists_of_deg_lem (l₁.filter (· ∈ P)) *
      ((if a ∈ P then gen a else 1) * ((if b ∈ P then gen b else 1) * abs_sum_exists_of_deg_lem (l₂.filter (· ∈ P)))) := by
  rw [coreArithmeticDef_36, e, List.filter_append, core_arithmetic_eq_lem_20256, List.filter_cons, List.filter_cons]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [ha, hb, matrix_linear_prop_lem_332]

private lemma core_arithmetic_iff_lem_62 {a b x : Fin d} {P : Finset (Fin d)} :
    x ∈ P.map (swap a b).toEmbedding ↔ swap a b x ∈ P := by
  simp [Finset.mem_map_equiv]

private lemma core_arithmetic_eq_lem_19942 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (CoreArithmeticNs212 d)}
    (hφ : IsCoreArithmeticEqPred504 a b φ) (P : Finset (Fin d)) (hP : b ∈ P → a ∈ P) :
    φ (coreArithmeticDef_36 P) = coreArithmeticDef_36 (P.map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := core_arithmetic_lt_lem_588 hab
  have hlt := core_arithmetic_exists_lem_1306 hab
  have val_fld_1588 : ∀ x ∈ l₁, x ≠ a ∧ x ≠ b := fun x hx => ⟨(h₁ x hx).ne, ((h₁ x hx).trans hlt).ne⟩
  have val_fld_186 : ∀ y ∈ l₂, y ≠ a ∧ y ≠ b := fun y hy => ⟨(hlt.trans (h₂ y hy)).ne', (h₂ y hy).ne'⟩
  have fix : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) → ∀ Q : Finset (Fin d),
      φ (abs_sum_exists_of_deg_lem (l.filter (· ∈ Q))) = abs_sum_exists_of_deg_lem (l.filter (· ∈ Q)) := fun l hl Q =>
    core_arithmetic_eq_lem_7902 φ _ fun x hx => hφ.2.2.2 x (hl x (List.mem_of_mem_filter hx)).1
      (hl x (List.mem_of_mem_filter hx)).2
  have statement_type_bridge : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) →
      l.filter (· ∈ P.map (swap a b).toEmbedding) = l.filter (· ∈ P) := fun l hl =>
    List.filter_congr fun x hx => by
      simp [swap_apply_of_ne_of_ne (hl x hx).1 (hl x hx).2]
  rw [core_arithmetic_mem_lem_288 e, core_arithmetic_mem_lem_288 e, map_mul, map_mul, map_mul, fix l₁ val_fld_1588,
    fix l₂ val_fld_186, statement_type_bridge l₁ val_fld_1588, statement_type_bridge l₂ val_fld_186]
  simp only [core_arithmetic_iff_lem_62, swap_apply_left, swap_apply_right]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · simp [ha, hb, hφ.2.1, hφ.2.2.1, mul_assoc, core_arithmetic_mem_lem_820]
  · simp [ha, hb, hφ.2.1]
  · exact absurd (hP hb) ha
  · simp [ha, hb]

private lemma core_arithmetic_eq_lem_18262 (a b : Fin d) (π : Perm (Fin d)) (q : Fin d) :
    (swap a b * π)⁻¹ q = π⁻¹ (swap a b q) := by
  rw [mul_inv_rev, swap_inv, Perm.mul_apply]

private lemma core_arithmetic_iff_lem_274 {a b c q : Fin d} (hab : (b : ℕ) = a + 1) (hc : c ≠ b)
    (hq : ¬(c = a ∧ q = a)) : swap a b c < q ↔ c < swap a b q := by
  rw [swap_apply_def, swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, ← Fin.val_inj, not_and] at * <;> omega

private lemma abs_lt_lem_344 {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p ≠ b) :
    ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, core_arithmetic_iff_lem_62, Perm.mul_apply,
    core_arithmetic_eq_lem_18262]
  refine and_congr_left fun hq => core_arithmetic_iff_lem_274 hab hp fun h => ?_
  have hpa : p = π⁻¹ a := by rw [← h.1]; simp
  rw [h.2, swap_apply_left, hpa] at hq
  exact lt_asymm hπ hq

private lemma abs_lt_lem_128 {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p = b) :
    coreArithmeticDef_36 ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      gen b * coreArithmeticDef_36 (({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := core_arithmetic_lt_lem_588 hab
  have hlt := core_arithmetic_exists_lem_1306 hab
  have hpb : p = π⁻¹ b := by rw [← hp]; simp
  have hap : π⁻¹ a < p := hpb ▸ hπ
  rw [core_arithmetic_mem_lem_288 e, core_arithmetic_mem_lem_288 e]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, core_arithmetic_iff_lem_62, Perm.mul_apply,
    core_arithmetic_eq_lem_18262, hp, swap_apply_left, swap_apply_right, lt_irrefl, false_and, ite_false,
    hlt.not_gt, ← hpb, hap, hlt, and_self, ite_true, one_mul]
  have e₁ : l₁.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => ((h₁ x hx).not_gt (of_decide_eq_true h).1)
  have e₂ : l₁.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => by
      rw [swap_apply_of_ne_of_ne (h₁ x hx).ne ((h₁ x hx).trans hlt).ne] at h
      exact ((h₁ x hx).trans hlt).not_gt (of_decide_eq_true h).1
  have e₃ : l₂.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) =
      l₂.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) :=
    List.filter_congr fun y hy => by
      rw [swap_apply_of_ne_of_ne (hlt.trans (h₂ y hy)).ne' (h₂ y hy).ne']
      simp [h₂ y hy, hlt.trans (h₂ y hy)]
  rw [e₁, e₂, e₃, core_arithmetic_ne_lem_70, one_mul, one_mul]

private lemma core_arithmetic_prop_lem_2304 {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (CoreArithmeticNs212 d)}
    (hφ : IsCoreArithmeticEqPred504 a b φ) {π : Perm (Fin d)} {ψ : MulAut (CoreArithmeticNs212 d)} (hπ : π⁻¹ a < π⁻¹ b)
    (hψ : ConvexMeasureNs256 π ψ) : ConvexMeasureNs256 (swap a b * π) (φ * ψ) := by
  intro p
  have hS : b ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) →
      a ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h₁, h₂⟩
    have h₃ := hπ.trans h₂
    have hpa : π p ≠ a := fun h => by
      rw [← h] at h₃; simp at h₃
    refine ⟨?_, h₃⟩
    have := Fin.val_ne_of_ne hpa
    rw [Fin.lt_def] at h₁ ⊢
    omega
  rw [MulAut.mul_apply, hψ p, map_mul, map_mul, map_inv, core_arithmetic_eq_lem_19942 hab hφ _ hS]
  by_cases hp : π p = b
  · rw [abs_lt_lem_128 hab hπ hp, Perm.mul_apply, hp, swap_apply_right, hφ.2.2.1, mul_inv_rev,
      core_arithmetic_eq_lem_11158]
    simp only [mul_assoc]
  · rw [abs_lt_lem_344 hab hπ hp, Perm.mul_apply]
    by_cases ha : π p = a
    · rw [ha, swap_apply_left, hφ.2.1]
    · rw [swap_apply_of_ne_of_ne ha hp, hφ.2.2.2 _ ha hp]

theorem core_arithmetic_eq_lem_9056 : IsCoreArithmeticExistsPred336 := fun _ _ _ =>
  ⟨core_arithmetic_exists_lem_1120, fun _ hφ => ⟨core_arithmetic_eq_lem_19942 hφ.1 hφ, fun _ _ hπ hψ => core_arithmetic_prop_lem_2304 hφ.1 hφ hπ hψ⟩⟩

end Arithmetic2.MilnorWood.Order
