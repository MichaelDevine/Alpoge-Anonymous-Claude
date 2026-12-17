import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs96

namespace IntermediateFieldDerivationNs18

open AuxNs6291 Filter Polynomial

section aux_sym_8606

variable {I : Type} (L : Filter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (Φ : ∀ i, F₀ → F i) (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i))

def aux_sym_8606 (f : F₀) : Prop := ∀ᶠ i in L, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

variable {L Φ} (hΦ : AuxNs5148 L Φ)
include hΦ

theorem aux_lem_2297 {a b : F₀} (ha : aux_sym_8606 L Φ X₀ D a) (hb : aux_sym_8606 L Φ X₀ D b) : aux_sym_8606 L Φ X₀ D (a + b) := by
  filter_upwards [ha, hb, hΦ.add a b, hΦ.add (X₀.D a) (X₀.D b)] with i h1 h2 h3 h4
  rw [h3, map_add, h1, h2, map_add X₀.D, h4]
  ring

theorem aux_lem_25030 {a b : F₀} (ha : aux_sym_8606 L Φ X₀ D a) (hb : aux_sym_8606 L Φ X₀ D b) : aux_sym_8606 L Φ X₀ D (a * b) := by
  filter_upwards [ha, hb, hΦ.mul a b, hΦ.add (a * X₀.D b) (b * X₀.D a), hΦ.mul a (X₀.D b),
    hΦ.mul b (X₀.D a)] with i h1 h2 h3 h4 h5 aux_sym_10106
  rw [h3, Derivation.leibniz, Derivation.leibniz X₀.D, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    h4, h5, aux_sym_10106, h1, h2]
  ring

theorem aux_lem_28707 {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) (c : k₀) :
    aux_sym_8606 L Φ X₀ D (algebraMap k₀ F₀ c) := by
  filter_upwards [hc c, hΦ.aux_sym_256] with i h1 h2
  rw [h1, Derivation.map_algebraMap, Derivation.map_algebraMap, h2, zero_mul]

theorem aux_lem_5295 : aux_sym_8606 L Φ X₀ D X₀.x := by
  filter_upwards [hΦ.one] with i h1
  rw [X₀.hD, h1, one_mul]

theorem eventually_sum_eq_of_finset_lem_3 (s : Finset ℕ) (g : ℕ → F₀) (f : F₀) :
    ∀ᶠ i in L, Φ i (∑ j ∈ s, g j * f ^ j) = ∑ j ∈ s, Φ i (g j) * Φ i f ^ j := by
  filter_upwards [hΦ.sum_lem_6 s g fun j => f ^ j, (eventually_all_finset s).mpr fun j _ => hΦ.pow f j]
    with i h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun j hj => by rw [h2 j hj]

theorem of_finset_sum_lem_17 (s : Finset ℕ) (c : ℕ → F₀) (f : F₀) (hc : ∀ j ∈ s, aux_sym_8606 L Φ X₀ D (c j))
    (h0 : ∑ j ∈ s, c j * f ^ j = 0) (h1 : ∑ j ∈ s, c j * j * f ^ (j - 1) ≠ 0) : aux_sym_8606 L Φ X₀ D f := by
  set A := ∑ j ∈ s, c j * j * f ^ (j - 1) with hA
  set B := ∑ j ∈ s, X₀.D (c j) * f ^ j with hB
  have hD : B + A * X₀.D f = 0 := by
    calc B + A * X₀.D f = ∑ j ∈ s, (X₀.D (c j) * f ^ j + c j * j * f ^ (j - 1) * X₀.D f) := by
          rw [hA, hB, Finset.sum_mul, ← Finset.sum_add_distrib]
      _ = ∑ j ∈ s, X₀.D (c j * f ^ j) := Finset.sum_congr rfl fun j _ => by
          rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
          ring
      _ = 0 := by rw [← map_sum, h0, map_zero]
  filter_upwards [hΦ.aux_sym_356 h1, (eventually_all_finset s).mpr hc, eventually_sum_eq_of_finset_lem_3 hΦ s c f, hΦ.aux_sym_256,
    eventually_sum_eq_of_finset_lem_3 hΦ s (fun j => X₀.D (c j)) f, hΦ.add B (A * X₀.D f), hΦ.mul A (X₀.D f),
    hΦ.sum_lem_6 s (fun j => c j * j) fun j => f ^ (j - 1),
    (eventually_all_finset s).mpr fun j _ => hΦ.mul (c j) (j : F₀),
    (eventually_all_finset s).mpr fun j _ => hΦ.natCast j,
    (eventually_all_finset s).mpr fun j _ => hΦ.pow f (j - 1)] with i e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197 h_step_33036 aux_sym_8291 aux_sym_1340 aux_sym_10327 h_step_19138
  have aux_sym_6612 : ∑ j ∈ s, Φ i (c j) * Φ i f ^ j = 0 := by rw [← aux_sym_7858, h0, aux_sym_755]
  have r1 := congrArg (D i) aux_sym_6612
  rw [map_sum, map_zero] at r1
  have r2 : ∑ j ∈ s, D i (Φ i (c j) * Φ i f ^ j) =
      Φ i B * D i (Φ i X₀.x) + Φ i A * D i (Φ i f) := by
    rw [aux_sym_6595, hA, aux_sym_8291, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      e2 j hj, aux_sym_1340 j hj, aux_sym_10327 j hj, h_step_19138 j hj]
    ring
  have aux_sym_1252 : Φ i B + Φ i A * Φ i (X₀.D f) = 0 := by rw [← h_step_33036, ← aux_sym_8197, hD, aux_sym_755]
  rw [r2] at r1
  apply mul_left_cancel₀ e1
  have : Φ i B = -(Φ i A * Φ i (X₀.D f)) := eq_neg_of_add_eq_zero_left aux_sym_1252
  rw [this] at r1
  linear_combination r1

theorem aux_lem_19176 {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) {a : F₀}
    (ha : aux_sym_8606 L Φ X₀ D a) : aux_sym_8606 L Φ X₀ D a⁻¹ := by
  by_cases h : a = 0
  · simpa [h] using aux_lem_28707 X₀ D hΦ hc 0
  · refine of_finset_sum_lem_17 X₀ D hΦ (Finset.range 2) (fun j => if j = 0 then -1 else a) a⁻¹ (fun j _ => ?_) ?_ ?_
    · split_ifs
      · simpa using aux_lem_28707 X₀ D hΦ hc (-1)
      · exact ha
    · simp [Finset.sum_range_succ, mul_inv_cancel₀ h]
    · simpa [Finset.sum_range_succ] using h

def intermediateFieldAlgHomEventuallyDef {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) :
    IntermediateField k₀ F₀ where
  carrier := {f | aux_sym_8606 L Φ X₀ D f}
  mul_mem' := aux_lem_25030 X₀ D hΦ
  one_mem' := by simpa using aux_lem_28707 X₀ D hΦ hc 1
  add_mem' := aux_lem_2297 X₀ D hΦ
  zero_mem' := by simpa using aux_lem_28707 X₀ D hΦ hc 0
  algebraMap_mem' := aux_lem_28707 X₀ D hΦ hc
  inv_mem' _ ha := aux_lem_19176 X₀ D hΦ hc ha

theorem aux_lem_3782 [AuxNs699 k₀ F₀] (hP : intermediateFieldFinrankAlgHomDef_3) {φ : I → k₀ → k}
    (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) (f : F₀) :
    aux_sym_8606 L Φ X₀ D f := by
  have hx : ∀ c : k₀, X₀.x ≠ algebraMap k₀ F₀ c := fun c h => by
    have h1 := X₀.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have := (hP k₀ F₀ X₀.x hx).1
  have hK : IntermediateField.adjoin k₀ {X₀.x} ≤ intermediateFieldAlgHomEventuallyDef X₀ D hΦ hc :=
    IntermediateField.adjoin_simple_le_iff.mpr (aux_lem_5295 X₀ D hΦ)
  have hint : IsIntegral (IntermediateField.adjoin k₀ {X₀.x}) f := IsIntegral.of_finite _ f
  have : CharZero k₀ := AuxNs699.fld_2218 (F := F₀)
  have : CharZero F₀ := (RingHom.charZero_iff (algebraMap k₀ F₀).injective).mp inferInstance
  have : CharZero (IntermediateField.adjoin k₀ {X₀.x}) :=
    (RingHom.charZero_iff (algebraMap (IntermediateField.adjoin k₀ {X₀.x}) F₀).injective).mpr inferInstance
  have hsep := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  set q := (minpoly (IntermediateField.adjoin k₀ {X₀.x}) f).map
    (algebraMap (IntermediateField.adjoin k₀ {X₀.x}) F₀) with hq
  refine of_finset_sum_lem_17 X₀ D hΦ q.support q.coeff f (fun j _ => ?_) ?_ ?_
  · rw [hq, Polynomial.coeff_map]
    exact hK (Subtype.property _)
  · have h0 : q.eval f = 0 := by rw [hq, eval_map_algebraMap, minpoly.aeval]
    rwa [eval_eq_sum, Polynomial.sum_def] at h0
  · have h1 : q.derivative.eval f ≠ 0 := by
      rw [hq, derivative_map, eval_map_algebraMap]
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ f)
    rwa [derivative_eval, Polynomial.sum_def] at h1

end aux_sym_8606

end IntermediateFieldDerivationNs18

theorem aux_lem_675 : auxDef_7993 := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_53029 X₀ D f
  exact IntermediateFieldDerivationNs18.aux_lem_3782 X₀ D h_step_53029.hom hL.aux_sym_5160 h_step_53029.comm f

end aux_sym_5167.AuxNs6225.AuxNs96
