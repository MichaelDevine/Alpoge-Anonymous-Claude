module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

private def IsZmodZmodLtPred6 (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

private def IsZmodZmodLtPred4 (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem artin_galois_lt_of_zmod_lem_2 (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem zmod_iff_lem_22 (c : ZMod m × Fin (q / m)) : (IsZmodZmodLtPred4 c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold IsZmodZmodLtPred4
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((artin_galois_lt_of_zmod_lem_2 c).trans_le (Nat.div_mul_le_self q m))]

private theorem zmod_iff_lem_98 {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = IsZmodZmodLtPred4 c := by
  have hm := NeZero.pos m
  have hc1 := ZMod.val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by
      have := congrArg (fun p : ZMod m × Fin (q / m) => p.1.val) he
      dsimp only at this
      rw [ZMod.val_natCast] at this
      exact this
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [zmod_iff_lem_22, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have core_arithmetic_eq_lem_15176 := zmod_iff_lem_22 (q := q) c
    have e1 : (c.1.val + m * c.2.val) % m = c.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have e2 : (c.1.val + m * c.2.val) / m = c.2.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]
    ext
    · apply ZMod.val_injective
      simp only [core_arithmetic_eq_lem_15176, ZMod.val_natCast, e1]
    · simp only [core_arithmetic_eq_lem_15176, e2]

omit [NeZero m] in
private theorem card_mem_lem_20 : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem card_zmod_lt_lem : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [card_mem_lem_20, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem card_eq_of_prime_lem_4 (c : ZMod m × Fin (q / m)) : Fintype.card {p // IsZmodZmodLtPred6 p = c} = q := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if IsZmodZmodLtPred6 (x, u) = c then 1 else 0) =
      (if x = IsZmodZmodLtPred4 c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), IsZmodZmodLtPred6 (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u => by simp [IsZmodZmodLtPred6, h]
      simp only [hx, zmod_iff_lem_98 h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have coeff_ne_zero_of_val_lem : x ≠ IsZmodZmodLtPred4 c := by
        rintro rfl; exact h (by rw [zmod_iff_lem_22]; exact artin_galois_lt_of_zmod_lem_2 c)
      have hx : ∀ u : ZMod m × Fin (q / m), IsZmodZmodLtPred6 (x, u) = u := fun u => by simp [IsZmodZmodLtPred6, h]
      simp [hx, coeff_ne_zero_of_val_lem, h]
  rw [Finset.sum_congr rfl fun x _ => hT x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true, Finset.sum_boole, card_zmod_lt_lem, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

private def zmodZmodDef_150 {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => IsZmodZmodLtPred6 (p.1 α, p.2 α)

private theorem artin_galois_prop_lem_1642 {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    CoreArithmeticNs118 (zmodZmodDef_150 (q := q) (m := m)) := by
  intro c
  let e : {p // zmodZmodDef_150 (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // IsZmodZmodLtPred6 r = c α}) :=
    { toFun := fun p α => ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r => ⟨(fun α => (r α).1.1, fun α => (r α).1.2), funext fun α => (r α).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_eq_of_prime_lem_4, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]


theorem zmod_exists_lem_30 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → towerBound → ZMod (q α)}
    (hX : MatrixLinearNs1134 fun o α => X α o) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {m : ℕ}
    [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → towerBound → ZMod m) (Q : (α : σ) → towerBound → Fin (q α / m)),
      MatrixLinearNs1134 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (X α) o ≠ core_arithmetic_iff_lem_206 (E α) o + (m : ℤ) * ((Q α o : ℕ) : ℤ)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨IsMonoMemPred, hIX⟩ := hX.1
  obtain ⟨h_step_hyp_51566, h_step_hyp_5958⟩ := IsConvexMeasureExistsPred82
  have hk : ∀ α, 0 < q α / m := fun α => Nat.div_pos (hm α) (NeZero.pos m)
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α => (0, ⟨0, hk α⟩)⟩
  obtain ⟨U, J, matrix_eq_zero_lem_168, hU, h_le_hyp_2596⟩ := disjoint_exists_lem_62 ((α : σ) → ZMod m × Fin (q α / m)) (IsMonoMemPred ∪ h_step_hyp_51566)
  have prop_fld_1338 := CombinatoricsGraphNs104.card_eq_lem_652 h_le_hyp_2596
  have h_le_hyp_10292 : Indep (fun o α => X α o) U :=
    convex_measure_prop_of_disjoint_lem_2 hIX prop_fld_1338 (Finset.disjoint_of_subset_left Finset.subset_union_left matrix_eq_zero_lem_168)
  have h_step_hyp_55606 : Indep U (mvpoly_poly_eq_lem_28 (fun o α => X α o) Z) :=
    convex_measure_prop_of_disjoint_lem_2 prop_fld_1338 (CombinatoricsGraphNs104.convex_measure_prop_lem_56 hIX h_step_hyp_5958) matrix_eq_zero_lem_168.symm
  have h_step_hyp_41482 : Indep (mvpoly_poly_eq_lem_28 U (fun o α => X α o)) Z := (Indep.convex_measure_eq_lem_18 h_step_hyp_55606 hXZ).1
  have hF : MatrixLinearNs1134 (zmodZmodDef_150 ∘ mvpoly_poly_eq_lem_28 (fun o α => X α o) U) := (convex_measure_iff_lem_102.2 ⟨hX, hU, h_le_hyp_10292⟩).comp artin_galois_prop_lem_1642
  refine ⟨fun α o => (zmodZmodDef_150 ((fun α => X α o), U o) α).1, fun α o => (zmodZmodDef_150 ((fun α => X α o), U o) α).2,
    hF, ?_, ?_⟩
  · refine h_step_hyp_41482.mono ?_ (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    simp only [h1, h2]
  · intro α
    have hsub : {o | core_arithmetic_iff_lem_206 (X α) o ≠ core_arithmetic_iff_lem_206 (fun o => (zmodZmodDef_150 ((fun α => X α o), U o) α).1) o +
        (m : ℤ) * (((zmodZmodDef_150 ((fun α => X α o), U o) α).2 : ℕ) : ℤ)} ⊆ {o | ¬ (X α o).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : zmodZmodDef_150 ((fun α => X α o), U o) α =
          (((X α o).val : ZMod m), ⟨(X α o).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [zmodZmodDef_150, IsZmodZmodLtPred6, hlt]
      simp only [core_arithmetic_iff_lem_206, he, ZMod.val_natCast]
      exact_mod_cast (Nat.mod_add_div (X α o).val m).symm
    have h_step_hyp_5936 : MatrixLinearNs1134 (X α) := ((convex_measure_iff_lem_316.1 hX).1 α)
    calc card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (X α) o ≠ core_arithmetic_iff_lem_206 (fun o => (zmodZmodDef_150 ((fun α => X α o), U o) α).1) o +
          (m : ℤ) * (((zmodZmodDef_150 ((fun α => X α o), U o) α).2 : ℕ) : ℤ))
        ≤ card_abs_prod_le_lem (fun o => ¬ (X α o).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h_step_hyp_5936 (fun x => ¬ x.val < q α / m * m)]
        unfold ComplexAnalyticNs196.card_abs_prod_le_lem
        rw [ZMod.card]
        congr 2
        convert card_zmod_lt_lem (q := q α) (m := m)
      _ ≤ (m : ℝ) / q α := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 := Nat.mod_add_div (q α) m
        have h2 := Nat.mod_lt (q α) (NeZero.pos m)
        have h3 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
        exact_mod_cast (by omega : q α - q α / m * m ≤ m)

theorem artin_galois_prop_lem_3100 {ω : ConvexMeasureNs10} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : ArtinGaloisNs1154 ω S n q) {X : (α : σ) → towerBound → ZMod (q α)}
    (hX : MatrixLinearNs1134 fun o α => X α o) : ArtinGaloisNs2378 ω S n a fun α => core_arithmetic_iff_lem_206 (X α) := by
  obtain ⟨hA, hcard, diff_on_diff_exists_lem_8⟩ := hst
  obtain ⟨IsMonoMemPred, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.convex_measure_eq_lem_7476 (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [core_arithmetic_iff_lem_206, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, diff_on_diff_exists_lem_8 P hP, ?_⟩⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have matrix_linear_iff_lem_194 : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have h_mem_hyp_3346 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨E, Q, h_le_hyp_1350, -, hpr⟩ := zmod_exists_lem_30 hX (Z := fun _ : towerBound => ()) ⟨∅, fun _ _ _ => rfl⟩
    (convex_measure_prop_of_disjoint_lem_2 hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) matrix_linear_iff_lem_194
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => E α o) (fun o α => Q α o)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_1350 e
  refine ⟨E, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 (X α)) o} ⊆
      {o | core_arithmetic_iff_lem_206 (X α) o ≠ core_arithmetic_iff_lem_206 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [matrixLinearDef_666]
    rw [heq]
    simp only [core_arithmetic_iff_lem_206, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have h_eq_hyp_5914 := (hq α).2 P hP
  calc card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 (X α)) o)
      ≤ card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (X α) o ≠ core_arithmetic_iff_lem_206 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ tau_2 S := by
      rw [div_le_iff₀ polynomial_rings_eq_lem_1442, tau_2, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have h_mem_hyp_3346 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end AnalyticZeroFree
