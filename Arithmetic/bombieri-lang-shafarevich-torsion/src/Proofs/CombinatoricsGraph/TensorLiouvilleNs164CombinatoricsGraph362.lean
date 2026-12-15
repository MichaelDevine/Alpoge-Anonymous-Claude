module

public import Proofs.TensorLiouville.TensorLiouvilleNs164TensorLiouville8
public import Proofs.CoreArithmetic.TensorLiouvilleNs164CoreArithmetic1230

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {I I' : Finset matrixDef_658} {x x' : ConvexMeasureNs406 matrixDef_658} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def combinatoricsGraphDef_362 (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m) (ω : CMFieldProperties (I ∪ I') j) :
    CMFieldProperties I j × CMFieldProperties I' j :=
  ((g c).1 • ω.tensor_liouville_le_lem_2 subset_union_left, (g c).2 • ω.tensor_liouville_le_lem_2 subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem inj_iff_lem_8 (c : Fin m) : Function.Injective (combinatoricsGraphDef_362 g c : CMFieldProperties (I ∪ I') j → _) := fun _ _ h =>
  CMFieldProperties.inj_eq_lem_466 subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))

private theorem combinatorics_graph_iff_lem_380 (σ : Equiv.Perm (Fin (2 ^ j))) (Y : ConvexMeasureNs106 matrixDef_658) (ω ω' : CMFieldProperties I j) :
    (σ • ω).convexMeasureDef_462 Y = (σ • ω').convexMeasureDef_462 Y ↔ ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y := by
  rw [CMFieldProperties.combinatorics_graph_eq_lem_5206, CMFieldProperties.combinatorics_graph_eq_lem_5206]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩

theorem combinatorics_graph_iff_lem_494 (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I' x') {e : ℝ} (he : 0 < e) (c : Fin m) (ω ω' : CMFieldProperties (I ∪ I') j) :
    ω.convexMeasureDef_462 (x.add x' e) = ω'.convexMeasureDef_462 (x.add x' e) ↔ (combinatoricsGraphDef_362 g c ω).1.convexMeasureDef_462 (x e) = (combinatoricsGraphDef_362 g c ω').1.convexMeasureDef_462 (x e) ∧
      (combinatoricsGraphDef_362 g c ω).2.convexMeasureDef_462 (x' e) = (combinatoricsGraphDef_362 g c ω').2.convexMeasureDef_462 (x' e) := by
  rw [disjoint_abs_exists_lem he, CMFieldProperties.combinatorics_graph_iff_lem_230 subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (combinatorics_graph_iff_lem_380 _ _ _ _).symm (combinatorics_graph_iff_lem_380 _ _ _ _).symm

def polynomial_rings_ne_zero_of_matrix_abs_lem (E : Finset ℝ) (j : ℕ) (e : E) : EuclideanPlaneR2 := !₂[e * absDef_16 j, 0]

structure MatrixLinearNs364 (I I' : Finset matrixDef_658) (E : Finset ℝ) (x x' : ConvexMeasureNs406 matrixDef_658) : Prop where
  on : CombinatoricsGraphNs406 I x
  val_fld_6358 : CombinatoricsGraphNs406 I' x'
  sub : matrix_linear_exists_lem_284 x ⊆ E
  sub' : matrix_linear_exists_lem_284 x' ⊆ E
  sub_add : matrix_linear_exists_lem_284 (x.add x') ⊆ E

private theorem combinatorics_graph_prop_lem_1604 (hx : x.CombinatoricsGraphNs34) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    MatrixLinearExpansionNs (R * absDef_16 j) (tensorLiouvilleDef_180 I j x E) (tensorLiouvilleDef_174 I j x) :=
  tensor_liouville_exists_lem_54 hx (tensor_liouville_subset_lem hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (sqrt_lt_lem_10 j).le

private theorem combinatorics_graph_le_lem_1260 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) : (tensorLiouvilleDef_180 I j x E).sum_mem_of_ideal_lem_10 ≤ R * absDef_16 j :=
  tendsto_abs_le_lem_6 hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2

private theorem combinatorics_graph_le_lem_974 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((tensorLiouvilleDef_180 I j x E).mul (tensorLiouvilleDef_180 I' j x' E)).sum_mem_of_ideal_lem_10 ≤ R * absDef_16 j :=
  (TensorLiouvilleTellNs.abs_eq_lem_838 _ _).trans_le (max_le (combinatorics_graph_le_lem_1260 hR hE) (combinatorics_graph_le_lem_1260 hR hE))

private theorem combinatorics_graph_prop_of_inj_abs_lem (h : MatrixLinearNs364 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (CMFieldProperties I j × CMFieldProperties I' j) × Fin n → CMFieldProperties (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, combinatoricsGraphDef_362 g (φ β).2 (φ β).1 = β.1)
    (hδ : |integralDef_22 (x.add x') (I ∪ I') j - (integralDef_22 x I j + integralDef_22 x' I' j)| ≤ δ) (c : ℝ) :
    IsInjNormExistsPred2 φ (Fin m) (polynomial_rings_ne_zero_of_matrix_abs_lem E j) δ (R * absDef_16 j) (((tensorLiouvilleDef_174 I j x).mul (tensorLiouvilleDef_174 I' j x')).up c)
      ((tensorLiouvilleDef_174 (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((abs_lt_lem_318 h.sub).mul (abs_lt_lem_318 h.sub')).up le_rfl, ?_,
    (combinatorics_graph_prop_lem_1604 (h.on.add h.val_fld_6358).1.1 hE).up c, combinatorics_graph_le_lem_974 hR hE, combinatorics_graph_le_lem_1260 (x := x.add x') (I := I ∪ I') hR hE⟩
  refine core_arithmetic_prop_of_inj_lem_52 hφ (fun β => (φ β).2) _ (((tensor_liouville_eq_lem_450 _ _ _ _).mul (tensor_liouville_eq_lem_450 _ _ _ _)).up c)
    ((tensor_liouville_eq_lem_450 _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key : ∀ (e : E) β β', (φ β).2 = (φ β').2 → (φ β).1.convexMeasureDef_462 (x.add x' e) = (φ β').1.convexMeasureDef_462 (x.add x' e) →
        β.1.1.convexMeasureDef_462 (x e) = β'.1.1.convexMeasureDef_462 (x e) ∧ β.1.2.convexMeasureDef_462 (x' e) = β'.1.2.convexMeasureDef_462 (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (combinatorics_graph_iff_lem_494 h.on h.val_fld_6358 (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -integralDef_22 x I j + -integralDef_22 x' I' j + c ≤ -integralDef_22 (x.add x') (I ∪ I') j + c + δ
    linarith [(abs_le.1 hδ).2]

private theorem combinatorics_graph_prop_of_inj_abs_lem_2 (h : MatrixLinearNs364 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : CMFieldProperties (I ∪ I') j × Fin m → (CMFieldProperties I j × CMFieldProperties I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = combinatoricsGraphDef_362 g β.2 β.1)
    (hδ : |integralDef_22 (x.add x') (I ∪ I') j - (integralDef_22 x I j + integralDef_22 x' I' j)| ≤ δ) (c : ℝ) :
    IsInjNormExistsPred2 φ (Fin m) (polynomial_rings_ne_zero_of_matrix_abs_lem E j) δ (R * absDef_16 j) ((tensorLiouvilleDef_174 (I ∪ I') j (x.add x')).up c)
      (((tensorLiouvilleDef_174 I j x).mul (tensorLiouvilleDef_174 I' j x')).up c) := by
  refine ⟨_, _, (abs_lt_lem_318 h.sub_add).up le_rfl, ?_,
    ((combinatorics_graph_prop_lem_1604 h.on.1.1 hE).mul (combinatorics_graph_prop_lem_1604 h.val_fld_6358.1.1 hE)).up c, combinatorics_graph_le_lem_1260 (x := x.add x') (I := I ∪ I') hR hE,
    combinatorics_graph_le_lem_974 hR hE⟩
  refine core_arithmetic_prop_of_inj_lem_52 hφ (fun β => β.2) _ ((tensor_liouville_eq_lem_450 _ _ _ _).up c)
    (((tensor_liouville_eq_lem_450 _ _ _ _).mul (tensor_liouville_eq_lem_450 _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (combinatorics_graph_iff_lem_494 (g := g) h.on h.val_fld_6358 (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -integralDef_22 (x.add x') (I ∪ I') j + c ≤ -integralDef_22 x I j + -integralDef_22 x' I' j + c + δ
    linarith [(abs_le.1 hδ).1]

private theorem abs_exists_of_disjoint_lem (hd : Disjoint I I') {ι : Type} [Fintype ι] (z : ι → ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)
    (hz : ∀ i, CombinatoricsGraphNs406 I (z i).1 ∧ CombinatoricsGraphNs406 I' (z i).2) : ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, MatrixLinearNs364 I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |integralDef_22 ((z i).1.add (z i).2) (I ∪ I') j -
        (integralDef_22 (z i).1 I j + integralDef_22 (z i).2 I' j)| ≤ C * (absDef_16 j * (j + 1)) := by
  choose C hC using fun i => abs_le_of_disjoint_lem_2 hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => matrix_linear_exists_lem_284 (z i).1 ∪ matrix_linear_exists_lem_284 (z i).2 ∪ matrix_linear_exists_lem_284 ((z i).1.add (z i).2)
  have sub : ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => matrix_linear_exists_lem_284 (z i).1 ∪ matrix_linear_exists_lem_284 (z i).2 ∪ matrix_linear_exists_lem_284 ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact tensor_liouville_exists_lem_6 hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := sqrt_lt_lem_10 j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)

private theorem log_abs_le_lem_136 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_lem_1316 {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h₁ : Real.log m ≤ Real.log ((2 ^ j) ^ C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]

private theorem log_exp_le_of_tendsto_lem {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (absDef_16 j * (j + 1))) +
      2 * Real.pi * (R * absDef_16 j) * (C' * (j + 1)) + 14 * (R * absDef_16 j) * L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (tendsto_eq_lem_576.const_mul (2 * C))).add
    (tendsto_eq_lem_576.const_mul (2 * Real.pi * R * C'))).add (tendsto_eq_lem_606.const_mul (14 * R * L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj

theorem combinatorics_graph_eventually_of_matrix_disjoint_lem (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c.1 ∧ CombinatoricsGraphNs406 I' (b k).c.2) (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c.1 ∧ CombinatoricsGraphNs406 I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (poly_exists_lem_16 1 (fun k => (tensorLiouvilleDef_174 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (tensorLiouvilleDef_174 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (poly_exists_lem_16 1 (fun k => ((tensorLiouvilleDef_174 I j (b k).c.1).mul (tensorLiouvilleDef_174 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((tensorLiouvilleDef_174 I j (a i).c.1).mul (tensorLiouvilleDef_174 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, h_eq_hyp_5914⟩ := abs_exists_of_disjoint_lem hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := card_exists_of_disjoint_lem (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have det_eq_lem_278 : Tendsto (fun j : ℕ => (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have f₁ : Tendsto (fun j : ℕ => (1 + 1 / 2 ^ j : ℝ)) atTop (𝓝 1) := by simpa using det_eq_lem_278.const_add 1
  have f₂ : Tendsto (fun j : ℕ => (1 - 1 / 2 ^ j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (det_eq_lem_278.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I') + 1), log_exp_le_of_tendsto_lem hη f₁ C R C' L,
    log_exp_le_of_tendsto_lem hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj' : #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hj'
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem ((card_le_card subset_union_left).trans hj')
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem ((card_le_card subset_union_right).trans hj')
  let S : CMFieldProperties I j × CMFieldProperties I' j → Finset (Fin n) := fun y => {c | ∃ ω, combinatoricsGraphDef_362 g c ω = y}
  have hS : ∀ y c, c ∈ S y ↔ ∃ ω, combinatoricsGraphDef_362 g c ω = y := fun y c => by simp [S]
  have hcov' : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀ : CMFieldProperties I j × CMFieldProperties I' j := Classical.arbitrary _
  have matrix_linear_eq_zero_lem_1390 : 0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have core_arithmetic_le_lem_1142 : 0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 matrix_linear_eq_zero_lem_1390
  have := Fin.pos_iff_nonempty.1 core_arithmetic_le_lem_1142
  have h_weighted_homog_hyp_12 : 0 ≤ R * absDef_16 j := mul_nonneg hR (sqrt_lt_lem_10 j).le
  have hq : ∀ e, ‖polynomial_rings_ne_zero_of_matrix_abs_lem E j e‖ ≤ R * absDef_16 j := fun e => (euclid_sqrt_norm_le_lem_2 _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (sqrt_lt_lem_10 j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (sqrt_lt_lem_10 j).le)
  have hμ : Real.log (Fintype.card (Fin n)) ≤ C' * (j + 1) := by
    rw [Fintype.card_fin]
    exact log_le_lem_1316 core_arithmetic_le_lem_1142 hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := inj_eq_lem_88 (combinatoricsGraphDef_362 g) inj_iff_lem_8 S hS fun y => (hcov' y).2
    refine (core_arithmetic_prop_of_matrix_log_lem_2 F hφ h_weighted_homog_hyp_12 hq
      (fun k => combinatorics_graph_prop_of_inj_abs_lem_2 (h_eq_hyp_5914 (.inl k)).1 hR hE hφ hg ((h_eq_hyp_5914 (.inl k)).2 j hj') _)
      (fun i => combinatorics_graph_prop_of_inj_abs_lem_2 (h_eq_hyp_5914 (.inr i)).1 hR hE hφ hg ((h_eq_hyp_5914 (.inr i)).2 j hj') _) m
      (log_abs_le_lem_136 (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := inj_eq_lem_560 (combinatoricsGraphDef_362 g) S hS fun y => (hcov' y).1
    refine (core_arithmetic_prop_of_matrix_log_lem_2 F hφ h_weighted_homog_hyp_12 hq
      (fun k => combinatorics_graph_prop_of_inj_abs_lem (h_eq_hyp_5914 (.inl k)).1 hR hE hφ hg ((h_eq_hyp_5914 (.inl k)).2 j hj') _)
      (fun i => combinatorics_graph_prop_of_inj_abs_lem (h_eq_hyp_5914 (.inr i)).1 hR hE hφ hg ((h_eq_hyp_5914 (.inr i)).2 j hj') _) m
      (log_abs_le_lem_136 (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _))
    have hpos : (0 : ℝ) < 1 - 1 / 2 ^ j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
