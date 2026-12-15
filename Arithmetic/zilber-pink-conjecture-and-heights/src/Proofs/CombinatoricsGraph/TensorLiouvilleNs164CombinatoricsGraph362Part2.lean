module

public import Proofs.TensorLiouville.TensorLiouvilleNs164TensorLiouville8Part2
public import Proofs.CoreArithmetic.TensorLiouvilleNs164CoreArithmetic1230Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {I I' : Finset matrixDef_658} {x x' : ConvexMeasureNs406 matrixDef_658} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def combinatoricsGraphDef_362 (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m)
    (ω : CMFieldProperties (I ∪ I') j) : CMFieldProperties I j × CMFieldProperties I' j :=
  ((g c).1 • ω.tensor_liouville_le_lem_2 subset_union_left, (g c).2 • ω.tensor_liouville_le_lem_2 subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem inj_iff_lem_8 (c : Fin m) :
    Function.Injective (combinatoricsGraphDef_362 g c : CMFieldProperties (I ∪ I') j → _) := by
  intro ω ω' h
  simp only [combinatoricsGraphDef_362, Prod.mk.injEq, smul_left_cancel_iff] at h
  exact CMFieldProperties.inj_eq_lem_466 subset_union_left subset_union_right subset_rfl (Prod.ext h.1 h.2)

private theorem combinatorics_graph_iff_lem_380 (σ : Equiv.Perm (Fin (2 ^ j))) (Y : ConvexMeasureNs106 matrixDef_658) (ω ω' : CMFieldProperties I j) :
    (σ • ω).convexMeasureDef_462 Y = (σ • ω').convexMeasureDef_462 Y ↔ ω.convexMeasureDef_462 Y = ω'.convexMeasureDef_462 Y := by
  rw [CMFieldProperties.combinatorics_graph_eq_lem_5206, CMFieldProperties.combinatorics_graph_eq_lem_5206]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => h ▸ rfl⟩

theorem combinatorics_graph_iff_lem_494 (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I' x') {e : ℝ} (he : 0 < e) (c : Fin m)
    (ω ω' : CMFieldProperties (I ∪ I') j) : ω.convexMeasureDef_462 (x.add x' e) = ω'.convexMeasureDef_462 (x.add x' e) ↔
      (combinatoricsGraphDef_362 g c ω).1.convexMeasureDef_462 (x e) = (combinatoricsGraphDef_362 g c ω').1.convexMeasureDef_462 (x e) ∧
      (combinatoricsGraphDef_362 g c ω).2.convexMeasureDef_462 (x' e) = (combinatoricsGraphDef_362 g c ω').2.convexMeasureDef_462 (x' e) := by
  rw [disjoint_abs_exists_lem he,
    CMFieldProperties.combinatorics_graph_iff_lem_230 subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  simp only [combinatoricsGraphDef_362, combinatorics_graph_iff_lem_380]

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

private theorem combinatorics_graph_le_lem_1260 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    (tensorLiouvilleDef_180 I j x E).sum_mem_of_ideal_lem_10 ≤ R * absDef_16 j :=
  tendsto_abs_le_lem_6 hR fun e he => (abs_of_pos (hE e he).1).le.trans (hE e he).2

private theorem combinatorics_graph_le_lem_974 (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((tensorLiouvilleDef_180 I j x E).mul (tensorLiouvilleDef_180 I' j x' E)).sum_mem_of_ideal_lem_10 ≤ R * absDef_16 j := by
  rw [TensorLiouvilleTellNs.abs_eq_lem_838]
  exact max_le (combinatorics_graph_le_lem_1260 hR hE) (combinatorics_graph_le_lem_1260 hR hE)

private theorem combinatorics_graph_prop_of_inj_abs_lem (h : MatrixLinearNs364 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (CMFieldProperties I j × CMFieldProperties I' j) × Fin n → CMFieldProperties (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, combinatoricsGraphDef_362 g (φ β).2 (φ β).1 = β.1)
    (hδ : |integralDef_22 (x.add x') (I ∪ I') j - (integralDef_22 x I j + integralDef_22 x' I' j)| ≤ δ) (c : ℝ) :
    IsInjNormExistsPred2 φ (Fin m) (polynomial_rings_ne_zero_of_matrix_abs_lem E j) δ (R * absDef_16 j) (((tensorLiouvilleDef_174 I j x).mul (tensorLiouvilleDef_174 I' j x')).up c)
      ((tensorLiouvilleDef_174 (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, (TensorLiouvilleTellNs.TensorLiouvilleNs146.mul (abs_lt_lem_318 h.sub) (abs_lt_lem_318 h.sub')).up le_rfl,
    core_arithmetic_prop_of_inj_lem_52 hφ (fun β => (φ β).2) _ (((tensor_liouville_eq_lem_450 ..).mul (tensor_liouville_eq_lem_450 ..)).up c)
      ((tensor_liouville_eq_lem_450 ..).up c) (fun _ _ h => h none rfl) ?_ ?_,
    (combinatorics_graph_prop_lem_1604 ⟨_, (CombinatoricsGraphNs406.add h.on h.val_fld_6358).2⟩ hE).up c, combinatorics_graph_le_lem_974 hR hE,
    combinatorics_graph_le_lem_1260 (I := I ∪ I') (x := x.add x') hR hE⟩
  · rintro ((_ | e) | (_ | e)) <;> first
      | refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      | exact .inl rfl
    all_goals
      have := (combinatorics_graph_iff_lem_494 (g := g) h.on h.val_fld_6358 (hE e e.2).1 (φ β).2 _ _).1 (hl (some e) rfl)
      rw [hg, hc, hg] at this
      first | exact this.1 | exact this.2
  · simp only [TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.mul, tensorLiouvilleDef_180]; linarith [(abs_le.1 hδ).2]

private theorem combinatorics_graph_prop_of_inj_abs_lem_2 (h : MatrixLinearNs364 I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : CMFieldProperties (I ∪ I') j × Fin m → (CMFieldProperties I j × CMFieldProperties I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = combinatoricsGraphDef_362 g β.2 β.1)
    (hδ : |integralDef_22 (x.add x') (I ∪ I') j - (integralDef_22 x I j + integralDef_22 x' I' j)| ≤ δ) (c : ℝ) :
    IsInjNormExistsPred2 φ (Fin m) (polynomial_rings_ne_zero_of_matrix_abs_lem E j) δ (R * absDef_16 j) ((tensorLiouvilleDef_174 (I ∪ I') j (x.add x')).up c)
      (((tensorLiouvilleDef_174 I j x).mul (tensorLiouvilleDef_174 I' j x')).up c) := by
  refine ⟨_, _, (abs_lt_lem_318 h.sub_add).up le_rfl,
    core_arithmetic_prop_of_inj_lem_52 hφ (fun β => β.2) _ ((tensor_liouville_eq_lem_450 ..).up c)
      (((tensor_liouville_eq_lem_450 ..).mul (tensor_liouville_eq_lem_450 ..)).up c)
      (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) ?_ ?_,
    ((combinatorics_graph_prop_lem_1604 ⟨_, h.on.2⟩ hE).mul (combinatorics_graph_prop_lem_1604 ⟨_, h.val_fld_6358.2⟩ hE)).up c,
    combinatorics_graph_le_lem_1260 (I := I ∪ I') (x := x.add x') hR hE, combinatorics_graph_le_lem_974 hR hE⟩
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc hl => ?_⟩
      have h1 : (φ β).1.1.convexMeasureDef_462 (x e) = (φ β').1.1.convexMeasureDef_462 (x e) := hl (.inl (some e)) rfl
      have h2 : (φ β).1.2.convexMeasureDef_462 (x' e) = (φ β').1.2.convexMeasureDef_462 (x' e) := hl (.inr (some e)) rfl
      rw [hg, hg, ← hc] at h1 h2
      exact (combinatorics_graph_iff_lem_494 (g := g) h.on h.val_fld_6358 (hE e e.2).1 β.2 _ _).2 ⟨h1, h2⟩
  · simp only [TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.mul, tensorLiouvilleDef_180]; linarith [(abs_le.1 hδ).1]

private theorem abs_exists_of_disjoint_lem (hd : Disjoint I I') {ι : Type} [Fintype ι]
    (z : ι → ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658) (hz : ∀ i, CombinatoricsGraphNs406 I (z i).1 ∧ CombinatoricsGraphNs406 I' (z i).2) :
    ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, MatrixLinearNs364 I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j →
        |integralDef_22 ((z i).1.add (z i).2) (I ∪ I') j - (integralDef_22 (z i).1 I j + integralDef_22 (z i).2 I' j)| ≤
          C * (absDef_16 j * (j + 1)) := by
  classical
  choose C hC using fun i => abs_le_of_disjoint_lem_2 hd (hz i).1 (hz i).2
  let B i := matrix_linear_exists_lem_284 (z i).1 ∪ matrix_linear_exists_lem_284 (z i).2 ∪ matrix_linear_exists_lem_284 ((z i).1.add (z i).2)
  have hmem i : B i ⊆ univ.biUnion B := subset_biUnion_of_mem B (mem_univ i)
  refine ⟨univ.biUnion B, ∑ e ∈ univ.biUnion B, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _,
    fun e he => ⟨?_, (le_abs_self e).trans (single_le_sum (fun e _ => abs_nonneg e) he)⟩,
    fun i => ⟨⟨(hz i).1, (hz i).2, fun e he => hmem i (by simp [B, he]),
      fun e he => hmem i (by simp [B, he]), fun e he => hmem i (by simp [B, he])⟩,
    fun j hj => (hC i j hj).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (fun i _ => abs_nonneg (C i)) (mem_univ i)))
      (mul_nonneg (sqrt_lt_lem_10 j).le (by positivity)))⟩⟩
  obtain ⟨i, -, he⟩ := mem_biUnion.1 he
  simp only [B, mem_union] at he
  rcases he with (he | he) | he <;> exact tensor_liouville_exists_lem_6 he

private theorem log_abs_le_lem_136 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_lem_1316 {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h2 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
    (Nat.cast_nonneg (α := ℝ) j)
  calc Real.log m ≤ Real.log (((2 : ℝ) ^ j) ^ C) :=
        Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
    _ = C * (j * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
    _ ≤ C * (j + 1) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C)

private theorem log_exp_le_of_tendsto_lem {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1))
    (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (absDef_16 j * (j + 1))) +
      2 * Real.pi * (R * absDef_16 j) * (C' * (j + 1)) + 14 * (R * absDef_16 j) * L) ≤ η := by
  have hw := tendsto_eq_lem_576
  have h0 : Tendsto (fun j : ℕ => Real.exp (Real.log (f j) + 2 * (C * (absDef_16 j * (j + 1))) +
      2 * Real.pi * R * C' * (absDef_16 j * (j + 1)) + 14 * R * L * absDef_16 j)) atTop
      (𝓝 (Real.exp (Real.log 1 + 2 * (C * 0) + 2 * Real.pi * R * C' * 0 + 14 * R * L * 0))) :=
    (Real.continuous_exp.tendsto _).comp
      (((((Real.continuousAt_log one_ne_zero).tendsto.comp hf).add
        ((hw.const_mul C).const_mul 2)).add (hw.const_mul _)).add (tendsto_eq_lem_606.const_mul _))
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h0
  filter_upwards [h0.eventually (ge_mem_nhds hη)] with j hj
  convert hj using 2; ring

theorem combinatorics_graph_eventually_of_matrix_disjoint_lem (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)) (a : ι → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c.1 ∧ CombinatoricsGraphNs406 I' (b k).c.2) (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c.1 ∧ CombinatoricsGraphNs406 I' (a i).c.2)
    {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (poly_exists_lem_16 1 (fun k => (tensorLiouvilleDef_174 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (tensorLiouvilleDef_174 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (poly_exists_lem_16 1 (fun k => ((tensorLiouvilleDef_174 I j (b k).c.1).mul (tensorLiouvilleDef_174 I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((tensorLiouvilleDef_174 I j (a i).c.1).mul (tensorLiouvilleDef_174 I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hF⟩ :=
    abs_exists_of_disjoint_lem hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C₂, hC₂⟩ := card_exists_of_disjoint_lem subset_union_left subset_union_right hd subset_rfl
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hhi : Tendsto (fun j : ℕ => 1 + (1 : ℝ) / 2 ^ j) atTop (𝓝 1) := by
    simpa using hlim.const_add 1
  have hlo : Tendsto (fun j : ℕ => (1 - (1 : ℝ) / 2 ^ j)⁻¹) atTop (𝓝 1) := by
    simpa using (hlim.const_sub 1).inv₀ (by norm_num)
  let L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [log_exp_le_of_tendsto_lem hη hhi C R C₂ L, log_exp_le_of_tendsto_lem hη hlo C R C₂ L,
    eventually_ge_atTop (#(I ∪ I') + 1)] with j h_step_hyp_59622 hjl hj
  intro P Q
  obtain ⟨m', lo, hi, g, h_le_hyp_15048, hm, polynomial_rings_eq_lem_148, hch, hS⟩ := hC₂ j hj
  have h_le_hyp_2860 : #(I ∪ I') ≤ j := by omega
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem ((card_le_card (subset_union_left (s₂ := I'))).trans h_le_hyp_2860)
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem ((card_le_card (subset_union_right (s₁ := I))).trans h_le_hyp_2860)
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem h_le_hyp_2860
  let S : CMFieldProperties I j × CMFieldProperties I' j → Finset (Fin m') := fun y => {c | ∃ ω, combinatoricsGraphDef_362 g c ω = y}
  have h_step_hyp_57186 : ∀ y c, c ∈ S y ↔ ∃ ω, combinatoricsGraphDef_362 g c ω = y := by simp [S]
  have hSc : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => hS y.1 y.2
  obtain ⟨y⟩ : Nonempty (CMFieldProperties I j × CMFieldProperties I' j) := inferInstance
  have hm0 : 0 < m' := h_le_hyp_15048.trans_le ((hSc y).1.trans ((card_le_univ _).trans (by simp)))
  have : Nonempty (Fin m') := ⟨⟨0, hm0⟩⟩
  have hR' : 0 ≤ R * absDef_16 j := mul_nonneg hR (sqrt_lt_lem_10 j).le
  have hq : ∀ p, ‖polynomial_rings_ne_zero_of_matrix_abs_lem E j p‖ ≤ R * absDef_16 j := fun p => by
    rw [polynomial_rings_ne_zero_of_matrix_abs_lem, euclid_sqrt_norm_le_lem_2, abs_mul, abs_of_pos (hE p p.2).1, abs_of_pos (sqrt_lt_lem_10 j)]
    exact mul_le_mul_of_nonneg_right (hE p p.2).2 (sqrt_lt_lem_10 j).le
  have hμ : Real.log (Fintype.card (Fin m')) ≤ C₂ * (j + 1) := by
    rw [Fintype.card_fin]; exact log_le_lem_1316 hm0 hm
  have hcard : ∀ (A : Type) [Fintype A] [Nonempty A], (0 : ℝ) < Fintype.card A :=
    fun _ _ _ => Nat.cast_pos.2 Fintype.card_pos
  constructor
  · obtain ⟨φ, hφ, hg⟩ := inj_eq_lem_88 (combinatoricsGraphDef_362 g) inj_iff_lem_8 S h_step_hyp_57186 fun y => (hSc y).2
    have : Nonempty (Fin hi) := ⟨⟨0, h_le_hyp_15048.trans_le ((hSc y).1.trans (hSc y).2)⟩⟩
    refine (core_arithmetic_prop_of_matrix_log_lem_2 F hφ hR' hq
      (fun k => combinatorics_graph_prop_of_inj_abs_lem_2 (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j h_le_hyp_2860) (-(b k).h))
      (fun i => combinatorics_graph_prop_of_inj_abs_lem_2 (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j h_le_hyp_2860) (a i).h) m
      (log_abs_le_lem_136 (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _)) ?_) hμ).trans
      (mul_le_mul_of_nonneg_right h_step_hyp_59622 (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at hch ⊢; linarith
  · obtain ⟨φ, hφ, hg⟩ := inj_eq_lem_560 (combinatoricsGraphDef_362 g) S h_step_hyp_57186 fun y => (hSc y).1
    have : Nonempty (Fin lo) := ⟨⟨0, h_le_hyp_15048⟩⟩
    have h2 : (1 : ℝ) / 2 ^ j < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega)
    refine (core_arithmetic_prop_of_matrix_log_lem_2 F hφ hR' hq
      (fun k => combinatorics_graph_prop_of_inj_abs_lem (hF (.inl k)).1 hR hE hφ hg ((hF (.inl k)).2 j h_le_hyp_2860) (-(b k).h))
      (fun i => combinatorics_graph_prop_of_inj_abs_lem (hF (.inr i)).1 hR hE hφ hg ((hF (.inr i)).2 j h_le_hyp_2860) (a i).h) m
      (log_abs_le_lem_136 (mul_pos (hcard _) (hcard _)) (mul_pos (hcard _) (hcard _))
        ((le_inv_mul_iff₀ (by linarith)).2 ?_)) hμ).trans
      (mul_le_mul_of_nonneg_right hjl (CoreArithmeticNs3752.exp_ne_zero_lem_4 _ _ _))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast
    ring_nf at polynomial_rings_eq_lem_148 ⊢; linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
