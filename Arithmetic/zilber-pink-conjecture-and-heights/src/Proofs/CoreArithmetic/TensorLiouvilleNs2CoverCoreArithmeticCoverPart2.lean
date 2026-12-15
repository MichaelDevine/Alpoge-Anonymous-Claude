module

public import Proofs.CoreArithmetic.TensorLiouvilleNs2CoreArithmeticEqPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2

variable {F F' : Flat} {I I' : Finset matrixDef_658} {r : PolynomialRingsNs2058 (IsCoreArithmeticExistsPred16 I × IsCoreArithmeticExistsPred16 I') (IsCoreArithmeticExistsPred16 I × IsCoreArithmeticExistsPred16 I')}

abbrev CoreArithmeticCoverNs (F F' : Flat) (I I' : Finset matrixDef_658) (r : PolynomialRingsNs2058 (IsCoreArithmeticExistsPred16 I × IsCoreArithmeticExistsPred16 I') (IsCoreArithmeticExistsPred16 I × IsCoreArithmeticExistsPred16 I')) :
    Prop :=
  TensorLiouvilleNs54 F (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)) 1 (fun c z => (tensorLiouvilleDef_114 F' I c.1 z).mul (tensorLiouvilleDef_114 F' I' c.2 z))
    (fun k z => (lin_indep_exists_lem F I k.1 z).mul (lin_indep_exists_lem F I' k.2 z)) r

theorem core_arithmetic_eq_lem_19128 {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)]
    [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {u' : C' → ∀ σ, TensorLiouvilleTellNs (ℬ σ)} (h : CombinatoricsGraphNs74 𝒰 u) (h' : CombinatoricsGraphNs74 𝒰 u') :
    CombinatoricsGraphNs74 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [TensorLiouvilleTellNs.abs_eq_lem_838, max_self] using (h c.1).max (h' c.2)

theorem core_arithmetic_exists_lem_656 (hm : CombinatoricsGraphNs60 F F') (hF : F.WittSubspaceNs908) (hF' : F'.WittSubspaceNs908) (I I' : Finset matrixDef_658) :
    ∃ r, CoreArithmeticCoverNs F F' I I' r ∧ r.HasHasseSchmidtDerivationKernel :=
  tensor_liouville_prop_lem_150 F ncard_abs_lt_of_card_lem one_pos _ _ (core_arithmetic_eq_lem_19128 tensor_liouville_eventually_lem_60 tensor_liouville_eventually_lem_60)
    (core_arithmetic_eq_lem_19128 tensor_liouville_prop_of_abs_lem_4 tensor_liouville_prop_of_abs_lem_4) fun c k => by
      obtain ⟨B, hB⟩ := tensor_liouville_eventually_lem_14 hm hF hF' c.1 k.1
      obtain ⟨B', hB'⟩ := tensor_liouville_eventually_lem_14 hm hF hF' c.2 k.2
      refine ⟨B * B', (hB.and hB').mono fun z hz => ?_⟩
      rw [core_arithmetic_eq_lem_12244]
      exact mul_le_mul hz.1 hz.2 (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) ((CoreArithmeticNs3752.exp_ne_zero_lem_4 ..).trans hz.1)

theorem CoreArithmeticCoverNs.matrix_lt_lem (hm : CombinatoricsGraphNs60 F F') (h : CoreArithmeticCoverNs F F' I I' r) :
    CoreArithmeticCoverNs F' F I I' r.matrix_lt_lem := by
  intro ι κ _ _ b a m
  have h' := TensorLiouvilleNs54.matrix_lt_lem hm @h b a m
  simp only [tensor_liouville_eq_lem_258, tensor_liouville_eq_lem_574] at h'
  exact h'

theorem CoreArithmeticCoverNs.core_arithmetic_prop_lem_2014 (hF : F.WittSubspaceNs908) (h : CoreArithmeticCoverNs F F' I I' r) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x)
    (hσ : 0 < combinatoricsGraphDef_620 I x) (b : ℝ) (k : IsCoreArithmeticExistsPred16 I') :
    r.CoreArithmeticNs898 (IsTensorLiouvilleLtPred4 I x b, k) (coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20, k) :=
  TensorLiouvilleNs54.core_arithmetic_prop_lem_2014 F one_pos @h tensor_liouville_prop_of_abs_lem_4 (.of_forall fun z => (tensor_liouville_eq_lem_964 z).2)
    (by rw [tensor_liouville_eq_lem_926 hx hσ]; exact tensor_liouville_eventually_lem_32 hF _) k

theorem CoreArithmeticCoverNs.core_arithmetic_prop_lem_3216 (hF : F.WittSubspaceNs908) (h : CoreArithmeticCoverNs F F' I I' r) {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I' x)
    (hσ : 0 < combinatoricsGraphDef_620 I' x) (b : ℝ) (k : IsCoreArithmeticExistsPred16 I) :
    r.CoreArithmeticNs898 (k, IsTensorLiouvilleLtPred4 I' x b) (k, coreArithmeticDef_2874 I' ConvexMeasureNs406.mvpoly_poly_eq_lem_20) :=
  TensorLiouvilleNs54.core_arithmetic_prop_lem_3216 F one_pos @h tensor_liouville_prop_of_abs_lem_4 (.of_forall fun z => (tensor_liouville_eq_lem_964 z).2)
    (by rw [tensor_liouville_eq_lem_926 hx hσ]; exact tensor_liouville_eventually_lem_32 hF _) k

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)}
  {a : ι → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)}

def matrixDef_48 (F : Flat) (I I' : Finset matrixDef_658) (b : κ → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658))
    (a : ι → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (poly_exists_lem_16 1 (fun k => (tensorLiouvilleDef_174 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (tensorLiouvilleDef_174 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def matrixDef_278 (F : Flat) (I I' : Finset matrixDef_658) (b : κ → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658))
    (a : ι → Tag (ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (poly_exists_lem_16 1 (fun k => ((tensorLiouvilleDef_174 I j (b k).c.1).mul (tensorLiouvilleDef_174 I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((tensorLiouvilleDef_174 I j (a i).c.1).mul (tensorLiouvilleDef_174 I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c.1 ∧ CombinatoricsGraphNs406 I' (b k).c.2)
  (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c.1 ∧ CombinatoricsGraphNs406 I' (a i).c.2)
include hb ha

theorem tendsto_eq_lem_574 {r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (h₀ : CombinatoricsGraphNs448 F r₀) :
    Tendsto (matrixDef_48 F I I' b a m) polynomial_rings_prop_lem_16
      (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  exact h₀ (I ∪ I') (Tag.map (fun p : ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658 => p.1.add p.2) ∘ b)
    (Tag.map (fun p : ConvexMeasureNs406 matrixDef_658 × ConvexMeasureNs406 matrixDef_658 => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2

theorem CoreArithmeticCoverNs.tendsto_eq_lem_258 (h : CoreArithmeticCoverNs F F' I I' r) :
    Tendsto (fun z : ℕ × ArtinGaloisDegreeNs => matrixDef_278 F I I' b a m z.2.2.2) ncard_abs_lt_of_card_lem
      (𝓝 (r.N (Tag.map (Prod.map (coreArithmeticDef_2874 I) (coreArithmeticDef_2874 I')) ∘ b)
        (Tag.map (Prod.map (coreArithmeticDef_2874 I) (coreArithmeticDef_2874 I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => tensor_liouville_eq_of_matrix_lem_34 one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, one_mul, tensor_liouville_eq_lem_262 (hb k).1, tensor_liouville_eq_lem_262 (hb k).2]
    exact tensor_liouville_eq_lem_746 _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact tensor_liouville_eq_lem_288 (tensor_liouville_eq_lem_70 (tensor_liouville_eq_lem_326 (ha i).1 z) (tensor_liouville_eq_lem_326 (ha i).2 z)) _

theorem core_arithmetic_eventually_of_disjoint_lem (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    matrixDef_48 F I I' b a m j ≤ η * matrixDef_278 F I I' b a m j ∧
      matrixDef_278 F I I' b a m j ≤ η * matrixDef_48 F I I' b a m j :=
  combinatorics_graph_eventually_of_matrix_disjoint_lem F hd b a m hb ha hη

theorem CoreArithmeticCoverNs.core_arithmetic_eq_of_disjoint_lem {r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (h : CoreArithmeticCoverNs F F' I I' r)
    (h₀ : CombinatoricsGraphNs448 F r₀) (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (coreArithmeticDef_2874 I) (coreArithmeticDef_2874 I')) ∘ b) (Tag.map (Prod.map (coreArithmeticDef_2874 I) (coreArithmeticDef_2874 I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hX := h.tendsto_eq_lem_258 m hb ha
  have hY := (tendsto_eq_lem_574 m hb ha h₀).comp tendsto_eq_lem_412
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := fun {η : ℝ} (hη : 1 < η) =>
    tendsto_eventually_lem_38.eventually (core_arithmetic_eventually_of_disjoint_lem (F := F) m hb ha hd hη)
  refine NNReal.eq (le_antisymm ?_ ?_) <;>
    refine (le_iff_forall_one_lt_le_mul₀ (NNReal.coe_nonneg _)).2 fun η hη => ?_ <;>
    rw [mul_comm]
  · exact le_of_tendsto_of_tendsto hX (hY.const_mul η) ((matrix_linear_eq_of_mvpoly_poly_lem_12 hη).mono fun _ h => h.2)
  · exact le_of_tendsto_of_tendsto hY (hX.const_mul η) ((matrix_linear_eq_of_mvpoly_poly_lem_12 hη).mono fun _ h => h.1)

end cover

theorem ConvexMeasureNs30.core_arithmetic_nonempty_of_disjoint_lem {r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (S : ConvexMeasureNs30 F F' r₀)
    (hd : Disjoint I I') :
    Nonempty (MatrixStruct102 r₀ I I') := by
  obtain ⟨r₁, h₁, s₁⟩ := tensor_liouville_exists_lem_108 S.mirror S.IsMvpolyPolySuppLePred16 S.val_fld_6202 I
  obtain ⟨r₂, h₂, s₂⟩ := tensor_liouville_exists_lem_108 S.mirror S.IsMvpolyPolySuppLePred16 S.val_fld_6202 I'
  obtain ⟨r, h, s⟩ := core_arithmetic_exists_lem_656 S.mirror S.IsMvpolyPolySuppLePred16 S.val_fld_6202 I I'
  have coeff_ne_zero_of_val_lem : ∀ᶠ z in (ncard_abs_lt_of_card_lem : Filter (ℕ × ArtinGaloisDegreeNs)),
      Nonempty (CMFieldProperties I z.2.2.2) ∧ Nonempty (CMFieldProperties I' z.2.2.2) :=
    ((tensor_liouville_eventually_lem_2 I).and (tensor_liouville_eventually_lem_2 I')).mono fun _ h =>
      ⟨CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem h.1, CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem h.2⟩
  exact ⟨{
    A := S.mvpolyPolyDef_6 h₁ s₁
    B := S.mvpolyPolyDef_6 h₂ s₂
    r := r
    matrixDef_46 := s
    mul := TensorLiouvilleNs54.mul F one_pos @h₁ @h₂ @h tensor_liouville_eventually_lem_60 tensor_liouville_prop_of_abs_lem_4 tensor_liouville_eventually_lem_60
      tensor_liouville_prop_of_abs_lem_4 coeff_ne_zero_of_val_lem
    agree := fun b a m hb ha => CoreArithmeticCoverNs.core_arithmetic_eq_of_disjoint_lem m hb ha @h S.val_fld_2624 hd
    abs_eq_lem_528 := fun x b u' hx hσ => CoreArithmeticNs760.CoreArithmeticNs898.core_arithmetic_eq_lem_22914
      (CoreArithmeticCoverNs.core_arithmetic_prop_lem_2014 S.val_fld_6202 (CoreArithmeticCoverNs.matrix_lt_lem S.mirror @h) hx hσ (-b) u')
    abs_eq_lem_916 := fun x b u hx hσ => CoreArithmeticNs760.CoreArithmeticNs898.core_arithmetic_eq_lem_22914
      (CoreArithmeticCoverNs.core_arithmetic_prop_lem_3216 S.val_fld_6202 (CoreArithmeticCoverNs.matrix_lt_lem S.mirror @h) hx hσ (-b) u)
    core_arithmetic_prop_lem_2014 := fun x b τ' hx hσ => CoreArithmeticCoverNs.core_arithmetic_prop_lem_2014 S.IsMvpolyPolySuppLePred16 @h hx hσ b τ'
    core_arithmetic_prop_lem_3216 := fun x b τ hx hσ => CoreArithmeticCoverNs.core_arithmetic_prop_lem_3216 S.IsMvpolyPolySuppLePred16 @h hx hσ b τ }⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2
