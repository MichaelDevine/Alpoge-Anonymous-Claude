module

public import Proofs.CoreArithmetic.TensorLiouvilleNs74UnitsConvexMeasureGlue
import Proofs.CombinatoricsGraph.TensorLiouvilleNs74ActionLogExpCard
import Proofs.CoreArithmetic.CoreArithmeticNs3408AbsEq174

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
open Flat (PolynomialRingsNs1990)

def artinGaloisDef (δ : ℝ) : EuclideanPlaneR2 := !₂[-δ, 0]

def combinatoricsGraphDef_624 (δ : ℝ) : Fin 2 → EuclideanPlaneR2 := ![artinGaloisDef δ, artinGaloisDef δ + !₂[0, 1]]

def combinatoricsGraphDef_72 : Fin 2 → EuclideanPlaneR2 := ![0, 0 + !₂[0, 1]]

private theorem combinatorics_graph_eq_lem_4602 : combinatoricsGraphDef_72 = ![0, !₂[0, 1]] := by rw [combinatoricsGraphDef_72, zero_add]

private theorem combinatorics_graph_le_lem_876 (δ : ℝ) : combinatoricsGraphDef_624 δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [combinatoricsGraphDef_624, artinGaloisDef]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem combinatorics_graph_eq_lem_5720 {δ : ℝ} (hδ : 0 ≤ δ) : PolynomialRingsNs1990 (Sum.elim combinatoricsGraphDef_72 (combinatoricsGraphDef_624 δ)) - PolynomialRingsNs1990 combinatoricsGraphDef_72 = δ := by
  have h0 : (0 : EuclideanPlaneR2) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim combinatoricsGraphDef_72 (combinatoricsGraphDef_624 δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, combinatorics_graph_eq_lem_4602, combinatorics_graph_le_lem_876, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [convex_measure_le_lem_560 _ _ hr, convex_measure_eq_lem_4750 (by linarith) (by linarith) zero_le_one, combinatorics_graph_eq_lem_4602, convex_measure_eq_lem_4960,
    dist_zero_left, CoreArithmeticNs3408.norm_abs_le_lem_144]
  simp
  ring

private theorem combinatorics_graph_le_lem_1232 {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → EuclideanPlaneR2) {u v : V} (hu : y u = 0)
    (core_arithmetic_eq_lem_15176 : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ PolynomialRingsNs1990 (Sum.elim y (combinatoricsGraphDef_624 δ)) - PolynomialRingsNs1990 y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at core_arithmetic_eq_lem_15176
  conv_lhs => rw [← combinatorics_graph_eq_lem_5720 hδ]
  simp only [convex_measure_eq_lem_5086]
  refine CoreArithmeticNs3408.convex_measure_le_lem_424 (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _) (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _) (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _)
    (CoreArithmeticNs3408.tensor_liouville_le_lem_4 _) fun θ => ?_
  have hmono : coreArithmeticDef_100 (Set.range y) θ ≤ coreArithmeticDef_100 (Set.range (Sum.elim y (combinatoricsGraphDef_624 δ))) θ :=
    CoreArithmeticNs3408.tensor_liouville_le_lem_92 fun w => CoreArithmeticNs3408.tensor_liouville_le_lem_242 (Sum.elim y (combinatoricsGraphDef_624 δ)) (.inl w) θ
  have h_step_hyp_6826 : coreArithmeticDef_100 (Set.range combinatoricsGraphDef_72) θ = max (coreArithmeticDef_940 θ 0) (coreArithmeticDef_940 θ !₂[0, 1]) := by rw [combinatorics_graph_eq_lem_4602, CoreArithmeticNs3408.tensor_liouville_lt_lem_28]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : coreArithmeticDef_100 (Set.range (Sum.elim combinatoricsGraphDef_72 (combinatoricsGraphDef_624 δ))) θ ≤ coreArithmeticDef_100 (Set.range combinatoricsGraphDef_72) θ := by
      refine CoreArithmeticNs3408.tensor_liouville_le_lem_92 ?_
      rintro (i | i)
      · exact CoreArithmeticNs3408.tensor_liouville_le_lem_242 combinatoricsGraphDef_72 i θ
      · rw [h_step_hyp_6826, combinatorics_graph_le_lem_876]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact CoreArithmeticNs3408.core_arithmetic_le_lem_1670 (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : coreArithmeticDef_100 (Set.range y) θ ≤ coreArithmeticDef_100 (Set.range combinatoricsGraphDef_72) θ := h_step_hyp_6826 ▸ CoreArithmeticNs3408.tensor_liouville_le_lem_92 fun w =>
      CoreArithmeticNs3408.core_arithmetic_le_lem_1670 (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : coreArithmeticDef_100 (Set.range (Sum.elim combinatoricsGraphDef_72 (combinatoricsGraphDef_624 δ))) θ ≤ coreArithmeticDef_100 (Set.range (Sum.elim y (combinatoricsGraphDef_624 δ))) θ := by
      refine CoreArithmeticNs3408.tensor_liouville_le_lem_92 ?_
      rintro (i | i)
      · rw [combinatorics_graph_eq_lem_4602]
        fin_cases i
        exacts [hu ▸ CoreArithmeticNs3408.tensor_liouville_le_lem_242 (Sum.elim y (combinatoricsGraphDef_624 δ)) (.inl u) θ,
          core_arithmetic_eq_lem_15176 ▸ CoreArithmeticNs3408.tensor_liouville_le_lem_242 (Sum.elim y (combinatoricsGraphDef_624 δ)) (.inl v) θ]
      · exact CoreArithmeticNs3408.tensor_liouville_le_lem_242 (Sum.elim y (combinatoricsGraphDef_624 δ)) (.inr i) θ
    linarith

private theorem combinatorics_graph_eq_lem_2104 {δ : ℝ} (hδ : 0 ≤ δ) (t : EuclideanPlaneR2) :
    PolynomialRingsNs1990 (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => artinGaloisDef δ + t) - PolynomialRingsNs1990 (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => artinGaloisDef δ + t) = Set.range ![0 + t, artinGaloisDef δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [convex_measure_le_lem_560 _ _ hr, convex_measure_eq_lem_4960, convex_measure_eq_zero_lem_996, dist_add_right, dist_zero_left, CoreArithmeticNs3408.norm_abs_le_lem_144]
  simp [artinGaloisDef, Real.sqrt_sq hδ]

private theorem combinatorics_graph_mem_lem_404 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : EuclideanPlaneR2) ∈ segment ℝ (artinGaloisDef δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [artinGaloisDef]; ring
  · simp [artinGaloisDef]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def matrixDef_332 (x : Fin q → ℝ) (r : Fin q) : EuclideanPlaneR2 := !₂[x r, 0]

abbrev matrixDef_94 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlaneR2) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : CoreArithmeticNs3752 :=
  poly_exists_lem_16 1 (fun k => coreArithmeticDef_1374 n p₀ (matrixDef_332 (z k)) (d k)) (fun i => coreArithmeticDef_1374 n p₀ (matrixDef_332 (x i)) (c i)) m

abbrev IsMatrixPropPred26 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlaneR2) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × ConvexMeasureGlueNs2 n → ∀ v, (matrixDef_94 n m p₀ z d x c).X v :=
  IsCoreArithmeticPropPred90 1 m (fun k => IsCoreArithmeticEqPred2684 p₀ (matrixDef_332 (z k)) (d k)) fun i => IsCoreArithmeticEqPred2684 p₀ (matrixDef_332 (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem log_card_eq_lem_44 (p₀ : EuclideanPlaneR2) : CoreArithmeticNs882 (matrixDef_94 n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (IsMatrixPropPred26 n m p₀ z d x c) :=
  core_arithmetic_eq_lem_672 1 m (fun _ => core_arithmetic_eq_lem_6112 _ _ _) fun _ => core_arithmetic_eq_lem_6112 _ _ _

theorem log_card_eq_lem_24 (p₀ : EuclideanPlaneR2) (σ) : (matrixDef_94 n m p₀ z d x c).witt_subspace_eq_lem_40 (IsMatrixPropPred26 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) := by
  rw [log_card_eq_of_matrix_lem_2, core_arithmetic_eq_lem_656, core_arithmetic_eq_lem_656]

private theorem combinatorics_graph_eq_lem_3760 {A : Type} {a : ι → TensorLiouvilleTellNs A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : IsCoreArithmeticEqPred1542 a ψ (i, ω) l = IsCoreArithmeticEqPred1542 a ψ (i', ω') l := by rw [hi, hω]

abbrev matrixDef_894 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : CoreArithmeticNs3752 :=
  ext (matrixDef_94 n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (IsMatrixPropPred26 n m 0 z d x c) Prod.snd (combinatoricsGraphDef_624 δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (ConvexMeasureGlueNs2 n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem log_exp_card_le_lem {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (matrixDef_94 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) / G) ≤
      (matrixDef_894 n m δ z d x c).ex F G := by
  have hC := CoreArithmeticNs882.log_exp_card_le_lem_16 F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ : κ × ι => m σ.1 σ.2)
    (log_card_eq_lem_44 (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((core_arithmetic_eq_lem_2930 1 m (convexMeasureDef_462 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (combinatoricsGraphDef_624 δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (CoreArithmeticNs3752.exp_ne_zero_lem_4 F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine combinatorics_graph_le_lem_1232 hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : EuclideanPlaneR2, 0 ≤ p 0 → p 1 = 0 → let p' : EuclideanPlaneR2 := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : EuclideanPlaneR2, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → EuclideanPlaneR2) (c : ℝ) l (ω ω' : ConvexMeasureGlueNs2 n),
        IsCoreArithmeticEqPred2684 0 p c ω l = IsCoreArithmeticEqPred2684 0 p c ω' l → IsCoreArithmeticEqPred2684 0 p c (g • ω) l = IsCoreArithmeticEqPred2684 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : ConvexMeasureGlueNs2 n → ConvexMeasureGlueNs2 n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact core_arithmetic_eq_lem_21260 (ψ := fun k ω => IsCoreArithmeticEqPred2684 (n := n) 0 (matrixDef_332 (z k)) (d k) (g • ω))
        (ψ' := fun k => IsCoreArithmeticEqPred2684 (n := n) 0 (matrixDef_332 (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact core_arithmetic_eq_lem_21260 (ψ := fun i ω => IsCoreArithmeticEqPred2684 (n := n) 0 (matrixDef_332 (x i)) (c i) (g • ω))
        (ψ' := fun i => IsCoreArithmeticEqPred2684 (n := n) 0 (matrixDef_332 (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have witt_subspace_eq_zero_lem_174 : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, witt_subspace_eq_zero_lem_174 _ _, rfl, witt_subspace_eq_zero_lem_174 _ _]

theorem log_exp_card_le_lem_2 [Nonempty (ConvexMeasureGlueNs2 n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (matrixDef_894 n m δ z d x c).ex F G ≤
      (matrixDef_94 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) / G) := by
  have h := (log_card_eq_lem_44 (n := n) m z d x c 0).log_exp_card_le_lem_10 F Prod.snd combinatoricsGraphDef_72 ?_ (combinatoricsGraphDef_624 δ) hG
  · rwa [combinatorics_graph_eq_lem_5720 hδ] at h
  · intro u
    fin_cases u
    · exact (core_arithmetic_eq_lem_2930 1 m (convexMeasureDef_462 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (core_arithmetic_eq_lem_9158 1 m (convexMeasureDef_462 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev IsCombinatoricsGraphEqPred24 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : TensorLiouvilleTellNs (ConvexMeasureGlueNs2 n) :=
  (coreArithmeticDef_1374 n (artinGaloisDef δ) (matrixDef_332 x) c).tensorLiouvilleDef_14 (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev IsCombinatoricsGraphLePred40 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : ConvexMeasureGlueNs2 n → ∀ l, (IsCombinatoricsGraphEqPred24 n δ x c).X l :=
  IsCoreArithmeticEqPred2194 (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (IsCoreArithmeticEqPred2684 (artinGaloisDef δ) (matrixDef_332 x) c)

theorem combinatorics_graph_prop_lem_608 [Nonempty (ConvexMeasureGlueNs2 n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (IsCombinatoricsGraphEqPred24 n δ x c).TensorLiouvilleTellNs2 (coreArithmeticDef_1374 n (artinGaloisDef δ) (matrixDef_332 x) c) := by
  obtain ⟨h_step_hyp_41136⟩ := ‹Nonempty (ConvexMeasureGlueNs2 n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update h_step_hyp_41136 r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (combinatorics_graph_mem_lem_404 hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (core_arithmetic_eq_lem_6112 _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ h_step_hyp_41136]

theorem exp_le_lem_682 [Nonempty (ConvexMeasureGlueNs2 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (matrixDef_894 n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (matrixDef_94 n m (artinGaloisDef δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => IsCombinatoricsGraphLePred40 n δ (z k) (d k - e)
  let ψ := fun i => IsCombinatoricsGraphLePred40 n δ (x i) (c i - e)
  let χ₀ := fun k => IsCoreArithmeticEqPred2684 (n := n) 0 (matrixDef_332 (z k)) (d k)
  let h_eq_hyp_6376 := fun i => IsCoreArithmeticEqPred2684 (n := n) 0 (matrixDef_332 (x i)) (c i)
  have hM := core_arithmetic_eq_lem_672 1 m (χ := χ) (ψ := ψ) (fun _ => (core_arithmetic_eq_lem_6112 _ _ _).tensorLiouvilleDef_14 _ _ _)
    fun _ => (core_arithmetic_eq_lem_6112 _ _ _).tensorLiouvilleDef_14 _ _ _
  refine ((core_arithmetic_eq_lem_11440 _ _).combinatorics_graph_le_lem_722 hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (tensor_liouville_le_of_matrix_lem_2 F hG (fun k => combinatorics_graph_prop_lem_608 hδ (hz k) _) (fun i => combinatorics_graph_prop_lem_608 hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (core_arithmetic_eq_lem_2492 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact combinatorics_graph_eq_lem_3760 χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => core_arithmetic_eq_lem_21260 (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (core_arithmetic_eq_lem_2492 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact combinatorics_graph_eq_lem_3760 h_eq_hyp_6376 hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => core_arithmetic_eq_lem_21260 (ψ := h_eq_hyp_6376) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (core_arithmetic_eq_lem_2492 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (core_arithmetic_eq_lem_2492 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [core_arithmetic_eq_lem_1140, log_card_eq_lem_24, log_card_eq_of_matrix_lem_2, tensor_liouville_eq_lem_886, tensor_liouville_eq_lem_886, core_arithmetic_eq_lem_656, core_arithmetic_eq_lem_656]
    linarith

theorem log_exp_card_le_lem_44 {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (matrixDef_94 n m (artinGaloisDef δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((matrixDef_894 n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => IsCoreArithmeticEqPred2684 (n := n) 0 (matrixDef_332 (z k)) (d k)
  let h_eq_hyp_6376 := fun i => IsCoreArithmeticEqPred2684 (n := n) 0 (matrixDef_332 (x i)) (c i)
  let χ := fun k => IsCoreArithmeticEqPred2684 (n := n) (artinGaloisDef δ) (matrixDef_332 (z k)) (d k - e)
  let ψ := fun i => IsCoreArithmeticEqPred2684 (n := n) (artinGaloisDef δ) (matrixDef_332 (x i)) (c i - e)
  have h₁ := core_arithmetic_eq_lem_11440 (μ := fun σ => m σ.1.1 σ.1.2) (φ := IsMatrixPropPred26 n m 0 z d x c) Prod.snd (combinatoricsGraphDef_624 δ)
  have h₂ := core_arithmetic_eq_lem_11440 (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := IsCoreArithmeticPropPred72 _ (fun σ => m σ.1.1 σ.1.2) (IsMatrixPropPred26 n m 0 z d x c) Prod.snd (combinatoricsGraphDef_624 δ))
    (fun σ => some σ.1.2) fun _ : Unit => artinGaloisDef δ + 0
  have t₂ := h₁.log_exp_card_le_lem_10 F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => artinGaloisDef δ + 0) hG
  have t₃ := h₂.log_exp_card_le_lem_10 F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => artinGaloisDef δ + !₂[0, 1]) hG
  rw [combinatorics_graph_eq_lem_2104 hδ] at t₂ t₃
  refine ((log_card_eq_lem_44 m z _ x _ _).combinatorics_graph_le_lem_722 (core_arithmetic_eq_lem_11440 _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact combinatorics_graph_eq_lem_3760 χ hk hω (some ⟨k, none⟩)
    · exact core_arithmetic_eq_lem_21260 (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact combinatorics_graph_eq_lem_3760 ψ hi hω (some ⟨i, none⟩)
    · exact core_arithmetic_eq_lem_21260 (ψ := ψ) (ψ' := h_eq_hyp_6376) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [core_arithmetic_eq_lem_1140, core_arithmetic_eq_lem_1140, core_arithmetic_eq_lem_1140, log_card_eq_lem_24, log_card_eq_lem_24]
    linarith

theorem combinatorics_graph_prop_lem_436 [Nonempty (ConvexMeasureGlueNs2 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (ConvexMeasureGlueNs2 n))
    let L := (matrixDef_94 n m (artinGaloisDef δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (matrixDef_94 n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (log_exp_card_le_lem F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (exp_le_lem_682 F m z d x c hδ hz hx e one_pos)
  have h2 := log_exp_card_le_lem_44 F (n := n) m z d x c hδ.le e one_pos
  have h3 := log_exp_card_le_lem_2 F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
