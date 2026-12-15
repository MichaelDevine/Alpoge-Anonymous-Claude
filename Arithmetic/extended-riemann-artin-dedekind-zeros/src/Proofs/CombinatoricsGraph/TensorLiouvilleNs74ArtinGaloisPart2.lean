module

public import Proofs.CoreArithmetic.TensorLiouvilleNs74UnitsConvexMeasureGluePart2
import Proofs.CombinatoricsGraph.TensorLiouvilleNs74ActionLogExpCardPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3408AbsEq676

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
open Flat (PolynomialRingsNs1990)

def artinGaloisDef (δ : ℝ) : EuclideanPlaneR2 := !₂[-δ, 0]

def combinatoricsGraphDef_624 (δ : ℝ) : Fin 2 → EuclideanPlaneR2 := ![artinGaloisDef δ, artinGaloisDef δ + !₂[0, 1]]

def combinatoricsGraphDef_72 : Fin 2 → EuclideanPlaneR2 := ![0, 0 + !₂[0, 1]]

private theorem combinatorics_graph_eq_lem_4602 : combinatoricsGraphDef_72 = ![0, !₂[0, 1]] := by
  simp [combinatoricsGraphDef_72]

private theorem combinatorics_graph_le_lem_876 (δ : ℝ) : combinatoricsGraphDef_624 δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [combinatoricsGraphDef_624, artinGaloisDef]

private theorem combinatorics_graph_eq_lem_5720 {δ : ℝ} (hδ : 0 ≤ δ) : PolynomialRingsNs1990 (Sum.elim combinatoricsGraphDef_72 (combinatoricsGraphDef_624 δ)) - PolynomialRingsNs1990 combinatoricsGraphDef_72 = δ :=
    by
  have h : Set.range (Sum.elim combinatoricsGraphDef_72 (combinatoricsGraphDef_624 δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0,
      1]] := by
    rw [Set.Sum.elim_range, combinatorics_graph_eq_lem_4602, combinatorics_graph_le_lem_876]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    ext p; simp only [Set.mem_union, Set.mem_singleton_iff]
    have : (0 : EuclideanPlaneR2) = !₂[0, 0] := by ext i; fin_cases i <;> simp
    rw [this]; tauto
  rw [convex_measure_le_lem_560 _ _ h, convex_measure_eq_lem_4750 (by linarith) (by linarith) zero_le_one, combinatorics_graph_eq_lem_4602, convex_measure_eq_lem_4960,
    dist_comm, dist_zero_right, CoreArithmeticNs3408.norm_abs_le_lem_144]
  simp; ring

private theorem combinatorics_graph_le_lem_1232 {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → EuclideanPlaneR2) {u v : V} (hu
    : y u = 0)
    (core_arithmetic_eq_lem_15176 : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ PolynomialRingsNs1990 (Sum.elim y (combinatoricsGraphDef_624 δ)) - PolynomialRingsNs1990 y := by
  have : Nonempty V := ⟨u⟩
  have hb : ∀ {W : Type} [Fintype W] (f : W → EuclideanPlaneR2), Bornology.IsBounded (Set.range f) :=
    fun f => (Set.finite_range f).isBounded
  refine (combinatorics_graph_eq_lem_5720 hδ).symm.trans_le ?_
  rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, convex_measure_eq_lem_5086]
  refine CoreArithmeticNs3408.convex_measure_le_lem_424 (hb _) (hb _) (hb _) (hb _) fun θ => ?_
  have hyL : ∀ w, coreArithmeticDef_940 θ (y w) ≤ coreArithmeticDef_100 (Set.range (Sum.elim y (combinatoricsGraphDef_624 δ))) θ :=
    fun w => CoreArithmeticNs3408.tensor_liouville_le_lem_242 (Sum.elim y (combinatoricsGraphDef_624 δ)) (Sum.inl w) θ
  rcases le_total 0 (Real.cos θ) with hc | hc
  ·
    have h1 : coreArithmeticDef_100 (Set.range (Sum.elim combinatoricsGraphDef_72 (combinatoricsGraphDef_624 δ))) θ ≤ coreArithmeticDef_100 (Set.range combinatoricsGraphDef_72) θ := by
      refine CoreArithmeticNs3408.tensor_liouville_le_lem_92 fun w => ?_
      rcases w with i | i
      · exact CoreArithmeticNs3408.tensor_liouville_le_lem_242 _ i θ
      · refine le_trans ?_ (CoreArithmeticNs3408.tensor_liouville_le_lem_242 _ i θ)
        rw [combinatorics_graph_eq_lem_4602, combinatorics_graph_le_lem_876]
        fin_cases i <;> simp [coreArithmeticDef_940] <;> nlinarith [mul_nonneg hδ hc]
    linarith [CoreArithmeticNs3408.tensor_liouville_le_lem_92 hyL]
  ·
    have h1 : coreArithmeticDef_100 (Set.range (Sum.elim combinatoricsGraphDef_72 (combinatoricsGraphDef_624 δ))) θ ≤
        coreArithmeticDef_100 (Set.range (Sum.elim y (combinatoricsGraphDef_624 δ))) θ := by
      refine CoreArithmeticNs3408.tensor_liouville_le_lem_92 fun w => ?_
      rcases w with i | i
      · rw [combinatorics_graph_eq_lem_4602]
        fin_cases i
        · simpa [hu] using hyL u
        · simpa [core_arithmetic_eq_lem_15176] using hyL v
      · exact CoreArithmeticNs3408.tensor_liouville_le_lem_242 (Sum.elim y (combinatoricsGraphDef_624 δ)) (Sum.inr i) θ
    have h2 : coreArithmeticDef_100 (Set.range y) θ ≤ coreArithmeticDef_100 (Set.range combinatoricsGraphDef_72) θ := by
      refine CoreArithmeticNs3408.tensor_liouville_le_lem_92 fun w => ?_
      rw [combinatorics_graph_eq_lem_4602, CoreArithmeticNs3408.tensor_liouville_lt_lem_28]
      exact CoreArithmeticNs3408.core_arithmetic_le_lem_1670 (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1
        (hy w).2.2
    linarith

private theorem combinatorics_graph_eq_lem_2104 {δ : ℝ} (hδ : 0 ≤ δ) {t t' : EuclideanPlaneR2} (h : t' = artinGaloisDef δ + t) :
    PolynomialRingsNs1990 (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') - PolynomialRingsNs1990 (fun _ : Unit => t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') = Set.range ![t, t'] := by
    simp [Set.Sum.elim_range, Matrix.range_cons, Set.union_comm]
  rw [convex_measure_le_lem_560 _ _ hr, convex_measure_eq_lem_4960, convex_measure_eq_zero_lem_996, h, add_comm, dist_self_add_right,
    CoreArithmeticNs3408.norm_abs_le_lem_144]
  simp [artinGaloisDef, Real.sqrt_sq hδ]

private theorem combinatorics_graph_mem_lem_404 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : EuclideanPlaneR2) ∈ segment ℝ (artinGaloisDef δ) !₂[x, 0] := by
  have hp : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i; fin_cases i
  · simp [artinGaloisDef]; field_simp; ring
  · simp [artinGaloisDef]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def matrixDef_332 (x : Fin q → ℝ) (r : Fin q) : EuclideanPlaneR2 := !₂[x r, 0]

abbrev matrixDef_94 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlaneR2) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : CoreArithmeticNs3752 :=
  poly_exists_lem_16 1 (fun k => coreArithmeticDef_1374 n p₀ (matrixDef_332 (z k)) (d k)) (fun i => coreArithmeticDef_1374 n p₀ (matrixDef_332 (x i)) (c i)) m

abbrev IsMatrixPropPred26 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlaneR2) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι
    → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × ConvexMeasureGlueNs2 n → ∀ v, (matrixDef_94 n m p₀ z d x c).X v :=
  IsCoreArithmeticPropPred90 1 m (fun k => IsCoreArithmeticEqPred2684 p₀ (matrixDef_332 (z k)) (d k)) fun i => IsCoreArithmeticEqPred2684 p₀ (matrixDef_332 (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem log_card_eq_lem_44 (p₀ : EuclideanPlaneR2) : CoreArithmeticNs882 (matrixDef_94 n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (IsMatrixPropPred26 n m p₀
    z d x c) :=
  core_arithmetic_eq_lem_672 _ _ (fun _ => core_arithmetic_eq_lem_6112 _ _ _) fun _ => core_arithmetic_eq_lem_6112 _ _ _

theorem log_card_eq_lem_24 (p₀ : EuclideanPlaneR2) (σ) : (matrixDef_94 n m p₀ z d x c).witt_subspace_eq_lem_40 (IsMatrixPropPred26 n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) := by
  rw [log_card_eq_of_matrix_lem_2, core_arithmetic_eq_lem_656, core_arithmetic_eq_lem_656]

private theorem combinatorics_graph_eq_lem_3760 {A : Type} {a : ι → TensorLiouvilleTellNs A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω
    ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : IsCoreArithmeticEqPred1542 a ψ (i, ω) l = IsCoreArithmeticEqPred1542 a ψ (i', ω') l := by
  subst hi hω; rfl

private theorem combinatorics_graph_eq_lem_6166 (p₀ : EuclideanPlaneR2) :
    CoreArithmeticNs3734 (matrixDef_94 n m p₀ z d x c) (IsMatrixPropPred26 n m p₀ z d x c) p₀ (fun σ => (σ.1.2, σ.2)) ∧
      CoreArithmeticNs3734 (matrixDef_94 n m p₀ z d x c) (IsMatrixPropPred26 n m p₀ z d x c) (p₀ + !₂[0, 1]) fun σ => (σ.1.1, σ.2)
          := by
  exact ⟨core_arithmetic_eq_lem_2930 (ψ := fun i => IsCoreArithmeticEqPred2684 p₀ (matrixDef_332 (x i)) (c i)) (b := fun k => coreArithmeticDef_1374 n p₀ (matrixDef_332 (z k))
      (d k))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩,
    core_arithmetic_eq_lem_9158 (χ := fun k => IsCoreArithmeticEqPred2684 p₀ (matrixDef_332 (z k)) (d k)) (a := fun i => coreArithmeticDef_1374 n p₀ (matrixDef_332 (x i)) (c i))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩⟩

abbrev matrixDef_894 (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : CoreArithmeticNs3752 :=
  ext (matrixDef_94 n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (IsMatrixPropPred26 n m 0 z d x c) Prod.snd (combinatoricsGraphDef_624 δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (ConvexMeasureGlueNs2 n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem log_exp_card_le_lem {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ}
    (hG : 0 < G) :
    (matrixDef_94 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) / G) ≤
      (matrixDef_894 n m δ z d x c).ex F G := by
  have hV := combinatorics_graph_le_lem_1232 hδ (matrixDef_94 n m 0 z d x c).y (u := Sum.inr none) (v := Sum.inl none) rfl rfl
      ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) (CoreArithmeticNs882.log_exp_card_le_lem_16 (I := κ × ι) (M := ConvexMeasureGlueNs2 n)
      (μ := fun p => m p.1 p.2) F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (log_card_eq_lem_44 m z d x c 0) ?_ ?_
          (Sum.inr none)
      ((combinatorics_graph_eq_lem_6166 (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2) (combinatoricsGraphDef_624 δ) hG)
    · gcongr
    · unfold CoreArithmeticNs3752.ex; split_ifs <;> positivity
    · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) g s s' h <;>
        simp only [IsMatrixPropPred26, IsCoreArithmeticPropPred90, IsCoreArithmeticEqPred1542, IsCoreArithmeticEqPred2684] at h ⊢ <;> grind [Pi.smul_apply']
    · rintro ((_ | ⟨k, l⟩) | (_ | ⟨i, l⟩)) g s
      · rfl
      · by_cases hk : k = s.1.1 <;> simp [IsMatrixPropPred26, IsCoreArithmeticPropPred90, IsCoreArithmeticEqPred1542, hk]
        rfl
      · rfl
      · by_cases hi : i = s.1.2 <;> simp [IsMatrixPropPred26, IsCoreArithmeticPropPred90, IsCoreArithmeticEqPred1542, hi]
        rfl
  rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) <;> simp [matrixDef_94, poly_exists_lem_16, core_arithmetic_eq_of_matrix_zmod_lem, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920, coreArithmeticDef_1374, matrixDef_332,
      CoreArithmeticNs3752.up, hz, hx]

theorem log_exp_card_le_lem_2 [Nonempty (ConvexMeasureGlueNs2 n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (matrixDef_894 n m δ z d x c).ex F G ≤
      (matrixDef_94 n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) / G) := by
  have h := (log_card_eq_lem_44 (n := n) m z d x c 0).log_exp_card_le_lem_10 F Prod.snd combinatoricsGraphDef_72 (fun u => ?_) (combinatoricsGraphDef_624 δ) hG
  · rwa [combinatorics_graph_eq_lem_5720 hδ] at h
  fin_cases u
  · exact (combinatorics_graph_eq_lem_6166 (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2
  · exact (combinatorics_graph_eq_lem_6166 (n := n) m z d x c 0).2.mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev IsCombinatoricsGraphEqPred24 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : TensorLiouvilleTellNs (ConvexMeasureGlueNs2 n) :=
  (coreArithmeticDef_1374 n (artinGaloisDef δ) (matrixDef_332 x) c).tensorLiouvilleDef_14 (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev IsCombinatoricsGraphLePred40 (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : ConvexMeasureGlueNs2 n → ∀ l, (IsCombinatoricsGraphEqPred24 n δ x c).X l
    :=
  IsCoreArithmeticEqPred2194 (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (IsCoreArithmeticEqPred2684 (artinGaloisDef δ) (matrixDef_332 x) c)

theorem combinatorics_graph_prop_lem_608 [Nonempty (ConvexMeasureGlueNs2 n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r)
    (c : ℝ) :
    (IsCombinatoricsGraphEqPred24 n δ x c).TensorLiouvilleTellNs2 (coreArithmeticDef_1374 n (artinGaloisDef δ) (matrixDef_332 x) c) := by
  obtain ⟨h_step_hyp_41136⟩ := ‹Nonempty (ConvexMeasureGlueNs2 n)›
  refine ⟨Fin q, inferInstance, fun r => Fin (n r), inferInstance, fun r ω => ω r, fun _ => 0,
    Relation.ReflTransGen.refl, fun r => ⟨{none, some r}, fun l => match l with
      | none => fun y => y r
      | some i => fun y => Function.update h_step_hyp_41136 i y r, ?_, fun ω y hy l hl => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (combinatorics_graph_mem_lem_404 (x := x r) hδ (hx r))
    exacts [⟨none, Or.inl rfl, rfl⟩, ⟨some r, Or.inr rfl, rfl⟩]
  · obtain rfl := (core_arithmetic_eq_lem_6112 (artinGaloisDef δ) (matrixDef_332 x) c).eq hy
    obtain rfl | rfl := hl
    · rfl
    · simp [IsCoreArithmeticEqPred2684]

theorem exp_le_lem_682 [Nonempty (ConvexMeasureGlueNs2 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx :
    ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (matrixDef_894 n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (matrixDef_94 n m (artinGaloisDef δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let h_eq_hyp_5784 := fun k => IsCombinatoricsGraphLePred40 n δ (z k) (d k - e)
  let h_step_hyp_45810 := fun i => IsCombinatoricsGraphLePred40 n δ (x i) (c i - e)
  have hcol : CoreArithmeticNs3734 _ (IsCoreArithmeticPropPred90 1 m h_eq_hyp_5784 h_step_hyp_45810) 0 fun σ => (σ.1.2, σ.2) := fun s s' h =>
    Prod.ext (core_arithmetic_eq_lem_17594 (φ := IsCoreArithmeticPropPred90 1 m h_eq_hyp_5784 h_step_hyp_45810) (Sum.inr none) s s' h) (funext fun r =>
      congrArg Prod.snd (core_arithmetic_eq_lem_2930 (χ := h_eq_hyp_5784) (ψ := h_step_hyp_45810) (convexMeasureDef_462 := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have artin_galois_le_lem_3434 : CoreArithmeticNs3734 _ (IsCoreArithmeticPropPred90 1 m h_eq_hyp_5784 h_step_hyp_45810) (0 + !₂[0, 1]) fun σ => (σ.1.1, σ.2) := fun s s' h =>
    Prod.ext (core_arithmetic_eq_lem_17594 (φ := IsCoreArithmeticPropPred90 1 m h_eq_hyp_5784 h_step_hyp_45810) (Sum.inl none) s s' h) (funext fun r =>
      congrArg Prod.snd (core_arithmetic_eq_lem_9158 (χ := h_eq_hyp_5784) (ψ := h_step_hyp_45810) (convexMeasureDef_462 := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have h1 := (core_arithmetic_eq_lem_11440 (μ := fun σ => m σ.1.1 σ.1.2) (φ := IsMatrixPropPred26 n m 0 z d x c)
    Prod.snd (combinatoricsGraphDef_624 δ)).combinatorics_graph_le_lem_722 (core_arithmetic_eq_lem_672 1 m (χ := h_eq_hyp_5784) (ψ := h_step_hyp_45810) (fun _ => (core_arithmetic_eq_lem_6112 _ _
        _).tensorLiouvilleDef_14 _ _ _)
      fun _ => (core_arithmetic_eq_lem_6112 _ _ _).tensorLiouvilleDef_14 _ _ _) ?_ (c := 2 * e) ?_ F hG
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact tensor_liouville_le_of_matrix_lem_2 F hG (fun k => combinatorics_graph_prop_lem_608 hδ (hz k) _) (fun i => combinatorics_graph_prop_lem_608 hδ (hx
        i) _) m
  · rintro (((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) | j)
    · exact artin_galois_le_lem_3434.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact artin_galois_le_lem_3434.mono fun _ _ h => combinatorics_graph_eq_lem_3760 (a := fun k => coreArithmeticDef_1374 n 0 (matrixDef_332 (z k)) (d k))
        (fun k => IsCoreArithmeticEqPred2684 0 (matrixDef_332 (z k)) (d k)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨k,
            none⟩)
    · exact (core_arithmetic_eq_lem_17594 (φ := IsCoreArithmeticPropPred90 1 m h_eq_hyp_5784 h_step_hyp_45810) (Sum.inl (some ⟨k, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · exact hcol.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact hcol.mono fun _ _ h => combinatorics_graph_eq_lem_3760 (a := fun i => coreArithmeticDef_1374 n 0 (matrixDef_332 (x i)) (c i))
        (fun i => IsCoreArithmeticEqPred2684 0 (matrixDef_332 (x i)) (c i)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨i,
            none⟩)
    · exact (core_arithmetic_eq_lem_17594 (φ := IsCoreArithmeticPropPred90 1 m h_eq_hyp_5784 h_step_hyp_45810) (Sum.inr (some ⟨i, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · fin_cases j
      · exact (core_arithmetic_eq_lem_2930 (χ := h_eq_hyp_5784) (ψ := h_step_hyp_45810) (convexMeasureDef_462 := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
      · exact (core_arithmetic_eq_lem_9158 (χ := h_eq_hyp_5784) (ψ := h_step_hyp_45810) (convexMeasureDef_462 := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
  · intro s
    simp only [h_eq_hyp_5784, h_step_hyp_45810, core_arithmetic_eq_lem_1140, log_card_eq_of_matrix_lem_2, tensor_liouville_eq_lem_886, core_arithmetic_eq_lem_656]
    linarith

theorem log_exp_card_le_lem_44 {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (matrixDef_94 n m (artinGaloisDef δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((matrixDef_894 n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let μ : (κ × ι) × ConvexMeasureGlueNs2 n → ℚ := fun σ => m σ.1.1 σ.1.2
  let φ₁ := IsCoreArithmeticPropPred72 (matrixDef_94 n m 0 z d x c) μ (IsMatrixPropPred26 n m 0 z d x c) Prod.snd (combinatoricsGraphDef_624 δ)
  let a₂ := ext (matrixDef_894 n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => artinGaloisDef δ
  let φ₂ := IsCoreArithmeticPropPred72 (matrixDef_894 n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => artinGaloisDef δ
  let φ₃ := IsCoreArithmeticPropPred72 a₂ μ φ₂ (fun σ => some σ.1.1) fun _ : Unit => artinGaloisDef δ + !₂[0, 1]
  have k₀ := combinatorics_graph_eq_lem_6166 (n := n) m z d x c 0
  have e₂ := (core_arithmetic_eq_lem_11440 (μ := μ) (φ := IsMatrixPropPred26 n m 0 z d x c) Prod.snd
    (combinatoricsGraphDef_624 δ)).log_exp_card_le_lem_10 F (fun σ => some σ.1.2) (fun _ : Unit => 0)
      (fun _ => (k₀.1.ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1) (fun _ : Unit
          => artinGaloisDef δ) hG
  have e₃ := (core_arithmetic_eq_lem_11440 (μ := μ) (φ := φ₁) (fun σ => some σ.1.2)
    fun _ : Unit => artinGaloisDef δ).log_exp_card_le_lem_10 F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
      (fun _ => ((k₀.2.ext _ _).ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1)
      (fun _ : Unit => artinGaloisDef δ + !₂[0, 1]) hG
  have h_ne_zero_hyp_1368 : CoreArithmeticNs3734 _ φ₃ (artinGaloisDef δ) Prod.snd := ((core_arithmetic_prop_lem_2020 _ _ 0).ext _ _).ext _ _
  have hA1 : CoreArithmeticNs3734 _ φ₃ (artinGaloisDef δ + !₂[0, 1]) Prod.snd :=
    ((core_arithmetic_prop_lem_2020 _ _ 1).ext _ _).ext _ _
  have hB0 : CoreArithmeticNs3734 _ φ₃ (artinGaloisDef δ) fun σ => some σ.1.2 := (core_arithmetic_prop_lem_2020 _ _ ()).ext _ _
  have hB1 : CoreArithmeticNs3734 _ φ₃ (artinGaloisDef δ + !₂[0, 1]) fun σ => some σ.1.1 := core_arithmetic_prop_lem_2020 _ _ ()
  rw [combinatorics_graph_eq_lem_2104 hδ (add_zero _).symm] at e₂
  rw [combinatorics_graph_eq_lem_2104 hδ (congrArg (artinGaloisDef δ + ·) (zero_add _).symm)] at e₃
  have e₄ := (log_card_eq_lem_44 m z (fun k => d k - e) x (fun i => c i - e) (artinGaloisDef δ)).combinatorics_graph_le_lem_722
    (core_arithmetic_eq_lem_11440 (a := a₂) (μ := μ) (φ := φ₂) (fun σ => some σ.1.1) fun _ : Unit => artinGaloisDef δ + !₂[0, 1])
        ?_ (c := -(2 * e)) ?_ F hG
  · exact e₄.trans (mul_le_mul_of_nonneg_left (e₃.trans (mul_le_mul_of_nonneg_right e₂
      (Real.exp_pos _).le))
      (Real.exp_pos _).le)
  · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩))
    · exact (((k₀.2.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => combinatorics_graph_eq_lem_3760 (a := fun k => coreArithmeticDef_1374 n (artinGaloisDef δ) (matrixDef_332 (z k)) (d k - e))
        (fun k => IsCoreArithmeticEqPred2684 (artinGaloisDef δ) (matrixDef_332 (z k)) (d k - e)) (Option.some.inj (hB1 s s' h)) (hA1 s s' h)
            (some ⟨k, none⟩)
    · exact ((((core_arithmetic_eq_lem_17594 (φ := IsMatrixPropPred26 n m 0 z d x c) (Sum.inl (some ⟨k, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
    · exact (((k₀.1.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => combinatorics_graph_eq_lem_3760 (a := fun i => coreArithmeticDef_1374 n (artinGaloisDef δ) (matrixDef_332 (x i)) (c i - e))
        (fun i => IsCoreArithmeticEqPred2684 (artinGaloisDef δ) (matrixDef_332 (x i)) (c i - e)) (Option.some.inj (hB0 s s' h)) (h_ne_zero_hyp_1368 s s' h)
            (some ⟨i, none⟩)
    · exact ((((core_arithmetic_eq_lem_17594 (φ := IsMatrixPropPred26 n m 0 z d x c) (Sum.inr (some ⟨i, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
  · intro s
    simp only [a₂, φ₂, φ₁, μ, matrixDef_894, core_arithmetic_eq_lem_1140, log_card_eq_lem_24]
    linarith

theorem combinatorics_graph_prop_lem_436 [Nonempty (ConvexMeasureGlueNs2 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r,
    0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (ConvexMeasureGlueNs2 n))
    let L := (matrixDef_94 n m (artinGaloisDef δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (matrixDef_94 n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card
        (Option κ))))) ≤ H := by
  intro e L H
  have hΛ : 2 * e = δ * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) := by simp only [e]; ring
  have h1 := log_exp_card_le_lem (n := n) F m z d x c hδ.le hz hx one_pos
  have h2 := exp_le_lem_682 (n := n) F m z d x c hδ hz hx e one_pos
  have h3 := log_exp_card_le_lem_2 (n := n) F m z d x c hδ.le one_pos
  have h4 := log_exp_card_le_lem_44 (n := n) F m z d x c hδ.le e one_pos
  simp only [div_one, hΛ] at h1 h2 h3 h4
  refine ⟨le_of_mul_le_mul_right (h1.trans (h2.trans_eq (mul_comm _ _))) (Real.exp_pos _), ?_⟩
  have hL : L ≤ H * (Real.exp (δ * Real.log (Fintype.card (Option ι))) *
      Real.exp (δ * Real.log (Fintype.card (Option κ)))) := by
    refine h4.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3
      (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [Real.exp_neg]
    field_simp
    rfl
  rwa [mul_add, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, ← mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
