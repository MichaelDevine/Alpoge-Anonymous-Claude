module
public import Proofs.PolynomialRings.PolynomialRingsNs806PolynomialRings614

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs806

open MvPolynomial MatrixLinearNs24 Matrix Arithmetic2.MatrixLinearNs88 CoreArithmeticNs758 TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}

private theorem matrix_linear_mem_lem_1024 (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] {ι : Type} {y : ι → K} {x : K} (hx : x ∈ convexMeasureDef_208 R y) : x ∈ convexMeasureDef_208 B y := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply R B K]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

private def MatrixLinearNs2056 {ι : Type} (y : ι → K) (h : R) (x : K) : Prop :=
  ∃ N : ℕ, algebraMap R K h ^ N * x ∈ convexMeasureDef_208 R y ∧ (algebraMap R K h = 0 → N = 0)

private theorem MatrixLinearNs2056.add {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : MatrixLinearNs2056 y h x)
    (hx' : MatrixLinearNs2056 y h x') : MatrixLinearNs2056 y h (x + x') := by
  obtain ⟨M, hM, prop_fld_1538⟩ := hx
  obtain ⟨N, hN, val_fld_4070⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [prop_fld_1538 h0, val_fld_4070 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x + x') = algebraMap R K h ^ N * (algebraMap R K h ^ M * x) +
      algebraMap R K h ^ M * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact add_mem (mul_mem (pow_mem ((convexMeasureDef_208 R y).algebraMap_mem h) _) hM)
    (mul_mem (pow_mem ((convexMeasureDef_208 R y).algebraMap_mem h) _) hN)

private theorem MatrixLinearNs2056.mul {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : MatrixLinearNs2056 y h x)
    (hx' : MatrixLinearNs2056 y h x') : MatrixLinearNs2056 y h (x * x') := by
  obtain ⟨M, hM, prop_fld_1538⟩ := hx
  obtain ⟨N, hN, val_fld_4070⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [prop_fld_1538 h0, val_fld_4070 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x * x') =
      (algebraMap R K h ^ M * x) * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact mul_mem hM hN

private theorem MatrixLinearNs2056.matrix_linear_prop_lem_36 {ι : Type} {y : ι → K} {h : R} {x : K} (hx : x ∈ convexMeasureDef_208 R y) :
    MatrixLinearNs2056 y h x :=
  ⟨0, by rwa [pow_zero, one_mul], fun _ => rfl⟩

private theorem matrix_linear_prop_lem_514 {ι : Type} (y : ι → K) (h : R) {x : K}
    (hx : x ∈ convexMeasureDef_208 (matrixLinearDef_4 K h) y) : MatrixLinearNs2056 y h x := by
  have hbase : ∀ b ∈ matrixLinearDef_4 K h, MatrixLinearNs2056 y h b := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      by_cases h0 : algebraMap R K h = 0
      · exact MatrixLinearNs2056.matrix_linear_prop_lem_36 (by rw [h0, _root_.inv_zero]; exact zero_mem _)
      · exact ⟨1, by rw [pow_one, _root_.mul_inv_cancel₀ h0]; exact one_mem _, fun h' => absurd h' h0⟩
    | algebraMap r => exact MatrixLinearNs2056.matrix_linear_prop_lem_36 ((convexMeasureDef_208 R y).algebraMap_mem r)
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    exact MatrixLinearNs2056.matrix_linear_prop_lem_36 (polynomial_rings_le_lem_258 R y p.1 p.2)
  | algebraMap b => exact hbase b b.2
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb

private theorem DerivSumStruct {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : ConvexMeasureNs1584 F B) (c : F.val_fld_2828) :
    ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ convexMeasureDef_208 B F.coord) ∧
      (∀ m, V m ∈ convexMeasureDef_208 R F.coord) ∧ ∀ j, F.val_fld_3646 c j = ∑ m, U m * F.deriv j (V m) := by
  have hgr := π.prop_fld_930.gradient F.origin c
  rw [π.prop_fld_2108] at hgr
  have hy : F.coord F.origin ≠ 0 := F.witt_subspace_ne_zero_lem_272 F.origin
  suffices H : ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ convexMeasureDef_208 B F.coord) ∧
      (∀ m, V m ∈ convexMeasureDef_208 R F.coord) ∧ ∀ j, (F.coord F.origin ^ 4)⁻¹ * (F.coord F.origin ^ 4 • F.val_fld_3646 c) j =
        ∑ m, U m * F.deriv j (V m) by
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := H
    refine ⟨κ, inferInstance, U, V, hU, hV, fun j => ?_⟩
    rw [← hrep j, Pi.smul_apply, smul_eq_mul, _root_.inv_mul_cancel_left₀ (pow_ne_zero 4 hy)]
  generalize F.coord F.origin ^ 4 • F.val_fld_3646 c = v at hgr ⊢
  induction hgr using Submodule.span_induction with
  | mem v core_arithmetic_eq_lem_15176 =>
    obtain ⟨w, hw, a, b, rfl⟩ := core_arithmetic_eq_lem_15176
    have hw' : w / F.coord F.origin ^ 2 ∈ convexMeasureDef_208 B F.coord := (polynomialRingsDef_474 B F.coord F.origin 2 ⟨w, hw⟩).2
    refine ⟨Bool, inferInstance, fun t => if t then w / F.coord F.origin ^ 2 * (F.coord b / F.coord F.origin) else -(w / F.coord F.origin ^ 2 * (F.coord a / F.coord F.origin)),
      fun t => if t then F.coord a / F.coord F.origin else F.coord b / F.coord F.origin, fun t => ?_, fun t => ?_, fun j => ?_⟩
    · cases t
      · exact neg_mem (mul_mem hw' (polynomial_rings_le_lem_258 B _ a F.origin))
      · exact mul_mem hw' (polynomial_rings_le_lem_258 B _ b F.origin)
    · cases t
      · exact polynomial_rings_le_lem_258 R _ b F.origin
      · exact polynomial_rings_le_lem_258 R _ a F.origin
    have hq : ∀ a, F.deriv j (F.coord a) = F.coord a / F.coord F.origin * F.deriv j (F.coord F.origin) + F.coord F.origin * F.deriv j (F.coord a / F.coord F.origin) :=
      fun a => by
        have := (F.deriv j).leibniz (F.coord a / F.coord F.origin) (F.coord F.origin)
        rwa [div_mul_cancel₀ _ hy, smul_eq_mul, smul_eq_mul] at this
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Pi.smul_apply, smul_eq_mul,
      π.deriv_eq, hq a, hq b]
    field_simp
    ring
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun m => m.elim, fun m => m.elim,
      fun j => by simp⟩
  | add v v' _ _ core_arithmetic_eq_lem_15176 hv' =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := core_arithmetic_eq_lem_15176
    obtain ⟨κ', _, U', V', hU', hV', h_eq_hyp_5202⟩ := hv'
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim U U', Sum.elim V V', fun m => ?_, fun m => ?_,
      fun j => ?_⟩
    · cases m
      · exact hU _
      · exact hU' _
    · cases m
      · exact hV _
      · exact hV' _
    rw [Fintype.sum_sum_type, Pi.add_apply, mul_add, hrep j, h_eq_hyp_5202 j]
    rfl
  | smul r v _ core_arithmetic_eq_lem_15176 =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := core_arithmetic_eq_lem_15176
    refine ⟨κ, inferInstance, fun m => algebraMap B K r * U m, V,
      fun m => mul_mem ((convexMeasureDef_208 B F.coord).algebraMap_mem r) (hU m), hV, fun j => ?_⟩
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm, hrep j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

private theorem sum_eq_of_deriv_lem {B S : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : ConvexMeasureNs1584 F B) (L : Fin g → convexMeasureDef_208 B F.coord → S) (ev : S → K)
    (hf : ∀ i v, algebraMap B K (π.mvpolyPolyIdealDef i) * ev (L i v) = π.prop_fld_930.field π.base i v) {E : Type}
    (ι : E → F.val_fld_2828) (e : E) {κ : Type} [Fintype κ] (U : κ → K) (V : κ → convexMeasureDef_208 B F.coord)
    (hrep : ∀ j, F.val_fld_3646 (ι e) j = ∑ m, U m * F.deriv j (V m)) (a : Fin g) :
    algebraMap B K (polynomialRingsDef_614 π ι e a) = ∑ m, U m * ev (L a (V m)) := by
  have hw : IsUnit (π.mvpolyPolyIdealDef a) := by
    unfold ConvexMeasureNs1584.mvpolyPolyIdealDef polynomialRingsDef_886
    split_ifs
    · exact isUnit_one
    · exact π.val_fld_2844
  refine mul_left_cancel₀ (hw.map (algebraMap B K)).ne_zero ?_
  rw [← map_mul, polynomialRingsDef_614, mul_left_comm, Ring.mul_inverse_cancel _ hw, mul_one, Finset.mul_sum]
  have hf' : ∀ f, π.prop_fld_930.field π.base a f =
      ∑ j, π.prop_fld_930.mvpolyPolyMvpolyDef_354 π.base a j * F.deriv j f := fun f => by
    rw [π.prop_fld_930.matrix_det_deriv_eq_lem_20, ← π.prop_fld_930.matrix_det_sum_eq_lem_6]
    simp [π.deriv_eq]
  have e₁ : ∀ m, algebraMap B K (π.mvpolyPolyIdealDef a) * (U m * ev (L a (V m))) =
      ∑ j, U m * (π.prop_fld_930.mvpolyPolyMvpolyDef_354 π.base a j * F.deriv j (V m)) := fun m => by
    rw [mul_left_comm, hf a (V m), hf', Finset.mul_sum]
  simp_rw [e₁]
  rw [Finset.sum_comm]
  have hc := π.prop_fld_930.sum_eq_lem_2608 π.base a (ι e)
  rw [π.prop_fld_2108, π.polynomial_rings_eq_lem_3164] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrep j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem matrix_linear_eq_lem_7640 {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T]
    [Algebra B T] {π : ConvexMeasureNs1584 F B} {𝒟 : MatrixLinearStruct340 F B T} (hs : π.CombinatoricsGraphNs192 𝒟) (c : F.val_fld_466) :
    𝒟.pole c = 𝒟.red ↑(polynomialRingsDef_612 B F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹ := by
  rw [hs.2.2.2.2.1 c, hs.2.1]
  rfl

variable {h h' : R} {T T' : Type} [CommRing T] [Algebra (matrixLinearDef_4 K h) T] [CommRing T']
  [Algebra (matrixLinearDef_4 K h') T']

private theorem matrix_linear_prop_lem_1306 {WittSubspaceNs134 h_step_hyp_3726 : Type} [CommRing WittSubspaceNs134] [Algebra T WittSubspaceNs134] [CommRing h_step_hyp_3726]
    [Algebra T' h_step_hyp_3726] {n n' : ℕ}
    {𝒟 : SchemesCurvesNs262 g n n' F.val_fld_466 (matrixLinearDef_4 K h) (convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord) T WittSubspaceNs134}
    {h_step_hyp_48896 : SchemesCurvesNs262 g n n' F.val_fld_466 (matrixLinearDef_4 K h') (convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) T' h_step_hyp_3726}
    (hb : 𝒟.base = algebraMap (matrixLinearDef_4 K h) T) (hb' : h_step_hyp_48896.base = algebraMap (matrixLinearDef_4 K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h) F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹)
    (hp' : ∀ c, h_step_hyp_48896.pole c = h_step_hyp_48896.red ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h') F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹)
    (ψ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896)
    (hc : ∀ r, ψ.mvpolyPolySuppDef_80 (algebraMap (matrixLinearDef_4 K h) T (algebraMap R _ r)) =
      algebraMap (matrixLinearDef_4 K h') T' (algebraMap R _ r))
    {x : K} (hx : x ∈ convexMeasureDef_208 R F.coord) (h₁ : x ∈ convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord)
    (h₂ : x ∈ convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) : ψ.onFun (𝒟.red ⟨x, h₁⟩) = h_step_hyp_48896.red ⟨x, h₂⟩ := by
  have hinv : ∀ c, ψ.onFun (𝒟.red ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h) F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹) =
      h_step_hyp_48896.red ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h') F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹ := fun c => by
    rw [← hp, ← hp', ψ.prop_fld_1334]
  have hdir : ∀ c, ψ.onFun (𝒟.red ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h) F.witt_subspace_ne_zero_lem_272 F.origin c)) =
      h_step_hyp_48896.red ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h') F.witt_subspace_ne_zero_lem_272 F.origin c) := fun c => by
    refine left_inv_eq_right_inv (a := h_step_hyp_48896.red ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h') F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹)
      ?_ ?_
    · rw [← hinv c, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
  revert h₁ h₂
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hz
    intro h₁ h₂
    have e₁ : (⟨_, h₁⟩ : convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord) =
        ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h) F.witt_subspace_ne_zero_lem_272 F.origin a) *
          ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h) F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.witt_subspace_ne_zero_lem_272 F.origin)).symm
    have e₂ : (⟨_, h₂⟩ : convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) =
        ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h') F.witt_subspace_ne_zero_lem_272 F.origin a) *
          ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h') F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.witt_subspace_ne_zero_lem_272 F.origin)).symm
    rw [e₁, e₂, map_mul, map_mul, map_mul, hdir a, hinv c]
  | algebraMap r =>
    intro h₁ h₂
    have e₁ : (⟨algebraMap R K r, h₁⟩ : convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord) =
        algebraMap (matrixLinearDef_4 K h) _ (algebraMap R _ r) := Subtype.ext rfl
    have e₂ : (⟨algebraMap R K r, h₂⟩ : convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) =
        algebraMap (matrixLinearDef_4 K h') _ (algebraMap R _ r) := Subtype.ext rfl
    rw [e₁, e₂, 𝒟.artin_galois_eq_lem_5758, h_step_hyp_48896.artin_galois_eq_lem_5758, ψ.prop_fld_790, hb, hb', hc]
  | add x x' hx hx' ihx h_step_hyp_20140 =>
    intro h₁ h₂
    have e₁ : (⟨x + x', h₁⟩ : convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord) =
        ⟨x, matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h) hx⟩ + ⟨x', matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h) hx'⟩ := rfl
    have e₂ : (⟨x + x', h₂⟩ : convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) =
        ⟨x, matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h') hx⟩ + ⟨x', matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_add, ihx (matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h) hx) (matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h') hx), h_step_hyp_20140 (matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h) hx') (matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h') hx')]
  | mul x x' hx hx' ihx h_step_hyp_20140 =>
    intro h₁ h₂
    have e₁ : (⟨x * x', h₁⟩ : convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord) =
        ⟨x, matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h) hx⟩ * ⟨x', matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h) hx'⟩ := rfl
    have e₂ : (⟨x * x', h₂⟩ : convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) =
        ⟨x, matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h') hx⟩ * ⟨x', matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_mul, ihx (matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h) hx) (matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h') hx), h_step_hyp_20140 (matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h) hx') (matrix_linear_mem_lem_1024 (matrixLinearDef_4 K h') hx')]

private theorem matrix_linear_prop_lem_892 {WittSubspaceNs134 h_step_hyp_3726 : Type} [CommRing WittSubspaceNs134] [Algebra T WittSubspaceNs134] [CommRing h_step_hyp_3726]
    [Algebra T' h_step_hyp_3726] {n n' : ℕ} {π : ConvexMeasureNs1584 F (matrixLinearDef_4 K h)} {π' : ConvexMeasureNs1584 F (matrixLinearDef_4 K h')}
    {𝒟 : SchemesCurvesNs262 g n n' F.val_fld_466 (matrixLinearDef_4 K h) (convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord) T WittSubspaceNs134}
    {h_step_hyp_48896 : SchemesCurvesNs262 g n n' F.val_fld_466 (matrixLinearDef_4 K h') (convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) T' h_step_hyp_3726}
    (hb : 𝒟.base = algebraMap (matrixLinearDef_4 K h) T) (hb' : h_step_hyp_48896.base = algebraMap (matrixLinearDef_4 K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h) F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹)
    (hp' : ∀ c, h_step_hyp_48896.pole c = h_step_hyp_48896.red ↑(polynomialRingsDef_612 (matrixLinearDef_4 K h') F.witt_subspace_ne_zero_lem_272 F.origin c)⁻¹)
    (hf : ∀ i v, algebraMap (matrixLinearDef_4 K h) K (π.mvpolyPolyIdealDef i) * (𝒟.val_fld_3152 i v : K) =
      π.prop_fld_930.field π.base i v)
    (hf' : ∀ i v, algebraMap (matrixLinearDef_4 K h') K (π'.mvpolyPolyIdealDef i) * (h_step_hyp_48896.val_fld_3152 i v : K) =
      π'.prop_fld_930.field π'.base i v) (ψ : 𝒟.SchemesCurvesNs576 h_step_hyp_48896)
    (hc : ∀ r, ψ.mvpolyPolySuppDef_80 (algebraMap (matrixLinearDef_4 K h) T (algebraMap R _ r)) =
      algebraMap (matrixLinearDef_4 K h') T' (algebraMap R _ r))
    {E : Type} (ι : E → F.val_fld_2828) (e : E) :
    ψ.matrix *ᵥ (fun i => ψ.mvpolyPolySuppDef_80 (algebraMap (matrixLinearDef_4 K h) T (polynomialRingsDef_614 π ι e i))) =
      fun i => algebraMap (matrixLinearDef_4 K h') T' (polynomialRingsDef_614 π' ι e i) := by
  classical
  obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := DerivSumStruct π (ι e)
  choose N hN val_fld_4070 using fun m => matrix_linear_prop_lem_514 F.coord h (hU m)
  set H := algebraMap R K h with hH
  set M := ∑ m, N m with hM
  have h_mem_hyp_4030 : H ∈ convexMeasureDef_208 R F.coord := (convexMeasureDef_208 R F.coord).algebraMap_mem h
  have val_fld_5000 : ∀ m, H ^ M * U m ∈ convexMeasureDef_208 R F.coord := fun m => by
    have hle : N m ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (pow_mem h_mem_hyp_4030 _) (hN m)
  have prop_fld_1538 : H = 0 → M = 0 := fun h0 => Finset.sum_eq_zero fun m _ => val_fld_4070 m h0
  let V₁ : κ → convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord := fun m => ⟨V m, matrix_linear_mem_lem_1024 _ (hV m)⟩
  let V₂ : κ → convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord := fun m => ⟨V m, matrix_linear_mem_lem_1024 _ (hV m)⟩
  have hc₁ := sum_eq_of_deriv_lem π _ _ hf ι e U V₁ hrep
  have hc₂ := sum_eq_of_deriv_lem π' _ _ hf' ι e U V₂ hrep
  let χ : convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord →+* _ := ψ.onFun.comp 𝒟.red
  let u : convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord := ⟨H ^ M, matrix_linear_mem_lem_1024 _ (pow_mem h_mem_hyp_4030 _)⟩
  have hu : IsUnit (χ u) := by
    refine IsUnit.map _ ?_
    by_cases h0 : H = 0
    · have e : u = 1 := Subtype.ext (by simp [u, prop_fld_1538 h0])
      rw [e]
      exact isUnit_one
    · have hinv : H⁻¹ ∈ convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord :=
        (convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord).algebraMap_mem ⟨H⁻¹, Algebra.subset_adjoin rfl⟩
      have e : u = (⟨H, matrix_linear_mem_lem_1024 _ h_mem_hyp_4030⟩ : convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord) ^ M :=
        Subtype.ext (by simp [u])
      rw [e]
      exact IsUnit.pow M ⟨Units.mkOfMulEqOne _ ⟨H⁻¹, hinv⟩ (Subtype.ext (_root_.mul_inv_cancel₀ h0)), rfl⟩
  have hs₁ : ∀ a, algebraMap (matrixLinearDef_4 K h) (convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord) (polynomialRingsDef_614 π ι e a) =
      ∑ m, ⟨U m, hU m⟩ * 𝒟.val_fld_3152 a (V₁ m) := fun a => Subtype.ext (by simpa using hc₁ a)
  have hV₂ : ∀ m, h_step_hyp_48896.red (V₂ m) = ψ.onFun (𝒟.red (V₁ m)) := fun m =>
    (matrix_linear_prop_lem_1306 hb hb' hp hp' ψ hc (hV m) (V₁ m).2 (V₂ m).2).symm
  funext b
  apply h_step_hyp_48896.injective
  refine hu.mul_left_cancel ?_
  have hL : algebraMap T' _ ((ψ.matrix *ᵥ fun i => ψ.mvpolyPolySuppDef_80 (algebraMap (matrixLinearDef_4 K h) T
      (polynomialRingsDef_614 π ι e i))) b) = ∑ m, χ ⟨U m, hU m⟩ * h_step_hyp_48896.red (h_step_hyp_48896.val_fld_3152 b (V₂ m)) := by
    have e₁ : ∀ a, algebraMap T' _ (ψ.mvpolyPolySuppDef_80 (algebraMap (matrixLinearDef_4 K h) T (polynomialRingsDef_614 π ι e a))) =
        ∑ m, χ ⟨U m, hU m⟩ * ψ.onFun (𝒟.field a (𝒟.red (V₁ m))) := fun a => by
      rw [← ψ.prop_fld_790, ← hb, ← 𝒟.artin_galois_eq_lem_5758, hs₁ a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_mul, 𝒟.prop_fld_162]
      rfl
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, e₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have k₁ := (h_step_hyp_48896.prop_fld_162 b (V₂ m)).symm.trans ((congrArg (h_step_hyp_48896.field b) (hV₂ m)).trans
      (ψ.sum_eq_fld b _))
    simp only [Algebra.smul_def] at k₁
    refine Eq.trans ?_ (congrArg (χ ⟨U m, hU m⟩ * ·) k₁).symm
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have h_step_hyp_4516 : χ u = h_step_hyp_48896.red ⟨H ^ M, matrix_linear_mem_lem_1024 _ (pow_mem h_mem_hyp_4030 _)⟩ :=
    matrix_linear_prop_lem_1306 hb hb' hp hp' ψ hc (pow_mem h_mem_hyp_4030 _) _ _
  have h_step_hyp_16730 : ∀ m, χ u * χ ⟨U m, hU m⟩ =
      h_step_hyp_48896.red ⟨H ^ M * U m, matrix_linear_mem_lem_1024 _ (val_fld_5000 m)⟩ := fun m =>
    (map_mul χ u ⟨U m, hU m⟩).symm.trans (matrix_linear_prop_lem_1306 hb hb' hp hp' ψ hc (val_fld_5000 m) _ _)
  have h_step_hyp_38058 : χ u * algebraMap T' _ (algebraMap (matrixLinearDef_4 K h') T' (polynomialRingsDef_614 π' ι e b)) =
      h_step_hyp_48896.red (⟨H ^ M, matrix_linear_mem_lem_1024 _ (pow_mem h_mem_hyp_4030 _)⟩ *
        algebraMap (matrixLinearDef_4 K h') (convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) (polynomialRingsDef_614 π' ι e b)) := by
    simp only [RingHom.map_mul, h_step_hyp_48896.artin_galois_eq_lem_5758, hb', h_step_hyp_4516]
  refine (congrArg (χ u * ·) hL).trans (Eq.trans ?_ h_step_hyp_38058.symm)
  simp only [Finset.mul_sum, ← mul_assoc, h_step_hyp_16730, ← RingHom.map_mul, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  have := hc₂ b
  simp only [AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul] at this ⊢
  rw [show ((algebraMap (matrixLinearDef_4 K h') (convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) (polynomialRingsDef_614 π' ι e b) :
    convexMeasureDef_208 (matrixLinearDef_4 K h') F.coord) : K) = algebraMap (matrixLinearDef_4 K h') K (polynomialRingsDef_614 π' ι e b) from rfl, this,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

public theorem matrix_linear_eq_lem_12078 : IsPolynomialRingsEqPred804 := by
  intro R K E _ _ _ g F ι k _ ρ h h' T T' _ _ _ _ _ _ _ _ P P' φ e
  letI := P.algebra
  letI := P'.algebra
  have hc : ∀ r, φ.mvpolyPolySuppDef_80 (algebraMap (matrixLinearDef_4 K h) T (algebraMap R _ r)) =
      algebraMap (matrixLinearDef_4 K h') T' (algebraMap R _ r) := fun r => by
    rw [P.algebraMap_eq, P'.algebraMap_eq]
    exact φ.prop_fld_1528 (ρ.red r)
  have e₁ := P.standard.1
  have e₂ := P'.standard.1
  change φ.matrix *ᵥ (fun i => φ.mvpolyPolySuppDef_80 (P.schemesCurvesDef_320.base (polynomialRingsDef_614 P.patch ι e i))) =
    fun i => P'.schemesCurvesDef_320.base (polynomialRingsDef_614 P'.patch ι e i)
  rw [e₁, e₂]
  exact matrix_linear_prop_lem_892 P.standard.1 P'.standard.1 (matrix_linear_eq_lem_7640 P.standard) (matrix_linear_eq_lem_7640 P'.standard)
    P.standard.2.2.2.2.2.2 P'.standard.2.2.2.2.2.2 φ.toSchemesCurvesNs576 hc ι e

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs806
