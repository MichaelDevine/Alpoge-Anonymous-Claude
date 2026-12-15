module
public import Proofs.SchemesCurves.CoreArithmeticNs758InjSumEq

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem matrix_linear_mem_lem_854 (P : SchemesCurvesNs168 B ν g y) (hy : ∀ a, y a ≠ 0) (E : Fin g → ν)
    (i : Fin g) {f : K} (hf : f ∈ convexMeasureDef_208 B y) : P.field E i f ∈ convexMeasureDef_208 B y := by
  unfold convexMeasureDef_208 at *
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hx
    exact polynomial_rings_ne_zero_lem_258 B y c (P.matrix_linear_mem_lem_1720 hy E i (submodule_abs_mem_lem_46 y a c))
  | algebraMap r => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hz) (mul_mem hz' hx)

private def matrixLinearDef_508 (P : SchemesCurvesNs168 B ν g y) : Derivation B (convexMeasureDef_208 B y) (Fin g → K) where
  toFun t j := P.deriv j t
  map_add' a b := by ext j; simp
  map_smul' r a := by ext j; simp
  map_one_eq_zero' := by ext j; simp
  leibniz' a b := by ext j; simp [Subalgebra.smul_def]

private theorem deriv_eq_lem_216 (P : SchemesCurvesNs168 B ν g y) (t : convexMeasureDef_208 B y) :
    matrixLinearDef_508 P t = fun j => P.deriv j t :=
  rfl

private abbrev derivDef_96 (P : SchemesCurvesNs168 B ν g y) : Ω[convexMeasureDef_208 B y⁄B] →ₗ[convexMeasureDef_208 B y] Fin g → K :=
  (matrixLinearDef_508 P).liftKaehlerDifferential

private theorem deriv_eq_lem_250 (P : SchemesCurvesNs168 B ν g y) (t : convexMeasureDef_208 B y) :
    derivDef_96 P (KaehlerDifferential.D B (convexMeasureDef_208 B y) t) = fun j => P.deriv j t :=
  (matrixLinearDef_508 P).liftKaehlerDifferential_comp_D t

private theorem inj_prop_lem_30 (P : SchemesCurvesNs168 B ν g y) (hP : IsSchemesCurvesPropPred18 P) :
    Function.Injective (derivDef_96 P) := by
  refine (injective_iff_map_eq_zero _).mpr fun ω hω => ?_
  have hmem : ω ∈ Submodule.span (convexMeasureDef_208 B y) (Set.range (KaehlerDifferential.D B (convexMeasureDef_208 B y))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  obtain ⟨n, u, v, rfl⟩ := Submodule.mem_span_set'.mp hmem
  choose w hw using fun i => (v i).2
  simp only [← hw] at hω ⊢
  refine hP n u w fun j => ?_
  have h := congrFun hω j
  simpa [map_sum, deriv_eq_lem_250, deriv_eq_lem_216, Subalgebra.smul_def] using h


private theorem sum_exists_of_submodule_deriv_lem (P : SchemesCurvesNs168 B ν g y) {c : ι} {x : Fin g → K}
    (hx : x ∈ Submodule.span (artin_galois_eq_lem_7100 B y c) (Set.range fun a j => P.deriv j (y a / y c))) :
    ∃ (m : ℕ) (u v : Fin m → convexMeasureDef_208 B y),
      (∀ i, (u i : K) ∈ artin_galois_eq_lem_7100 B y c ∧ (v i : K) ∈ artin_galois_eq_lem_7100 B y c) ∧
        derivDef_96 P (∑ i, u i • KaehlerDifferential.D B (convexMeasureDef_208 B y) (v i)) = x := by
  obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.mp hx
  choose a ha using fun i => (w i).2
  refine ⟨n, fun i => ⟨f i, polynomial_rings_ne_zero_lem_258 B y c (f i).2⟩,
    fun i => ⟨y (a i) / y c, polynomial_rings_le_lem_258 B y (a i) c⟩,
    fun i => ⟨(f i).2, submodule_abs_mem_lem_46 y (a i) c⟩, ?_⟩
  rw [← hw]
  ext j
  simp [map_sum, deriv_eq_lem_216, Subalgebra.smul_def, ← ha]

private theorem deriv_sum_eq_lem_80 (P : SchemesCurvesNs168 B ν g y) (E : Fin g → ν) (f : K)
    (j : Fin g) :
    ∑ i, P.field E i f * P.val_fld_3646 (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
  have h := congrFun (P.det_eq_of_submodule_matrix_lem E fun j => P.deriv j f) j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [SchemesCurvesNs168.field]

private theorem matrix_linear_eq_lem_11494 (P : SchemesCurvesNs168 B ν g y) (E : Fin g → ν) (k i : Fin g) :
    algebraMap B K (P.minor (Function.update E k (E i))) =
      if i = k then algebraMap B K (P.minor E) else 0 := by
  split_ifs with h
  · rw [h, Function.update_eq_self]
  · rw [P.matrix_det_eq_fld]
    refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
    ext l
    simp [Function.update_of_ne h, Function.update_self]

private theorem sum_eq_lem_1968 (P : SchemesCurvesNs168 B ν g y) (E : Fin g → ν) (k : Fin g)
    (c : Fin g → K) :
    ∑ j, P.mvpolyPolyMvpolyDef_354 E k j * ∑ i, c i * P.val_fld_3646 (E i) j = c k * algebraMap B K (P.minor E) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (c _), ← Finset.mul_sum, P.sum_eq_lem_2608,
    matrix_linear_eq_lem_11494]
  simp

private theorem matrix_linear_eq_lem_5118 {u : B} (hu : IsUnit u) (i : Fin g) :
    polynomialRingsDef_886 u i * polynomialRingsDef_886 (↑hu.unit⁻¹ : B) i = 1 := by
  unfold polynomialRingsDef_886
  split_ifs <;> simp

theorem matrix_linear_eq_lem_10186 : IsSchemesCurvesExistsPred162 := by
  intro B K ι ν _ _ _ _ g y P E hy hu hP
  have hinj := inj_prop_lem_30 P hP
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have hrange : ∀ e, ∃ ω, derivDef_96 P ω = P.val_fld_3646 e := fun e =>
    have ⟨_, _, _, _, h⟩ := sum_exists_of_submodule_deriv_lem P (P.submodule_deriv_mem_lem hy c₀ e)
    ⟨_, h⟩
  choose ω hω using hrange
  set A := algebraMap B K
  set tensor_liouville_eq_lem_620 : B := ↑hu.unit⁻¹
  let s : Fin g → B := fun i => polynomialRingsDef_886 (P.minor E) i * tensor_liouville_eq_lem_620
  let h_step_hyp_1312 : Fin g → B := fun i => polynomialRingsDef_886 tensor_liouville_eq_lem_620 i
  let e : Fin g → Ω[convexMeasureDef_208 B y⁄B] := fun i => s i • ω (E i)
  have h_step_hyp_17968 : ∀ i, derivDef_96 P (e i) = s i • P.val_fld_3646 (E i) := fun i => by
    simp [e, hω]
  have h_step_hyp_14074 : ∀ i, h_step_hyp_1312 i * s i = tensor_liouville_eq_lem_620 := fun i => by
    linear_combination tensor_liouville_eq_lem_620 * matrix_linear_eq_lem_5118 hu i
  have artin_galois_eq_lem_9628 : ∀ i, s i * (P.minor E * h_step_hyp_1312 i) = 1 := fun i => by
    linear_combination polynomialRingsDef_886 (P.minor E) i * h_step_hyp_1312 i * hu.val_inv_mul +
      matrix_linear_eq_lem_5118 hu i
  let coeff : convexMeasureDef_208 B y → Fin g → convexMeasureDef_208 B y := fun v i =>
    ⟨h_step_hyp_1312 i • P.field E i v, Subalgebra.smul_mem _ (matrix_linear_mem_lem_854 P hy E i v.2) _⟩
  have hcoeff : ∀ v i, (coeff v i : K) = A (h_step_hyp_1312 i) * P.field E i v := fun v i =>
    Algebra.smul_def _ _
  have hD : ∀ v, KaehlerDifferential.D B (convexMeasureDef_208 B y) v = ∑ i, coeff v i • e i := by
    intro v
    apply hinj
    rw [deriv_eq_lem_250]
    ext j
    simp only [map_sum, LinearMap.map_smul, h_step_hyp_17968, Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def]
    calc P.deriv j v = ∑ i, A tensor_liouville_eq_lem_620 * (P.field E i v * P.val_fld_3646 (E i) j) := by
          rw [← Finset.mul_sum, deriv_sum_eq_lem_80, ← mul_assoc, ← map_mul, hu.val_inv_mul,
            map_one, one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
          change _ = (coeff v i : K) * _
          rw [hcoeff, ← h_step_hyp_14074 i, map_mul]
          ring
  have hli : LinearIndependent (convexMeasureDef_208 B y) e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h := congrArg (fun ω => ∑ j, P.mvpolyPolyMvpolyDef_354 E k j * derivDef_96 P ω j) hc
    simp only [map_sum, LinearMap.map_smul, h_step_hyp_17968, Finset.sum_apply, Pi.smul_apply, map_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    simp only [Algebra.smul_def] at h
    have hk := sum_eq_lem_1968 P E k fun i => algebraMap (convexMeasureDef_208 B y) K (c i) * A (s i)
    have h2 : algebraMap (convexMeasureDef_208 B y) K (c k) * A (s k) * A (P.minor E) = 0 := by
      rw [← hk]
      simpa only [mul_assoc] using h
    have h' := congrArg (· * A (h_step_hyp_1312 k)) h2
    simp only [zero_mul] at h'
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, artin_galois_eq_lem_9628, map_one, mul_one] at h'
    exact Subtype.ext h'
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span (convexMeasureDef_208 B y) (Set.range e) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [hD v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6, fun v i => ?_, fun c a => ?_⟩
  · have h : KaehlerDifferential.D B (convexMeasureDef_208 B y) v =
        ∑ i, coeff v i • Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6 i := by
      simp only [Module.Basis.mk_apply, hD v]
    rw [h, Module.Basis.repr_sum_self, hcoeff, ← mul_assoc, ← map_mul, matrix_linear_eq_lem_5118,
      map_one, one_mul]
  · obtain ⟨m, u, v, hmem, zmodDef_48⟩ :=
      sum_exists_of_submodule_deriv_lem P (Submodule.smul_of_tower_mem _ (s a) (P.submodule_deriv_mem_lem hy c (E a)))
    refine ⟨m, u, v, hmem, ?_⟩
    rw [Module.Basis.mk_apply]
    exact hinj (by rw [h_step_hyp_17968, zmodDef_48])

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
