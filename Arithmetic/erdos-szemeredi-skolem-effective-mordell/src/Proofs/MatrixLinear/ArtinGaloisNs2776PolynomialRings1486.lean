module
public import Proofs.ArtinGalois.ArtinGaloisNs2776ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs2776
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem polynomial_rings_prop_lem_1486 {u x : K} (hx : x ∈ Algebra.adjoin k {u}) :
    IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin k {u}))

theorem prod_eq_of_mvpoly_poly_lem_40 (u : K) (p : k[X]) : IsIntegral (Algebra.adjoin k {u}) (aeval u p) :=
  polynomial_rings_prop_lem_1486 (aeval_mem_adjoin_singleton k u)

theorem matrix_linear_mem_lem_2250 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

open Classical in
def IsMatrixLinearExistsPred462 (k : Type) [Field k] [Algebra k K] (t f : K) : ℕ :=
  if h : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) then Nat.find h else 0

theorem matrix_linear_prop_lem_722 {t f : K} {D E : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) (hDE : D ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ E) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hDE
  rw [pow_add, ← mul_assoc]
  exact h.mul (polynomial_rings_prop_lem_1486
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) e))

open Classical in
theorem matrix_linear_le_lem_1498 {t f : K} {D : ℕ} (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) :
    IsMatrixLinearExistsPred462 k t f ≤ D := by
  classical
  have hex : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) := ⟨D, h⟩
  unfold IsMatrixLinearExistsPred462
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex h

open Classical in
theorem matrix_linear_prop_lem_2246 {t f : K} (ht : t ≠ 0) (hf : IsIntegral (Algebra.adjoin k {t}) f) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ IsMatrixLinearExistsPred462 k t f) := by
  classical
  have hex := artin_galois_prop_lem_2876 ht hf
  unfold IsMatrixLinearExistsPred462
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem matrix_linear_iff_lem_366 {t f : K} (ht : t ≠ 0)
    (hf : IsIntegral (Algebra.adjoin k {t}) f) {D : ℕ} :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) ↔ IsMatrixLinearExistsPred462 k t f ≤ D :=
  ⟨matrix_linear_le_lem_1498, matrix_linear_prop_lem_722 (matrix_linear_prop_lem_2246 ht hf)⟩

theorem matrix_linear_eq_zero_lem_326 (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t f : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hf : IsIntegral (Algebra.adjoin k {t}) f) (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t)) :
    f = 0 := by
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  have hB : IsIntegral (Algebra.adjoin k {t⁻¹}) f := by
    have hft : f = f * t * t⁻¹ := by field_simp
    rw [hft]
    exact h.mul (polynomial_rings_prop_lem_1486 (Algebra.self_mem_adjoin_singleton k _))
  obtain ⟨c, rfl⟩ := hK f (artin_galois_prop_lem_1152 ht hf hB)
  by_contra hc
  have hc' : c ≠ 0 := fun h0 => hc (by simp [h0])
  apply ht
  have h_step_hyp_23630 : IsIntegral (Algebra.adjoin k {t⁻¹}) t := by
    have mvpoly_poly_tot_deg_le_lem_206 := (polynomial_rings_prop_lem_1486
      (Subalgebra.algebraMap_mem (Algebra.adjoin k {t⁻¹}) c⁻¹)).mul h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc', map_one, one_mul] at mvpoly_poly_tot_deg_le_lem_206
  exact artin_galois_prop_lem_1152 ht
    (polynomial_rings_prop_lem_1486 (Algebra.self_mem_adjoin_singleton k t)) h_step_hyp_23630

variable {ι : Type} [Fintype ι]

structure MatrixLinearNs1742 (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop where
  integral : ∀ l, IsIntegral (Algebra.adjoin k {t}) (ω l)
  matrix_linear_eq_zero_of_matrix_sum_lem : ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
    ∃ c : ι → k[X], f = ∑ l, aeval t (c l) * ω l

theorem finrank_lin_indep_card_eq_lem (t : K) (a : k⟮t⟯) (v : K) : a • v = (a : K) * v := rfl

theorem MatrixLinearNs1742.nat_deg_eq_of_lin_indep_deriv_lem {t : K} [FiniteDimensional k⟮t⟯ K] {ω : ι → K}
    (hω : MatrixLinearNs1742 k t ω) (hcard : Fintype.card ι = finrank k⟮t⟯ K) :
    LinearIndependent k⟮t⟯ ω := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => ?_) hcard
  have hx : IsAlgebraic (Algebra.adjoin k {t}) x := by
    have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have := Algebra.IsAlgebraic.trans (Algebra.adjoin k {t}) k⟮t⟯ K
    exact Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  obtain ⟨c, hc⟩ := hω.matrix_linear_eq_zero_of_matrix_sum_lem _ hy
  have h_step_hyp_17542 : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have polynomial_rings_eq_lem_5492 : (y : K) ∈ k⟮t⟯ := algebra_adjoin_le_adjoin k {t} y.2
  have hxe : x = ∑ l, (⟨(y : K)⁻¹ * aeval t (c l),
      mul_mem (inv_mem polynomial_rings_eq_lem_5492) (matrix_linear_mem_lem_2250 t _)⟩ : k⟮t⟯) • ω l := by
    simp only [finrank_lin_indep_card_eq_lem, mul_assoc, ← Finset.mul_sum, ← hc]
    rw [Algebra.smul_def]
    field_simp
    rfl
  rw [hxe]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem matrix_linear_eq_of_lin_indep_sum_lem_6 {t : K} (ht : Transcendental k t) {ω : ι → K}
    (hli : LinearIndependent k⟮t⟯ ω) {c c' : ι → k[X]}
    (h : ∑ l, aeval t (c l) * ω l = ∑ l, aeval t (c' l) * ω l) : c = c' := by
  have h0 := Fintype.linearIndependent_iff.1 hli
    (fun l => (⟨aeval t (c l - c' l), matrix_linear_mem_lem_2250 t _⟩ : k⟮t⟯)) (by
      simp only [finrank_lin_indep_card_eq_lem, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self])
  funext l
  have hl := congrArg Subtype.val (h0 l)
  simp only [ZeroMemClass.coe_zero] at hl
  rw [← sub_eq_zero]
  exact (transcendental_iff_injective.1 ht) (by rw [hl, map_zero])

theorem MatrixLinearNs1742.artin_galois_eq_lem_134 {t : K} {ω : ι → K} (hω : MatrixLinearNs1742 k t ω) (e : ι ≃ ι) :
    MatrixLinearNs1742 k t (ω ∘ e) where
  integral l := hω.integral (e l)
  matrix_linear_eq_zero_of_matrix_sum_lem f hf := by
    obtain ⟨c, hc⟩ := hω.matrix_linear_eq_zero_of_matrix_sum_lem f hf
    refine ⟨c ∘ e, ?_⟩
    rw [hc]
    exact (e.sum_comp fun l => aeval t (c l) * ω l).symm

theorem MatrixLinearNs1742.matrix_linear_eq_of_mvpoly_poly_lem_10 [DecidableEq ι] {t : K} {ω : ι → K} (hω : MatrixLinearNs1742 k t ω)
    (convexMeasureDef_642 : ι) {a : k} (ha : a ≠ 0) (q : ι → k[X]) :
    MatrixLinearNs1742 k t (Function.update ω convexMeasureDef_642
      (algebraMap k K a * ω convexMeasureDef_642 + ∑ l ∈ univ.erase convexMeasureDef_642, aeval t (q l) * ω l)) where
  integral l := by
    rcases eq_or_ne l convexMeasureDef_642 with rfl | hl
    · rw [Function.update_self]
      refine ((polynomial_rings_prop_lem_1486 (Subalgebra.algebraMap_mem _ a)).mul
        (hω.integral _)).add (IsIntegral.sum _ fun l _ => ?_)
      exact (prod_eq_of_mvpoly_poly_lem_40 t _).mul (hω.integral l)
    · rw [Function.update_of_ne hl]
      exact hω.integral l
  matrix_linear_eq_zero_of_matrix_sum_lem f hf := by
    obtain ⟨c, hc⟩ := hω.matrix_linear_eq_zero_of_matrix_sum_lem f hf
    let c0 : k[X] := C a⁻¹ * c convexMeasureDef_642
    refine ⟨Function.update (fun l => c l - c0 * q l) convexMeasureDef_642 c0, ?_⟩
    rw [hc, ← Finset.add_sum_erase _ _ (mem_univ convexMeasureDef_642), ← Finset.add_sum_erase _ _ (mem_univ convexMeasureDef_642)]
    simp only [Function.update_self]
    have hsum : ∑ x ∈ univ.erase convexMeasureDef_642, aeval t (Function.update (fun l => c l - c0 * q l) convexMeasureDef_642 c0 x) *
        Function.update ω convexMeasureDef_642 (algebraMap k K a * ω convexMeasureDef_642 + ∑ l ∈ univ.erase convexMeasureDef_642, aeval t (q l) * ω l) x
        = ∑ x ∈ univ.erase convexMeasureDef_642, (aeval t (c x) * ω x - aeval t c0 * (aeval t (q x) * ω x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx0 := Finset.ne_of_mem_erase hx
      rw [Function.update_of_ne hx0, Function.update_of_ne hx0, map_sub, map_mul]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc0 : aeval t c0 * algebraMap k K a = aeval t (c convexMeasureDef_642) := by
      change aeval t (C a⁻¹ * c convexMeasureDef_642) * _ = _
      rw [map_mul, aeval_C, mul_comm (algebraMap k K a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ ha,
        map_one, mul_one]
    linear_combination -(ω convexMeasureDef_642) * hc0

theorem MatrixLinearNs1742.wittSubspaceDef_454 {t : K} {ω : ι → K} (hω : MatrixLinearNs1742 k t ω) (j : ι)
    (r : ι → k[X]) (hr : r j = 0) :
    MatrixLinearNs1742 k t (fun l => ω l + aeval t (r l) * ω j) where
  integral l := (hω.integral l).add ((prod_eq_of_mvpoly_poly_lem_40 t _).mul (hω.integral j))
  matrix_linear_eq_zero_of_matrix_sum_lem f hf := by
    classical
    obtain ⟨c, hc⟩ := hω.matrix_linear_eq_zero_of_matrix_sum_lem f hf
    refine ⟨Function.update c j (c j - ∑ l, c l * r l), ?_⟩
    have h1 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * aeval t (r l) =
        aeval t (c l) * aeval t (r l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [hr]
      · rw [Function.update_of_ne hl]
    have h2 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * ω l =
        aeval t (c l) * ω l - (if l = j then aeval t (∑ l, c l * r l) * ω j else 0) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [map_sub, sub_mul]
      · simp [hl]
    simp only [mul_add, Finset.sum_add_distrib, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      mem_univ, ite_true, ← mul_assoc, h1, ← Finset.sum_mul, map_sum, map_mul, hc]
    ring

theorem matrix_linear_prop_of_nat_deg_lem_4 {t w : K} (ht : t ≠ 0)
    (hw : IsIntegral (Algebra.adjoin k {t}) w) {p : k[X]} {E : ℕ}
    (h : p.natDegree + IsMatrixLinearExistsPred462 k t w ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t p * w * t⁻¹ ^ E) := by
  obtain ⟨E', rfl⟩ : ∃ E', E = E' + IsMatrixLinearExistsPred462 k t w := ⟨E - IsMatrixLinearExistsPred462 k t w, by omega⟩
  have h_exp_le_hyp_114 : p.natDegree ≤ E' := by omega
  have hsplit : aeval t p * w * t⁻¹ ^ (E' + IsMatrixLinearExistsPred462 k t w) =
      aeval t p * t⁻¹ ^ E' * (w * t⁻¹ ^ IsMatrixLinearExistsPred462 k t w) := by
    rw [pow_add]
    ring
  rw [hsplit, artin_galois_eq_of_nat_deg_lem_28 ht h_exp_le_hyp_114]
  exact (prod_eq_of_mvpoly_poly_lem_40 _ _).mul (matrix_linear_prop_lem_2246 ht hw)

theorem matrix_linear_eq_zero_lem_784 (t : K) : IsMatrixLinearExistsPred462 k t (1 : K) = 0 :=
  Nat.le_zero.1 (matrix_linear_le_lem_1498 (D := 0) (by simpa using isIntegral_one))

def ArtinGaloisNs1074 (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop :=
  MatrixLinearNs1742 k t ω ∧ ∀ ω' : ι → K, MatrixLinearNs1742 k t ω' →
    ∑ l, IsMatrixLinearExistsPred462 k t (ω l) ≤ ∑ l, IsMatrixLinearExistsPred462 k t (ω' l)

theorem matrix_linear_prop_lem_1764 {t : K} (h : ∃ ω : ι → K, MatrixLinearNs1742 k t ω) :
    ∃ ω : ι → K, ArtinGaloisNs1074 k t ω := by
  classical
  have hex : ∃ N, ∃ ω : ι → K, MatrixLinearNs1742 k t ω ∧ ∑ l, IsMatrixLinearExistsPred462 k t (ω l) = N :=
    let ⟨ω, hω⟩ := h
    ⟨_, ω, hω, rfl⟩
  obtain ⟨ω, hω, hN⟩ := Nat.find_spec hex
  refine ⟨ω, hω, fun ω' h_step_hyp_25444 => ?_⟩
  rw [hN]
  exact Nat.find_min' hex ⟨ω', h_step_hyp_25444, rfl⟩

theorem ArtinGaloisNs1074.core_arithmetic_le_lem_78 {t : K} {ω ω' : ι → K} (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs1074 k t ω)
    (h_step_hyp_25444 : MatrixLinearNs1742 k t ω') (hle : ∀ l, IsMatrixLinearExistsPred462 k t (ω' l) ≤ IsMatrixLinearExistsPred462 k t (ω l)) :
    ArtinGaloisNs1074 k t ω' :=
  ⟨h_step_hyp_25444, fun h_step_hyp_22558 h'' => (Finset.sum_le_sum fun l _ => hle l).trans (artin_galois_exists_of_submodule_matrix_lem.2 h_step_hyp_22558 h'')⟩

end Corollaries.Curves.ArtinGaloisNs2776
