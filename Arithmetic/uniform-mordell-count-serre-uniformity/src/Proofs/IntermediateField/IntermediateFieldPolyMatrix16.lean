module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly6
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField

namespace AuxNs5270

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def subringDef_6 (k : Type) [Field k] : Subring (RatFunc k) where
  carrier := {r | r.intDegree ≤ 0}
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [RatFunc.intDegree_mul hx0 hy0]
    omega
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    by_cases hxy : x + y = 0
    · simp [hxy]
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    simpa using hx

def polyAlgHomSubringDef (k : Type) [Field k] : Subring (RatFunc k) := (algebraMap k[X] (RatFunc k)).range

theorem poly_alg_hom_iff_lem_5 {r : RatFunc k} : r ∈ polyAlgHomSubringDef k ↔ ∃ p : k[X], algebraMap k[X] (RatFunc k) p = r :=
  RingHom.mem_range

theorem matrix_sum_eq_of_alg_hom_lem (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (r : ι → RatFunc k)
    (M : Matrix ι ι (RatFunc k)) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j) :
    ∑ l, φ (r l) * u l = ∑ j, φ (Matrix.vecMul r M j) * v j := by
  simp only [hu, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem aux_eq_lem_5460 (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (M N : Matrix ι ι (RatFunc k))
    (v w : ι → K) (aux_sym_6589 : ∀ j, v j = ∑ l, φ (N j l) * w l) (i : ι) :
    ∑ j, φ (M i j) * v j = ∑ l, φ ((M * N) i l) * w l := by
  rw [matrix_sum_eq_of_alg_hom_lem φ (M i) N v w aux_sym_6589]
  rfl

theorem matrix_eq_lem_70 (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → K) (i : ι) :
    ∑ l, φ ((1 : Matrix ι ι (RatFunc k)) i l) * w l = w i := by
  simp [Matrix.one_apply]

theorem sum_eq_of_matrix_alg_hom_lem (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (S : Subring (RatFunc k))
    (M : Matrix ι ι (RatFunc k)) (hM : ∀ i j, M i j ∈ S) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j)
    (x : K) (hx : ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * u l) :
    ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * v l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨Matrix.vecMul r M, fun j => ?_, matrix_sum_eq_of_alg_hom_lem φ r M u v hu⟩
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hr l) (hM l j)


theorem aux_iff_lem_1846 {r : RatFunc k} : r ∈ subringDef_6 k ↔ r.intDegree ≤ 0 := Iff.rfl

theorem mem_of_matrix_det_lem_11 {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι (RatFunc k))
    (hQ : ∀ i j, Q i j ∈ subringDef_6 k) (aux_sym_8921 : Q.det.intDegree = 0) (i j : ι) :
    Q⁻¹ i j ∈ subringDef_6 k := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine Subring.mul_mem _ ?_ ?_
  · rw [aux_iff_lem_1846, RatFunc.intDegree_inv, aux_sym_8921, neg_zero]
  · let Q' : Matrix ι ι (subringDef_6 k) := fun a b => ⟨Q a b, hQ a b⟩
    have hQ' : (subringDef_6 k).subtype.mapMatrix Q' = Q := by
      ext a b
      rfl
    rw [← hQ', ← RingHom.map_adjugate]
    exact (Q'.adjugate i j).2

def aux_sym_268 (t : K) (ht : Transcendental k t) : RatFunc k →ₐ[k] K :=
  RatFunc.liftAlgHom (aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp ht))

theorem poly_alg_hom_eq_lem_47 {t : K} (ht : Transcendental k t) (p : k[X]) :
    aux_sym_268 t ht (algebraMap k[X] (RatFunc k) p) = aeval t p := by
  rw [aux_sym_268, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

theorem poly_alg_hom_eq_lem_49 {t : K} (ht : Transcendental k t) (a b : k[X]) :
    aux_sym_268 t ht (algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b) = aeval t a / aeval t b :=
  RatFunc.liftAlgHom_apply_div _ _ a b

theorem aux_eq_lem_10005 {t : K} (ht : Transcendental k t) (r : RatFunc k) :
    aux_sym_268 t ht r = aeval t r.num / aeval t r.denom :=
  RatFunc.liftAlgHom_apply _ _ r

theorem aux_eq_lem_4074 {t : K} (ht : Transcendental k t) : aux_sym_268 t ht RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, poly_alg_hom_eq_lem_47, aeval_X]

theorem aux_mem_lem_581 {t : K} (ht : Transcendental k t) (r : RatFunc k) : aux_sym_268 t ht r ∈ k⟮t⟯ := by
  have h : ∀ p : k[X], aeval t p ∈ k⟮t⟯ := fun p => by
    rw [← AdjoinSimple.algebraMap_gen k t, aeval_algebraMap_apply, IntermediateField.algebraMap_apply]
    exact (aeval (AdjoinSimple.gen k t) p).2
  rw [aux_eq_lem_10005]
  exact div_mem (h _) (h _)

theorem aux_eq_lem_4427 {t : K} (ht : Transcendental k t) (c : k⟮t⟯) : ∃ r, aux_sym_268 t ht r = c := by
  have h : k⟮t⟯ ≤ (aux_sym_268 t ht).fieldRange := adjoin_simple_le_iff.mpr ⟨RatFunc.X, aux_eq_lem_4074 ht⟩
  exact AlgHom.mem_fieldRange.mp (h c.2)

theorem aux_eq_lem_10199 {t : K} (c : k⟮t⟯) (x : K) : c • x = (c : K) * x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]

theorem sum_eq_of_submodule_lem_4 {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range v) = ⊤) (x : K) : ∃ r : ι → RatFunc k, x = ∑ l, aux_sym_268 t ht (r l) * v l := by
  have hx : x ∈ Submodule.span k⟮t⟯ (Set.range v) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mp hx
  choose r hr using fun l => aux_eq_lem_4427 ht (c l)
  refine ⟨r, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [aux_eq_lem_10199, hr]

theorem aux_eq_zero_lem_557 {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hi : LinearIndependent k⟮t⟯ v) (r : ι → RatFunc k) (h : ∑ l, aux_sym_268 t ht (r l) * v l = 0) : r = 0 := by
  have h0 := Fintype.linearIndependent_iff.mp hi (fun l => ⟨aux_sym_268 t ht (r l), aux_mem_lem_581 ht _⟩) (by
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aux_eq_lem_10199])
  funext l
  have h1 := congrArg Subtype.val (h0 l)
  simpa using h1

theorem submodule_eq_of_matrix_sum_lem {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {u v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range u) = ⊤) (M : Matrix ι ι (RatFunc k))
    (hu : ∀ l, u l = ∑ j, aux_sym_268 t ht (M l j) * v j) : Submodule.span k⟮t⟯ (Set.range v) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨r, hr⟩ := sum_eq_of_submodule_lem_4 ht hs x
  obtain ⟨r', -, hr'⟩ := sum_eq_of_matrix_alg_hom_lem (aux_sym_268 t ht) ⊤ M (fun _ _ => Subring.mem_top _) u v hu x
    ⟨r, fun _ => Subring.mem_top _, hr⟩
  refine (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mpr ⟨fun l => ⟨aux_sym_268 t ht (r' l), aux_mem_lem_581 ht _⟩, ?_⟩
  rw [hr']
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [aux_eq_lem_10199]

theorem sum_iff_lem_14 {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ polyAlgHomSubringDef k) ∧ x = ∑ l, aux_sym_268 t ht (r l) * v l := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun l => algebraMap _ _ (p l), fun l => poly_alg_hom_iff_lem_5.mpr ⟨p l, rfl⟩, by simp only [poly_alg_hom_eq_lem_47]⟩
  · rintro ⟨r, hr, rfl⟩
    simp only [poly_alg_hom_iff_lem_5] at hr
    choose p hp using hr
    exact ⟨p, by simp only [← hp, poly_alg_hom_eq_lem_47]⟩

theorem aux_iff_lem_1944 {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ subringDef_6 k) ∧ x = ∑ l, aux_sym_268 t ht (r l) * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩
    refine ⟨fun l => algebraMap _ _ (a l) / algebraMap _ _ (b l), fun l => ?_, by simp only [poly_alg_hom_eq_lem_49]⟩
    rw [aux_iff_lem_1846]
    by_cases ha : a l = 0
    · simp [ha]
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero ha) (RatFunc.algebraMap_ne_zero (hb l)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    have := hab l
    omega
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun l => (r l).num, fun l => (r l).denom, fun l => (r l).denom_ne_zero, fun l => ?_,
      by simp only [aux_eq_lem_10005]⟩
    have := aux_iff_lem_1846.mp (hr l)
    unfold RatFunc.intDegree at this
    show (r l).num.natDegree ≤ (r l).denom.natDegree
    omega

end AuxNs5270

open AuxNs5270 in
theorem aux_lem_10896 : AuxNs5270 := by
  intro hB k K _ _ _ _ _ t ht m e f he aux_sym_2136 h_step_37441 hf aux_sym_6822 h_step_53241
  classical
  choose A hA using fun i => sum_eq_of_submodule_lem_4 ht aux_sym_6822 (e i)
  have aux_sym_6395 : (Matrix.of A).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hw0
    apply aux_eq_zero_lem_557 ht he
    rw [matrix_sum_eq_of_alg_hom_lem (aux_sym_268 t ht) w (Matrix.of A) e f hA, hw]
    simp
  obtain ⟨P, Q, d, hP, hQ, h_step_17208, h_step_21559, hPQ⟩ := hB k m (Matrix.of A) aux_sym_6395
  set φ := aux_sym_268 t ht with hφ
  set aux_sym_7730 := P.map (algebraMap k[X] (RatFunc k)) with h_step_50477
  set h_step_22035 := P⁻¹.map (algebraMap k[X] (RatFunc k)) with h_step_24771
  have h_step_22659 : aux_sym_7730 * h_step_22035 = 1 := by
    rw [h_step_50477, h_step_24771, ← Matrix.map_mul, Matrix.mul_nonsing_inv P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have h_step_33539 : h_step_22035 * aux_sym_7730 = 1 := by
    rw [h_step_50477, h_step_24771, ← Matrix.map_mul, Matrix.nonsing_inv_mul P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let ω : Fin m → K := fun i => ∑ j, φ (h_step_22035 i j) * e j
  have h_step_54218 : ∀ i, e i = ∑ j, φ (aux_sym_7730 i j) * ω j := fun i => by
    rw [aux_eq_lem_5460 φ aux_sym_7730 h_step_22035 ω e (fun j => rfl) i, h_step_22659, matrix_eq_lem_70]
  have h_step_51069 : ∀ i, ω i = ∑ j, φ ((Matrix.diagonal (fun l => RatFunc.X ^ d l) * Q : Matrix (Fin m) (Fin m) (RatFunc k)) i j) * f j := by
    intro i
    show ∑ j, φ (h_step_22035 i j) * e j = _
    rw [aux_eq_lem_5460 φ h_step_22035 (Matrix.of A) e f hA i, hPQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_33539, Matrix.one_mul]
  have aux_sym_9449 : t ≠ 0 := by
    rw [← aux_eq_lem_4074 ht]
    exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  let ω' : Fin m → K := fun i => ω i * t ^ (-d i)
  have h_step_39251 : ∀ i, ω' i = ∑ j, φ (Q i j) * f j := by
    intro i
    simp only [ω', h_step_51069 i, Matrix.diagonal_mul, map_mul, map_zpow₀, hφ, aux_eq_lem_4074, mul_assoc, ← Finset.mul_sum]
    rw [mul_comm, mul_assoc, ← zpow_add₀ aux_sym_9449, neg_add_cancel, zpow_zero, mul_one]
  have h_step_18211 : ∀ i, f i = ∑ j, φ (Q⁻¹ i j) * ω' j := fun i => by
    rw [aux_eq_lem_5460 φ Q⁻¹ Q ω' f h_step_39251 i, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr h_step_17208), matrix_eq_lem_70]
  have h_step_26873 : Submodule.span k⟮t⟯ (Set.range ω) = ⊤ := submodule_eq_of_matrix_sum_lem ht aux_sym_2136 aux_sym_7730 h_step_54218
  refine ⟨ω, d, ⟨?_, h_step_26873, fun x => ?_, fun x => ?_⟩⟩
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank h_step_26873.ge ?_
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he aux_sym_2136.ge)]
  · refine (h_step_37441 x).trans ((sum_iff_lem_14 ht e x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (sum_iff_lem_14 ht ω x).symm))
    · exact sum_eq_of_matrix_alg_hom_lem φ _ aux_sym_7730 (fun i j => poly_alg_hom_iff_lem_5.mpr ⟨P i j, rfl⟩) e ω h_step_54218 x h
    · exact sum_eq_of_matrix_alg_hom_lem φ _ h_step_22035 (fun i j => poly_alg_hom_iff_lem_5.mpr ⟨P⁻¹ i j, rfl⟩) ω e (fun i => rfl) x h
  · refine (h_step_53241 x).trans ((aux_iff_lem_1944 ht f x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (aux_iff_lem_1944 ht ω' x).symm))
    · exact sum_eq_of_matrix_alg_hom_lem φ _ Q⁻¹ (mem_of_matrix_det_lem_11 Q hQ h_step_21559) f ω' h_step_18211 x h
    · exact sum_eq_of_matrix_alg_hom_lem φ _ Q hQ ω' f h_step_39251 x h

end aux_sym_5167.aux_sym_9420
