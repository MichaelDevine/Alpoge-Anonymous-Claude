import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2618SuppCoeffEq
import Proofs.MatrixLinear.BaseChangeMatrixLinear54

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_eq_zero_lem_136 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

private theorem sum_eq_lem_1842 (p : ℕ → R) (y : R⸨X⸩) {N : ℕ} (hN : ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) :
    value_2 p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  unfold value_2
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hl (by simp [hN l (by omega)])

private theorem schemes_curves_iff_lem_130 (p : ℕ → R) : value_2 p 0 = 0 := by
  simp [value_2]

private theorem schemes_curves_eq_lem_556 (p : ℕ → R) (y z : R⸨X⸩) : value_2 p (y + z) = value_2 p y + value_2 p z := by
  obtain ⟨M, hM⟩ := coeff_eq_zero_lem_136 y
  obtain ⟨N, hN⟩ := coeff_eq_zero_lem_136 z
  rw [sum_eq_lem_1842 p y (N := M + N) fun l hl => hM l (by omega),
    sum_eq_lem_1842 p z (N := M + N) fun l hl => hN l (by omega),
    sum_eq_lem_1842 p (y + z) (N := M + N) fun l hl => by
      rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_add, add_mul]

private theorem combinatorics_graph_eq_of_coeff_lem_6 (p : ℕ → R) (a : R) (y : R⸨X⸩) : value_2 p (a • y) = a * value_2 p y := by
  obtain ⟨N, hN⟩ := coeff_eq_zero_lem_136 y
  rw [sum_eq_lem_1842 p y hN, sum_eq_lem_1842 p (a • y) (N := N) fun l hl => by
      rw [HahnSeries.coeff_smul, hN l hl, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private def coreArithmeticDef_616 (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := value_2 p
  map_add' := schemes_curves_eq_lem_556 p
  map_smul' := combinatorics_graph_eq_of_coeff_lem_6 p

private theorem core_arithmetic_eq_lem_25182 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {p : ℕ → R} (hp : ∀ j ∈ C.card_le_of_prime_lem_16, p j = 0) (j : ℕ) :
    value_2 p (C.f j) = p j := by
  by_cases hj : j ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero j hj, hp j hj, schemes_curves_iff_lem_130]
  · unfold value_2
    rw [finsum_eq_single _ j fun l hl => ?_]
    · rw [hC.mvpoly_poly_submodule_exists_lem_28 j hj j hj]
      simp
    · by_cases hlg : l ∈ C.card_le_of_prime_lem_16
      · rw [hp l hlg, mul_zero]
      · rw [hC.mvpoly_poly_submodule_exists_lem_28 j hj l hlg]
        simp [hl]

private theorem matrix_linear_eq_of_submodule_lem_112 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {p : ℕ → R} (hp : IsWittSubspacePropPred52 C p)
    {y z : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) (hz : z ∈ Submodule.span R (Set.range C.f)) :
    value_2 p (y * z) = value_2 p y * value_2 p z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← hp.2.2 a b, core_arithmetic_eq_lem_25182 hC hp.2.1, core_arithmetic_eq_lem_25182 hC hp.2.1]
    | zero => rw [mul_zero, schemes_curves_iff_lem_130, mul_zero]
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [mul_add, schemes_curves_eq_lem_556, schemes_curves_eq_lem_556, hu, core_arithmetic_eq_lem_15176, mul_add]
    | smul c u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul, combinatorics_graph_eq_of_coeff_lem_6,
        HahnSeries.C_mul_eq_smul, combinatorics_graph_eq_of_coeff_lem_6, hu, mul_left_comm]
  | zero => rw [zero_mul, schemes_curves_iff_lem_130, zero_mul]
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [add_mul, schemes_curves_eq_lem_556, schemes_curves_eq_lem_556, hu, core_arithmetic_eq_lem_15176, add_mul]
  | smul c u _ hu =>
    rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, combinatorics_graph_eq_of_coeff_lem_6, HahnSeries.C_mul_eq_smul,
      combinatorics_graph_eq_of_coeff_lem_6, hu, mul_assoc]

private theorem deriv_eq_lem_10 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private theorem artin_galois_eq_lem_1346 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {p : ℕ → R} (hp : IsWittSubspacePropPred52 C p) (r : R) :
    value_2 p (algebraMap R R⸨X⸩ r) = r := by
  rw [deriv_eq_lem_10, ← mul_one (HahnSeries.C r), HahnSeries.C_mul_eq_smul, combinatorics_graph_eq_of_coeff_lem_6, ← hC.one, core_arithmetic_eq_lem_25182 hC hp.2.1, hp.1, mul_one]

private def mvpolyPolyDef_1128 (C : CoreArithmeticNs2430 R g) (hC : C.CoreArithmeticModelNs) (p : ℕ → R) (hp : IsWittSubspacePropPred52 C p) : C.ring →ₐ[R] R where
  toFun y := value_2 p y.1
  map_one' := by
    show value_2 p (1 : R⸨X⸩) = 1
    rw [← hC.one, core_arithmetic_eq_lem_25182 hC hp.2.1, hp.1]
  map_mul' y z := matrix_linear_eq_of_submodule_lem_112 hC hp ((MatrixLinearNs2618.submodule_abs_iff_lem_6 hC _).1 y.2)
    ((MatrixLinearNs2618.submodule_abs_iff_lem_6 hC _).1 z.2)
  map_zero' := schemes_curves_iff_lem_130 p
  map_add' y z := schemes_curves_eq_lem_556 p y.1 z.1
  commutes' r := artin_galois_eq_lem_1346 hC hp r

private theorem matrix_linear_exists_lem_1422 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (χ : C.ring →ₐ[R] R) :
    ∃ p, IsWittSubspacePropPred52 C p ∧ ∀ y, χ y = value_2 p y.1 := by
  let e : ℕ → C.ring := fun j => ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let p : ℕ → R := fun j => χ (e j)
  have key : ∀ y : C.ring, χ y = value_2 p y.1 := by
    intro y
    obtain ⟨N, hN⟩ := coeff_eq_zero_lem_136 y.1
    have hy : y = ∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l := by
      apply Subtype.ext
      refine ((MatrixLinearNs2618.ideal_prime_iff_of_fin_place_lem_2 hC y.1).1 y.2).trans ?_
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun l hl => ?_]
      · simp only [e, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def, deriv_eq_lem_10, HahnSeries.C_mul_eq_smul]
      · rw [Finset.mem_coe, Finset.mem_range]
        by_contra h
        exact hl (by simp [hN l (by omega)])
    rw [sum_eq_lem_1842 p y.1 hN]
    calc χ y = χ (∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l) := congrArg χ hy
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, p]
  refine ⟨p, ⟨?_, fun j hj => ?_, fun a b => ?_⟩, key⟩
  · show χ (e 0) = 1
    rw [show e 0 = 1 from Subtype.ext hC.one, map_one]
  · show χ (e j) = 0
    rw [show e j = 0 from Subtype.ext (hC.zero j hj), map_zero]
  · show χ (e a) * χ (e b) = _
    rw [← map_mul, key]
    rfl

private theorem coeff_sum_mem_lem_70 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {p : ℕ → R} (hp : IsWittSubspacePropPred52 C p) {j : ℕ}
    (hj : 4 * g + 1 < j) : p j = p (2 * g + 1) * p (j - (2 * g + 1)) -
      ∑ l ∈ Finset.range j, (C.f (2 * g + 1) * C.f (j - (2 * g + 1))).coeff (-(l : ℤ)) * p l := by
  have hm : CoreArithmeticEchelonNs2 j (C.f (2 * g + 1) * C.f (j - (2 * g + 1))) := by
    have h := MatrixLinearNs2618.core_arithmetic_prop_lem_2280 (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (j := 2 * g + 1) (by omega))
      (MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at h
  rw [hp.2.2, sum_eq_lem_1842 p _ (N := j + 1) fun l hl => hm.2 _ (by omega), Finset.sum_range_succ, hm.1, one_mul]
  ring

private theorem matrix_linear_eq_lem_13446 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {p p' : ℕ → R} (hp : IsWittSubspacePropPred52 C p)
    (hp' : IsWittSubspacePropPred52 C p') (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) : p' = p := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [coeff_sum_mem_lem_70 hC hp hj, coeff_sum_mem_lem_70 hC hp' hj, ih _ (by omega), ih _ (by omega)]
      exact congrArg _ (Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_range.1 hl)])
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1, hp'.1]
      · exact h j ⟨hj0, hj⟩

private theorem matrix_linear_mem_lem_104 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {p : ℕ → R} (hp : IsWittSubspacePropPred52 C p) (S : Subring R)
    (hc : ∀ j w, C.c j w ∈ S) (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) (j : ℕ) : p j ∈ S := by
  have hf : ∀ i n, (C.f i).coeff n ∈ S := fun i n => by
    simpa [CoreArithmeticNs2430.c] using hc i (n + i)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ a b n, (C.f a * C.f b).coeff n ∈ S := fun a b n => by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _ _) (hf _ _)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [coeff_sum_mem_lem_70 hC hp hj]
      exact S.sub_mem (S.mul_mem (ih _ (by omega)) (ih _ (by omega)))
        (S.sum_mem fun l hl => S.mul_mem (mvpoly_poly_tot_deg_le_lem_206 _ _ _) (ih l (Finset.mem_range.1 hl)))
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1]
        exact S.one_mem
      · exact h j ⟨hj0, hj⟩

private theorem artin_galois_eq_of_mvpoly_poly_lem_134 {R' : Type} [CommRing R'] (ρ : R →+* R') (p : ℕ → R) (y : R⸨X⸩) :
    value_2 (ρ ∘ p) (y.map ρ) = ρ (value_2 p y) := by
  obtain ⟨N, hN⟩ := coeff_eq_zero_lem_136 y
  rw [sum_eq_lem_1842 p y hN, sum_eq_lem_1842 (ρ ∘ p) (y.map ρ) (N := N) fun l hl => by
      rw [HahnSeries.map_coeff, hN l hl, map_zero], map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.map_coeff, map_mul, Function.comp_apply]

private theorem witt_subspace_eq_lem_3208 {C : CoreArithmeticNs2430 R g} {p : ℕ → R} (hp : IsWittSubspacePropPred52 C p) {R' : Type} [CommRing R']
    (ρ : R →+* R') : IsWittSubspacePropPred52 (C.map ρ) (ρ ∘ p) := by
  refine ⟨by rw [Function.comp_apply, hp.1, map_one], fun j hj => ?_, fun a b => ?_⟩
  · rw [Function.comp_apply, hp.2.1 j hj, map_zero]
  · rw [Function.comp_apply, Function.comp_apply, ← map_mul, hp.2.2, ← artin_galois_eq_of_mvpoly_poly_lem_134]
    congr 1
    exact map_mul (BaseChange.matrixLinearDef_54 ρ) (C.f a) (C.f b)

private theorem matrix_linear_mem_lem_274 {C C' : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring) {p p' : ℕ → R} (hp : IsWittSubspacePropPred52 C p)
    (hp' : IsWittSubspacePropPred52 C' p') (h : ∀ j, p j = value_2 p' (Φ (C.f j))) : ∀ y ∈ C.ring, value_2 p y = value_2 p' (Φ y) := by
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have h_mem_hyp_2074 : ∀ {D : CoreArithmeticNs2430 R g}, D.CoreArithmeticModelNs → ∀ x ∈ D.ring, x ∈ Submodule.span R (Set.range D.f) :=
    fun hD x hx => (MatrixLinearNs2618.submodule_abs_iff_lem_6 hD x).1 hx
  intro y hy
  have hy' : y ∈ Algebra.adjoin R (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [core_arithmetic_eq_lem_25182 hC hp.2.1, h]
  | algebraMap r => rw [AlgEquiv.commutes, artin_galois_eq_lem_1346 hC hp, artin_galois_eq_lem_1346 hC' hp']
  | add x z _ _ hx hz => rw [map_add, schemes_curves_eq_lem_556, schemes_curves_eq_lem_556, hx, hz]
  | mul x z hx' hz' hx hz =>
    rw [map_mul, matrix_linear_eq_of_submodule_lem_112 hC hp (h_mem_hyp_2074 hC x hx') (h_mem_hyp_2074 hC z hz'),
      matrix_linear_eq_of_submodule_lem_112 hC' hp' (h_mem_hyp_2074 hC' _ (hmem x hx')) (h_mem_hyp_2074 hC' _ (hmem z hz')), hx, hz]

private theorem matrix_linear_exists_lem_1114 {C C' : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.MatrixLinearNs62 C' μ Φ) {p : ℕ → R} (hp : IsWittSubspacePropPred52 C p) :
    (∃! p', IsWittSubspacePropPred52 C' p' ∧ ∀ j, p j = value_2 p' (Φ (C.f j))) ∧
      ∀ p', IsWittSubspacePropPred52 C' p' → (∀ j, p j = value_2 p' (Φ (C.f j))) → ∀ y ∈ C.ring, value_2 p y = value_2 p' (Φ y) := by
  have hΦ := hiso.2
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  let E : C.ring ≃ₐ[R] C'.ring := (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ hΦ)
  have hE : ∀ x (hx : x ∈ C.ring), E.symm ⟨Φ x, hmem x hx⟩ = ⟨x, hx⟩ := fun x hx => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  obtain ⟨p', hp', core_arithmetic_eq_lem_15176⟩ := matrix_linear_exists_lem_1422 hC' ((mvpolyPolyDef_1128 C hC p hp).comp (E.symm : C'.ring →ₐ[R] C.ring))
  have key : ∀ x ∈ C.ring, value_2 p x = value_2 p' (Φ x) := fun x hx => by
    rw [← core_arithmetic_eq_lem_15176 ⟨Φ x, hmem x hx⟩, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE x hx]
    rfl
  refine ⟨⟨p', ⟨hp', fun j => ?_⟩, fun p'' ⟨hp'', h''⟩ => ?_⟩,
    fun p'' hp'' h'' => matrix_linear_mem_lem_274 hC hC' hΦ hp hp'' h''⟩
  · rw [← key _ (Algebra.subset_adjoin ⟨j, rfl⟩), core_arithmetic_eq_lem_25182 hC hp.2.1]
  · have h_step_hyp_48690 := matrix_linear_mem_lem_274 hC hC' hΦ hp hp'' h''
    funext j
    have hj : C'.f j ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hΦ ▸ Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨y, hy, h_step_hyp_59288⟩ := Subalgebra.mem_map.1 hj
    rw [AlgEquiv.coe_toAlgHom] at h_step_hyp_59288
    rw [← core_arithmetic_eq_lem_25182 hC' hp''.2.1, ← core_arithmetic_eq_lem_25182 hC' hp'.2.1, ← h_step_hyp_59288, ← h_step_hyp_48690 y hy, key y hy]

theorem matrix_linear_eq_lem_1812 : IsCoreArithmeticEqPred2522 := by
  intro _ R _ g C hC
  exact ⟨matrix_linear_exists_lem_1422 hC, fun p hp => ⟨⟨mvpolyPolyDef_1128 C hC p hp, fun _ => rfl⟩, core_arithmetic_eq_lem_25182 hC hp.2.1,
    fun _ hp' h => matrix_linear_eq_lem_13446 hC hp hp' h, fun S hc h => matrix_linear_mem_lem_104 hC hp S hc h,
    fun _ _ ρ => ⟨witt_subspace_eq_lem_3208 hp ρ, fun y => artin_galois_eq_of_mvpoly_poly_lem_134 ρ p y⟩,
    fun _ _ _ hC' hiso => matrix_linear_exists_lem_1114 hC hC' hiso hp⟩⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
