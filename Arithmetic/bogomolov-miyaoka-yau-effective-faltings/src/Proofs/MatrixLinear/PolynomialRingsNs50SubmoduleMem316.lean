import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.MatrixLinear.MatrixLinearNs1140AbsExistsPred40
import Proofs.MatrixLinear.MatrixLinearNs810MatrixLinearNe

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
open Arithmetic2.MilnorWood.Genus Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs2088.MatrixLinearNs1140 Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.ConvexMeasureNs1032.MatrixLinearNs2088.MatrixLinearNs810

variable {K : Type} [Field K]

private theorem submodule_mem_lem_316 {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {v : K⸨X⸩}
    (core_arithmetic_eq_lem_15176 : v ∈ C.ring) : v ∈ Submodule.span K (Set.range C.f) := by
  have hleft : ∀ i y, y ∈ Submodule.span K (Set.range C.f) →
      C.f i * y ∈ Submodule.span K (Set.range C.f) := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hC.mul i j
    | zero => simp
    | add z w _ _ hz hw =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [polynomial_rings_eq_lem_646, mul_left_comm, ← polynomial_rings_eq_lem_646]
      exact Submodule.smul_mem _ a hz
  have hmul : ∀ x y, x ∈ Submodule.span K (Set.range C.f) → y ∈ Submodule.span K (Set.range C.f) →
      x * y ∈ Submodule.span K (Set.range C.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hleft i y hy
    | zero => simp
    | add z w _ _ hz hw =>
      rw [add_mul]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [polynomial_rings_eq_lem_646, mul_assoc, ← polynomial_rings_eq_lem_646]
      exact Submodule.smul_mem _ a hz
  have matrix_linear_le_lem_796 : (1 : K⸨X⸩) ∈ Submodule.span K (Set.range C.f) :=
    Submodule.subset_span ⟨0, hC.one⟩
  induction core_arithmetic_eq_lem_15176 using Algebra.adjoin_induction with
  | mem z hz => exact Submodule.subset_span hz
  | algebraMap r =>
    rw [← mul_one (algebraMap K K⸨X⸩ r), ← polynomial_rings_eq_lem_646]
    exact Submodule.smul_mem _ r matrix_linear_le_lem_796
  | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
  | mul z w _ _ hz hw => exact hmul z w hz hw

private theorem coeff_sum_mem_of_submodule_lem {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {v : K⸨X⸩}
    (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span K (Set.range C.f)) :
    ∃ F : Finset ℕ, v = ∑ l ∈ F, v.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp core_arithmetic_eq_lem_15176
  have hcoeff : ∀ l ∉ C.card_le_of_prime_lem_16, v.coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.mvpoly_poly_submodule_exists_lem_28 l hl l hl]
      simp
    · intro i _ artin_galois_eq_lem_4524
      by_cases hi : i ∈ C.card_le_of_prime_lem_16
      · rw [hC.zero i hi]
        simp
      · rw [hC.mvpoly_poly_submodule_exists_lem_28 i hi l hl]
        simp [Ne.symm artin_galois_eq_lem_4524]
    · intro hl'
      rw [Finsupp.notMem_support_iff.mp hl', zero_mul]
  refine ⟨c.support, ?_⟩
  conv_lhs => rw [← hc]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero i hi, smul_zero, smul_zero]
  · rw [hcoeff i hi]

private theorem matrix_linear_le_lem_1642 {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {v : K⸨X⸩}
    (core_arithmetic_eq_lem_15176 : v ∈ C.ring) : v.order ≤ 0 := by
  obtain ⟨F, hF⟩ := coeff_sum_mem_of_submodule_lem hC (submodule_mem_lem_316 hC core_arithmetic_eq_lem_15176)
  by_contra h_lt_hyp_1972
  have hpos := not_le.mp h_lt_hyp_1972
  have hz : ∀ l : ℕ, v.coeff (-(l : ℤ)) = 0 := fun l =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have abs_sum_le_lem_246 : v = 0 := by
    rw [hF]
    simp [hz]
  rw [abs_sum_le_lem_246, HahnSeries.order_zero] at hpos
  exact lt_irrefl _ hpos

private theorem coeff_eq_zero_lem_52 {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {l N : ℕ}
    (hl : l ≤ N) (hN : 2 * g ≤ N) : ∀ n < -(N : ℤ), (C.f l).coeff n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  by_cases hlg : l ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero l hlg]
    simp
  · have hm : m ∉ C.card_le_of_prime_lem_16 := fun hm => by
      have := (hC.range m hm).2
      omega
    rw [hC.mvpoly_poly_submodule_exists_lem_28 l hlg m hm]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega

private theorem submodule_mem_of_coeff_lem_4 {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {v : K⸨X⸩}
    (core_arithmetic_eq_lem_15176 : v ∈ C.ring) {N : ℕ} (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v ∈ Submodule.span K
      (↑(((Finset.range (N + 1)).filter (· ∉ C.card_le_of_prime_lem_16)).image C.f) : Set K⸨X⸩) := by
  obtain ⟨F, hF⟩ := coeff_sum_mem_of_submodule_lem hC (submodule_mem_lem_316 hC core_arithmetic_eq_lem_15176)
  rw [hF]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero l hl, smul_zero]
    exact Submodule.zero_mem _
  by_cases h_log_ne_zero_hyp : l ≤ N
  · refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩))))
  · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by omega), zero_smul]
    exact Submodule.zero_mem _

private theorem lin_indep_eq_of_coeff_lem (s : Finset ℕ) (v : ℕ → K⸨X⸩)
    (core_arithmetic_eq_lem_15176 : ∀ i ∈ s, ∀ j ∈ s, (v j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    LinearIndependent K (fun i : s => v i) := by
  rw [linearIndependent_iff']
  intro t c hsum i hi
  have h := congrArg (fun z : K⸨X⸩ => z.coeff (-(i.1 : ℤ))) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · rw [core_arithmetic_eq_lem_15176 i.1 i.2 i.1 i.2] at h
    simpa using h
  · intro j _ hji
    have coeff_ne_zero_of_val_lem : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [core_arithmetic_eq_lem_15176 i.1 i.2 j.1 j.2]
    simp [coeff_ne_zero_of_val_lem]
  · intro h'
    exact absurd hi h'

private theorem matrix_linear_prop_of_lin_indep_lem_14 (s t : Finset ℕ) (v w : ℕ → K⸨X⸩)
    (hli : LinearIndependent K (fun i : s => v i))
    (mvpoly_poly_submodule_exists_lem_6 : ∀ i ∈ s, v i ∈ Submodule.span K (↑(t.image w) : Set K⸨X⸩)) : s.card ≤ t.card := by
  have h := linearIndependent_le_span_aux' (fun i : s => v i) hli (↑(t.image w) : Set K⸨X⸩)
    (by rintro _ ⟨i, rfl⟩; exact mvpoly_poly_submodule_exists_lem_6 i.1 i.2)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (↑(t.image w) : Set K⸨X⸩) := h
    _ = (t.image w).card := by simp
    _ ≤ t.card := Finset.card_image_le

private theorem card_eq_lem_196 {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {N : ℕ} (hN : 2 * g ≤ N) :
    ((Finset.range (N + 1)).filter (· ∉ IsAbsExistsPred40 A)).card = g := by
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => matrix_linear_le_lem_1642 hC (hCA ▸ hf)
  choose! E hE using fun j (hj : j ∈ IsAbsExistsPred40 A) => matrix_linear_exists_lem_1140 A j hj
  set P := (Finset.range (N + 1)).filter (· ∈ IsAbsExistsPred40 A) with hP
  set Q := (Finset.range (N + 1)).filter (· ∉ C.card_le_of_prime_lem_16) with hQ
  have hPQ : P.card ≤ Q.card := by
    refine matrix_linear_prop_of_lin_indep_lem_14 P Q E C.f ?_ ?_
    · refine lin_indep_eq_of_coeff_lem P E fun i hi j hj => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hij : i = j
      · subst hij
        simpa using (hE i hi').2.2.1
      · simpa [hij] using (hE j hj').2.2.2 i hi' hij
    · intro i hi
      have convexMeasureDef_912 : i < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi' := (Finset.mem_filter.mp hi).2
      refine submodule_mem_of_coeff_lem_4 hC (hCA ▸ (hE i hi').1) fun n hn => ?_
      exact (hE i hi').2.1 n (by omega)
  have hQP : Q.card ≤ P.card := by
    refine matrix_linear_prop_of_lin_indep_lem_14 Q P C.f E ?_ ?_
    · exact lin_indep_eq_of_coeff_lem Q C.f fun i hi j hj =>
        hC.mvpoly_poly_submodule_exists_lem_28 j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2
    · intro l hl
      have h_log_ne_zero_hyp : l < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hmem : C.f l ∈ A := hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
      rw [coeff_sum_mem_lem_110 hA hE hmem N (coeff_eq_zero_lem_52 hC (by omega) hN)]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem E hj)
  have h_step_hyp_30238 : (Finset.range (N + 1)).filter (· ∈ C.card_le_of_prime_lem_16) = C.card_le_of_prime_lem_16 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    have := (hC.range i hi).2
    omega
  have h_card_eq_hyp_34 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ C.card_le_of_prime_lem_16)
  have h_card_eq_hyp_8 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ IsAbsExistsPred40 A)
  rw [h_step_hyp_30238, hC.card] at h_card_eq_hyp_34
  simp only [Finset.card_range] at h_card_eq_hyp_34 h_card_eq_hyp_8
  have hQ' : Q.card = N + 1 - g := by rw [hQ]; omega
  have hP' : P.card = N + 1 - g := by omega
  rw [hP] at hP'
  omega

private theorem matrix_linear_le_lem_1826 {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {k : ℕ} (hk : k ∉ IsAbsExistsPred40 A) : k ≤ 2 * g := by
  by_contra hle
  have hlt : 2 * g < k := Nat.lt_of_not_le hle
  have h_step_hyp_47216 := card_eq_lem_196 hC hCA (le_refl (2 * g))
  have h_eq_hyp_6426 := card_eq_lem_196 hC hCA hlt.le
  have hsub : (Finset.range (2 * g + 1)).filter (· ∉ IsAbsExistsPred40 A) ⊂
      (Finset.range (k + 1)).filter (· ∉ IsAbsExistsPred40 A) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hk⟩
      · simp only [Finset.mem_filter, Finset.mem_range, not_and]
        intro h
        exact absurd h (by omega)
    · refine Finset.filter_subset_filter _ fun x hx => ?_
      simp only [Finset.mem_range] at hx ⊢
      omega
  have := Finset.card_lt_card hsub
  omega

private theorem ncard_abs_ne_lem_6 {g : ℕ} {C : CoreArithmeticNs2430 K g} (hC : C.CoreArithmeticModelNs) {A : Subalgebra K K⸨X⸩}
    (hCA : C.ring = A) : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g := by
  have h_closed_hyp_32 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} =
      ↑((Finset.range (2 * g + 1)).filter (· ∉ IsAbsExistsPred40 A)) := by
    ext k
    simp only [Finset.coe_filter, Finset.mem_range]
    show (∀ f ∈ A, f.order ≠ -(k : ℤ)) ↔ _
    constructor
    · intro h
      have hk : k ∉ IsAbsExistsPred40 A := fun ⟨f, hf, h_inj_hyp_240⟩ => h f hf h_inj_hyp_240
      exact ⟨Nat.lt_succ_of_le (matrix_linear_le_lem_1826 hC hCA hk), hk⟩
    · rintro ⟨_, hk⟩ f hf h_inj_hyp_240
      exact hk ⟨f, hf, h_inj_hyp_240⟩
  rw [h_closed_hyp_32, Set.encard_coe_eq_coe_finsetCard, card_eq_lem_196 hC hCA (le_refl _)]

theorem matrix_linear_le_lem_1204 : IsCoreArithmeticEqPred618 := by
  intro _ K _ g A
  refine ⟨fun hA h_step_hyp_30238 => log_eventually_lem_42 hA h_step_hyp_30238, fun C hC hCA => ?_⟩
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => matrix_linear_le_lem_1642 hC (hCA ▸ hf)
  refine ⟨hA, ncard_abs_ne_lem_6 hC hCA, fun a y hy ha => ?_⟩
  exact finrank_eq_lem_36 hA (fun k hk => matrix_linear_le_lem_1826 hC hCA hk) y hy ha

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
