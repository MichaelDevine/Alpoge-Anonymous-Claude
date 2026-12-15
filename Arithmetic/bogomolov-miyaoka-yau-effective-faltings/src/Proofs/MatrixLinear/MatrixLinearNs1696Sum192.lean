import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.MatrixLinear.MatrixLinearNs2618SuppCoeffEq
import Proofs.PolynomialRings.PolynomialRingsNs1078Sum536
import Proofs.PolynomialRings.PolynomialRingsNs1250MvpolyPolyFinrank

noncomputable section

open scoped LaurentSeries


namespace Arithmetic2.MilnorWood.Genus.MatrixLinearNs1696

open PolynomialRingsNs50 PolynomialRingsNs1078 PolynomialRingsNs1250

variable {L : Type} [Field L] {g : ℕ}

def sumDef_192 (C : CoreArithmeticNs2430 L g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

theorem sum_eq_lem_598 (C : CoreArithmeticNs2430 L g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    (⟨sumDef_536 C t, polynomial_rings_mem_lem_130 t⟩ : C.ring) = sumDef_192 C (4 * g + 1) + ∑ j, ((t j : ℕ) : L) • sumDef_192 C j := by
  apply Subtype.ext
  simp only [sumDef_536, sumDef_192, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Genus.polynomial_rings_eq_lem_646]
  exact (Algebra.smul_def _ _).symm

theorem sum_eq_lem_2178 (C : CoreArithmeticNs2430 L g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    (⟨sumDef_198 C u, coeff_sum_eq_zero_lem_22 u⟩ : C.ring) = sumDef_192 C (4 * g) + ∑ j, ((u j : ℕ) : L) • sumDef_192 C j := by
  apply Subtype.ext
  simp only [sumDef_198, sumDef_192, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Genus.polynomial_rings_eq_lem_646]
  exact (Algebra.smul_def _ _).symm

theorem ideal_mem_lem_12 {C : CoreArithmeticNs2430 L g} (hC : C.CoreArithmeticModelNs) (χ : C.ring →ₐ[L] L) (x : C.ring) :
    x - algebraMap L C.ring (χ x) ∈ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      sumDef_192 C j - algebraMap L C.ring (χ (sumDef_192 C j))) := by
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Algebra.adjoin L (C.f '' Set.Iic (4 * g + 1)) := MatrixLinearNs2618.matrix_linear_eq_lem_11596 hC ▸ hx
  induction hx' using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine Ideal.subset_span ⟨⟨j, by simp at hj; omega⟩, rfl⟩
  | algebraMap r =>
    have : (⟨algebraMap L L⸨X⸩ r, hx⟩ : C.ring) = algebraMap L C.ring r := rfl
    rw [this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact Ideal.zero_mem _
  | add x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := MatrixLinearNs2618.matrix_linear_eq_lem_11596 hC ▸ hx1
    have hyr : y ∈ C.ring := MatrixLinearNs2618.matrix_linear_eq_lem_11596 hC ▸ hy1
    have e : (⟨x + y, hx⟩ : C.ring) = ⟨x, hxr⟩ + ⟨y, hyr⟩ := rfl
    rw [e, map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ (ihx hxr) (ihy hyr)
  | mul x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := MatrixLinearNs2618.matrix_linear_eq_lem_11596 hC ▸ hx1
    have hyr : y ∈ C.ring := MatrixLinearNs2618.matrix_linear_eq_lem_11596 hC ▸ hy1
    have e : (⟨x * y, hx⟩ : C.ring) = ⟨x, hxr⟩ * ⟨y, hyr⟩ := rfl
    have key : (⟨x, hxr⟩ : C.ring) * ⟨y, hyr⟩ - algebraMap L C.ring (χ (⟨x, hxr⟩ * ⟨y, hyr⟩)) =
        (⟨x, hxr⟩ - algebraMap L C.ring (χ ⟨x, hxr⟩)) * ⟨y, hyr⟩ +
          algebraMap L C.ring (χ ⟨x, hxr⟩) * (⟨y, hyr⟩ - algebraMap L C.ring (χ ⟨y, hyr⟩)) := by
      rw [map_mul, map_mul]; ring
    rw [e, key]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ihx hxr)) (Ideal.mul_mem_left _ _ (ihy hyr))

theorem matrix_linear_eq_lem_10874 {C : CoreArithmeticNs2430 L g} (hC : C.CoreArithmeticModelNs) {χ χ' : C.ring →ₐ[L] L}
    (h : ∀ j ≤ 4 * g + 1, χ' (sumDef_192 C j) = χ (sumDef_192 C j)) : χ' = χ := by
  ext x
  have hx := ideal_mem_lem_12 hC χ x
  have det_exists_lem_30 : Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      sumDef_192 C j - algebraMap L C.ring (χ (sumDef_192 C j))) ≤ RingHom.ker χ' := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, h j (by omega)]
  have := det_exists_lem_30 hx
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem ideal_le_lem_50 {C : CoreArithmeticNs2430 L g} (hC : C.CoreArithmeticModelNs) (χ : C.ring →ₐ[L] L) :
    RingHom.ker χ ≤ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      sumDef_192 C j - algebraMap L C.ring (χ (sumDef_192 C j))) := by
  intro x hx
  have := ideal_mem_lem_12 hC χ x
  rwa [RingHom.mem_ker.1 hx, map_zero, sub_zero] at this

theorem matrix_linear_mem_of_ideal_lem_30 {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {x : A}
    (hx : x ∈ RingHom.ker χ) : ∃ c : L, x - algebraMap L A c * y₀ ∈ RingHom.ker χ ^ 2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h hx)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine ⟨χ r, ?_⟩
  have hr : r - algebraMap L A (χ r) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have e : r * y₀ + b - algebraMap L A (χ r) * y₀ = (r - algebraMap L A (χ r)) * y₀ + b := by ring
  rw [e]
  refine Ideal.add_mem _ ?_ hb
  rw [pow_two]
  exact Ideal.mul_mem_mul hr hy₀

theorem ideal_le_lem_24 {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ w : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {k : L}
    (hk : k ≠ 0) (hw : w - algebraMap L A k * y₀ ∈ RingHom.ker χ ^ 2) :
    RingHom.ker χ ≤ Ideal.span {w} ⊔ RingHom.ker χ ^ 2 := by
  intro x hx
  obtain ⟨c, hc⟩ := matrix_linear_mem_of_ideal_lem_30 χ hy₀ h hx
  refine Submodule.mem_sup.2 ⟨algebraMap L A (c / k) * w,
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self w), x - algebraMap L A (c / k) * w, ?_, by ring⟩
  have e : x - algebraMap L A (c / k) * w =
      (x - algebraMap L A c * y₀) - algebraMap L A (c / k) * (w - algebraMap L A k * y₀) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ c hk]
    ring
  rw [e]
  exact Ideal.sub_mem _ hc (Ideal.mul_mem_left _ _ hw)

theorem matrix_linear_prop_lem_854 {a : ℕ} (ha : 0 < a) {y : L⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) (r : L) :
    CoreArithmeticEchelonNs2 a (y - algebraMap L L⸨X⸩ r) := by
  rw [Genus.matrix_linear_le_lem_1900]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.1]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.2 n hn]

theorem matrix_linear_ne_zero_lem_98 {a : ℕ} {y : L⸨X⸩} (hy : CoreArithmeticEchelonNs2 a y) :
    y ≠ 0 ∧ y.order = -(a : ℤ) := by
  have coeff_ne_zero_of_val_lem : y ≠ 0 := fun h => by
    have h1 := hy.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  refine ⟨coeff_ne_zero_of_val_lem, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push Not at hlt
  exact coeff_ne_zero_of_val_lem (HahnSeries.coeff_order_eq_zero.1 (hy.2 _ hlt))

theorem matrix_linear_exists_of_mvpoly_poly_lem_64 [IsAlgClosed L] (hSR : MatrixLinearNs602)
    (h_eq_hyp_8192 : MatrixLinearNs132) {C : CoreArithmeticNs2430 L g} (hC : C.CoreArithmeticModelNs) (hg : 0 < g) {N : ℕ}
    (hN : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j) (h_le_hyp_7400 : 4 * g + 1 ≤ N)
    (F : (Fin (4 * g + 1) → Fin (N + 1)) → (Fin (4 * g) → Fin (N + 1)) → MvPolynomial (Fin 2) L)
    (hF : ∀ t u, IsMvpolyPolySuppEqZeroPred (4 * g + 1) (4 * g) (sumDef_536 C t) (sumDef_198 C u) (F t u)) :
    IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ t u,
      MvPolynomial.eval ![χ ⟨sumDef_536 C t, polynomial_rings_mem_lem_130 t⟩, χ ⟨sumDef_198 C u, coeff_sum_eq_zero_lem_22 u⟩]
        (MvPolynomial.pderiv 1 (F t u)) ≠ 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := (h_eq_hyp_8192 g).1 L C hC
  have hcop : (4 * g + 1).Coprime (4 * g) := by simp
  have hSR' := fun t u => hSR L g (4 * g + 1) (4 * g) C ⟨sumDef_536 C t, polynomial_rings_mem_lem_130 t⟩ ⟨sumDef_198 C u, coeff_sum_eq_zero_lem_22 u⟩
    (F t u) hC (by omega) (by omega) hcop (polynomial_rings_prop_lem_1852 hC t) (polynomial_rings_prop_lem_1296 hC u) (hF t u)
  constructor
  swap
  · intro h
    refine h1.2 fun χ => ?_
    obtain ⟨t, u, htu⟩ := h χ
    obtain ⟨-, hk⟩ := ((hSR' t u).2 χ).1 htu
    exact ⟨_, by simp [RingHom.mem_ker], hk⟩
  intro h_le_hyp_2146 χ
  obtain ⟨y₀, hy₀, det_exists_lem_30⟩ := h1.1 h_le_hyp_2146 χ
  set e : ℕ → C.ring := fun j => sumDef_192 C j - algebraMap L C.ring (χ (sumDef_192 C j)) with h_step_hyp_55846
  have he : ∀ j, e j ∈ RingHom.ker χ := fun j => by simp [e, RingHom.mem_ker]
  choose c hc using fun j => matrix_linear_mem_of_ideal_lem_30 χ hy₀ det_exists_lem_30 (he j)
  have hc0 : ∃ j ≤ 4 * g + 1, c j ≠ 0 := by
    by_contra! core_arithmetic_eq_lem_7230
    apply h2 χ
    refine (ideal_le_lem_50 hC χ).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := hc j
    rw [core_arithmetic_eq_lem_7230 j (by omega), map_zero, zero_mul, sub_zero] at this
    exact this
  obtain ⟨t, ht⟩ := sum_ne_zero_of_card_lem (ι := Unit) hN {()} (by rw [Finset.card_singleton]; omega) (fun _ => c (4 * g + 1))
    (fun _ j => c j) (by
      intro _ _
      by_cases h : c (4 * g + 1) = 0
      · right
        obtain ⟨j, hj, hcj⟩ := hc0
        have hj' : j < 4 * g + 1 := lt_of_le_of_ne hj (by rintro rfl; exact hcj h)
        intro core_arithmetic_eq_lem_15176
        exact hcj (congrFun core_arithmetic_eq_lem_15176 ⟨j, hj'⟩)
      · exact Or.inl h)
  have hk := ht () (Finset.mem_singleton_self _)
  set k := c (4 * g + 1) + ∑ j : Fin (4 * g + 1), c j * ((t j : ℕ) : L) with h_step_hyp_58644
  set y : C.ring := ⟨sumDef_536 C t, polynomial_rings_mem_lem_130 t⟩ with h_step_hyp_61354
  set w := y - algebraMap L C.ring (χ y) with h_step_hyp_2108
  have zmodDef_48 : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ' (sumDef_192 C (4 * g + 1)) +
      ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (sumDef_192 C j) := by
    intro χ'
    rw [h_step_hyp_61354, sum_eq_lem_598, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hwe : w - algebraMap L C.ring k * y₀ = (e (4 * g + 1) - algebraMap L C.ring (c (4 * g + 1)) * y₀) +
      ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) := by
    have hsum : ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) =
        ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j -
          (∑ j : Fin (4 * g + 1), algebraMap L C.ring (c j * ((t j : ℕ) : L))) * y₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    have hwy : w = e (4 * g + 1) + ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j := by
      rw [h_step_hyp_2108, zmodDef_48 χ, h_step_hyp_61354, sum_eq_lem_598]
      simp only [e, Algebra.smul_def, map_add, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsum, hwy, h_step_hyp_58644, map_add, map_sum]
    ring
  have hw : w - algebraMap L C.ring k * y₀ ∈ RingHom.ker χ ^ 2 := by
    rw [hwe]
    exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))
  have h_eq_hyp_2322 := ideal_le_lem_24 χ hy₀ det_exists_lem_30 hk hw
  obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := matrix_linear_ne_zero_lem_98
    (matrix_linear_prop_lem_854 (by omega) (polynomial_rings_prop_lem_1852 hC t) (χ y))
  have h_abs_eq_hyp_10 : w ≠ 0 := fun h => hw1 (congrArg Subtype.val h)
  have hQ := h3 (4 * g + 1) w h_abs_eq_hyp_10 core_arithmetic_exists_lem_718
  have h_finite_hyp_12 : {χ' : C.ring →ₐ[L] L | χ' w = 0}.Finite := Set.finite_of_encard_le_coe hQ
  set s := h_finite_hyp_12.toFinset.erase χ with h_step_hyp_21154
  have hs : s.card ≤ N := by
    have h4 : h_finite_hyp_12.toFinset.card ≤ 4 * g + 1 := by
      rw [h_finite_hyp_12.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    calc s.card ≤ h_finite_hyp_12.toFinset.card := Finset.card_erase_le
      _ ≤ N := by omega
  have h_step_hyp_35812 : ∀ χ' : C.ring →ₐ[L] L, χ' w = χ' y - χ y := by
    intro χ'
    rw [h_step_hyp_2108, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have h_step_hyp_20122 : ∀ (u : Fin (4 * g) → Fin (N + 1)) (χ' : C.ring →ₐ[L] L),
      χ' ⟨sumDef_198 C u, coeff_sum_eq_zero_lem_22 u⟩ = χ' (sumDef_192 C (4 * g)) +
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (sumDef_192 C j) := by
    intro u χ'
    rw [sum_eq_lem_2178, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  set d : (C.ring →ₐ[L] L) → ℕ → L := fun χ' j => χ' (sumDef_192 C j) - χ (sumDef_192 C j) with h_abs_hyp_130
  obtain ⟨u, hu⟩ := sum_ne_zero_of_card_lem hN s hs (fun χ' => d χ' (4 * g)) (fun χ' j => d χ' j) (by
    intro χ' hχ'
    by_contra! witt_subspace_eq_zero_lem_174
    obtain ⟨h4, core_arithmetic_eq_lem_15176⟩ := witt_subspace_eq_zero_lem_174
    obtain ⟨coeff_ne_zero_of_val_lem, hmem⟩ := Finset.mem_erase.1 hχ'
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_step_hyp_35812, sub_eq_zero] at hmem
    apply coeff_ne_zero_of_val_lem
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j ≤ 4 * g, χ' (sumDef_192 C j) = χ (sumDef_192 C j) := by
      intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · have := congrFun core_arithmetic_eq_lem_15176 ⟨j, hj⟩
        simpa [d, sub_eq_zero] using this
      · simpa [d, sub_eq_zero] using h4
    apply matrix_linear_eq_lem_10874 hC
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact polynomial_rings_le_of_mvpoly_poly_lem_152 j (by omega)
    · rw [zmodDef_48 χ', zmodDef_48 χ] at hmem
      have hsum : ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (sumDef_192 C j) =
          ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ (sumDef_192 C j) :=
        Finset.sum_congr rfl fun j _ => by rw [polynomial_rings_le_of_mvpoly_poly_lem_152 j (by omega)]
      rw [hsum] at hmem
      exact add_right_cancel hmem)
  have huniq : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ y →
      χ' ⟨sumDef_198 C u, coeff_sum_eq_zero_lem_22 u⟩ = χ ⟨sumDef_198 C u, coeff_sum_eq_zero_lem_22 u⟩ → χ' = χ := by
    intro χ' hy' hz'
    by_contra coeff_ne_zero_of_val_lem
    have hmem : χ' ∈ s := Finset.mem_erase.2 ⟨coeff_ne_zero_of_val_lem, by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_step_hyp_35812, hy', sub_self]⟩
    apply hu χ' hmem
    rw [h_step_hyp_20122 u χ', h_step_hyp_20122 u χ] at hz'
    have hsum : ∑ j : Fin (4 * g), (χ' (sumDef_192 C j) - χ (sumDef_192 C j)) * ((u j : ℕ) : L) =
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (sumDef_192 C j) -
          ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ (sumDef_192 C j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    show χ' (sumDef_192 C (4 * g)) - χ (sumDef_192 C (4 * g)) +
      ∑ j : Fin (4 * g), (χ' (sumDef_192 C j) - χ (sumDef_192 C j)) * ((u j : ℕ) : L) = 0
    rw [hsum]
    linear_combination hz'
  exact ⟨t, u, ((hSR' t u).2 χ).2 ⟨huniq, h_eq_hyp_2322⟩⟩

end Arithmetic2.MilnorWood.Genus.MatrixLinearNs1696
