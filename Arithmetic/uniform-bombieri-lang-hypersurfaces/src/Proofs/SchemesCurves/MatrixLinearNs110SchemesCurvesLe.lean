import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma schemes_curves_le_lem_104 (A : Subalgebra k K) (s : K) : A ≤ matrixLinearDef_4 A s := fun _ hx =>
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private lemma core_arithmetic_mem_lem_550 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ matrixLinearDef_4 A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private lemma polynomial_rings_mem_of_ideal_lem_14 {A : Subalgebra k K} {s x : K} (hs : s ∈ A) {e f : ℕ}
    (hef : e ≤ f) (h : s ^ e * x ∈ A) : s ^ f * x ∈ A := by
  have : s ^ f * x = s ^ (f - e) * (s ^ e * x) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hef]
  rw [this]
  exact A.mul_mem (A.pow_mem hs _) h

private lemma schemes_curves_mem_lem_194 {A : Subalgebra k K} {s : K} (hs : s ∈ A) (h0 : s ≠ 0) (x : K) :
    x ∈ matrixLinearDef_4 A s ↔ ∃ e : ℕ, s ^ e * x ∈ A := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact A.one_mem⟩
      · exact ⟨0, by rwa [pow_zero, one_mul]⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem r⟩
    | add x y _ _ hx hy =>
      obtain ⟨e, he⟩ := hx
      obtain ⟨f, hf⟩ := hy
      refine ⟨e + f, ?_⟩
      rw [mul_add]
      exact A.add_mem (polynomial_rings_mem_of_ideal_lem_14 hs (by omega) he) (polynomial_rings_mem_of_ideal_lem_14 hs (by omega) hf)
    | mul x y _ _ hx hy =>
      obtain ⟨e, he⟩ := hx
      obtain ⟨f, hf⟩ := hy
      refine ⟨e + f, ?_⟩
      have : s ^ (e + f) * (x * y) = (s ^ e * x) * (s ^ f * y) := by ring
      rw [this]
      exact A.mul_mem he hf
  · rintro ⟨e, he⟩
    have : x = (s ^ e * x) * s⁻¹ ^ e := by
      rw [inv_pow, mul_comm (s ^ e) x, mul_assoc, mul_inv_cancel₀ (pow_ne_zero e h0), mul_one]
    rw [this]
    exact Subalgebra.mul_mem _ (schemes_curves_le_lem_104 A s he) (Subalgebra.pow_mem _ (core_arithmetic_mem_lem_550 A s) _)

private lemma schemes_curves_eq_lem_2156 {A : Subalgebra k K} {s : K} (hs : s ∈ A) (h0 : s ≠ 0)
    [Algebra.FormallySmooth k A] : Algebra.FormallySmooth k (matrixLinearDef_4 A s) := by
  let _ : Algebra A (matrixLinearDef_4 A s) := (Subalgebra.inclusion (schemes_curves_le_lem_104 A s)).toRingHom.toAlgebra
  have : IsScalarTower k A (matrixLinearDef_4 A s) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization.Away (⟨s, hs⟩ : A) (matrixLinearDef_4 A s) := by
    refine IsLocalization.Away.mk _ ?_ ?_ ?_
    · refine IsUnit.of_mul_eq_one ⟨s⁻¹, core_arithmetic_mem_lem_550 A s⟩ ?_
      apply Subtype.ext
      change s * s⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · rintro ⟨x, hx⟩
      obtain ⟨e, he⟩ := (schemes_curves_mem_lem_194 hs h0 x).1 hx
      refine ⟨e, ⟨s ^ e * x, he⟩, ?_⟩
      apply Subtype.ext
      change x * s ^ e = s ^ e * x
      ring
    · intro a b hab
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, one_mul]
      exact Subtype.ext (congrArg Subtype.val hab :)
  have : Algebra.FormallySmooth A (matrixLinearDef_4 A s) :=
    Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (⟨s, hs⟩ : A))
  exact Algebra.FormallySmooth.comp k A (matrixLinearDef_4 A s)

private lemma sum_mem_lem_974 {A : Subalgebra k K} {s : K} (hs : s ∈ A) {n : ℕ}
    {z : Fin n → K}
    (hA : ∀ w ∈ A, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i))
    (w : K) (hw : w ∈ matrixLinearDef_4 A s) : ∃ c : Fin n → K, (∀ i, c i ∈ matrixLinearDef_4 A s) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · obtain ⟨c, hc, hD⟩ := hA s hs
      refine ⟨fun i => -s⁻¹ ^ 2 * c i, fun i => ?_, ?_⟩
      · exact Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.pow_mem _ (core_arithmetic_mem_lem_550 A s) _))
          (schemes_curves_le_lem_104 A s (hc i))
      · rw [Derivation.leibniz_inv, hD, Finset.smul_sum]
        simp only [smul_smul]
    · obtain ⟨c, hc, hD⟩ := hA x hx
      exact ⟨c, fun i => schemes_curves_le_lem_104 A s (hc i), hD⟩
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨c + c', fun i => Subalgebra.add_mem _ (hc i) (hc' i), ?_⟩
    rw [map_add, hD, hD', ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, add_smul]
  | mul x y hxm h_step_hyp_56996 hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun i => x * c' i + y * c i, fun i => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' i)) (Subalgebra.mul_mem _ h_step_hyp_56996 (hc i)), ?_⟩
    rw [Derivation.leibniz, hD, hD', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

private lemma schemes_curves_prop_lem_602 {A : Subalgebra k K} {s : K} (hs : s ∈ A) (h0 : s ≠ 0) {n d : ℕ}
    {y : Fin d → K} {z : Fin n → K} {a : Fin n → ℕ} (h : ProdSumProdStruct k y A z a) :
    ProdSumProdStruct k y (matrixLinearDef_4 A s) z a where
  mem i := ⟨schemes_curves_le_lem_104 A s (h.mem i).1, (h.mem i).2⟩
  span w hw := sum_mem_lem_974 hs h.span w hw
  coprime i w hw hwz := by
    obtain ⟨e, he⟩ := (schemes_curves_mem_lem_194 hs h0 w).1 hw
    obtain ⟨f, hf⟩ := (schemes_curves_mem_lem_194 hs h0 _).1 hwz
    have h1 : s ^ (e + f) * w ∈ A := polynomial_rings_mem_of_ideal_lem_14 hs (by omega) he
    have h2 := polynomial_rings_mem_of_ideal_lem_14 hs (show f ≤ e + f by omega) hf
    have h3 := h.coprime i _ h1 (by
      have e1 : s ^ (e + f) * w * (∏ j ∈ Finset.univ.erase i, z j) / z i =
          s ^ (e + f) * ((w * ∏ j ∈ Finset.univ.erase i, z j) / z i) := by ring
      rw [e1]
      exact h2)
    exact (schemes_curves_mem_lem_194 hs h0 _).2 ⟨e + f, by rwa [mul_div_assoc] at h3⟩
  monomial := by
    obtain ⟨l, hl, h1, h2, h3⟩ := h.monomial
    exact ⟨l, hl, fun j => schemes_curves_le_lem_104 A s (h1 j), schemes_curves_le_lem_104 A s h2, schemes_curves_le_lem_104 A s h3⟩

theorem schemes_curves_eq_lem_1828 : PolynomialRingsStruct190 := by
  intro k K _ _ _ A s hs h0
  refine ⟨schemes_curves_mem_lem_194 hs h0, fun hA => ?_, fun n d y z a h => schemes_curves_prop_lem_602 hs h0 h⟩
  have := hA
  exact schemes_curves_eq_lem_2156 hs h0

end Arithmetic2.MilnorWood.MatrixLinearNs110
