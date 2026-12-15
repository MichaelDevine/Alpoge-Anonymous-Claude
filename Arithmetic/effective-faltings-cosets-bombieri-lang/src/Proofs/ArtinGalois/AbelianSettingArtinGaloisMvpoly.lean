import Proofs.MatrixLinear.AbelianSettingPolynomialRingsEqPart2
import Proofs.MatrixLinear.AbelianSettingPolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs832IdealIdeal8

namespace AbelianSetting

namespace WittSubspaceNs620

open MvPolynomial Corollaries.LogCotangent MatrixLinearNs2172

section ComplexAnalyticNs64

variable {k : Type} [Field k] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k} {E : Type} [Field E]
  [Algebra k E]

private theorem artin_galois_prop_of_mvpoly_poly_lem_38 (hρ : Homogeneous2 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {y : Fin (r + 1) → E} (hy : IsMvpolyPolyPropPred232 ρ S y) {u : E} (hu : u ≠ 0) :
    IsMvpolyPolyPropPred232 ρ S (u • y) := by
  refine ⟨hy.1.smul hρ hu, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := hS p hp
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 hm, hy.2 p hp, mul_zero]

private def idealIdealDef_8 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k))
    (E : Type) [Field E] [Algebra k E] (b : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y → y b = 1 → aeval y a = 0}
  add_mem' {a c} ha hc y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha hc
    rw [map_add, ha y hy hyb, hc y hy hyb, add_zero]
  zero_mem' y _ _ := map_zero _
  smul_mem' c a ha y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha
    rw [smul_eq_mul, map_mul, ha y hy hyb, mul_zero]

private theorem polynomial_rings_iff_of_mvpoly_poly_lem_24 {S : Set (MvPolynomial (Fin (r + 1)) k)} {b : Fin (r + 1)}
    {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ idealIdealDef_8 ρ S E b ↔ ∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y → y b = 1 → aeval y a = 0 :=
  Iff.rfl

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_66 (hρ : Homogeneous2 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {b : Fin (r + 1)} {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (h_mem_hyp_2486 : q ∈ idealIdealDef_8 ρ S E b) {y : Fin (r + 1) → E} (hy : IsMvpolyPolyPropPred232 ρ S y) :
    aeval y (X b * q) = 0 := by
  rw [map_mul, aeval_X]
  by_cases hyb : y b = 0
  · rw [hyb, zero_mul]
  · have h := polynomial_rings_iff_of_mvpoly_poly_lem_24.1 h_mem_hyp_2486 _ (artin_galois_prop_of_mvpoly_poly_lem_38 hρ hS hy (inv_ne_zero hyb)) (by simp [hyb])
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 hq] at h
    rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero hyb)), mul_zero]

private theorem prime_prop_of_mvpoly_poly_lem_12 (hρ : Homogeneous2 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : IsMvpolyPolyPropPred50 ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y ∧ y b = 1) : (idealIdealDef_8 ρ S E b).IsPrime := by
  have h_le_hyp_11880 : ¬ ∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y → aeval y (X b : MvPolynomial (Fin (r + 1)) k) = 0 := by
    obtain ⟨y, hy, hyb⟩ := hb
    exact fun h => by simpa [hyb] using h y hy
  refine ⟨fun h => ?_, fun {a c} hac => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hb
    have := polynomial_rings_iff_of_mvpoly_poly_lem_24.1 ((Ideal.eq_top_iff_one _).1 h) y hy hyb
    simp at this
  · obtain ⟨A, hA, hAa⟩ := mvpoly_poly_eq_lem_2184 a b a.totalDegree le_rfl
    obtain ⟨C, hC, h_compact_hyp_6⟩ := mvpoly_poly_eq_lem_2184 c b c.totalDegree le_rfl
    have hAC : A * C ∈ idealIdealDef_8 ρ S E b := polynomial_rings_iff_of_mvpoly_poly_lem_24.2 fun y hy hyb => by
      rw [map_mul, hAa E y hyb, h_compact_hyp_6 E y hyb, ← map_mul]
      exact polynomial_rings_iff_of_mvpoly_poly_lem_24.1 hac y hy hyb
    have h1 := hirr.2 (X b) (A * C) 1 _ (isHomogeneous_X k b) (hA.mul hC)
      fun y hy => artin_galois_eq_zero_of_mvpoly_poly_lem_66 hρ hS (hA.mul hC) hAC hy
    refine (hirr.2 A C _ _ hA hC (h1.resolve_left h_le_hyp_11880)).imp (fun h => ?_) (fun h => ?_)
    · exact polynomial_rings_iff_of_mvpoly_poly_lem_24.2 fun y hy hyb => by rw [← hAa E y hyb]; exact h y hy
    · exact polynomial_rings_iff_of_mvpoly_poly_lem_24.2 fun y hy hyb => by rw [← h_compact_hyp_6 E y hyb]; exact h y hy

private theorem artin_galois_prop_of_mvpoly_poly_lem_330 (hρ : Homogeneous2 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : IsMvpolyPolyPropPred50 ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y ∧ y b = 1) {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (h_mem_hyp_2486 : ¬ ∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y → aeval y q = 0) :
    q ∉ idealIdealDef_8 ρ S E b := fun h => by
  rcases hirr.2 (X b) q 1 m (isHomogeneous_X k b) hq fun y hy => artin_galois_eq_zero_of_mvpoly_poly_lem_66 hρ hS hq h hy with h' | h'
  · obtain ⟨y, hy, hyb⟩ := hb
    simpa [hyb] using h' y hy
  · exact h_mem_hyp_2486 h'

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_6 [IsAlgClosed E] {S : Set (MvPolynomial (Fin (r + 1)) k)}
    {L : Type} [Field L] [Algebra k L] {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hxb : x b = 1)
    (h_lt_hyp_2280 : ∀ i, aeval x (ρ i) = 0) (hxS : ∀ p ∈ S, aeval x p = 0) {a : MvPolynomial (Fin (r + 1)) k}
    (ha : a ∈ idealIdealDef_8 ρ S E b) : aeval x a = 0 := by
  refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 (E := E) (S ∪ Set.range ρ ∪ {X b - 1}) x ?_ a fun y hy => ?_
  · rintro s ((hs | ⟨i, rfl⟩) | hs)
    · exact hxS s hs
    · exact h_lt_hyp_2280 i
    · rw [Set.mem_singleton_iff.1 hs]
      simp [hxb]
  · have hyb : y b = 1 := by
      have h := hy (X b - 1) (by simp)
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    refine polynomial_rings_iff_of_mvpoly_poly_lem_24.1 ha y ⟨⟨fun h => ?_, fun i => hy _ (by simp)⟩, fun p hp => hy p (by simp [hp])⟩ hyb
    have := congrFun h b
    simp [hyb] at this

private theorem mvpoly_poly_lt_lem {N : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) k)} [P₀.IsPrime] [P.IsPrime]
    (h : P₀ < P) :
    Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P) < Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P₀) := by
  by_contra hle
  push_neg at hle
  haveI : Algebra.FiniteType k (MvPolynomial (Fin N) k ⧸ P₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P₀) (Ideal.Quotient.mkₐ_surjective k P₀)
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := k) (S := MvPolynomial (Fin N) k ⧸ P₀))
  exact h.ne (PolynomialRingsNs832.PolynomialRingsNs18.polynomial_rings_eq_of_mvpoly_poly_lem_812 h.le (by rw [← hd]; exact hle) hd.le)

open IntermediateField.algebraAdjoinAdjoin in
private theorem artin_galois_eq_lem_1886 {L : Type} [Field L] [Algebra k L] (s : Set L) :
    Algebra.trdeg k (IntermediateField.adjoin k s) = Algebra.trdeg k (Algebra.adjoin k s) := by
  haveI : FaithfulSMul k (Algebra.adjoin k s) :=
    (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k _).injective
  rw [← trdeg_add_eq k (Algebra.adjoin k s) (A := IntermediateField.adjoin k s),
    trdeg_eq_zero (R := Algebra.adjoin k s) (A := IntermediateField.adjoin k s), add_zero]

private theorem mvpoly_poly_ne_zero_lem_2 {a b : Cardinal} (h : a < b) : a + 1 ≤ b :=
  (Cardinal.add_one_le_succ a).trans (Order.succ_le_of_lt h)

end ComplexAnalyticNs64

variable {k E : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] {r n n' : ℕ}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

theorem artin_galois_prop_of_mvpoly_poly_lem_34 (hρ : Homogeneous2 ρ) (hirr : IsMvpolyPolyPropPred50 ρ ∅ E) {K : Type} [Field K] [Algebra k K]
    {ξ : Fin (r + 1) → K}
    (h_step_hyp_7446 : ∀ i, aeval ξ (ρ i) = 0)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → y b = 1 → aeval y a = 0))
    (h_mem_hyp_992 : ∀ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → aeval y q = 0))
    (σ : Fin n' → MvPolynomial (Fin (r + 1)) k) (hσ : Homogeneous2 σ)
    (hW : ∀ S : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S, ∃ m, p.IsHomogeneous m) → IsMvpolyPolyPropPred50 ρ S E →
      (∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y → ∀ i, aeval y (σ i) = 0) →
      ∃ S' : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ IsMvpolyPolyPropPred50 ρ S' E ∧
        (∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S y → IsMvpolyPolyPropPred232 ρ S' y) ∧
        (∃ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S' y ∧ ¬ IsMvpolyPolyPropPred232 ρ S y) ∧
        ∃ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y ∧ ¬ IsMvpolyPolyPropPred232 ρ S' y)
    (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L) (hxb : x b = 1)
    (h_lt_hyp_2280 : ∀ i, aeval x (ρ i) = 0) (h_step_hyp_43982 : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K := by
  classical
  set CombinatoricsGraphNs800 : Set (MvPolynomial (Fin (r + 1)) k) := {p | (∃ m, p.IsHomogeneous m) ∧ aeval x p = 0}
  have h_exists_hyp_330 : ∀ p ∈ CombinatoricsGraphNs800, ∃ m, p.IsHomogeneous m := fun p hp => hp.1
  have h_mem_hyp_1116 : ∀ p ∈ CombinatoricsGraphNs800, aeval x p = 0 := fun p hp => hp.2
  have h_mem_hyp_1406 : ∀ q : MvPolynomial (Fin (r + 1)) k, (∀ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ CombinatoricsGraphNs800 y → aeval y q = 0) →
      aeval x q = 0 := fun q hq =>
    artin_galois_eq_zero_of_mvpoly_poly_lem_6 (E := E) (b := b) hxb h_lt_hyp_2280 h_mem_hyp_1116 (polynomial_rings_iff_of_mvpoly_poly_lem_24.2 fun y hy _ => hq y hy)
  have hy0 : ∃ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ CombinatoricsGraphNs800 y ∧ y b = 1 := by
    by_contra h
    push_neg at h
    have := artin_galois_eq_zero_of_mvpoly_poly_lem_6 (E := E) (ρ := ρ) (S := CombinatoricsGraphNs800) (a := 1) hxb h_lt_hyp_2280 h_mem_hyp_1116
      (polynomial_rings_iff_of_mvpoly_poly_lem_24.2 fun y hy hyb => absurd hyb (h y hy))
    simp at this
  have h_step_hyp_44210 : IsMvpolyPolyPropPred50 ρ CombinatoricsGraphNs800 E := by
    obtain ⟨y, hy, -⟩ := hy0
    refine ⟨⟨y, hy⟩, fun p q a c hp hq hpq => ?_⟩
    have hx := h_mem_hyp_1406 _ hpq
    rw [map_mul] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact Or.inl fun y hy => hy.2 p ⟨⟨a, hp⟩, h⟩
    · exact Or.inr fun y hy => hy.2 q ⟨⟨c, hq⟩, h⟩
  obtain ⟨S', h_step_hyp_5200, h_step_hyp_29714, hsub, ⟨core_arithmetic_le_lem_1694, hy1, h_step_hyp_56688⟩, ⟨y2, hy2, h_step_hyp_36740⟩⟩ :=
    hW CombinatoricsGraphNs800 h_exists_hyp_330 h_step_hyp_44210 fun y hy i => hy.2 _ ⟨hσ i, h_step_hyp_43982 i⟩
  obtain ⟨sumDef_200, h_step_hyp_8956, h_step_hyp_61702⟩ := hy0
  have hb' : ∃ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ S' y ∧ y b = 1 := ⟨sumDef_200, hsub sumDef_200 h_step_hyp_8956, h_step_hyp_61702⟩
  have polynomial_rings_eq_lem_496 : ∃ y : Fin (r + 1) → E, IsMvpolyPolyPropPred232 ρ ∅ y ∧ y b = 1 := ⟨sumDef_200, ⟨h_step_hyp_8956.1, by simp⟩, h_step_hyp_61702⟩
  have h_eq_hyp_450 : ∀ p ∈ S', aeval x p = 0 := fun p hp => h_mem_hyp_1406 p fun y hy => (hsub y hy).2 p hp
  haveI := prime_prop_of_mvpoly_poly_lem_12 hρ (S := ∅) (by simp) hirr polynomial_rings_eq_lem_496
  haveI := prime_prop_of_mvpoly_poly_lem_12 hρ h_step_hyp_5200 h_step_hyp_29714 hb'
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] Algebra.adjoin k (Set.range x) :=
    (aeval x).codRestrict _ fun p => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, rfl⟩
  have h_mem_hyp_278 : ∀ a, a ∈ RingHom.ker f ↔ aeval x a = 0 := fun a => by
    rw [RingHom.mem_ker, ← Subalgebra.coe_eq_zero]
    rfl
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have h0 : idealIdealDef_8 ρ ∅ E b < idealIdealDef_8 ρ S' E b := by
    refine lt_of_le_of_ne (fun a ha => polynomial_rings_iff_of_mvpoly_poly_lem_24.2 fun y hy hyb => polynomial_rings_iff_of_mvpoly_poly_lem_24.1 ha y ⟨hy.1, by simp⟩ hyb)
      fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ S', aeval y2 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_step_hyp_36740 ⟨hy2, hc⟩
    obtain ⟨m, hm⟩ := h_step_hyp_5200 p hp
    refine artin_galois_prop_of_mvpoly_poly_lem_330 hρ (S := ∅) (by simp) hirr polynomial_rings_eq_lem_496 hm (fun core_arithmetic_eq_lem_15176 => hpy (core_arithmetic_eq_lem_15176 y2 ⟨hy2, by simp⟩)) ?_
    rw [h]
    exact polynomial_rings_iff_of_mvpoly_poly_lem_24.2 fun y hy _ => hy.2 p hp
  have h1 : idealIdealDef_8 ρ S' E b < RingHom.ker f := by
    refine lt_of_le_of_ne (fun a ha => (h_mem_hyp_278 a).2 (artin_galois_eq_zero_of_mvpoly_poly_lem_6 hxb h_lt_hyp_2280 h_eq_hyp_450 ha)) fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ CombinatoricsGraphNs800, aeval core_arithmetic_le_lem_1694 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_step_hyp_56688 ⟨hy1.1, hc⟩
    obtain ⟨m, hm⟩ := hp.1
    refine artin_galois_prop_of_mvpoly_poly_lem_330 hρ h_step_hyp_5200 h_step_hyp_29714 hb' hm (fun core_arithmetic_eq_lem_15176 => hpy (core_arithmetic_eq_lem_15176 core_arithmetic_le_lem_1694 hy1)) ?_
    rw [h, h_mem_hyp_278]
    exact hp.2
  have h_mem_hyp_2296 : ξ b ≠ 0 := by
    intro h
    have := (h_mem_hyp_992 (X b) 1 (isHomogeneous_X k b)).1 (by simp [h]) sumDef_200 h_step_hyp_8956.1
    simp [h_step_hyp_61702] at this
  have det_exists_lem_30 : ∀ a, a ∈ idealIdealDef_8 ρ ∅ E b ↔ aeval (fun l => ξ l / ξ b) a = 0 := fun a => by
    rw [polynomial_rings_iff_of_mvpoly_poly_lem_24, hξ b h_mem_hyp_2296]
    exact ⟨fun h y hy hyb => h y ⟨hy, by simp⟩ hyb, fun h y hy hyb => h y hy.1 hyb⟩
  have hK : Algebra.trdeg k (MvPolynomial (Fin (r + 1)) k ⧸ idealIdealDef_8 ρ ∅ E b) ≤ Algebra.trdeg k K := by
    refine trdeg_le_of_injective (Ideal.Quotient.liftₐ _ (aeval fun l => ξ l / ξ b)
      fun a ha => (det_exists_lem_30 a).1 ha) ?_
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, det_exists_lem_30]
    exact hq
  rw [artin_galois_eq_lem_1886, ← (Ideal.quotientKerAlgEquivOfSurjective hf).trdeg_eq, ← one_add_one_eq_two, ← add_assoc]
  exact (add_le_add (mvpoly_poly_ne_zero_lem_2 (mvpoly_poly_lt_lem h1)) le_rfl).trans
    ((mvpoly_poly_ne_zero_lem_2 (mvpoly_poly_lt_lem h0)).trans hK)

end WittSubspaceNs620

end AbelianSetting
