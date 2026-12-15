import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace ArtinGaloisNs450

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem artin_galois_mem_of_prime_lem_60 (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) {y : K}
    (hy : y ∈ X.artin_galois_eq_lem_7100 b) : y ∈ X.localRing b q :=
  ⟨1, Ideal.one_notMem q.asIdeal, by simpa using hy⟩

theorem artin_galois_eq_lem_4270 {X Y Z : ArtinGaloisNs80 L K} (h1 : IsPolynomialRingsEqPred4 X Y) (h2 : IsPolynomialRingsEqPred4 Y Z) : IsPolynomialRingsEqPred4 X Z := by
  intro b
  obtain ⟨mvpoly_poly_eq_lem_1986, hb1⟩ := h1 b
  obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := h2 mvpoly_poly_eq_lem_1986
  exact ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496.trans hb1⟩

def idealPrimeDef_8 (A : Subalgebra L K) (Q : Ideal A) [hQ : Q.IsPrime] : Subalgebra L K where
  carrier := {y | ∃ s : A, s ∉ Q ∧ (s : K) * y ∈ A}
  mul_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, h_step_hyp_18114⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.mul_mem hsy h_step_hyp_18114
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro y z ⟨s, hs, hsy⟩ ⟨t, ht, h_step_hyp_18114⟩
    refine ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    have := A.add_mem (A.mul_mem t.2 hsy) (A.mul_mem s.2 h_step_hyp_18114)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' r := ⟨1, Ideal.one_notMem Q, by simp⟩
  one_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩
  zero_mem' := ⟨1, Ideal.one_notMem Q, by simp⟩

def toCoreArithmeticNs16 (A : Subalgebra L K) (O : ValuationSubring K) (hA : ∀ a ∈ A, a ∈ O) : A →+* O where
  toFun a := ⟨a, hA a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_eq_lem (O : ValuationSubring K) {z : K} (h_step_hyp_21172 : z ≠ 0) (hz : z ∈ O)
    (hz' : z⁻¹ ∈ O) :
    O.valuation z = 1 := by
  have hu : IsUnit (⟨z, hz⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨z⁻¹, hz'⟩, Subtype.ext (by simp [mul_inv_cancel₀ h_step_hyp_21172])⟩
  exact (O.valuation_eq_one_iff _).1 hu

theorem artin_galois_prop_lem_2104 (hC : CoreArithmeticNs2600) (X X' : ArtinGaloisNs80 L K) (h_step_hyp_30444 : IsPolynomialRingsEqPred4 X' X) (O : ValuationSubring K)
    (hO : PolynomialRingsTransportNs2 X O) : PolynomialRingsTransportNs2 X' O := by
  obtain ⟨coeff_ne_zero_of_val_lem, b, q, h_step_hyp_24546⟩ := hO
  have hmem : ∀ y, y ∈ O ↔ y ∈ X.localRing b q := fun y => by
    rw [← SetLike.mem_coe, h_step_hyp_24546]
  have h_step_hyp_260 : ∀ y ∈ X.artin_galois_eq_lem_7100 b, y ∈ O := fun y hy => (hmem y).2 (artin_galois_mem_of_prime_lem_60 X b q hy)
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h_step_hyp_260 _ (Subalgebra.algebraMap_mem _ a)
  obtain ⟨b', q', -, hq'⟩ := hC L K X' O hL
  have hA : ∀ y ∈ X'.artin_galois_eq_lem_7100 b', y ∈ O := fun y hy => hq' (artin_galois_mem_of_prime_lem_60 X' b' q' hy)
  obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := h_step_hyp_30444 b'
  let P : PrimeSpectrum (X'.artin_galois_eq_lem_7100 b') :=
    ⟨Ideal.comap (toCoreArithmeticNs16 _ O hA) (IsLocalRing.maximalIdeal O), inferInstance⟩
  have hP : ∀ a : X'.artin_galois_eq_lem_7100 b', a ∈ P.asIdeal ↔ O.valuation (a : K) < 1 := fun a =>
    O.valuation_lt_one_iff (toCoreArithmeticNs16 _ O hA a)
  have h_step_hyp_25710 : ∀ a : X'.artin_galois_eq_lem_7100 b', a ∉ P.asIdeal → O.valuation (a : K) = 1 := fun a ha =>
    le_antisymm (O.valuation_le_one (toCoreArithmeticNs16 _ O hA a)) (not_lt.1 fun h => ha ((hP a).2 h))
  let S := idealPrimeDef_8 (X'.artin_galois_eq_lem_7100 b') P.asIdeal
  have hSA : ∀ y ∈ X'.artin_galois_eq_lem_7100 b', y ∈ S := fun y hy =>
    ⟨1, Ideal.one_notMem _, by simpa using hy⟩
  have h_mem_hyp_3180 : ∀ y ∈ S, O.valuation y = 1 → y⁻¹ ∈ S := by
    rintro y ⟨t, ht, h_step_hyp_46168⟩ hy
    refine ⟨⟨_, h_step_hyp_46168⟩, fun h => ?_, ?_⟩
    · have h1 := (hP _).1 h
      simp only [map_mul, h_step_hyp_25710 t ht, hy, one_mul, lt_self_iff_false] at h1
    · have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
      simp [mul_assoc, mul_inv_cancel₀ hy0]
  have hx0 : ∀ i, X.x i ≠ 0 := X.x_ne
  have h_le_hyp_11880 : X.artin_galois_eq_lem_7100 b ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have hi : X.x i / X.x matrix_linear_eq_lem_4104 ∈ X'.artin_galois_eq_lem_7100 b' := polynomial_rings_eq_lem_496 (Algebra.subset_adjoin ⟨i, rfl⟩)
    have h_ne_zero_hyp_1932 : X.x b / X.x matrix_linear_eq_lem_4104 ∈ X'.artin_galois_eq_lem_7100 b' := polynomial_rings_eq_lem_496 (Algebra.subset_adjoin ⟨b, rfl⟩)
    have core_arithmetic_eq_lem_15176 : O.valuation (X.x b / X.x matrix_linear_eq_lem_4104) = 1 := by
      refine val_eq_lem O (div_ne_zero (hx0 b) (hx0 matrix_linear_eq_lem_4104)) (hA _ h_ne_zero_hyp_1932) ?_
      rw [inv_div]
      exact h_step_hyp_260 _ (Algebra.subset_adjoin ⟨matrix_linear_eq_lem_4104, rfl⟩)
    have key : X.x i / X.x b = X.x i / X.x matrix_linear_eq_lem_4104 * (X.x b / X.x matrix_linear_eq_lem_4104)⁻¹ := by
      rw [inv_div, div_mul_div_comm, mul_comm (X.x matrix_linear_eq_lem_4104) (X.x b), mul_div_mul_right _ _ (hx0 matrix_linear_eq_lem_4104)]
    show X.x i / X.x b ∈ S
    rw [key]
    exact S.mul_mem (hSA _ hi) (h_mem_hyp_3180 _ (hSA _ h_ne_zero_hyp_1932) core_arithmetic_eq_lem_15176)
  refine ⟨coeff_ne_zero_of_val_lem, b', P, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, hsy⟩ := (hmem y).1 hy
    have hs0 : (s : K) ≠ 0 := fun h => hs (by
      have : s = 0 := Subtype.ext h
      rw [this]
      exact q.asIdeal.zero_mem)
    have h_mem_hyp_2446 : (s : K)⁻¹ ∈ O := (hmem _).2
      ⟨s, hs, by rw [mul_inv_cancel₀ hs0]; exact (X.artin_galois_eq_lem_7100 b).one_mem⟩
    have artin_galois_eq_lem_4258 : O.valuation (s : K) = 1 := val_eq_lem O hs0 (h_step_hyp_260 _ s.2) h_mem_hyp_2446
    have : y = (s * y) * (s : K)⁻¹ := by field_simp
    rw [this]
    exact S.mul_mem (h_le_hyp_11880 hsy) (h_mem_hyp_3180 _ (h_le_hyp_11880 s.2) artin_galois_eq_lem_4258)
  · rintro ⟨s, hs, hsy⟩
    have artin_galois_eq_lem_4258 := h_step_hyp_25710 s hs
    have hs0 : (s : K) ≠ 0 := fun h => by simp [h] at artin_galois_eq_lem_4258
    have : y = ((s : K) * y) * (s : K)⁻¹ := by field_simp
    change y ∈ O
    rw [this]
    refine O.mul_mem _ _ (hA _ hsy) (O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, artin_galois_eq_lem_4258, inv_one]

theorem artin_galois_prop_lem_1412 {E : Type} [Field E] [Algebra L E] (Y : ArtinGaloisNs80 L E)
    {μ μ' : ValuationSubring E → ℝ≥0∞} (h : ∀ D, μ' D ≤ μ D) {p : ℕ}
    (hB : MatrixLinearNs2662 Y μ' p) :
    MatrixLinearNs2662 Y μ p := by
  obtain ⟨m, ω, hind, hω⟩ := hB
  refine ⟨m, ω, hind, fun i D hD => ?_⟩
  obtain ⟨u, a, hu, ha, hreg⟩ := hω i D hD
  refine ⟨u, a, hu, le_trans ?_ ha, hreg⟩
  gcongr
  exact h D

theorem artin_galois_le_lem_12 (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X) (O : ValuationSubring K) :
    1 ≤ IsValExistsPred4 Δ O := by
  unfold IsValExistsPred4
  exact le_sup_left

theorem artin_galois_le_lem_2830 (X X' : ArtinGaloisNs80 L K) (E : IntermediateField L K)
    (μ μ' : ValuationSubring K → ℝ≥0∞) (hμ : ∀ O, μ' O ≤ μ O)
    (hX : ∀ O, PolynomialRingsTransportNs2 X O → PolynomialRingsTransportNs2 X' O) (D : ValuationSubring E) :
    artinGaloisDef_496 X' μ' E D ≤ artinGaloisDef_496 X μ E D := by
  unfold artinGaloisDef_496
  refine le_iInf fun O => le_iInf fun e => le_iInf fun h => ?_
  refine iInf_le_of_le O <| iInf_le_of_le e <| iInf_le_of_le ⟨hX O h.1, h.2⟩ ?_
  gcongr
  exact hμ O

theorem matrix_linear_exists_lem_8 {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Prop) (hrefl : ∀ i, r i i)
    (h_le_hyp_7034 : ∀ i j, r i j ∨ r j i) (h_not_hyp_46 : ∀ i j k, r i j → r j k → r i k) :
    ∃ c, ∀ i, r i c := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ
    (fun c => (Finset.univ.filter fun i => r i c).card) Finset.univ_nonempty
  refine ⟨c, fun i => ?_⟩
  by_contra h
  have hci := (h_le_hyp_7034 i c).resolve_left h
  have hsub : (Finset.univ.filter fun j => r j c) ⊆ Finset.univ.filter fun j => r j i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact h_not_hyp_46 _ _ _ hj hci
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
    ⟨i, by simp [hrefl], by simpa using h⟩)
  exact absurd (hc i (Finset.mem_univ _)) (not_le.2 hlt)

end ArtinGaloisNs450

open ArtinGaloisNs450 in
theorem ArtinGaloisNs450 : IsArtinGaloisEqPred1128 := by
  intro hS hC hR L K _ _ _ _ X E hE
  classical
  obtain ⟨h_step_hyp_32994, p, hp, matrix_linear_mem_lem_1702, core_arithmetic_eq_lem_7230⟩ := hE
  refine ⟨h_step_hyp_32994, p, hp, matrix_linear_mem_lem_1702, fun Y hY => ?_⟩
  obtain ⟨Y', h_step_hyp_32162, hY'⟩ := hR L K X (Finset.univ.image
    fun mvpolyPolyAbsDef_78 : Fin (Y.M + 1) × Fin (Y.M + 1) => (Y.x mvpolyPolyAbsDef_78.1 : K) / (Y.x mvpolyPolyAbsDef_78.2 : K))
  obtain ⟨X', h_step_hyp_5848, h_step_hyp_61220⟩ := hS L K Y'
  have hx : ∀ i, (Y.x i : K) ≠ 0 := fun i h => Y.x_ne i (by simpa using h)
  have h_eq_hyp_5218 : IsArtinGaloisExistsPred66 X' Y := by
    intro b q
    obtain ⟨b', hb'⟩ := h_step_hyp_61220 b
    obtain ⟨c, hc⟩ := matrix_linear_exists_lem_8 (fun i j => (Y.x i : K) / (Y.x j : K) ∈ Y'.artin_galois_eq_lem_7100 b')
      (fun i => by rw [div_self (hx i)]; exact (Y'.artin_galois_eq_lem_7100 b').one_mem)
      (fun i j => by
        have := hY' b' _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
        rwa [inv_div] at this)
      (fun i j k hij hjk => by
        have := (Y'.artin_galois_eq_lem_7100 b').mul_mem hij hjk
        rwa [div_mul_div_comm, mul_comm (Y.x i : K), mul_div_mul_left _ _ (hx j)] at this)
    exact ⟨c, fun i => artin_galois_mem_of_prime_lem_60 X' b q (hb' (by push_cast; exact hc i))⟩
  have hX : ∀ O, PolynomialRingsTransportNs2 X O → PolynomialRingsTransportNs2 X' O := fun O hO =>
    artin_galois_prop_lem_2104 hC X X' (artin_galois_eq_lem_4270 h_step_hyp_61220 h_step_hyp_32162) O hO
  exact artin_galois_prop_lem_1412 Y (fun D => artin_galois_le_lem_2830 X X' E _ _ (fun O => artin_galois_le_lem_12 X _ O) hX D)
    (core_arithmetic_eq_lem_7230 X' Y h_step_hyp_5848 hY h_eq_hyp_5218)

end Arithmetic2.ArtinGaloisNs2112
