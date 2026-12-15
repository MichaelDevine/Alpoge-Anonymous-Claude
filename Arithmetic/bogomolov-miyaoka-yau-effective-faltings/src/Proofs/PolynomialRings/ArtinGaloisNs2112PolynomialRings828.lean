import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace PolynomialRingsNs1706

open MvPolynomial IsLocalRing

variable {L K : Type} [Field L] [Field K] [Algebra L K]

abbrev polynomialRingsDef_828 (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) :
    Algebra L (ResidueField O) :=
  ((residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra

open Classical in
def tensor_liouville_le_lem_2 (O : ValuationSubring K) (a : K) : ResidueField O :=
  if h : a ∈ O then residue O ⟨a, h⟩ else 0

variable {O : ValuationSubring K}

theorem polynomial_rings_mem_lem_294 {a : K} (h : a ∈ O) : tensor_liouville_le_lem_2 O a = residue O ⟨a, h⟩ := by
  simp [tensor_liouville_le_lem_2, h]

theorem polynomial_rings_mem_lem_566 {a c : K} (ha : a ∈ O) (hc : c ∈ O) : tensor_liouville_le_lem_2 O (a + c) = tensor_liouville_le_lem_2 O a + tensor_liouville_le_lem_2 O c := by
  rw [polynomial_rings_mem_lem_294 ha, polynomial_rings_mem_lem_294 hc, polynomial_rings_mem_lem_294 (add_mem ha hc), ← map_add]; rfl

theorem polynomial_rings_eq_lem_4188 {a c : K} (ha : a ∈ O) (hc : c ∈ O) : tensor_liouville_le_lem_2 O (a * c) = tensor_liouville_le_lem_2 O a * tensor_liouville_le_lem_2 O c := by
  rw [polynomial_rings_mem_lem_294 ha, polynomial_rings_mem_lem_294 hc, polynomial_rings_mem_lem_294 (mul_mem ha hc), ← map_mul]; rfl

theorem surj_eq_lem_66 : tensor_liouville_le_lem_2 O 1 = 1 := by
  rw [polynomial_rings_mem_lem_294 O.one_mem, ← map_one (residue O)]; rfl

theorem polynomial_rings_ne_zero_of_prime_lem_8 {a : K} (ha : a ∈ O) : tensor_liouville_le_lem_2 O a ≠ 0 ↔ O.valuation a = 1 := by
  rw [polynomial_rings_mem_lem_294 ha, residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]

theorem coeff_eq_lem_1024 {a : K} (ha : a ∈ O) (ha' : a⁻¹ ∈ O) : tensor_liouville_le_lem_2 O a⁻¹ = (tensor_liouville_le_lem_2 O a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0
    have : tensor_liouville_le_lem_2 O 0 = 0 := by rw [polynomial_rings_mem_lem_294 O.zero_mem]; exact map_zero (residue O)
    rw [inv_zero, this, inv_zero]
  have h1 : tensor_liouville_le_lem_2 O a * tensor_liouville_le_lem_2 O a⁻¹ = 1 := by rw [← polynomial_rings_eq_lem_4188 ha ha', mul_inv_cancel₀ h0, surj_eq_lem_66]
  exact eq_inv_of_mul_eq_one_right h1

theorem mvpoly_poly_val_mem_lem {a : K} (h : O.valuation a = 1) : a ∈ O ∧ a⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff a).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

variable [Algebra L (ResidueField O)]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_234 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = tensor_liouville_le_lem_2 O (algebraMap L K a))
    {ι : Type} (z : ι → K) (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι L) :
    aeval z P ∈ O ∧ tensor_liouville_le_lem_2 O (aeval z P) = aeval (fun i => tensor_liouville_le_lem_2 O (z i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact ⟨hL a, (halg a).symm⟩
  | add P Q hP hQ =>
    simp only [map_add]; exact ⟨add_mem hP.1 hQ.1, by rw [polynomial_rings_mem_lem_566 hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hP.1 (hz i), by rw [polynomial_rings_eq_lem_4188 hP.1 (hz i), hP.2]⟩

theorem polynomial_rings_prop_lem_376 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = tensor_liouville_le_lem_2 O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O)
    (h : AlgebraicIndependent L fun i => tensor_liouville_le_lem_2 O (z i)) : MatrixLinearNs220 L O z := by
  intro P hP
  have hr := polynomial_rings_mem_of_mvpoly_poly_lem_234 hL halg z hz P
  rw [← polynomial_rings_ne_zero_of_prime_lem_8 hr.1, hr.2]
  intro h0
  exact hP (algebraicIndependent_iff.1 h P h0)

theorem polynomial_rings_eq_lem_5704 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = tensor_liouville_le_lem_2 O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O) (h : MatrixLinearNs220 L O z) :
    AlgebraicIndependent L fun i => tensor_liouville_le_lem_2 O (z i) := by
  refine algebraicIndependent_iff.2 fun P h0 => ?_
  by_contra hP
  have hr := polynomial_rings_mem_of_mvpoly_poly_lem_234 hL halg z hz P
  exact (polynomial_rings_ne_zero_of_prime_lem_8 hr.1).2 (h P hP) (hr.2.trans h0)


theorem polynomial_rings_mem_of_prime_lem_18 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = tensor_liouville_le_lem_2 O (algebraMap L K a))
    (X : ArtinGaloisNs80 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b))
    (hO : (O : Set K) = X.localRing b q) (hx : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O)
    (C : Subfield (ResidueField O)) (val_fld_4704 : ∀ a : L, algebraMap L (ResidueField O) a ∈ C)
    (h_eq_hyp_6460 : ∀ i, tensor_liouville_le_lem_2 O (X.x i) ∈ C) {w : K} (hw : w ∈ O) : tensor_liouville_le_lem_2 O w ∈ C := by
  have h_step_hyp_260 : ∀ a ∈ X.artin_galois_eq_lem_7100 b, a ∈ O ∧ tensor_liouville_le_lem_2 O a ∈ C := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      show X.x i / X.x b ∈ O ∧ tensor_liouville_le_lem_2 O (X.x i / X.x b) ∈ C
      rw [div_eq_mul_inv]
      refine ⟨mul_mem (hx i).1 (hx b).2, ?_⟩
      rw [polynomial_rings_eq_lem_4188 (hx i).1 (hx b).2, coeff_eq_lem_1024 (hx b).1 (hx b).2]
      exact C.mul_mem (h_eq_hyp_6460 i) (C.inv_mem (h_eq_hyp_6460 b))
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact val_fld_4704 a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [polynomial_rings_mem_lem_566 ha.1 hc.1]; exact C.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [polynomial_rings_eq_lem_4188 ha.1 hc.1]; exact C.mul_mem ha.2 hc.2⟩
  have hw' : w ∈ X.localRing b q := by rw [← hO]; exact hw
  obtain ⟨s, hs, h_step_hyp_14074⟩ := hw'
  have hs0 : (s : K) ≠ 0 := zmod_exists_lem_38 hs
  have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, hO]; exact artin_galois_mem_of_ideal_prime_lem_4 hs
  have h1 := h_step_hyp_260 _ s.2
  have h2 := h_step_hyp_260 _ h_step_hyp_14074
  have h_step_hyp_18950 : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [h_step_hyp_18950, polynomial_rings_eq_lem_4188 h2.1 hsi, coeff_eq_lem_1024 h1.1 hsi]
  exact C.mul_mem h2.2 (C.inv_mem h1.2)

omit [Algebra L K] in
theorem polynomial_rings_prop_of_poly_coeff_lem (A' : Subalgebra L (ResidueField O)) {x : K} (hx : x ∈ O)
    (P : Polynomial K) (hPc : ∀ d, P.coeff d ∈ O ∧ tensor_liouville_le_lem_2 O (P.coeff d) ∈ A')
    (hPx : P.eval x = 0) (hlead : O.valuation P.leadingCoeff = 1) :
    IsAlgebraic A' (tensor_liouville_le_lem_2 O x) := by
  have hl : P ∈ Polynomial.lifts O.subtype :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun d => ⟨⟨_, (hPc d).1⟩, rfl⟩
  obtain ⟨h_ne_hyp_174, h_eq_hyp_4406⟩ := hl
  replace h_eq_hyp_4406 : h_ne_hyp_174.map O.subtype = P := h_eq_hyp_4406
  have hcoeff : ∀ d, residue O (h_ne_hyp_174.coeff d) = tensor_liouville_le_lem_2 O (P.coeff d) := by
    intro d
    have h : (h_ne_hyp_174.coeff d : K) = P.coeff d := by rw [← h_eq_hyp_4406, Polynomial.coeff_map]; rfl
    rw [polynomial_rings_mem_lem_294 (hPc d).1]
    exact congrArg _ (Subtype.ext h)
  have hQl : h_ne_hyp_174.map (residue O) ∈ Polynomial.lifts (algebraMap A' (ResidueField O)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun d =>
      ⟨⟨(h_ne_hyp_174.map (residue O)).coeff d, by rw [Polynomial.coeff_map, hcoeff]; exact (hPc d).2⟩, rfl⟩
  obtain ⟨Q', hQ'⟩ := hQl
  replace hQ' : Q'.map (algebraMap A' (ResidueField O)) = h_ne_hyp_174.map (residue O) := hQ'
  refine ⟨Q', ?_, ?_⟩
  · rintro rfl
    have h0 : (h_ne_hyp_174.map (residue O)).coeff P.natDegree = 0 := by
      rw [← hQ', Polynomial.map_zero, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, hcoeff] at h0
    exact (polynomial_rings_ne_zero_of_prime_lem_8 (hPc _).1).2 hlead h0
  · have matrix_linear_eq_of_mvpoly_poly_lem_12 : h_ne_hyp_174.eval (⟨x, hx⟩ : O) = 0 := by
      have h := Polynomial.eval₂_at_apply (p := h_ne_hyp_174) O.subtype ⟨x, hx⟩
      rw [← Polynomial.eval_map, h_eq_hyp_4406] at h
      exact Subtype.ext (h.symm.trans hPx)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_map, polynomial_rings_mem_lem_294 hx,
      Polynomial.eval₂_at_apply, matrix_linear_eq_of_mvpoly_poly_lem_12, map_zero]

theorem ideal_exists_of_prime_lem : IsArtinGaloisEqPred1588 := by
  intro hDiv L K _ _ _ _ X E Y n p hn hp hX
  classical
  obtain ⟨u, hu⟩ := hn
  obtain ⟨t, ht⟩ := hp
  have cardSumDef_10 : AlgebraicIndependent L (fun j => (t j : K)) :=
    ht.1.map' (f := E.val) Subtype.val_injective
  obtain ⟨B, h_step_hyp_62516, hB⟩ :=
    exists_isTranscendenceBasis_superset (s := Set.range fun j => (t j : K)) cardSumDef_10.to_subtype_range
  have h_le_hyp_1628 : Cardinal.mk B = Cardinal.mk (Fin n) := by
    rw [hB.cardinalMk_eq_trdeg, hu.cardinalMk_eq_trdeg]
  obtain ⟨s, hsB, hBs, hscard⟩ : ∃ s : Finset K, (↑s : Set K) ⊆ B ∧
      B ⊆ Set.range (fun j => (t j : K)) ∪ ↑s ∧ s.card + p = n := by
    obtain ⟨eB⟩ := Cardinal.eq.1 h_le_hyp_1628
    have : Finite B := Finite.of_equiv _ eB.symm
    have h_supp_finite_hyp_4 : B.Finite := Set.toFinite B
    have h_card_le_hyp_118 : h_supp_finite_hyp_4.toFinset.card = n := by
      rw [← Set.ncard_eq_toFinset_card B h_supp_finite_hyp_4, ← Nat.card_coe_set_eq, Nat.card_congr eB,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsub : Finset.univ.image (fun j => (t j : K)) ⊆ h_supp_finite_hyp_4.toFinset := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact h_supp_finite_hyp_4.mem_toFinset.2 (h_step_hyp_62516 ⟨j, rfl⟩)
    have h_step_hyp_6472 : (Finset.univ.image (fun j => (t j : K))).card = p := by
      rw [Finset.card_image_of_injective _ cardSumDef_10.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨h_supp_finite_hyp_4.toFinset \ Finset.univ.image (fun j => (t j : K)), ?_, ?_, ?_⟩
    · intro c hc
      exact h_supp_finite_hyp_4.mem_toFinset.1 (Finset.mem_sdiff.1 hc).1
    · intro c hc
      by_cases hct : c ∈ Set.range (fun j => (t j : K))
      · exact Or.inl hct
      · refine Or.inr (Finset.mem_coe.2 (Finset.mem_sdiff.2
          ⟨h_supp_finite_hyp_4.mem_toFinset.2 hc, fun h => hct ?_⟩))
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact ⟨j, hj⟩
    · have hle := Finset.card_le_card hsub
      rw [h_card_le_hyp_118, h_step_hyp_6472] at hle
      rw [Finset.card_sdiff_of_subset hsub, h_card_le_hyp_118, h_step_hyp_6472]
      omega
  have hE : ∀ a ∈ E, a ∈ IntermediateField.adjoin L (Set.range fun j => (Y.x j : K)) := by
    intro a ha
    have h := IntermediateField.adjoin_map L (Set.range Y.x) E.val
    rw [Y.adjoin_x, ← Set.range_comp] at h
    have ha' : a ∈ IntermediateField.map E.val ⊤ :=
      (IntermediateField.mem_map _).2 ⟨⟨a, ha⟩, trivial, rfl⟩
    rw [h] at ha'
    exact ha'
  set absDef_488 : Set K := Set.range (fun j => (Y.x j : K)) ∪ ↑s with h_step_hyp_47058
  have core_arithmetic_eq_lem_21894 : ∀ c ∈ B, c ∈ IntermediateField.adjoin L absDef_488 := by
    intro c hc
    rcases hBs hc with ⟨j, rfl⟩ | hc'
    · have h := hE _ (t j).2
      exact IntermediateField.adjoin.mono L _ _ Set.subset_union_left h
    · exact IntermediateField.subset_adjoin L absDef_488 (Or.inr hc')
  have h_step_hyp_44398 : ∀ a : K, IsAlgebraic (Algebra.adjoin L absDef_488) a := by
    intro a
    have h1 : IsAlgebraic (Algebra.adjoin L (Set.range (Subtype.val : B → K))) a :=
      hB.isAlgebraic.isAlgebraic a
    have hle : Algebra.adjoin L (Set.range (Subtype.val : B → K)) ≤
        (IntermediateField.adjoin L absDef_488).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      exact core_arithmetic_eq_lem_21894 c c.2
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (h1.tower_top_of_subalgebra_le hle)
  have hrel : ∀ i, ∃ P : Polynomial K, P ≠ 0 ∧ (∀ d, P.coeff d ∈ Algebra.adjoin L absDef_488) ∧
      P.eval (X.x i) = 0 := by
    intro i
    obtain ⟨P, hP0, hP⟩ := h_step_hyp_44398 (X.x i)
    refine ⟨P.map (algebraMap (Algebra.adjoin L absDef_488) K),
      (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hP0, fun d => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (P.coeff d).2
    · rw [Polynomial.eval_map_algebraMap]; exact hP
  choose P hP0 hPc hPx using hrel
  refine ⟨Finset.univ.image X.x ∪ Finset.univ.image (fun j => (Y.x j : K)) ∪ s ∪
    Finset.univ.image (fun i => (P i).leadingCoeff), ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨⟨⟨fun ⟨i, hi⟩ => X.x_ne i hi, fun ⟨j, hj⟩ => Y.x_ne j (by exact_mod_cast hj)⟩,
      fun h0 => hB.1.ne_zero ⟨0, hsB h0⟩ rfl⟩,
      fun ⟨i, hi⟩ => hP0 i (Polynomial.leadingCoeff_eq_zero.1 hi)⟩
  intro O h_step_hyp_56208 hT
  obtain ⟨hL, -, z, h_mem_hyp_2126, h_step_hyp_12584⟩ := hDiv L K X n O ⟨u, hu⟩ hX h_step_hyp_56208
  obtain ⟨-, b, q, hO⟩ := h_step_hyp_56208
  have hxu : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O := fun i => mvpoly_poly_val_mem_lem (hT _ (by simp))
  have h_mem_hyp_1758 : ∀ j, O.valuation (Y.x j : K) = 1 := fun j => hT _ (by simp)
  have artin_galois_eq_lem_9628 : ∀ c ∈ s, c ∈ O := fun c hc => (mvpoly_poly_val_mem_lem (hT c (by simp [hc]))).1
  have hcu : ∀ i, O.valuation (P i).leadingCoeff = 1 := fun i => hT _ (by simp)
  refine ⟨h_mem_hyp_1758, ?_⟩
  let _ : Algebra L (IsLocalRing.ResidueField O) := polynomialRingsDef_828 O hL
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = tensor_liouville_le_lem_2 O (algebraMap L K a) :=
    fun a => (polynomial_rings_mem_lem_294 (hL a)).symm
  have hGK : ∀ c ∈ absDef_488, c ∈ O := by
    rintro c (⟨j, rfl⟩ | hc)
    · exact (mvpoly_poly_val_mem_lem (h_mem_hyp_1758 j)).1
    · exact artin_galois_eq_lem_9628 c hc
  set G : Set (IsLocalRing.ResidueField O) := tensor_liouville_le_lem_2 O '' absDef_488 with h_step_hyp_34592
  set A' := Algebra.adjoin L G with h_step_hyp_29980
  have h_step_hyp_14068 : ∀ a ∈ Algebra.adjoin L absDef_488, a ∈ O ∧ tensor_liouville_le_lem_2 O a ∈ A' := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ⟨hGK a ha, Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact A'.algebraMap_mem a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [polynomial_rings_mem_lem_566 ha.1 hc.1]; exact A'.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [polynomial_rings_eq_lem_4188 ha.1 hc.1]; exact A'.mul_mem ha.2 hc.2⟩
  set C := algebraicClosure (IntermediateField.adjoin L G) (IsLocalRing.ResidueField O) with h_step_hyp_20810
  have h_step_hyp_25626 : ∀ y, y ∈ C ↔ IsAlgebraic A' y := fun y =>
    mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff
  have h_eq_hyp_6460 : ∀ i, tensor_liouville_le_lem_2 O (X.x i) ∈ C := fun i => (h_step_hyp_25626 _).2
    (polynomial_rings_prop_of_poly_coeff_lem A' (hxu i).1 (P i) (fun d => h_step_hyp_14068 _ (hPc i d)) (hPx i) (hcu i))
  have val_fld_4704 : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a ∈ C := fun a =>
    (h_step_hyp_25626 _).2 (isAlgebraic_algebraMap (⟨_, A'.algebraMap_mem a⟩ : A'))
  have core_arithmetic_eq_lem_7230 : ∀ y : IsLocalRing.ResidueField O, IsAlgebraic A' y := by
    intro y
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective y
    have h := polynomial_rings_mem_of_prime_lem_18 hL halg X b q hO hxu C.toSubfield val_fld_4704 h_eq_hyp_6460 w.2
    rw [polynomial_rings_mem_lem_294 w.2] at h
    exact (h_step_hyp_25626 _).1 h
  have : Algebra.IsAlgebraic A' (IsLocalRing.ResidueField O) := ⟨core_arithmetic_eq_lem_7230⟩
  obtain ⟨MatrixLinearNs2220, h_step_hyp_53484, h_sum_hyp_130⟩ := exists_isTranscendenceBasis_subset (R := L) G
  have h_ne_hyp_262 : G.Finite := ((Set.finite_range _).union s.finite_toSet).image _
  have h_finite_hyp_60 : MatrixLinearNs2220.Finite := h_ne_hyp_262.subset h_step_hyp_53484
  have hz' := polynomial_rings_eq_lem_5704 hL halg z h_mem_hyp_2126 h_step_hyp_12584
  have h1 : Cardinal.mk (Fin (n - 1)) ≤ Cardinal.mk MatrixLinearNs2220 := by
    rw [h_sum_hyp_130.cardinalMk_eq_trdeg]; exact hz'.cardinalMk_le_trdeg
  have h2 : n - 1 ≤ MatrixLinearNs2220.ncard := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard h_finite_hyp_60] at h1; exact_mod_cast h1
  set CoreArithmeticNs3954 := tensor_liouville_le_lem_2 O '' Set.range (fun j => (Y.x j : K)) with h_step_hyp_9600
  have h3 : MatrixLinearNs2220.ncard ≤ (MatrixLinearNs2220 ∩ CoreArithmeticNs3954).ncard + s.card := by
    have hsub : MatrixLinearNs2220 ⊆ (MatrixLinearNs2220 ∩ CoreArithmeticNs3954) ∪ tensor_liouville_le_lem_2 O '' ↑s := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := h_step_hyp_53484 hy
      rcases hc with hc | hc
      · exact Or.inl ⟨hy, c, hc, rfl⟩
      · exact Or.inr ⟨c, hc, rfl⟩
    have h4 := Set.ncard_image_le (f := tensor_liouville_le_lem_2 O) (s := (↑s : Set K)) s.finite_toSet
    rw [Set.ncard_coe_finset] at h4
    calc MatrixLinearNs2220.ncard ≤ ((MatrixLinearNs2220 ∩ CoreArithmeticNs3954) ∪ tensor_liouville_le_lem_2 O '' ↑s).ncard :=
          Set.ncard_le_ncard hsub ((h_finite_hyp_60.inter_of_left _).union (s.finite_toSet.image _))
      _ ≤ (MatrixLinearNs2220 ∩ CoreArithmeticNs3954).ncard + (tensor_liouville_le_lem_2 O '' ↑s).ncard := Set.ncard_union_le _ _
      _ ≤ (MatrixLinearNs2220 ∩ CoreArithmeticNs3954).ncard + s.card := by omega
  have h4 : p - 1 ≤ (MatrixLinearNs2220 ∩ CoreArithmeticNs3954).ncard := by omega
  have h_eq_hyp_3850 : (MatrixLinearNs2220 ∩ CoreArithmeticNs3954).Finite := h_finite_hyp_60.inter_of_left _
  have h5 : Cardinal.mk (Fin (p - 1)) ≤ Cardinal.mk ↥(MatrixLinearNs2220 ∩ CoreArithmeticNs3954) := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard h_eq_hyp_3850]; exact_mod_cast h4
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h5
  have hσ : ∀ i, ∃ j, tensor_liouville_le_lem_2 O (Y.x j : K) = (e i : IsLocalRing.ResidueField O) := by
    intro i
    obtain ⟨c, ⟨j, rfl⟩, hc⟩ := (e i).2.2
    exact ⟨j, hc⟩
  choose σ hσ using hσ
  refine ⟨σ, polynomial_rings_prop_lem_376 hL halg _ (fun i => (mvpoly_poly_val_mem_lem (h_mem_hyp_1758 (σ i))).1) ?_⟩
  have hind := h_sum_hyp_130.1.comp (fun i => (⟨e i, (e i).2.1⟩ : MatrixLinearNs2220))
    (by
      intro i i' h
      have h' := congrArg Subtype.val h
      exact e.injective (Subtype.ext h'))
  convert hind using 1
  funext i
  exact hσ i

end PolynomialRingsNs1706

theorem polynomial_rings_eq_lem_3354 : IsArtinGaloisEqPred1588 := by
  exact PolynomialRingsNs1706.ideal_exists_of_prime_lem

end Arithmetic2.ArtinGaloisNs2112
