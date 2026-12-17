import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace IntermediateFieldMvpolyNs47

open MvPolynomial IsLocalRing

variable {L K : Type} [Field L] [Field K] [Algebra L K]

abbrev algHomDef_179 (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) :
    Algebra L (ResidueField O) :=
  ((residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra

open Classical in
def aux_sym_81 (O : ValuationSubring K) (a : K) : ResidueField O :=
  if h : a ∈ O then residue O ⟨a, h⟩ else 0

variable {O : ValuationSubring K}

theorem aux_sym_5062 {a : K} (h : a ∈ O) : aux_sym_81 O a = residue O ⟨a, h⟩ := by
  simp [aux_sym_81, h]

theorem aux_eq_lem_14540 {a c : K} (ha : a ∈ O) (hc : c ∈ O) : aux_sym_81 O (a + c) = aux_sym_81 O a + aux_sym_81 O c := by
  rw [aux_sym_5062 ha, aux_sym_5062 hc, aux_sym_5062 (add_mem ha hc), ← map_add]; rfl

theorem aux_eq_lem_9442 {a c : K} (ha : a ∈ O) (hc : c ∈ O) : aux_sym_81 O (a * c) = aux_sym_81 O a * aux_sym_81 O c := by
  rw [aux_sym_5062 ha, aux_sym_5062 hc, aux_sym_5062 (mul_mem ha hc), ← map_mul]; rfl

theorem aux_lem_27988 : aux_sym_81 O 1 = 1 := by
  rw [aux_sym_5062 O.one_mem, ← map_one (residue O)]; rfl

theorem aux_lem_15880 {a : K} (ha : a ∈ O) : aux_sym_81 O a ≠ 0 ↔ O.valuation a = 1 := by
  rw [aux_sym_5062 ha, residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]

theorem aux_eq_lem_16517 {a : K} (ha : a ∈ O) (ha' : a⁻¹ ∈ O) : aux_sym_81 O a⁻¹ = (aux_sym_81 O a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0
    have : aux_sym_81 O 0 = 0 := by rw [aux_sym_5062 O.zero_mem]; exact map_zero (residue O)
    rw [inv_zero, this, inv_zero]
  have h1 : aux_sym_81 O a * aux_sym_81 O a⁻¹ = 1 := by rw [← aux_eq_lem_9442 ha ha', mul_inv_cancel₀ h0, aux_lem_27988]
  exact eq_inv_of_mul_eq_one_right h1

theorem aux_mem_lem_367 {a : K} (h : O.valuation a = 1) : a ∈ O ∧ a⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff a).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

variable [Algebra L (ResidueField O)]

theorem aeval_eq_of_mvpoly_alg_hom_lem_20 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = aux_sym_81 O (algebraMap L K a))
    {ι : Type} (z : ι → K) (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι L) :
    aeval z P ∈ O ∧ aux_sym_81 O (aeval z P) = aeval (fun i => aux_sym_81 O (z i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact ⟨hL a, (halg a).symm⟩
  | add P Q hP hQ =>
    simp only [map_add]; exact ⟨add_mem hP.1 hQ.1, by rw [aux_eq_lem_14540 hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hP.1 (hz i), by rw [aux_eq_lem_9442 hP.1 (hz i), hP.2]⟩

theorem of_alg_hom_lem_47 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = aux_sym_81 O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O)
    (h : AlgebraicIndependent L fun i => aux_sym_81 O (z i)) : AuxNs670 L O z := by
  intro P hP
  have hr := aeval_eq_of_mvpoly_alg_hom_lem_20 hL halg z hz P
  rw [← aux_lem_15880 hr.1, hr.2]
  intro h0
  exact hP (algebraicIndependent_iff.1 h P h0)

theorem of_alg_hom_lem_171 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = aux_sym_81 O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O) (h : AuxNs670 L O z) :
    AlgebraicIndependent L fun i => aux_sym_81 O (z i) := by
  refine algebraicIndependent_iff.2 fun P h0 => ?_
  by_contra hP
  have hr := aeval_eq_of_mvpoly_alg_hom_lem_20 hL halg z hz P
  exact (aux_lem_15880 hr.1).2 (h P hP) (hr.2.trans h0)


theorem mem_of_alg_hom_subfield_lem_2 (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = aux_sym_81 O (algebraMap L K a))
    (X : AuxNs400 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.aux_sym_7565 b))
    (hO : (O : Set K) = X.aux_sym_5398 b q) (hx : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O)
    (C : Subfield (ResidueField O)) (aux_sym_7773 : ∀ a : L, algebraMap L (ResidueField O) a ∈ C)
    (h_step_37224 : ∀ i, aux_sym_81 O (X.x i) ∈ C) {w : K} (hw : w ∈ O) : aux_sym_81 O w ∈ C := by
  have h_step_206 : ∀ a ∈ X.aux_sym_7565 b, a ∈ O ∧ aux_sym_81 O a ∈ C := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      show X.x i / X.x b ∈ O ∧ aux_sym_81 O (X.x i / X.x b) ∈ C
      rw [div_eq_mul_inv]
      refine ⟨mul_mem (hx i).1 (hx b).2, ?_⟩
      rw [aux_eq_lem_9442 (hx i).1 (hx b).2, aux_eq_lem_16517 (hx b).1 (hx b).2]
      exact C.mul_mem (h_step_37224 i) (C.inv_mem (h_step_37224 b))
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact aux_sym_7773 a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [aux_eq_lem_14540 ha.1 hc.1]; exact C.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [aux_eq_lem_9442 ha.1 hc.1]; exact C.mul_mem ha.2 hc.2⟩
  have hw' : w ∈ X.aux_sym_5398 b q := by rw [← hO]; exact hw
  obtain ⟨s, hs, h_step_12413⟩ := hw'
  have hs0 : (s : K) ≠ 0 := aux_ne_zero_lem_578 hs
  have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, hO]; exact aux_mem_lem_290 hs
  have h1 := h_step_206 _ s.2
  have h2 := h_step_206 _ h_step_12413
  have h_step_16748 : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [h_step_16748, aux_eq_lem_9442 h2.1 hsi, aux_eq_lem_16517 h1.1 hsi]
  exact C.mul_mem h2.2 (C.inv_mem h1.2)

omit [Algebra L K] in
theorem of_poly_subalgebra_lem (A' : Subalgebra L (ResidueField O)) {x : K} (hx : x ∈ O)
    (P : Polynomial K) (hPc : ∀ d, P.coeff d ∈ O ∧ aux_sym_81 O (P.coeff d) ∈ A')
    (hPx : P.eval x = 0) (hlead : O.valuation P.leadingCoeff = 1) :
    IsAlgebraic A' (aux_sym_81 O x) := by
  have hl : P ∈ Polynomial.lifts O.subtype :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun d => ⟨⟨_, (hPc d).1⟩, rfl⟩
  obtain ⟨h_step_21536, h_step_25143⟩ := hl
  replace h_step_25143 : h_step_21536.map O.subtype = P := h_step_25143
  have hcoeff : ∀ d, residue O (h_step_21536.coeff d) = aux_sym_81 O (P.coeff d) := by
    intro d
    have h : (h_step_21536.coeff d : K) = P.coeff d := by rw [← h_step_25143, Polynomial.coeff_map]; rfl
    rw [aux_sym_5062 (hPc d).1]
    exact congrArg _ (Subtype.ext h)
  have hQl : h_step_21536.map (residue O) ∈ Polynomial.lifts (algebraMap A' (ResidueField O)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun d =>
      ⟨⟨(h_step_21536.map (residue O)).coeff d, by rw [Polynomial.coeff_map, hcoeff]; exact (hPc d).2⟩, rfl⟩
  obtain ⟨Q', hQ'⟩ := hQl
  replace hQ' : Q'.map (algebraMap A' (ResidueField O)) = h_step_21536.map (residue O) := hQ'
  refine ⟨Q', ?_, ?_⟩
  · rintro rfl
    have h0 : (h_step_21536.map (residue O)).coeff P.natDegree = 0 := by
      rw [← hQ', Polynomial.map_zero, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, hcoeff] at h0
    exact (aux_lem_15880 (hPc _).1).2 hlead h0
  · have aux_sym_398 : h_step_21536.eval (⟨x, hx⟩ : O) = 0 := by
      have h := Polynomial.eval₂_at_apply (p := h_step_21536) O.subtype ⟨x, hx⟩
      rw [← Polynomial.eval_map, h_step_25143] at h
      exact Subtype.ext (h.symm.trans hPx)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_map, aux_sym_5062 hx,
      Polynomial.eval₂_at_apply, aux_sym_398, map_zero]

theorem aux_decl_21 : auxDef_10172 := by
  intro hDiv L K _ _ _ _ X E Y n p hn hp hX
  classical
  obtain ⟨u, hu⟩ := hn
  obtain ⟨t, ht⟩ := hp
  have aux_sym_9582 : AlgebraicIndependent L (fun j => (t j : K)) :=
    ht.1.map' (f := E.val) Subtype.val_injective
  obtain ⟨B, h_step_55351, hB⟩ :=
    exists_isTranscendenceBasis_superset (s := Set.range fun j => (t j : K)) aux_sym_9582.to_subtype_range
  have h_step_6099 : Cardinal.mk B = Cardinal.mk (Fin n) := by
    rw [hB.cardinalMk_eq_trdeg, hu.cardinalMk_eq_trdeg]
  obtain ⟨s, hsB, hBs, hscard⟩ : ∃ s : Finset K, (↑s : Set K) ⊆ B ∧
      B ⊆ Set.range (fun j => (t j : K)) ∪ ↑s ∧ s.card + p = n := by
    obtain ⟨eB⟩ := Cardinal.eq.1 h_step_6099
    have : Finite B := Finite.of_equiv _ eB.symm
    have h_step_19817 : B.Finite := Set.toFinite B
    have h_step_17621 : h_step_19817.toFinset.card = n := by
      rw [← Set.ncard_eq_toFinset_card B h_step_19817, ← Nat.card_coe_set_eq, Nat.card_congr eB,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsub : Finset.univ.image (fun j => (t j : K)) ⊆ h_step_19817.toFinset := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact h_step_19817.mem_toFinset.2 (h_step_55351 ⟨j, rfl⟩)
    have h_step_5657 : (Finset.univ.image (fun j => (t j : K))).card = p := by
      rw [Finset.card_image_of_injective _ aux_sym_9582.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨h_step_19817.toFinset \ Finset.univ.image (fun j => (t j : K)), ?_, ?_, ?_⟩
    · intro c hc
      exact h_step_19817.mem_toFinset.1 (Finset.mem_sdiff.1 hc).1
    · intro c hc
      by_cases hct : c ∈ Set.range (fun j => (t j : K))
      · exact Or.inl hct
      · refine Or.inr (Finset.mem_coe.2 (Finset.mem_sdiff.2
          ⟨h_step_19817.mem_toFinset.2 hc, fun h => hct ?_⟩))
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact ⟨j, hj⟩
    · have hle := Finset.card_le_card hsub
      rw [h_step_17621, h_step_5657] at hle
      rw [Finset.card_sdiff_of_subset hsub, h_step_17621, h_step_5657]
      omega
  have hE : ∀ a ∈ E, a ∈ IntermediateField.adjoin L (Set.range fun j => (Y.x j : K)) := by
    intro a ha
    have h := IntermediateField.adjoin_map L (Set.range Y.x) E.val
    rw [Y.intermediate_field_fld_3, ← Set.range_comp] at h
    have ha' : a ∈ IntermediateField.map E.val ⊤ :=
      (IntermediateField.mem_map _).2 ⟨⟨a, ha⟩, trivial, rfl⟩
    rw [h] at ha'
    exact ha'
  set aux_sym_9353 : Set K := Set.range (fun j => (Y.x j : K)) ∪ ↑s with h_step_41577
  have aux_sym_9408 : ∀ c ∈ B, c ∈ IntermediateField.adjoin L aux_sym_9353 := by
    intro c hc
    rcases hBs hc with ⟨j, rfl⟩ | hc'
    · have h := hE _ (t j).2
      exact IntermediateField.adjoin.mono L _ _ Set.subset_union_left h
    · exact IntermediateField.subset_adjoin L aux_sym_9353 (Or.inr hc')
  have h_step_39219 : ∀ a : K, IsAlgebraic (Algebra.adjoin L aux_sym_9353) a := by
    intro a
    have h1 : IsAlgebraic (Algebra.adjoin L (Set.range (Subtype.val : B → K))) a :=
      hB.isAlgebraic.isAlgebraic a
    have hle : Algebra.adjoin L (Set.range (Subtype.val : B → K)) ≤
        (IntermediateField.adjoin L aux_sym_9353).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      exact aux_sym_9408 c c.2
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (h1.tower_top_of_subalgebra_le hle)
  have hrel : ∀ i, ∃ P : Polynomial K, P ≠ 0 ∧ (∀ d, P.coeff d ∈ Algebra.adjoin L aux_sym_9353) ∧
      P.eval (X.x i) = 0 := by
    intro i
    obtain ⟨P, hP0, hP⟩ := h_step_39219 (X.x i)
    refine ⟨P.map (algebraMap (Algebra.adjoin L aux_sym_9353) K),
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
  intro O h_step_49761 hT
  obtain ⟨hL, -, z, h_step_27609, h_step_11113⟩ := hDiv L K X n O ⟨u, hu⟩ hX h_step_49761
  obtain ⟨-, b, q, hO⟩ := h_step_49761
  have hxu : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O := fun i => aux_mem_lem_367 (hT _ (by simp))
  have h_step_21911 : ∀ j, O.valuation (Y.x j : K) = 1 := fun j => hT _ (by simp)
  have aux_sym_10045 : ∀ c ∈ s, c ∈ O := fun c hc => (aux_mem_lem_367 (hT c (by simp [hc]))).1
  have hcu : ∀ i, O.valuation (P i).leadingCoeff = 1 := fun i => hT _ (by simp)
  refine ⟨h_step_21911, ?_⟩
  let _ : Algebra L (IsLocalRing.ResidueField O) := algHomDef_179 O hL
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = aux_sym_81 O (algebraMap L K a) :=
    fun a => (aux_sym_5062 (hL a)).symm
  have hGK : ∀ c ∈ aux_sym_9353, c ∈ O := by
    rintro c (⟨j, rfl⟩ | hc)
    · exact (aux_mem_lem_367 (h_step_21911 j)).1
    · exact aux_sym_10045 c hc
  set G : Set (IsLocalRing.ResidueField O) := aux_sym_81 O '' aux_sym_9353 with h_step_30488
  set A' := Algebra.adjoin L G with h_step_26469
  have h_step_12408 : ∀ a ∈ Algebra.adjoin L aux_sym_9353, a ∈ O ∧ aux_sym_81 O a ∈ A' := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ⟨hGK a ha, Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact A'.algebraMap_mem a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [aux_eq_lem_14540 ha.1 hc.1]; exact A'.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [aux_eq_lem_9442 ha.1 hc.1]; exact A'.mul_mem ha.2 hc.2⟩
  set C := algebraicClosure (IntermediateField.adjoin L G) (IsLocalRing.ResidueField O) with h_step_18410
  have h_step_22649 : ∀ y, y ∈ C ↔ IsAlgebraic A' y := fun y =>
    mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff
  have h_step_37224 : ∀ i, aux_sym_81 O (X.x i) ∈ C := fun i => (h_step_22649 _).2
    (of_poly_subalgebra_lem A' (hxu i).1 (P i) (fun d => h_step_12408 _ (hPc i d)) (hPx i) (hcu i))
  have aux_sym_7773 : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a ∈ C := fun a =>
    (h_step_22649 _).2 (isAlgebraic_algebraMap (⟨_, A'.algebraMap_mem a⟩ : A'))
  have aux_sym_3246 : ∀ y : IsLocalRing.ResidueField O, IsAlgebraic A' y := by
    intro y
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective y
    have h := mem_of_alg_hom_subfield_lem_2 hL halg X b q hO hxu C.toSubfield aux_sym_7773 h_step_37224 w.2
    rw [aux_sym_5062 w.2] at h
    exact (h_step_22649 _).1 h
  have : Algebra.IsAlgebraic A' (IsLocalRing.ResidueField O) := ⟨aux_sym_3246⟩
  obtain ⟨aux_sym_8534, h_step_47348, h_step_23733⟩ := exists_isTranscendenceBasis_subset (R := L) G
  have h_step_31417 : G.Finite := ((Set.finite_range _).union s.finite_toSet).image _
  have h_step_18969 : aux_sym_8534.Finite := h_step_31417.subset h_step_47348
  have hz' := of_alg_hom_lem_171 hL halg z h_step_27609 h_step_11113
  have h1 : Cardinal.mk (Fin (n - 1)) ≤ Cardinal.mk aux_sym_8534 := by
    rw [h_step_23733.cardinalMk_eq_trdeg]; exact hz'.cardinalMk_le_trdeg
  have h2 : n - 1 ≤ aux_sym_8534.ncard := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard h_step_18969] at h1; exact_mod_cast h1
  set aux_sym_10825 := aux_sym_81 O '' Set.range (fun j => (Y.x j : K)) with h_step_8444
  have h3 : aux_sym_8534.ncard ≤ (aux_sym_8534 ∩ aux_sym_10825).ncard + s.card := by
    have hsub : aux_sym_8534 ⊆ (aux_sym_8534 ∩ aux_sym_10825) ∪ aux_sym_81 O '' ↑s := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := h_step_47348 hy
      rcases hc with hc | hc
      · exact Or.inl ⟨hy, c, hc, rfl⟩
      · exact Or.inr ⟨c, hc, rfl⟩
    have h4 := Set.ncard_image_le (f := aux_sym_81 O) (s := (↑s : Set K)) s.finite_toSet
    rw [Set.ncard_coe_finset] at h4
    calc aux_sym_8534.ncard ≤ ((aux_sym_8534 ∩ aux_sym_10825) ∪ aux_sym_81 O '' ↑s).ncard :=
          Set.ncard_le_ncard hsub ((h_step_18969.inter_of_left _).union (s.finite_toSet.image _))
      _ ≤ (aux_sym_8534 ∩ aux_sym_10825).ncard + (aux_sym_81 O '' ↑s).ncard := Set.ncard_union_le _ _
      _ ≤ (aux_sym_8534 ∩ aux_sym_10825).ncard + s.card := by omega
  have h4 : p - 1 ≤ (aux_sym_8534 ∩ aux_sym_10825).ncard := by omega
  have h_step_21797 : (aux_sym_8534 ∩ aux_sym_10825).Finite := h_step_18969.inter_of_left _
  have h5 : Cardinal.mk (Fin (p - 1)) ≤ Cardinal.mk ↥(aux_sym_8534 ∩ aux_sym_10825) := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard h_step_21797]; exact_mod_cast h4
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h5
  have hσ : ∀ i, ∃ j, aux_sym_81 O (Y.x j : K) = (e i : IsLocalRing.ResidueField O) := by
    intro i
    obtain ⟨c, ⟨j, rfl⟩, hc⟩ := (e i).2.2
    exact ⟨j, hc⟩
  choose σ hσ using hσ
  refine ⟨σ, of_alg_hom_lem_47 hL halg _ (fun i => (aux_mem_lem_367 (h_step_21911 (σ i))).1) ?_⟩
  have hind := h_step_23733.1.comp (fun i => (⟨e i, (e i).2.1⟩ : aux_sym_8534))
    (by
      intro i i' h
      have h' := congrArg Subtype.val h
      exact e.injective (Subtype.ext h'))
  convert hind using 1
  funext i
  exact hσ i

end IntermediateFieldMvpolyNs47

theorem aux_lem_15132 : auxDef_10172 := by
  exact IntermediateFieldMvpolyNs47.aux_decl_21

end aux_sym_5167.AuxNs4562
