module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24
public import Proofs.NumberField.NumberFieldDerivationMvpoly27
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.AuxNs890

namespace AuxNs127

variable {K : Type} [Field K] [CharZero K]

theorem aux_sym_10156 (O : ValuationSubring K) (R : Subalgebra ℚ K) (h_step_16706 : ∀ r ∈ R, r ∈ O) {x : K}
    (hx : IsIntegral R x) : x ∈ O := by
  let φ : R →+* O := (algebraMap R K).codRestrict O fun r => h_step_16706 r r.2
  have h : IsIntegral O x := by
    simpa using hx.map_of_comp_eq φ (RingHom.id K) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2

theorem aux_lem_21223 {R S : Subalgebra ℚ K} (hRS : R ≤ S) {x : K} (hx : IsIntegral R x) : IsIntegral S x := by
  simpa using hx.map_of_comp_eq (Subalgebra.inclusion hRS) (RingHom.id K) (by ext; rfl)

theorem of_subalgebra_lem_53 {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

theorem eq_of_derivation_lem_363 (F : Derivation ℚ K K) {u s s' P : K} (hu : u ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hP : P ≠ 0) : P ^ 2 * (F u / u) = F (s * (P * u)) * (s' * (P * u⁻¹)) * s⁻¹ * s'⁻¹ -
      P ^ 2 * (F s * s⁻¹) - P * F P := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem aux_lem_11172 (h_step_33136 : derivationSubalgebraDef_6 fun _ _ _ _ => True) (O : ValuationSubring K) (R : Subalgebra ℚ K)
    (h_step_40488 : R.FG) (h_step_16706 : ∀ r ∈ R, r ∈ O) (F : Derivation ℚ K K) (hF : ∀ r ∈ R, IsIntegral R (F r)) {h u s s' : K}
    (N : ℕ) (hh : h ≠ 0) (h_step_10149 : h ∈ R) (h_step_1316 : IsIntegral R (F h / h)) (hs : O.valuation s = 1)
    (hs' : O.valuation s' = 1) (h_step_2664 : s ∈ R) (h_step_4875 : s' ∈ R) (ha : s * (h ^ N * u) ∈ R)
    (ha' : s' * (h ^ N * u⁻¹) ∈ R) : F u / u ∈ O := by
  classical
  by_cases hu : u = 0
  · simp [hu]
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have h_step_44136 : s' ≠ 0 := fun h0 => by simp [h0] at hs'
  have hP : h ^ N ≠ 0 := pow_ne_zero _ hh
  set R' : Subalgebra ℚ K := R ⊔ Algebra.adjoin ℚ {s⁻¹, s'⁻¹} with hR'
  have h_step_14898 : R ≤ R' := le_sup_left
  have hinv : s⁻¹ ∈ R' ∧ s'⁻¹ ∈ R' :=
    ⟨le_sup_right (a := R) (Algebra.subset_adjoin (by simp)),
      le_sup_right (a := R) (Algebra.subset_adjoin (by simp))⟩
  let h_step_15783 : Subalgebra ℚ K :=
    { O.toSubring with algebraMap_mem' := fun q => h_step_16706 _ (R.algebraMap_mem q) }
  have h_step_54111 : ∀ r ∈ R', r ∈ O := by
    intro r hr
    have hle : R' ≤ h_step_15783 := by
      refine sup_le (fun x hx => h_step_16706 x hx) (Algebra.adjoin_le ?_)
      intro x hx
      rcases hx with rfl | rfl
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs])
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs'])
    exact hle hr
  have h_step_16206 : R'.FG := by
    refine h_step_40488.sup ?_
    simpa using Subalgebra.fg_adjoin_finset (R := ℚ) ({s⁻¹, s'⁻¹} : Finset K)
  have h_step_37832 : ∀ r ∈ R', IsIntegral R' (F r) := by
    have hS : ∀ x ∈ (R : Set K) ∪ {s⁻¹, s'⁻¹}, IsIntegral R' x ∧ IsIntegral R' (F x) := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨of_subalgebra_lem_53 (h_step_14898 hx), aux_lem_21223 h_step_14898 (hF x hx)⟩
      · have key : ∀ t ∈ R, t⁻¹ ∈ R' → t ≠ 0 → IsIntegral R' (F t⁻¹) := by
          intro t ht hti aux_sym_9449
          have e : F t⁻¹ = -(F t * (t⁻¹ * t⁻¹)) := by
            rw [Derivation.leibniz_inv, smul_eq_mul]
            ring
          rw [e]
          exact ((aux_lem_21223 h_step_14898 (hF t ht)).mul
            ((of_subalgebra_lem_53 hti).mul (of_subalgebra_lem_53 hti))).neg
        rcases hx with rfl | rfl
        · exact ⟨of_subalgebra_lem_53 hinv.1, key _ h_step_2664 hinv.1 hs0⟩
        · exact ⟨of_subalgebra_lem_53 hinv.2, key _ h_step_4875 hinv.2 h_step_44136⟩
    intro r hr
    have hr' : r ∈ Algebra.adjoin ℚ ((R : Set K) ∪ {s⁻¹, s'⁻¹}) := by
      rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (mem_of_derivation_subalgebra_lem_4 R' F _ hS r hr').2
  have halg : IsAlgebraic R' u := by
    have hc : s * h ^ N ∈ R' := h_step_14898 (R.mul_mem h_step_2664 (R.pow_mem h_step_10149 N))
    have hc0 : s * h ^ N ≠ 0 := mul_ne_zero hs0 hP
    refine ⟨Polynomial.C (⟨s * h ^ N, hc⟩ : R') * Polynomial.X - Polynomial.C ⟨s * (h ^ N * u), h_step_14898 ha⟩,
      ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at this
      apply hc0
      simpa using congrArg Subtype.val this
    · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, mul_assoc]
  have h_step_52772 : IsIntegral R' (h ^ (2 * N) * (F u / u)) := by
    rw [pow_mul', eq_of_derivation_lem_363 F hu hs0 h_step_44136 hP]
    have hPR : h ^ N ∈ R := R.pow_mem h_step_10149 N
    refine IsIntegral.sub (IsIntegral.sub ?_ ?_) ?_
    · exact (((aux_lem_21223 h_step_14898 (hF _ ha)).mul (of_subalgebra_lem_53 (h_step_14898 ha'))).mul
        (of_subalgebra_lem_53 hinv.1)).mul (of_subalgebra_lem_53 hinv.2)
    · exact (of_subalgebra_lem_53 (h_step_14898 (R.pow_mem hPR 2))).mul
        ((aux_lem_21223 h_step_14898 (hF _ h_step_2664)).mul (of_subalgebra_lem_53 hinv.1))
    · exact (of_subalgebra_lem_53 (h_step_14898 hPR)).mul (aux_lem_21223 h_step_14898 (hF _ hPR))
  have := h_step_33136 K R' F h u (2 * N) trivial h_step_16206 h_step_37832 (h_step_14898 h_step_10149) hh (aux_lem_21223 h_step_14898 h_step_1316) halg h_step_52772
  exact aux_sym_10156 O R' h_step_54111 this

end AuxNs127

open aux_sym_5167.AuxNs2660.AuxNs127 in
theorem aux_lem_23423 : auxDef_10859 := by
  classical
  intro dual ext h_step_33136 G h_step_47929 E _ O g A h u s s' N D h_step_300 hy hcard hA hh hs hs' hadj hD
  obtain ⟨ι, hfin, ξ, R, hξ, h_step_56110, h_step_40488, h_step_16706, h_step_26250, h_step_34018⟩ := h_step_47929 E O g h_step_300 hy hcard
  have := Fintype.ofFinite ι
  obtain ⟨aux_sym_4596, -, h_step_16601⟩ := dual E.K ⊥ ι ξ ((AuxNs5957.AuxNs373.intermediate_field_iff_lem_6 ξ).2 hξ)
  have h_step_12211 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ E.K E.K := fun j => ξ j • aux_sym_4596 j
  have h_step_53335 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * aux_sym_4596 j (ξ k) = _
    rw [h_step_16601]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  have h_step_1233 : ∀ j k, ∃ c : ℚ, F j (ξ k) = c • ξ k := fun j k =>
    ⟨if j = k then 1 else 0, by rw [h_step_53335]; split_ifs <;> simp⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext E.K ⊥ E.K ι ξ ((AuxNs5957.AuxNs373.intermediate_field_iff_lem_6 ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, AuxNs5957.AuxNs373.sum_eq_lem_245, sub_eq_zero]
      simp_rw [h_step_53335]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h), div_mul_cancel₀ _ (h_step_12211 k)]
  have h_step_10155 : Algebra.adjoin ℚ A ≤ R :=
    Algebra.adjoin_le fun a ha => h_step_26250 a trivial (hA a (Set.mem_insert_of_mem _ ha)).1
      (hA a (Set.mem_insert_of_mem _ ha)).2
  have hmem : ∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ R := fun a ha => h_step_10155 (hadj a ha)
  have aux_sym_1977 := hA h (Set.mem_insert _ _)
  have h_step_12338 : ∀ j, F j u / u ∈ O := fun j =>
    aux_lem_11172 h_step_33136 O R h_step_40488 h_step_16706 (F j) (h_step_34018 (F j) (h_step_1233 j)).1 N hh (h_step_26250 h trivial aux_sym_1977.1 aux_sym_1977.2)
      ((h_step_34018 (F j) (h_step_1233 j)).2 h trivial aux_sym_1977.1) hs hs' (hmem _ (by simp)) (hmem _ (by simp))
      (hmem _ (by simp)) (hmem _ (by simp))
  have h_step_36023 : ∀ j, D (ξ j) / ξ j ∈ O := fun j =>
    (O.valuation_le_one_iff _).1 (hD (ξ j) trivial (h_step_56110 j)).1
  have h_step_32482 : D u = ∑ j, D (ξ j) / ξ j * F j u := by
    rw [← AuxNs5957.AuxNs373.sum_eq_lem_245, ← hsum]
  rw [h_step_32482, Finset.sum_div]
  exact sum_mem fun j _ => by rw [mul_div_assoc]; exact O.mul_mem _ _ (h_step_36023 j) (h_step_12338 j)

end aux_sym_5167.AuxNs2660
