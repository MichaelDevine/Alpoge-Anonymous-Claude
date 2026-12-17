import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs3393

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem prod_eq_of_derivation_lem_9 (d : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    auxDef_13294 d u = aux_sym_211 d u * ∏ k, (u k)⁻¹ := by
  unfold auxDef_13294 aux_sym_211
  rw [← Matrix.det_transpose (Matrix.of fun i j => d j (u i)), ← Matrix.det_diagonal,
    ← Matrix.det_mul]
  congr 1
  ext a k
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

theorem aux_sym_8037 {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : AuxNs711 O t)
    (p : MvPolynomial ι ℚ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_ratCast]; exact hO.1 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO.2 j)

omit [CharZero K] in
theorem aeval_mem_of_mvpoly_lem_39 {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : ∀ j, t j ∈ O)
    (p : MvPolynomial ι ℤ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO j)

theorem aux_sym_93 (D : Fin n → Derivation ℚ K K) (t : Fin n → K) (h : derivationDef_74 D t)
    (i : Fin n) (p : MvPolynomial (Fin n) ℚ) : D i (aeval t p) = aeval t (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, pderiv_C, map_zero]; exact (D i).map_algebraMap a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h i j, Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

theorem mvpoly_lem_52 (q : MvPolynomial (Fin n) ℚ) (hq : Prime q) :
    ∃ i, pderiv i q ≠ 0 ∧ degreeOf i q ≠ 0 := by
  have aux_sym_8921 : q.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hq.not_isUnit
    have hc : q.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at h0; exact hq.ne_zero h0
    rw [h0]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ q.support, ∃ x, m x ≠ 0 := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    exact aux_sym_8921 ((totalDegree_eq_zero_iff _ q).mpr aux_sym_8036)
  refine ⟨i, ?_, ?_⟩
  · intro h0
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h0]; simp
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact (mem_support_iff.mp hm) h
    · exact absurd h (by positivity)
  · rw [← mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_mem_support]
    exact ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩

omit [CharZero K] in
theorem det_lem_55 (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K) (h : ∀ a b, M a b ∈ O) :
    M.det ∈ O := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem O _) (prod_mem fun k _ => h _ _)

theorem mem_of_derivation_lem_46 (h_step_42221 : derivationDef_108) (O : ValuationSubring K) (z : Fin n → K)
    (D : Fin n → Derivation ℚ K K) (i : Fin n) (hz : IsTranscendenceBasis ℚ z)
    (hD : derivationDef_74 D z) (ha : auxDef_133 O z i) (u : Fin n → K) : z i * auxDef_13294 D u ∈ O := by
  have hb := fun x => h_step_42221 K O n z D i hz hD ha x
  unfold auxDef_13294
  set M := Matrix.of fun a k => D a (u k) / u k with hM
  have aux_sym_6395 : z i * M.det = (M.updateRow i (z i • M i)).det := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [aux_sym_6395]
  apply det_lem_55
  intro a k
  by_cases hai : a = i
  · subst hai
    have h1 := (hb (u k)).1.1
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc] at h1
    simpa [hM] using (O.valuation_le_one_iff _).mp h1
  · rw [Matrix.updateRow_ne hai]
    exact (O.valuation_le_one_iff _).mp ((hb (u k)).2 a hai).1

theorem aux_sym_288 (hF : AuxNs5256) (D : Fin n → Derivation ℚ K K) (z : Fin n → K)
    (hj : aux_sym_211 D z ≠ 0) : AlgebraicIndependent ℚ z ∧ ∃ D' : Fin n → Derivation ℚ K K,
      derivationDef_74 D' z ∧ ∀ u, auxDef_13294 D u = auxDef_13294 D' u * aux_sym_211 D z := by
  obtain ⟨h1, D', h2, h3⟩ := (hF K n D z).2 hj
  refine ⟨h1, D', h2, fun u => ?_⟩
  rw [prod_eq_of_derivation_lem_9, prod_eq_of_derivation_lem_9, h3]
  ring

theorem aux_lem_14034 (τ z : Fin n → K) (hB : IsTranscendenceBasis ℚ τ) (hz : AlgebraicIndependent ℚ z) :
    IsTranscendenceBasis ℚ z :=
  hz.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge

theorem aeval_of_mvpoly_lem_48 (O : ValuationSubring K) (τ : Fin n → K) (q : MvPolynomial (Fin n) ℚ)
    (i : Fin n) (h_step_42409 : degreeOf i q ≠ 0) (hC : AuxNs711 O τ)
    (hlt : O.valuation (aeval τ q) < 1)
    (hu : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval τ c) = 1) :
    auxDef_133 O (Function.update τ i (aeval τ q)) i := by
  set z := Function.update τ i (aeval τ q) with h_step_4499
  have h_step_27609 : ∀ j, z j ∈ O := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [z] using aux_sym_8037 O τ hC q
    · simpa [z, hj] using hC.2 j
  have hzi : z i = aeval τ q := by simp [z]
  intro h
  refine ⟨⟨hC.1, h_step_27609⟩, by rw [hzi]; exact hlt, fun c _ hc => ?_⟩
  set b := c.modMonomial (Finsupp.single i 1) with h_step_48490
  set a := c.divMonomial (Finsupp.single i 1) with h_step_39045
  have hcab : c = X i * a + b := (divMonomial_add_modMonomial_single c i).symm
  have aux_sym_989 : b ≠ 0 := fun h0 => hc (X_dvd_iff_modMonomial_eq_zero.mpr h0)
  have aux_sym_6026 : ∀ m ∈ b.support, m i = 0 := by
    intro m hm
    by_contra hmi
    apply mem_support_iff.mp hm
    exact coeff_modMonomial_of_le c (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmi))
  have hbz : aeval z b = aeval τ (map (algebraMap ℤ ℚ) b) := by
    rw [aeval_map_algebraMap, aeval_def, aeval_def]
    apply eval₂_congr
    intro j m hj hm
    have hji : j ≠ i := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) (aux_sym_6026 m (mem_support_iff.mpr hm))
    simp [z, hji]
  have h_step_22107 : ¬ q ∣ map (algebraMap ℤ ℚ) b := by
    rintro ⟨r, hr⟩
    have hbq : map (algebraMap ℤ ℚ) b ≠ 0 := by
      intro h0
      apply aux_sym_989
      exact map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm)
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hbq hr
    have aux_sym_2439 : q ≠ 0 := by rintro rfl; rw [zero_mul] at hr; exact hbq hr
    have h1 := degreeOf_mul_eq (n := i) aux_sym_2439 hr0
    rw [← hr] at h1
    have h2 : degreeOf i (map (algebraMap ℤ ℚ) b) = 0 := by
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      exact (aux_sym_6026 m (support_map_subset _ _ hm)).le
    omega
  have hvb : O.valuation (aeval z b) = 1 := by rw [hbz]; exact hu _ h_step_22107
  have hva : O.valuation (aeval z (X i * a)) < 1 := by
    rw [map_mul, aeval_X, map_mul]
    have aux_sym_4153 := (O.valuation_le_one_iff _).mpr (aeval_mem_of_mvpoly_lem_39 O z h_step_27609 a)
    calc _ ≤ O.valuation (z i) * 1 := mul_le_mul' le_rfl aux_sym_4153
      _ < 1 := by rw [mul_one, hzi]; exact hlt
  rw [hcab, map_add, Valuation.map_add_eq_of_lt_right _ (by rw [hvb]; exact hva)]
  exact hvb

end AuxNs3393

theorem AuxNs3393 : auxDef_3307 := by
  intro hAD h_step_42221 hF d X O
  have hτ : AlgebraicIndependent ℚ X.τ := X.basis.1
  have h_step_35907 : derivationDef_74 (⇑X.D) X.τ := X.dual
  constructor
  · intro q hq hC hlt hu
    obtain ⟨i, hpi, hdi⟩ := AuxNs3393.mvpoly_lem_52 q hq
    set z := Function.update X.τ i (aeval X.τ q) with h_step_4499
    have h_step_4656 : aux_sym_211 (⇑X.D) z = aeval X.τ (pderiv i q) := by
      rw [(hF X.K X.n X.D X.τ).1 h_step_35907 i _, AuxNs3393.aux_sym_93 _ _ h_step_35907]
    have h_step_42397 : aux_sym_211 (⇑X.D) z ≠ 0 := by
      rw [h_step_4656]; intro h0; exact hpi (hτ (h0.trans (map_zero _).symm))
    obtain ⟨hzi, D', hD', hrel⟩ := AuxNs3393.aux_sym_288 hF _ z h_step_42397
    have aux_sym_8993 := AuxNs3393.aux_lem_14034 X.τ z X.basis hzi
    have h_step_52144 := AuxNs3393.aeval_of_mvpoly_lem_48 O X.τ q i hdi hC hlt hu
    have h_step_50983 : z i = aeval X.τ q := by simp [z]
    have h_step_18726 : z i ≠ 0 := by
      rw [h_step_50983]; intro h0; exact hq.ne_zero (hτ (h0.trans (map_zero _).symm))
    refine ⟨hAD X.K O X.n z i h_step_18726 h_step_52144, fun u => ?_⟩
    have hmem := AuxNs3393.mem_of_derivation_lem_46 h_step_42221 O z D' i aux_sym_8993 hD' h_step_52144 u
    rw [hrel u, h_step_4656, ← h_step_50983, ← mul_assoc]
    exact mul_mem hmem (AuxNs3393.aux_sym_8037 O X.τ hC _)
  · intro l hl
    set z := Function.update X.τ l (X.τ l)⁻¹ with h_step_4499
    have h_step_36194 : X.τ l ≠ 0 := hτ.ne_zero l
    have h_step_8231 : z l = (X.τ l)⁻¹ := by simp [z]
    have h_step_4656 : aux_sym_211 (⇑X.D) z = -(z l) ^ 2 := by
      rw [(hF X.K X.n X.D X.τ).1 h_step_35907 l _, Derivation.leibniz_inv, h_step_35907 l l, h_step_8231]
      simp
    have h_step_18726 : z l ≠ 0 := by rw [h_step_8231]; exact inv_ne_zero h_step_36194
    have h_step_42397 : aux_sym_211 (⇑X.D) z ≠ 0 := by rw [h_step_4656]; simp [h_step_18726]
    obtain ⟨hzi, D', hD', hrel⟩ := AuxNs3393.aux_sym_288 hF _ z h_step_42397
    have aux_sym_8993 := AuxNs3393.aux_lem_14034 X.τ z X.basis hzi
    refine ⟨hAD X.K O X.n z l h_step_18726 hl, fun u => ?_⟩
    have hmem := AuxNs3393.mem_of_derivation_lem_46 h_step_42221 O z D' l aux_sym_8993 hD' hl u
    have h_step_27609 : z l ∈ O := (hl 0).1.2 l
    rw [hrel u, h_step_4656]
    have he : auxDef_13294 (fun a => D' a) u * -z l ^ 2 = (z l * auxDef_13294 D' u) * (-(z l)) := by
      ring
    rw [he]
    exact mul_mem hmem (O.neg_mem _ h_step_27609)

end aux_sym_5167.aux_sym_7962.AuxNs2938
