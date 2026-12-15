module
public import Proofs.ArtinGalois.ArtinGaloisNs2296CoreArithmeticNs2216

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs2296
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem polynomial_rings_iff_lem_384 (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) :
    polynomialRingsDef_1170 v x hx = 0 ↔ v x < 1 := by
  rw [polynomialRingsDef_1170, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]

variable [Algebra ArtinGaloisStruct462 F] {g : ℕ}

theorem schemes_curves_prop_of_sum_lem_16 (h_step_hyp_48964 : MatrixLinearRelationsNs) {v : Valuation F ℝ≥0} {T : Fin g → F} {u : F}
    (hT : IsFrame v T) (hu : v u ≤ 1) {a : Fin g → F} (ha : ∀ j, v (a j) ≤ 1)
    (hdu : KaehlerDifferential.D ArtinGaloisStruct462 F u = ∑ j, a j • KaehlerDifferential.D ArtinGaloisStruct462 F (T j)) {i : Fin g}
    (hi : v (a i) = 1) : IsFrame v (Function.update T i u) := by
  classical
  have h_ne_zero_hyp_1694 : a i ≠ 0 := by
    intro h
    rw [h, map_zero] at hi
    exact zero_ne_one hi
  have h_eq_hyp_8708 := h_step_hyp_48964 ArtinGaloisStruct462 F g
  refine ⟨?_, fun j => ?_, fun f hf => ?_⟩
  · have hind : AlgebraicIndependent ArtinGaloisStruct462 (Function.update T i u) := by
      rw [(h_eq_hyp_8708 (Function.update T i u)).2.1]
      have artin_galois_le_lem_3434 : ∀ j, KaehlerDifferential.D ArtinGaloisStruct462 F (Function.update T i u j) =
          ∑ k, ((1 : Matrix (Fin g) (Fin g) F).updateRow i a) j k • KaehlerDifferential.D ArtinGaloisStruct462 F (T k) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp [hdu, Matrix.updateRow_self]
        · simp [Function.update_of_ne hj, Matrix.updateRow_ne hj, Matrix.one_apply]
      rw [(h_eq_hyp_8708 T).1 1 _ _ artin_galois_le_lem_3434, one_mul]
      have diff_det_eq_of_matrix_lem_6 : ((1 : Matrix (Fin g) (Fin g) F).updateRow i a).det = a i := by
        have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i a
        rw [Matrix.det_one, smul_eq_mul, mul_one] at h
        rw [← h]
        congr 2
        ext k
        simp [Matrix.one_apply]
      rw [diff_det_eq_of_matrix_lem_6]
      have h1 : sum_eq_lem_32 ArtinGaloisStruct462 (1 : F) T ≠ 0 := (h_eq_hyp_8708 T).2.1.1 hT.basis.1
      have e : sum_eq_lem_32 ArtinGaloisStruct462 (a i) T = a i • sum_eq_lem_32 ArtinGaloisStruct462 1 T := by simp [sum_eq_lem_32, smul_smul]
      rw [e]
      exact smul_ne_zero h_ne_zero_hyp_1694 h1
    exact ((h_eq_hyp_8708 T).2.2 hT.basis).2.1 _ hind
  · by_cases hj : j = i
    · subst hj
      simpa using hu
    · simpa [Function.update_of_ne hj] using hT.mem j
  · obtain ⟨b, hb, artin_galois_eq_lem_6832⟩ := hT.span f hf
    refine ⟨fun j => if j = i then b i / a i else b j - b i / a i * a j, fun j => ?_, ?_⟩
    · have matrix_linear_eq_lem_7622 : v (b i / a i) ≤ 1 := by rw [map_div₀, hi, div_one]; exact hb i
      by_cases hj : j = i
      · simpa [hj] using matrix_linear_eq_lem_7622
      · simp only [hj, if_false]
        refine (Valuation.map_sub v _ _).trans (max_le (hb j) ?_)
        rw [map_mul]
        exact mul_le_one' matrix_linear_eq_lem_7622 (ha j)
    · have h_det_eq_hyp_6 : ∀ j, (if j = i then b i / a i else b j - b i / a i * a j) •
          KaehlerDifferential.D ArtinGaloisStruct462 F (Function.update T i u j) =
          Function.update (fun j => (b j - b i / a i * a j) • KaehlerDifferential.D ArtinGaloisStruct462 F (T j)) i
            ((b i / a i) • KaehlerDifferential.D ArtinGaloisStruct462 F u) j := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      rw [Finset.sum_congr rfl fun j _ => h_det_eq_hyp_6 j, Finset.sum_update_of_mem (Finset.mem_univ i), artin_galois_eq_lem_6832, hdu,
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => b j • _),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => a j • _)]
      simp only [smul_add, Finset.smul_sum, smul_smul, div_mul_cancel₀ _ h_ne_zero_hyp_1694, sub_smul,
        Finset.sum_sub_distrib]
      abel

theorem artin_galois_eq_lem_2428 (hA : ArtinGaloisNs1118) (hB : ArtinGaloisNs1222) (hC : IsSumExistsPred112) : IsCoreArithmeticEqPred2282 := by
  intro h_step_hyp_48964 h_le_hyp_1434 F _ _ s v g T u hT hu deriv_coeff_nat_deg_le_lem_6
  classical
  obtain ⟨a, ha, hdu⟩ := hT.frame.span u hu
  suffices h : ∃ i, v (a i) = 1 by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, schemes_curves_prop_of_sum_lem_16 h_step_hyp_48964 hT.frame hu ha hdu hi⟩
  by_contra hno
  push_neg at hno
  have hlt : ∀ j, v (a j) < 1 := fun j => lt_of_le_of_ne (ha j) (hno j)
  obtain ⟨D, h_step_hyp_27566, hDf⟩ := hC h_step_hyp_48964 F s v g T hT.frame hT.place
  have h_step_hyp_45388 : v (s.p : F) < 1 := by
    have h := hT.place.const (s.p : ArtinGaloisStruct462)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hp : ((s.p : ℕ) : CoreArithmeticNs2216 v) = 0 := by
    have e : ((s.p : ℕ) : CoreArithmeticNs2216 v) = polynomialRingsDef_1170 v (s.p : F) h_step_hyp_45388.le := by
      rw [polynomialRingsDef_1170, ← map_natCast (IsLocalRing.residue v.valuationSubring)]
      congr 1
    rw [e, polynomial_rings_iff_lem_384]
    exact h_step_hyp_45388
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (CoreArithmeticNs2216 v) s.p := (CharP.charP_iff_prime_eq_zero s.prime).2 hp
  obtain ⟨y, hy⟩ := hA (CoreArithmeticNs2216 v) s.p g (fun i => polynomialRingsDef_1170 v (T i) (hT.frame.mem i)) D h_step_hyp_27566
    (hB h_le_hyp_1434 F s v g T hT) (polynomialRingsDef_1170 v u hu) fun j =>
      (hDf u hu a ha hdu j).trans ((polynomial_rings_iff_lem_384 v _ _).2 (hlt j))
  obtain ⟨⟨t, ht⟩, rfl⟩ := IsLocalRing.residue_surjective y
  have ht' : v t ≤ 1 := ht
  have h1 : v (u - t ^ s.p) ≤ 1 :=
    (Valuation.map_sub v _ _).trans (max_le hu (by rw [map_pow]; exact pow_le_one' ht' _))
  have e : polynomialRingsDef_1170 v (u - t ^ s.p) h1 = 0 := by
    have hs : (⟨u - t ^ s.p, (v.mem_valuationSubring_iff _).2 h1⟩ : v.valuationSubring) =
        ⟨u, (v.mem_valuationSubring_iff _).2 hu⟩ - ⟨t, ht⟩ ^ s.p := Subtype.ext (by simp)
    rw [polynomialRingsDef_1170, hs, map_sub, map_pow, hy, polynomialRingsDef_1170, sub_self]
  exact absurd ((polynomial_rings_iff_lem_384 v _ h1).1 e) (not_lt.2 (deriv_coeff_nat_deg_le_lem_6 t))

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs2296
