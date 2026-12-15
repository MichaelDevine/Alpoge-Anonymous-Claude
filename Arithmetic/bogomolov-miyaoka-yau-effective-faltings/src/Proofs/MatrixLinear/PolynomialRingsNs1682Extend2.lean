import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace ConvexMeasureNs2236

open Arithmetic2.V.SchemeSetting

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem extend_2 {n k : ℕ} (hn : HasTrdeg L K n) (s : Fin k → K) (hs : AlgebraicIndependent L s) :
    ∃ (z : Fin n → K) (f : Fin k → Fin n), IsTranscendenceBasis L z ∧ Function.Injective f ∧
      ∀ i, z (f i) = s i := by
  obtain ⟨b, hb⟩ := hn
  obtain ⟨T, h_sum_hyp_338, hT⟩ := exists_isTranscendenceBasis_superset (R := L) (A := K)
    (s := Set.range s) hs.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (hb.cardinalMk_eq hT)
  refine ⟨fun i => (e i : K), fun i => e.symm ⟨s i, h_sum_hyp_338 ⟨i, rfl⟩⟩, ?_, ?_, ?_⟩
  · exact (isTranscendenceBasis_equiv e).2 hT
  · intro i j h
    have h' := congrArg (fun w => ((e w : T) : K)) h
    simp only [Equiv.apply_symm_apply] at h'
    exact hs.injective h'
  · intro i
    simp

theorem schemes_curves_prop_of_sum_lem_10 {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K)
    (hD : ∀ a i, D a (z i) = if a = i then 1 else 0) (i : Fin n) (J : Fin p → Fin n)
    (matrix_eq_zero_lem_168 : ∀ k, J k ≠ i) (y : Fin p → K) :
    mvpolyPolyMvpolyDef (D ∘ Fin.cons i J) (Fin.cons (z i) y : Fin (p + 1) → K) = mvpolyPolyMvpolyDef (D ∘ J) y := by
  unfold mvpolyPolyMvpolyDef
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Function.comp_apply, Fin.cons_zero, Fin.cons_succ, hD, matrix_eq_zero_lem_168,
    ite_true, ite_false, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

variable [CharZero L]

theorem schemes_curves_iff_lem_130 (val_fld_898 : MvpolyPolyStruct206) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (h : sum_eq_lem_32 L c y = 0) (D : Fin p → Derivation L K K) : ∑ a, c a * mvpolyPolyMvpolyDef D (y a) = 0 := by
  have h' := ((val_fld_898 L K p).2 t 0 c y Fin.elim0 (fun a => Fin.elim0 a)).1
    (by rw [h]; simp [sum_eq_lem_32]) D
  simpa using h'

end ConvexMeasureNs2236

theorem ConvexMeasureNs2236 : IsCoreArithmeticEqPred130 := by
  intro trdeg val_fld_898 dual L K _ _ _ _ p t c y hX
  obtain ⟨n, hn⟩ := trdeg L K hX
  have key : ∀ {k : ℕ} (s : Fin k → K) (z : Fin n → K) (f : Fin k → Fin n)
      (D : Fin n → Derivation L K K), TorusFourierNs6 D z → (∀ i, z (f i) = s i) →
      (∀ i, sum_eq_lem_32 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) →
      ∀ (J : Fin p → Fin n) i, (∀ k, J k ≠ f i) → ∑ a, c a * mvpolyPolyMvpolyDef (D ∘ J) (y a) = 0 := by
    intro k s z f D hD hzs hs J i matrix_eq_zero_lem_168
    have h := ConvexMeasureNs2236.schemes_curves_iff_lem_130 val_fld_898 _ _ (hs i) (D ∘ Fin.cons (f i) J)
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hzs i, ConvexMeasureNs2236.schemes_curves_prop_of_sum_lem_10 D z hD.1 (f i) J matrix_eq_zero_lem_168]
  refine ⟨fun s hs hω => ?_, fun s hs hω => ?_⟩
  · obtain ⟨z, f, hz, hf, hzs⟩ := ConvexMeasureNs2236.extend_2 hn s hs
    obtain ⟨D, hD⟩ := (dual L K n z).1 hz
    refine ⟨∑ a, c a * mvpolyPolyMvpolyDef (D ∘ f) (y a), ?_⟩
    have hr : (∑ a, c a * mvpolyPolyMvpolyDef (D ∘ f) (y a)) • Arithmetic2.V.SchemeSetting.wedgeD L p s =
        sum_eq_lem_32 L (fun _ : Fin 1 => ∑ a, c a * mvpolyPolyMvpolyDef (D ∘ f) (y a)) (fun _ => s) := by
      simp [sum_eq_lem_32]
    rw [hr]
    refine ((val_fld_898 L K p).2 t 1 c y _ _).2 n D z hD fun J matrix_eq_zero_lem_168 => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    by_cases hc : ∃ i, ∀ k, J k ≠ f i
    · obtain ⟨i, hi⟩ := hc
      have hm : mvpolyPolyMvpolyDef (D ∘ J) s = 0 := Matrix.det_eq_zero_of_column_eq_zero i fun k => by
        simp [← hzs i, hD.1, hi k]
      rw [key s z f D hD hzs hω J i hi, hm, mul_zero]
    · push Not at hc
      choose σ hσ using hc
      have hσi : Function.Injective σ := fun i j h => hf (by rw [← hσ i, ← hσ j, h])
      let e : Equiv.Perm (Fin p) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
      have h_step_hyp_4030 : ∀ w : Fin p → K,
          mvpolyPolyMvpolyDef (D ∘ f) w = ((Equiv.Perm.sign e : ℤ) : K) * mvpolyPolyMvpolyDef (D ∘ J) w := by
        intro w
        unfold mvpolyPolyMvpolyDef
        rw [← Matrix.det_permute]
        congr 1
        ext k l
        simp [e, hσ]
      have hsq : ((Equiv.Perm.sign e : ℤ) : K) * ((Equiv.Perm.sign e : ℤ) : K) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      have h_ne_zero_hyp_1870 : ∀ w : Fin p → K,
          mvpolyPolyMvpolyDef (D ∘ J) w = ((Equiv.Perm.sign e : ℤ) : K) * mvpolyPolyMvpolyDef (D ∘ f) w := by
        intro w
        rw [h_step_hyp_4030, ← mul_assoc, hsq, one_mul]
      have matrix_linear_le_lem_796 : mvpolyPolyMvpolyDef (D ∘ f) s = 1 := by
        have : (Matrix.of fun k l => (D ∘ f) k (s l)) = 1 := by
          ext k l
          simp [Matrix.one_apply, ← hzs, hD.1, hf.eq_iff]
        unfold mvpolyPolyMvpolyDef
        rw [this, Matrix.det_one]
      simp only [h_ne_zero_hyp_1870, matrix_linear_le_lem_796]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
  · obtain ⟨z, f, hz, hf, hzs⟩ := ConvexMeasureNs2236.extend_2 hn s hs
    obtain ⟨D, hD⟩ := (dual L K n z).1 hz
    have h0 : (0 : ⋀[K]^p Ω[K⁄L]) = sum_eq_lem_32 L (Fin.elim0 : Fin 0 → K) (fun a => Fin.elim0 a) := by
      simp [sum_eq_lem_32]
    rw [h0]
    refine ((val_fld_898 L K p).2 t 0 c y _ _).2 n D z hD fun J matrix_eq_zero_lem_168 => ?_
    obtain ⟨i, hi⟩ : ∃ i, ∀ k, J k ≠ f i := by
      by_contra h
      push Not at h
      choose g hg using h
      have hg' : Function.Injective g := fun i j e => hf (by rw [← hg i, ← hg j, e])
      simpa using Fintype.card_le_of_injective g hg'
    rw [key s z f D hD hzs hω J i hi]
    simp

end Arithmetic2.PolynomialRingsNs1682
