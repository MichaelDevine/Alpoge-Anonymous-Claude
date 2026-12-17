import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs6864

open aux_sym_5167.V.aux_sym_956

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_sym_383 {n k : ℕ} (hn : HasTrdeg2 L K n) (s : Fin k → K) (hs : AlgebraicIndependent L s) :
    ∃ (z : Fin n → K) (f : Fin k → Fin n), IsTranscendenceBasis L z ∧ Function.Injective f ∧
      ∀ i, z (f i) = s i := by
  obtain ⟨b, hb⟩ := hn
  obtain ⟨T, h_step_53037, hT⟩ := exists_isTranscendenceBasis_superset (R := L) (A := K)
    (s := Set.range s) hs.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (hb.cardinalMk_eq hT)
  refine ⟨fun i => (e i : K), fun i => e.symm ⟨s i, h_step_53037 ⟨i, rfl⟩⟩, ?_, ?_, ?_⟩
  · exact (isTranscendenceBasis_equiv e).2 hT
  · intro i j h
    have h' := congrArg (fun w => ((e w : T) : K)) h
    simp only [Equiv.apply_symm_apply] at h'
    exact hs.injective h'
  · intro i
    simp

theorem of_derivation_lem_136 {n p : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K)
    (hD : ∀ a i, D a (z i) = if a = i then 1 else 0) (i : Fin n) (J : Fin p → Fin n)
    (aux_sym_5952 : ∀ k, J k ≠ i) (y : Fin p → K) :
    aux_sym_14 (D ∘ Fin.cons i J) (Fin.cons (z i) y : Fin (p + 1) → K) = aux_sym_14 (D ∘ J) y := by
  unfold aux_sym_14
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Function.comp_apply, Fin.cons_zero, Fin.cons_succ, hD, aux_sym_5952,
    ite_true, ite_false, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

variable [CharZero L]

theorem aux_lem_17322 (aux_sym_1781 : derivationSumDef_9) {p t : ℕ} (c : Fin t → K) (y : Fin t → Fin p → K)
    (h : aux_sym_198 L c y = 0) (D : Fin p → Derivation L K K) : ∑ a, c a * aux_sym_14 D (y a) = 0 := by
  have h' := ((aux_sym_1781 L K p).2 t 0 c y Fin.elim0 (fun a => Fin.elim0 a)).1
    (by rw [h]; simp [aux_sym_198]) D
  simpa using h'

end AuxNs6864

theorem AuxNs6864 : auxDef_797 := by
  intro trdeg aux_sym_1781 dual L K _ _ _ _ p t c y hX
  obtain ⟨n, hn⟩ := trdeg L K hX
  have key : ∀ {k : ℕ} (s : Fin k → K) (z : Fin n → K) (f : Fin k → Fin n)
      (D : Fin n → Derivation L K K), AuxNs1177 D z → (∀ i, z (f i) = s i) →
      (∀ i, aux_sym_198 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) →
      ∀ (J : Fin p → Fin n) i, (∀ k, J k ≠ f i) → ∑ a, c a * aux_sym_14 (D ∘ J) (y a) = 0 := by
    intro k s z f D hD hzs hs J i aux_sym_5952
    have h := AuxNs6864.aux_lem_17322 aux_sym_1781 _ _ (hs i) (D ∘ Fin.cons (f i) J)
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hzs i, AuxNs6864.of_derivation_lem_136 D z hD.1 (f i) J aux_sym_5952]
  refine ⟨fun s hs hω => ?_, fun s hs hω => ?_⟩
  · obtain ⟨z, f, hz, hf, hzs⟩ := AuxNs6864.aux_sym_383 hn s hs
    obtain ⟨D, hD⟩ := (dual L K n z).1 hz
    refine ⟨∑ a, c a * aux_sym_14 (D ∘ f) (y a), ?_⟩
    have hr : (∑ a, c a * aux_sym_14 (D ∘ f) (y a)) • aux_sym_5167.V.aux_sym_956.wedgeD_2 L p s =
        aux_sym_198 L (fun _ : Fin 1 => ∑ a, c a * aux_sym_14 (D ∘ f) (y a)) (fun _ => s) := by
      simp [aux_sym_198]
    rw [hr]
    refine ((aux_sym_1781 L K p).2 t 1 c y _ _).2 n D z hD fun J aux_sym_5952 => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    by_cases hc : ∃ i, ∀ k, J k ≠ f i
    · obtain ⟨i, hi⟩ := hc
      have hm : aux_sym_14 (D ∘ J) s = 0 := Matrix.det_eq_zero_of_column_eq_zero i fun k => by
        simp [← hzs i, hD.1, hi k]
      rw [key s z f D hD hzs hω J i hi, hm, mul_zero]
    · push Not at hc
      choose σ hσ using hc
      have hσi : Function.Injective σ := fun i j h => hf (by rw [← hσ i, ← hσ j, h])
      let e : Equiv.Perm (Fin p) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
      have h_step_3546 : ∀ w : Fin p → K,
          aux_sym_14 (D ∘ f) w = ((Equiv.Perm.sign e : ℤ) : K) * aux_sym_14 (D ∘ J) w := by
        intro w
        unfold aux_sym_14
        rw [← Matrix.det_permute]
        congr 1
        ext k l
        simp [e, hσ]
      have hsq : ((Equiv.Perm.sign e : ℤ) : K) * ((Equiv.Perm.sign e : ℤ) : K) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      have h_step_49881 : ∀ w : Fin p → K,
          aux_sym_14 (D ∘ J) w = ((Equiv.Perm.sign e : ℤ) : K) * aux_sym_14 (D ∘ f) w := by
        intro w
        rw [h_step_3546, ← mul_assoc, hsq, one_mul]
      have aux_sym_3753 : aux_sym_14 (D ∘ f) s = 1 := by
        have : (Matrix.of fun k l => (D ∘ f) k (s l)) = 1 := by
          ext k l
          simp [Matrix.one_apply, ← hzs, hD.1, hf.eq_iff]
        unfold aux_sym_14
        rw [this, Matrix.det_one]
      simp only [h_step_49881, aux_sym_3753]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
  · obtain ⟨z, f, hz, hf, hzs⟩ := AuxNs6864.aux_sym_383 hn s hs
    obtain ⟨D, hD⟩ := (dual L K n z).1 hz
    have h0 : (0 : ⋀[K]^p Ω[K⁄L]) = aux_sym_198 L (Fin.elim0 : Fin 0 → K) (fun a => Fin.elim0 a) := by
      simp [aux_sym_198]
    rw [h0]
    refine ((aux_sym_1781 L K p).2 t 0 c y _ _).2 n D z hD fun J aux_sym_5952 => ?_
    obtain ⟨i, hi⟩ : ∃ i, ∀ k, J k ≠ f i := by
      by_contra h
      push Not at h
      choose g hg using h
      have hg' : Function.Injective g := fun i j e => hf (by rw [← hg i, ← hg j, e])
      simpa using Fintype.card_le_of_injective g hg'
    rw [key s z f D hD hzs hω J i hi]
    simp

end aux_sym_5167.AuxNs4944
