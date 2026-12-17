module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField28
public import Proofs.NumberField.NumberFieldMatrixFinrankEqZero4
public import Proofs.NumberField.NumberFieldMatrixLogLe5
public import Proofs.Galois.GaloisNumberFieldPlace6
public import Proofs.Galois.GaloisNumberFieldPlace4
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldNeZero2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq8
public import Proofs.NumberField.NumberFieldPlacePolyEq2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma alg_hom_comap_eq_lem_7 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q⟩, hQq.over.symm⟩

private lemma log_ne_zero_of_number_field_lem {K : Type} [Field K] [NumberField K] (j : K) :
    ∃ u u' : K, u ≠ 0 ∧ u' ≠ 0 ∧ ht u + ht u' ≤ 2 * ht j + Real.log 3456 ∧
      ∀ q : HeightOneSpectrum (𝓞 K), aux_sym_7900 q u = 0 → aux_sym_7900 q u' = 0 →
        j = 0 ∨ j = 1728 ∨ (aux_sym_7900 q j = 0 ∧ aux_sym_7900 q (j - 1728) = 0) := by
  by_cases hj : j = 0 ∨ j = 1728
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, fun _ _ _ => hj.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    have h₁ := aux_sym_6339 j
    have h₂ : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    rw [aux_sym_7452, add_zero]
    linarith
  · push Not at hj
    refine ⟨j, j - 1728, hj.1, sub_ne_zero.mpr hj.2, ?_, fun q h₁ h₂ => Or.inr (Or.inr ⟨h₁, h₂⟩)⟩
    linarith [log_le_of_number_field_lem_38 j]

theorem aux_lem_13692 (hT : AuxStruct167) (h_step_26073 : aux_sym_3910) (h_step_50015 : numberFieldFinrankIdealDef_25)
    (h_step_15831 : numberFieldFinrankIdealDef_8) (hL : AuxNs6016) : weierstrassNumberFieldFinrankDef_47 := by
  classical
  intro F _ _ W₁ W₂ p h hΔ₁ h_step_12010 h_step_10895 hp hc hh
  have : Fact p.Prime := ⟨hp⟩
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD : 1 ≤ (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
  have h_step_16006 : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have aux_sym_8602 : 0 ≤ h := hh ▸ add_nonneg (aux_sym_6339 _) (aux_sym_6339 _)
  have aux_sym_5417 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
  obtain ⟨u₁, u₁', hu₁, h_step_11465, h_step_30475, h_step_34287⟩ := log_ne_zero_of_number_field_lem (aux_sym_4971 W₁)
  obtain ⟨aux_sym_2424, u₂', hu₂, h_step_12320, h_step_1463, h_step_9446⟩ := log_ne_zero_of_number_field_lem (aux_sym_4971 W₂)
  have hx : ∀ k, (![u₁, u₁', aux_sym_2424, u₂'] : Fin 4 → F) k ≠ 0 := by
    intro k; fin_cases k <;> assumption
  have hsum : ∑ k, ht ((![u₁, u₁', aux_sym_2424, u₂'] : Fin 4 → F) k) ≤ 4 * h + 4 * Real.log 3456 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  rcases aux_sym_8876 h_step_15831 _ hx h aux_sym_8602 hsum p hp with h_step_23718 |
    ⟨h_step_54108, l, q, hl, h_step_20083, aux_sym_2101, h_step_12603, h_step_50404, h_step_27671, hq, h_step_26621⟩
  · exact h_step_23718
  obtain ⟨σ₀⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, h_step_30850, aux_sym_6200, -, -, -, he, hτ, -, hlift⟩ :=
    h_step_26073 F W₁ W₂ σ₀ p hΔ₁ h_step_12010 h_step_54108
  subst h_step_30850 aux_sym_6200
  have hΔ : ∀ i, (W i).Δ ≠ 0 := by
    intro i; fin_cases i; exacts [hΔ₁, h_step_12010]
  have h_step_12317 : l % 3 = 1 := by omega
  have h_step_2231 : l % 4 = 1 := by omega
  have hj : ∀ i, (aux_sym_4971 (W i) = 0 ∧ l % 3 = 1) ∨ (aux_sym_4971 (W i) = 1728 ∧ l % 4 = 1) ∨
      (aux_sym_4971 (W i) ≠ 0 ∧ aux_sym_4971 (W i) ≠ 1728 ∧ aux_sym_7900 q (aux_sym_4971 (W i)) = 0 ∧
        aux_sym_7900 q (aux_sym_4971 (W i) - 1728) = 0) := by
    intro i
    have key : aux_sym_4971 (W i) = 0 ∨ aux_sym_4971 (W i) = 1728 ∨
        (aux_sym_7900 q (aux_sym_4971 (W i)) = 0 ∧ aux_sym_7900 q (aux_sym_4971 (W i) - 1728) = 0) := by
      fin_cases i
      exacts [h_step_34287 q (h_step_26621 0) (h_step_26621 1), h_step_9446 q (h_step_26621 2) (h_step_26621 3)]
    by_cases h0 : aux_sym_4971 (W i) = 0
    · exact Or.inl ⟨h0, h_step_12317⟩
    by_cases h1 : aux_sym_4971 (W i) = 1728
    · exact Or.inr (Or.inl ⟨h1, h_step_2231⟩)
    rcases key with h_step_51736 | h_step_48525 | hu
    exacts [absurd h_step_51736 h0, absurd h_step_48525 h1, Or.inr (Or.inr ⟨h0, h1, hu⟩)]
  obtain ⟨ρ₀, h_step_8417⟩ := weierstrass_matrix_exists_of_prime_lem (L := L) (W 0) p (e 0) (he 0)
  obtain ⟨ρ₁, h_step_44265⟩ := weierstrass_matrix_exists_of_prime_lem (L := L) (W 1) p (e 1) (he 1)
  obtain ⟨ψ, h_step_47500, hψ⟩ := matrix_det_ne_zero_of_weierstrass_lem_7 (W 0) (W 1) hΔ₁ h_step_12010 p (e 0) (e 1)
    (he 0) (he 1) ρ₀ ρ₁ h_step_8417 h_step_44265 hc
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p ψ.det h_step_54108 h_step_47500
  obtain ⟨ρ, h_step_15557, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, h_step_46987, h_step_13602, -⟩ := hτ 0
  obtain ⟨Λ₁, h_step_23900, hτ₁, -⟩ := hτ 1
  have h_step_12408 : R ψ (τ 0) (τ 1) ≠ 0 := hR.ne_zero ψ (τ 0) (τ 1) rfl fun X hX _ =>
    absurd hX (of_weierstrass_matrix_lem_3 (h_step_10895 (ι.comp (algebraMap F L))) Λ₀ Λ₁ h_step_46987 h_step_23900 (τ 0) (τ 1) h_step_13602 hτ₁ X)
  have h_step_22640 : ρ ≠ 0 := by
    rintro rfl
    exact h_step_12408 (by rw [← h_step_15557, map_zero])
  obtain ⟨w₀, hw₀⟩ := alg_hom_comap_eq_lem_7 (L := L) q
  obtain ⟨h_step_32232, h_step_119⟩ := alg_hom_exists_of_galois_number_field_lem q l hl hq w₀ hw₀
  have h_step_39268 := place_finrank_le_of_galois_lem q l hl hq w₀ hw₀ h_step_32232 h_step_119 ⊤ 1
    (by rw [Subgroup.index_top]) (fun _ => True) (fun _ _ => trivial)
  have h_step_9445 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ : L ≃ₐ[F] L, algHomDef_140 l w σ ∧ True},
      auxDef_1645 p A N ρ (algebraMap F L (aux_sym_4971 (W 0))) (algebraMap F L (aux_sym_4971 (W 1))) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ, hσ, -⟩
    have hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[F] L)
        (e i v) = e i (((![(ρ₀ σ : Matrix (Fin 2) (Fin 2) (ZMod p)), (ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p))] :
          Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p)) i).mulVec v) := by
      intro i v; fin_cases i; exacts [h_step_8417 σ v, h_step_44265 σ v]
    convert alg_hom_of_weierstrass_galois_lem hT ι p h_step_54108 W hΔ e he τ hτ hR ψ rfl h_step_47500 ρ h_step_15557 h_step_22640 l hl h_step_20083 aux_sym_2101
      h_step_27671 q hq hj w hw σ hσ _ hM (Or.inl (hψ σ)) using 1
    ring
  have h_step_7688 := finrank_ideal_le_of_galois_lem_5 h_step_50015 ρ (algebraMap F L (aux_sym_4971 (W 0))) (algebraMap F L (aux_sym_4971 (W 1))) p N A hp
    hR.pos.1 hR.pole h_step_22640 hbase ?_ q _ (fun w hw => hw.1) _
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)) h_step_9445 1 h_step_39268
  · rw [alg_hom_eq_of_number_field_lem_2, alg_hom_eq_of_number_field_lem_2, ← hh, hq] at h_step_7688
    rw [h_step_16006] at h_step_50404 ⊢
    refine log_le_lem_751 _ _ h p l hd hD aux_sym_8602 hp.two_le h_step_20083 h_step_50404 ?_
    have hX : 0 ≤ h + Real.log p ^ 3 := add_nonneg aux_sym_8602 (pow_nonneg (Real.log_natCast_nonneg p) 3)
    have h_step_17414 : 0 ≤ (finrank ℚ F : ℝ) * (h + Real.log p ^ 3) := mul_nonneg (Nat.cast_nonneg _) hX
    push_cast at h_step_7688
    nlinarith
  · intro σ
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_step_18050⟩ := hconj σ
    rw [h_step_18050, ← hj₁, ← hj₂]
    exact hR.size ψ' τ₁ τ₂ hψ'

end AuxNs3019
