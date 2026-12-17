import Proofs.NumberField.NumberFieldMvpolyPoly110
import Proofs.NumberField.NumberFieldPolyMatrixNeZero7
import Proofs.Polynomial.PolyMatrixSubmodule7
import Proofs.NumberField.NumberFieldFinrankAlgHomLe2

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial Module aux_sym_4249 aux_sym_5167 aux_sym_5167.D aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section

def auxDef_10432 (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def auxDef_10309 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * auxDef_10432 a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * auxDef_10432 a N + 3)

end

section AuxNs6858
variable {F : Type} [Field F] [NumberField F]

private theorem log_coeff_le_of_mvpoly_lem_6 {a N : ℕ} {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : MvpolyPolyCoeffStruct2 a N aux_sym_5294) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (aux_sym_4071 : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative aux_sym_5294).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [mvpoly_coeff_eq_lem_69, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi1 := log_le_lem_648 (F           := F) (i + 1)
    push_cast at hi1 ⊢
    linarith [log_le_lem_122 ((i : F)       + 1) (((aux_sym_5294.coeff (i + 1)).coeff m : 𝓞 F) : F),
      aux_sym_4071 (i + 1) m]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show aux_sym_5294.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), aux_eq_zero_lem_58]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private theorem log_coeff_le_of_mvpoly_lem_3 {a N : ℕ}
    {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvpolyPolyCoeffStruct2 a N aux_sym_5294) (ha : 1 ≤ a) {α β : 𝓞
             F}
    {lam : MvPolynomial (Fin 2) (𝓞 F)} (aux_sym_6910 : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (aux_sym_4071 : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ)
    (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((mvpolyDef_282 aux_sym_5294 α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have aux_sym_989 : 0 ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (aux_sym_5294.coeff i)).coeff m :
        𝓞 F) : F))) ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (aux_sym_5294.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, log_eq_zero_lem_5]
      exact aux_sym_989
    have aux_sym_8921 := aux_le_lem_2215 hG i (MvPolynomial.mem_support_iff.2 hc)
    have aux_sym_1068 : ((m k : ℕ) : ℝ) + 1 ≤ a * N := by
      norm_cast
      fin_cases k <;> simp at aux_sym_8921 ⊢ <;> omega
    have aux_sym_6640 := log_le_lem_648 (F := F) (m k + 1)
    push_cast at aux_sym_6640 ⊢
    linarith [log_le_lem_122 (γ : F)
        ((((aux_sym_5294.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) * ((m k : F) + 1)),
      log_le_lem_122 (((aux_sym_5294.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) ((m k : F) + 1),
      aux_sym_4071 i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (aux_sym_5294.coeff (i + 1) *
      ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + ((a : ℝ) * N + N + a) + 2 := by
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := card_le_lem_406 (aux_sym_6910.map (algebraMap (𝓞 F) F))
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 F) F)] at this
      exact_mod_cast (show lam.support.card ≤ a by omega)
    rw [show ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) by simp,
      ← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hs := log_card_le_of_finset_lem lam.support (fun v => (((MvPolynomial.monomial v (lam.coeff v) *
      (aux_sym_5294.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m : 𝓞 F) : F))
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · have : (0 : ℝ) ≤ a * N := by positivity
      push_cast at hs ⊢
      linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with aux_sym_6589
    · rw [mul_comm (aux_sym_5294.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have hi1 := log_le_lem_648 (F           := F) (i + 1)
        push_cast at hi1 ⊢
        linarith [log_le_lem_122 ((lam.coeff    v : 𝓞 F) : F)
            (((i : F) + 1) * (((aux_sym_5294.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F)),
          log_le_lem_122 ((i : F) + 1) (((aux_sym_5294.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F),
          hl v, aux_sym_4071 (i + 1) (m - v)]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show aux_sym_5294.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), aux_eq_zero_lem_58]
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [log_eq_zero_lem_5]
      positivity
  have h0 := hT 0 α hα
  have h1 := hT 1 β hβ
  rw [mvpoly_coeff_lem_12]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  push_cast at h0 h1 hL ⊢
  have := log_le_lem_251 (by positivity) (log_le_lem_251 aux_sym_989 h0 h1) hL
  linarith

end AuxNs6858

private theorem mvpoly_of_number_field_poly_lem {F K : Type} [Field F] [NumberField F] [Field K]
    (f : 𝓞 F →+* K) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : G.Monic)
    (H : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    MvPolynomial.map f (mvpolyNormDef G H) =
      aux_sym_81 (G.map (MvPolynomial.map f)) (H.map (MvPolynomial.map f)) :=
  mvpoly_poly_lem_24 _ _ f G H hG

theorem witt_number_field_ne_zero_lem_3 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F)) (Λ :
      ℝ), 0 ≤ Λ →
      MvpolyPolyCoeffStruct2 a N aux_sym_5294 → AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ
        →
      (∀ m, Real.log (max 1 (house ((h_step_20242.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ aux_sym_5167.aux_sym_17 E ≤ (auxDef_10309 auxDef_8448) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ E →
            auxDef_3609 a N d < p →
          ∀ h : AuxStruct153 (aux_sym_7932 p), h ∣ aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)) →
            h ∣ aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (aux_sym_9992 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (wittRingHomPrimeDef (σ α₁)) (wittRingHomPrimeDef (σ
                β₁)) (h_step_20242.map
              (wittRingHomPrimeDef.comp σ))) →
            h.totalDegree + 2 * N < a * N * (N - 1) := by
  intro a N d F _ _ hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  classical
  set cr := auxDef_8448 a N d
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  set Δ := mvpolyNormDef aux_sym_5294 (derivative aux_sym_5294)
  set Φ := mvpolyNormDef aux_sym_5294 (mvpolyDef_282 aux_sym_5294 α₁ β₁ h_step_20242)
  have h_step_47238 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Δ =
      aux_sym_81 (aux_sym_5294.map (MvPolynomial.map f)) (derivative (aux_sym_5294.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [mvpoly_of_number_field_poly_lem f h_step_41516.monic, Polynomial.derivative_map]
  have h_step_40766 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Φ =
      aux_sym_81 (aux_sym_5294.map (MvPolynomial.map f))
        (aux_sym_9992 (aux_sym_5294.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_step_20242)) := by
    intro K _ f
    rw [mvpoly_of_number_field_poly_lem f h_step_41516.monic, mvpoly_of_ring_hom_lem_2]
    rfl
  have h_step_4153 := h_step_47238 F (algebraMap (𝓞 F) F)
  have h_step_48871 := h_step_40766 F (algebraMap (𝓞 F) F)
  have h_step_55082 := hD ▸ aux_lem_19187 h_step_9309.form
  have h_step_44859 := he ▸ aux_lem_15506 h_step_9309.form h_step_9309.a1 h_step_9309.aux_sym_6910 (α₁ : F) (β₁ : F)
  have h_step_33472 : Δ.IsHomogeneous D := of_mvpoly_ring_hom_lem_14 hinj (h_step_4153 ▸ h_step_55082)
  have h_step_18659 : Φ.IsHomogeneous e := of_mvpoly_ring_hom_lem_14 hinj (h_step_48871 ▸ h_step_44859)
  have aux_sym_6910 : h_step_20242.IsHomogeneous (a - 1) := of_mvpoly_ring_hom_lem_14 hinj h_step_9309.aux_sym_6910
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)
  have h_step_14704 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have h_step_26407 : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ L :=
    fun i m => by linarith [aux_sym_4071 i m]
  have h_step_35226 := number_field_mvpoly_le_lem_2 a N d F hd aux_sym_5294 (derivative aux_sym_5294) L h_step_14704 h_step_41516
    ((Polynomial.natDegree_derivative_le aux_sym_5294).trans (by rw [h_step_41516.natDegree_eq]; omega))
    (fun i => (coeff_of_mvpoly_lem_20 h_step_41516 i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    h_step_26407 (fun i m => by linarith [log_coeff_le_of_mvpoly_lem_6 h_step_41516 hΛ aux_sym_4071 i m])
  have h_step_34249 := number_field_mvpoly_le_lem_2 a N d F hd aux_sym_5294 (mvpolyDef_282 aux_sym_5294 α₁ β₁ h_step_20242) L
    h_step_14704 h_step_41516
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_eq_zero_of_mvpoly_lem_7 h_step_41516 hi.le)
    (fun i => (coeff_of_mvpoly_lem_28 h_step_41516 h_step_9309.a1 aux_sym_6910 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_step_26407 (fun i m => log_coeff_le_of_mvpoly_lem_3 h_step_41516 h_step_9309.a1 aux_sym_6910 hΛ aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446 i m)
  set l : ℝ := (cr : ℝ) * (1 + L)
  have h_step_17229 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((aux_sym_4781.aux_sym_3584 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeff_eq_of_mvpoly_lem_75 hP k
    exact hm ▸ hb m
  set A := matrixCoeffDef_5 e D (aux_sym_4781.aux_sym_3584 Δ) (aux_sym_4781.aux_sym_3584 Φ)
  have h_step_51502 : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [A, matrixCoeffDef_5, Matrix.of_apply, polyDef_186, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_step_33472 h_step_35226 _
      · rw [log_eq_zero_lem_5]
        exact h_step_17229
    | right j =>
      simp only [A, matrixCoeffDef_5, Matrix.of_apply, polyDef_186, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_step_18659 h_step_34249 _
      · rw [log_eq_zero_lem_5]
        exact h_step_17229
  obtain ⟨E₁, h_step_20940, h_step_45851, h_step_50285⟩ := number_field_matrix_ne_zero_lem_5 d F hd (e + D) (e + D) A l h_step_17229 h_step_51502
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (aux_sym_4781.aux_sym_3584 Δ).coeff D
  obtain ⟨E₂, h_step_26162, h_step_40999, h_step_11561⟩ :=
    number_field_matrix_ne_zero_lem_5 d F hd 1 1 A₀ l h_step_17229 (fun _ _ => hentry _ _ h_step_33472 h_step_35226 D)
  refine ⟨E₁ * E₂, mul_ne_zero h_step_20940 h_step_26162, ?_, ?_⟩
  ·
    have hS : auxDef_10432 a N = e + D := by rw [auxDef_10432, he, hD]
    set C : ℝ := (cr : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2)
    have h_step_25284 : l ≤ C * (1 + Λ) := by
      have : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by nlinarith
      calc l ≤ (cr : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = C * (1 + Λ) := by ring
    have aux_sym_7333 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_step_28299 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have h_step_11388 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by
        positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : aux_sym_5167.aux_sym_17 E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_step_45851.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : aux_sym_5167.aux_sym_17 E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      h_step_40999.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((auxDef_10309 auxDef_8448 a N d : ℕ) : ℝ) = (d : ℝ) *
        (2 * ((e + D : ℕ) : ℝ) + 2) * (C + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [auxDef_10309, hS, C, cr]
      push_cast
      ring
    calc aux_sym_5167.aux_sym_17 (E₁ * E₂) ≤ aux_sym_5167.aux_sym_17 E₁ + aux_sym_5167.aux_sym_17 E₂ := aux_le_lem_10091 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((auxDef_10309 auxDef_8448 a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG]
        push_cast
        ring
  ·
    intro p _ σ h_step_43532 _ h h_step_23650 h_step_269
    set φp : 𝓞 F →+* aux_sym_7932 p := wittRingHomPrimeDef.comp σ
    have h_step_36968 : ∀ E : ℤ, E ∣ E₁ * E₂ → (E : aux_sym_7932 p) ≠ 0 := fun E hE h0 =>
      h_step_43532 (((CharP.intCast_eq_zero_iff (aux_sym_7932 p) p E).1 h0).trans hE)
    have h_step_49276 : MvPolynomial.map φp Δ = aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)) := by
      rw [mvpoly_eq_of_witt_number_field_lem]
      exact h_step_47238 (aux_sym_7932 p) φp
    have h_step_49419 : MvPolynomial.map φp Φ = aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)
        (aux_sym_9992 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (wittRingHomPrimeDef (σ α₁)) (wittRingHomPrimeDef (σ β₁)) (h_step_20242.map
                 (wittRingHomPrimeDef.comp σ))) := by
      rw [mvpoly_eq_of_witt_number_field_lem]
      exact h_step_40766 (aux_sym_7932 p) φp
    rw [← h_step_49276] at h_step_23650
    rw [← h_step_49419] at h_step_269
    have h_step_17678 := h_step_33472.map φp
    have h_step_34013 := h_step_18659.map φp
    have hcF : (aux_sym_4781.aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)))).coeff D ≠
        0 := by
      rwa [← mvpoly_coeff_eq_lem_21 h_step_55082]
    have h_step_43323 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp Δ) ≠ 0 := by
      rw [mvpoly_coeff_eq_lem_21 h_step_17678, ← mvpoly_eq_of_ring_hom_lem_14, Polynomial.coeff_map]
      intro h0
      have hr := h_step_11561 (aux_sym_7932 p) φp (h_step_36968 E₂ (dvd_mul_left _ _))
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [A₀, h0]
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        refine isUnit_iff_ne_zero.2 ?_
        simpa [A₀, ← Polynomial.coeff_map, mvpoly_eq_of_ring_hom_lem_14, h_step_4153] using hcF
      rw [hz, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have h_step_41902 : aux_sym_4781.aux_sym_3584 (MvPolynomial.map φp Δ) ≠ 0 := by
      intro h0
      apply h_step_43323
      rw [mvpoly_coeff_eq_lem_21 h_step_17678, h0, Polynomial.coeff_zero]
    have aux_sym_6640 := mvpoly_poly_le_of_eval_lem h_step_17678 h_step_43323 h_step_23650
    have hD1 := poly_le_lem_53 (e := e)
      ((poly_le_of_mvpoly_lem_2 _).trans h_step_17678.totalDegree_le) h_step_41902
      ((poly_le_of_mvpoly_lem_2 _).trans h_step_34013.totalDegree_le) (map_dvd aux_sym_4781.aux_sym_3584 h_step_23650)
      (map_dvd aux_sym_4781.aux_sym_3584 h_step_269)
    have h_step_35244 : A.map φp = matrixCoeffDef_5 e D (aux_sym_4781.aux_sym_3584 (MvPolynomial.map φp Δ))
        (aux_sym_4781.aux_sym_3584 (MvPolynomial.map φp Φ)) := by
      rw [eq_of_poly_ring_hom_lem_53, mvpoly_eq_of_ring_hom_lem_14, mvpoly_eq_of_ring_hom_lem_14]
    have hAF : A.map (algebraMap (𝓞 F) F) = matrixCoeffDef_5 e D
        (aux_sym_4781.aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))))
        (aux_sym_4781.aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (aux_sym_9992 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F)
          (h_step_20242.map (algebraMap (𝓞 F) F))))) := by
      rw [eq_of_poly_ring_hom_lem_53, mvpoly_eq_of_ring_hom_lem_14, mvpoly_eq_of_ring_hom_lem_14, h_step_4153, h_step_48871]
    have h_step_9508 : aux_sym_4781.aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 :=
      fun h0 => hcF (by rw [h0, Polynomial.coeff_zero])
    have aux_sym_8433 := poly_le_lem_86 (e := e)
      (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((poly_le_of_mvpoly_lem_2 _).trans h_step_55082.totalDegree_le) hcF) h_step_9508
      ((poly_le_of_mvpoly_lem_2 _).trans h_step_44859.totalDegree_le)
    have hC := poly_lt_of_mvpoly_lem_3 h_step_55082 h_step_44859 h_step_9309.R h_step_9508
    have hrank := h_step_50285 (aux_sym_7932 p) φp (h_step_36968 E₁ (dvd_mul_right _ _))
    rw [h_step_35244, hAF] at hrank
    omega

end aux_sym_4781.AuxNs6255
