import Proofs.General.AuxLemmas1228
import Proofs.NumberField.NumberFieldPolyDet
import Proofs.NumberField.NumberFieldMvpolyPolyLe51
import Proofs.WittVector.WittNumberFieldDerivation
import Proofs.MvPolynomial.MvpolyPoly2

namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem of_mvpoly_ring_hom_lem_16 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem mvpoly_eq_of_witt_number_field_lem_2 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    wittNumberFieldMvpolyDef_8 σ G = G.map (MvPolynomial.map (aux_decl_983.comp σ)) := by
  rw [wittNumberFieldMvpolyDef_8, Polynomial.map_map]
  congr 1
  ext <;> simp

private theorem mvpoly_coeff_le_lem_27 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : AuxNs6769 a N G) (i : ℕ) : ((derivative G).coeff i).totalDegree ≤ a * N := by
  rw [Polynomial.coeff_derivative]
  have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
  rw [hc]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact hG.mvpoly_coeff_le_lem_12 (i + 1)

private theorem le_of_log_lem_38 {a N e D : ℕ} (he : N * (a * N - 1) = e) (hD : N * (a * (N - 1)) = D) {Λ Q L l x₁ x₂ : ℝ}
    (hΛ : 0 ≤ Λ) (hQ : Q = (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ))
    (hL : L = 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)) (hl : l = N * (N + 2) * (Q + L))
    (h_step_45851 : x₁ ≤ (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) * (l + Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1)))
    (h_step_40999 : x₂ ≤ (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (l + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1))) :
    x₁ + x₂ ≤ (auxDef_2057 a N : ℝ) * (1 + Λ) := by
  have h_step_14704 : 0 ≤ L := by rw [hL]; positivity
  have h_step_17229 : 0 ≤ l := by rw [hl, hQ]; positivity
  set X : ℕ := a + N + 2 with hX
  set Y : ℝ := (X : ℝ) with hY
  set W : ℝ := 1 + Λ with hW
  have aux_sym_6200 : 1 ≤ W := by linarith
  have h_step_33477 : (2 : ℝ) ≤ Y := by rw [hY]; exact_mod_cast (show 2 ≤ X by omega)
  have h_step_40752 : (1 : ℝ) ≤ Y := by linarith
  have hN1 : N + 1 ≤ X := by omega
  have hN2 : N + 2 ≤ X := by omega
  have haN : a * N + 1 ≤ X ^ 2 := by nlinarith
  have h_step_12133 : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X ^ 6 := by
    calc (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X * X * (X ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
      _ = X ^ 6 := by ring
  have hNX : N * (N + 2) ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hN2
  have h_step_31711 : a * N + N + a + 4 ≤ X ^ 2 := by nlinarith
  have h_step_21329 : e + D ≤ 2 * X ^ 3 := by
    rw [← he, ← hD]
    calc N * (a * N - 1) + N * (a * (N - 1)) ≤ X * (X * X) + X * (X * X) :=
          add_le_add (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))))
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = 2 * X ^ 3 := by ring
  have h_step_53018 : Q ≤ Y ^ 6 := by rw [hQ, hY]; exact_mod_cast h_step_12133
  have h_step_21492 : (N : ℝ) * (N + 2) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast hNX
  have h_step_44954 : ((a * N + N + a + 4 : ℕ) : ℝ) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast h_step_31711
  have hsY : ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) ≤ 4 * Y ^ 3 := by
    have : ((e + D : ℕ) : ℝ) ≤ 2 * Y ^ 3 := by rw [hY]; exact_mod_cast h_step_21329
    linarith
  have h_step_35208 : 1 ≤ Y ^ 3 := one_le_pow₀ h_step_40752
  have h_step_30250 : 1 ≤ Y ^ 6 := one_le_pow₀ h_step_40752
  have h_step_26567 : Y ^ 2 ≤ Y ^ 6 := pow_le_pow_right₀ h_step_40752 (by norm_num)
  have h_step_21643 : (4 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_33477 5)
  have h_step_11240 : 4 * Y ^ 3 ≤ Y ^ 8 := by
    calc 4 * Y ^ 3 ≤ Y ^ 5 * Y ^ 3 := mul_le_mul_of_nonneg_right h_step_21643 (by positivity)
      _ = Y ^ 8 := by ring
  set u : ℝ := Y ^ 8 * W with hu
  have hu0 : 0 ≤ u := by positivity
  have h_step_15581 : Y ^ 8 ≤ u := le_mul_of_one_le_right (by positivity) aux_sym_6200
  have h_step_17208 : 0 ≤ Q := by rw [hQ]; positivity
  have hlu : l ≤ 3 * u := by
    have h_step_50202 := mul_le_mul_of_nonneg_right h_step_30250 hΛ
    have h_step_52295 : Q + L ≤ 3 * Y ^ 6 * W := by rw [hL, hW]; nlinarith
    calc l = N * (N + 2) * (Q + L) := hl
      _ ≤ Y ^ 2 * (3 * Y ^ 6 * W) := mul_le_mul h_step_21492 h_step_52295 (add_nonneg h_step_17208 h_step_14704) (by positivity)
      _ = 3 * u := by rw [hu]; ring
  have hs0 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_28299 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ u :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h_step_45269 : 0 ≤ Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h_step_11388 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    push_cast at h ⊢
    linarith
  have h_step_33162 : 0 ≤ Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by norm_num)
  have h1 : x₁ ≤ 4 * Y ^ 3 * (4 * u) :=
    h_step_45851.trans (mul_le_mul hsY (by linarith) (add_nonneg h_step_17229 h_step_45269) (by positivity))
  have h2 : x₂ ≤ 2 * (4 * u) :=
    h_step_40999.trans (mul_le_mul (by norm_num) (by linarith) (add_nonneg h_step_17229 h_step_33162) (by norm_num))
  have h_step_53743 : (24 : ℝ) ≤ Y ^ 13 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_33477 13)
  have h_step_4040 : 16 * Y ^ 3 + 8 ≤ Y ^ 16 := by
    calc 16 * Y ^ 3 + 8 ≤ 24 * Y ^ 3 := by linarith
      _ ≤ Y ^ 13 * Y ^ 3 := mul_le_mul_of_nonneg_right h_step_53743 (by positivity)
      _ = Y ^ 16 := by ring
  have hc : (auxDef_2057 a N : ℝ) = Y ^ 24 := by
    rw [hY, hX]
    unfold auxDef_2057
    exact Nat.cast_pow _ _
  calc x₁ + x₂ ≤ 4 * Y ^ 3 * (4 * u) + 2 * (4 * u) := add_le_add h1 h2
    _ = (16 * Y ^ 3 + 8) * u := by ring
    _ ≤ Y ^ 16 * u := mul_le_mul_of_nonneg_right h_step_4040 hu0
    _ = (auxDef_2057 a N : ℝ) * W := by
      rw [hc, hu]
      ring

theorem aux_lem_24557 : mvpolyDef_307 auxDef_2057 := by
  intro a N F _ _ aux_sym_5294 α₁ β₁ h_step_20242 Λ hI
  classical
  have hΛ : 0 ≤ Λ := hI.nonneg
  have h_step_41516 : AuxNs6769 a N aux_sym_5294 := hI.form
  have aux_sym_4071 : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hI.size
  have aux_sym_3145 := hI.lead
  have h_step_9309 := hI.data
  have h_step_45747 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ := hI.small.1
  have h_step_38914 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ := hI.small.2.1
  have aux_sym_446 : ∀ m, Real.log (max 1 (house ((h_step_20242.coeff m : 𝓞 F) : F))) ≤ Λ := hI.small.2.2
  have h_step_18950 : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have h_step_47238 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)) =
      aux_sym_81 (aux_sym_5294.map (MvPolynomial.map f)) (derivative (aux_sym_5294.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [aux_lem_6817 (𝓞 F) K f aux_sym_5294 (derivative aux_sym_5294) h_step_41516.monic, Polynomial.derivative_map]
    rfl
  have h_step_40766 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)) =
      aux_sym_81 (aux_sym_5294.map (MvPolynomial.map f)) (aux_sym_9992 (aux_sym_5294.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f h_step_20242)) := by
    intro K _ f
    rw [aux_lem_6817 (𝓞 F) K f aux_sym_5294 _ h_step_41516.monic, mvpoly_of_ring_hom_lem_6]
    rfl
  have h_step_4153 := h_step_47238 F (algebraMap (𝓞 F) F)
  have h_step_48871 := h_step_40766 F (algebraMap (𝓞 F) F)
  have h_step_55082 := aux_lem_19187 h_step_9309.form
  have h_step_44859 := aux_lem_15506 h_step_9309.form h_step_9309.a1 h_step_9309.aux_sym_6910 (α₁ : F) (β₁ : F)
  rw [hD] at h_step_55082
  rw [he] at h_step_44859
  have h_step_23897 : (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)).IsHomogeneous D :=
    of_mvpoly_ring_hom_lem_16 h_step_18950 (by rw [h_step_4153]; exact h_step_55082)
  have h_step_48594 : (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)).IsHomogeneous e :=
    of_mvpoly_ring_hom_lem_16 h_step_18950 (by rw [h_step_48871]; exact h_step_44859)
  have h_step_730 : h_step_20242.IsHomogeneous (a - 1) := of_mvpoly_ring_hom_lem_16 h_step_18950 h_step_9309.aux_sym_6910
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have h_step_14704 : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have h_step_26407 : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := aux_sym_4071 i m
    linarith
  have h_step_35226 := log_coeff_le_of_mvpoly_lem_10 (H := derivative aux_sym_5294) h_step_14704 h_step_41516
    ((Polynomial.natDegree_derivative_le aux_sym_5294).trans (by rw [h_step_41516.deg]; omega))
    (mvpoly_coeff_le_lem_27 h_step_41516) h_step_26407
    (fun i m => by have := log_coeff_le_of_mvpoly_lem_6 h_step_41516 hΛ aux_sym_4071 i m; linarith)
  have h_step_34249 := log_coeff_le_of_mvpoly_lem_10 (H := mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242) h_step_14704 h_step_41516
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => coeff_eq_zero_of_mvpoly_lem_6 h_step_41516 hi.le)
    (fun i => (coeff_of_mvpoly_lem_14 h_step_41516 h_step_9309.a1 h_step_730 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    h_step_26407 (fun i m => by have := log_coeff_le_of_mvpoly_lem h_step_41516 h_step_9309.a1 h_step_730 hΛ aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446 i m; linarith)
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  set l : ℝ := N * (N + 2) * (Q + L) with hl
  have h_step_17229 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((aux_sym_3584 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeff_eq_of_mvpoly_lem_75 hP k
    rw [hm]
    exact hb m
  set A := matrixCoeffDef_5 e D (aux_sym_3584 (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))) (aux_sym_3584 (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)))
    with hA
  have h_step_51502 : ∀ i j, aux_sym_2211 (A i j) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, matrixCoeffDef_5, Matrix.of_apply, polyDef_186, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_step_23897 h_step_35226 _
      · exact (log_eq_zero_lem_5 (F := F)).trans_le h_step_17229
    | right j =>
      simp only [hA, matrixCoeffDef_5, Matrix.of_apply, polyDef_186, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ h_step_48594 h_step_34249 _
      · exact (log_eq_zero_lem_5 (F := F)).trans_le h_step_17229
  obtain ⟨E₁, h_step_20940, h_step_45851, h_step_50285⟩ := aux_lem_28738 F (e + D) (e + D) A l h_step_17229 h_step_51502
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (aux_sym_3584 (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))).coeff D
    with hA₀
  obtain ⟨E₂, h_step_26162, h_step_40999, h_step_11561⟩ := aux_lem_28738 F 1 1 A₀ l h_step_17229 (fun _ _ => hentry _ _ h_step_23897 h_step_35226 D)
  refine ⟨E₁ * E₂, mul_ne_zero h_step_20940 h_step_26162, ?_, ?_⟩
  · exact (log_le_lem_130 E₁ E₂).trans (le_of_log_lem_38 he hD hΛ rfl rfl rfl h_step_45851 h_step_40999)
  ·
    intro p _ σ h_step_43532 _ h h_step_23650 h_step_269
    set φp : 𝓞 F →+* aux_sym_7932 p := aux_decl_983.comp σ with h_step_7634
    have hu : IsUnit (φp (E₁ * E₂)) := h_step_43532.map aux_decl_983
    rw [map_mul, IsUnit.mul_iff] at hu
    have h_step_11928 : φp E₁ ≠ 0 := hu.1.ne_zero
    have h_step_30445 : φp E₂ ≠ 0 := hu.2.ne_zero
    have h_step_23599 := mvpoly_eq_of_witt_number_field_lem_2 σ aux_sym_5294
    have h_step_49276 : MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)) =
        aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)) := by
      rw [h_step_23599]
      exact h_step_47238 (aux_sym_7932 p) φp
    have h_step_49419 : MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)) = aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)
        (aux_sym_9992 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (aux_decl_983 (σ α₁)) (aux_decl_983 (σ β₁)) (h_step_20242.map (aux_decl_983.comp σ))) := by
      rw [h_step_23599]
      exact h_step_40766 (aux_sym_7932 p) φp
    rw [← h_step_49276] at h_step_23650
    rw [← h_step_49419] at h_step_269
    have h_step_17678 := h_step_23897.map φp
    have h_step_34013 := h_step_48594.map φp
    have h_step_9614 : algebraMap (𝓞 F) F ((aux_sym_3584 (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, mvpoly_eq_of_ring_hom_lem_14, h_step_4153, ← mvpoly_coeff_eq_lem_21 h_step_55082]
      exact aux_sym_3145
    have h_step_43323 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))) ≠ 0 := by
      rw [mvpoly_coeff_eq_lem_21 h_step_17678, ← mvpoly_eq_of_ring_hom_lem_14, Polynomial.coeff_map]
      intro h0
      have hr := h_step_11561 (aux_sym_7932 p) φp h_step_30445
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using h_step_9614)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have aux_sym_6640 := mvpoly_poly_le_of_eval_lem h_step_17678 h_step_43323 h_step_23650
    have h_step_41902 : aux_sym_3584 (MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))) ≠ 0 := by
      intro h0
      apply h_step_43323
      rw [mvpoly_coeff_eq_lem_21 h_step_17678, h0, Polynomial.coeff_zero]
    have hD1 := poly_le_lem_53 (e := e) ((poly_le_of_mvpoly_lem_2 _).trans h_step_17678.totalDegree_le) h_step_41902
      ((poly_le_of_mvpoly_lem_2 _).trans h_step_34013.totalDegree_le) (map_dvd aux_sym_3584 h_step_23650) (map_dvd aux_sym_3584 h_step_269)
    have h_step_35244 : A.map φp = matrixCoeffDef_5 e D (aux_sym_3584 (MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294))))
        (aux_sym_3584 (MvPolynomial.map φp (mvpolyNormDef_2 aux_sym_5294 (mvpolyDef_147 aux_sym_5294 α₁ β₁ h_step_20242)))) := by
      rw [hA, eq_of_poly_ring_hom_lem_53, mvpoly_eq_of_ring_hom_lem_14, mvpoly_eq_of_ring_hom_lem_14]
    have hAF : A.map (algebraMap (𝓞 F) F) = matrixCoeffDef_5 e D
        (aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))))
        (aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (aux_sym_9992 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, eq_of_poly_ring_hom_lem_53, mvpoly_eq_of_ring_hom_lem_14, mvpoly_eq_of_ring_hom_lem_14, h_step_4153, h_step_48871]
    have hcF : (aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)))).coeff D ≠ 0 := by
      rw [← mvpoly_coeff_eq_lem_21 h_step_55082]
      exact aux_sym_3145
    have h_step_44505 : (aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((poly_le_of_mvpoly_lem_2 _).trans h_step_55082.totalDegree_le) hcF
    have h_step_9508 : aux_sym_3584 (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have aux_sym_8433 := poly_le_lem_86 (e := e) h_step_44505 h_step_9508 ((poly_le_of_mvpoly_lem_2 _).trans h_step_44859.totalDegree_le)
    have hC := poly_lt_of_mvpoly_lem_3 h_step_55082 h_step_44859 h_step_9309.R h_step_9508
    have hrank := h_step_50285 (aux_sym_7932 p) φp h_step_11928
    rw [h_step_35244, hAF] at hrank
    omega

end aux_sym_5167.aux_sym_10058
