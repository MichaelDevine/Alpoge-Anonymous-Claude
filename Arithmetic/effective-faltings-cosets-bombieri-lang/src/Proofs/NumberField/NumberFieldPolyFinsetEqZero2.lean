module
public import Proofs.NumberField.NumberFieldPolyRingHom11
public import Proofs.NumberField.NumberFieldPlaceIdealEq9

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3904

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem poly_card_eq_zero_lem [DecidableEq F] {n : ℕ} {P : F[X]} (hP : P ≠ 0)
    {v : Fin n → F} (aux_sym_6589 : Function.Injective v) :
    (Finset.univ.filter fun i ↦ P.eval (v i) = 0).card ≤ P.natDegree := by
  rw [← Finset.card_image_of_injective _ aux_sym_6589]
  refine card_le_degree_of_subset_roots fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
  exact (mem_roots hP).2 (Finset.mem_filter.1 hi).2

omit [NumberField F] in
private theorem eval_ne_zero_of_poly_lem {P : F[X]} (hP : P ≠ 0)
    (aux_sym_8921 : P.natDegree ≤ 10) {v : Fin 20 → F} (aux_sym_6589 : Function.Injective v) :
    ∃ e : Fin 3 ↪ Fin 20, ∀ k, P.eval (v (e k)) ≠ 0 := by
  classical
  have aux_sym_6647 := poly_card_eq_zero_lem hP aux_sym_6589
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 20))) fun i ↦ P.eval (v i) = 0
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have h_step_18168 : 3 ≤ (Finset.univ.filter fun i ↦ ¬P.eval (v i) = 0).card := by omega
  obtain ⟨t, aux_sym_1270, hcard⟩ := Finset.exists_subset_card_eq h_step_18168
  refine ⟨(t.orderEmbOfFin hcard).toEmbedding, fun k ↦ ?_⟩
  exact (Finset.mem_filter.1 (aux_sym_1270 (t.orderEmbOfFin_mem hcard k))).2

private theorem le_of_eval_lem_2 (aux_sym_5102 : numberFieldPolyCoeffDef_3) {P : F[X]} (hP : P ≠ 0)
    (aux_sym_8921 : P.natDegree ≤ 10) {b : ℕ} (hb : AuxNs3725 b P) {w : F} (hw : P.eval w = 0) :
    ht w ≤ (2 * (10 + 1) * b + 1 : ℕ) := by
  have h := aux_sym_5102 F F P 10 b w hP aux_sym_8921 hb.2 (by rw [coe_aeval_eq_eval]; exact hw)
  exact_mod_cast h

omit [NumberField F] in
private theorem coeff_eq_of_poly_lem_22 {A B : F[X]} (hA : A.natDegree ≤ 1)
    (hB : B.natDegree ≤ 1) (z w : F) :
    aux_sym_9266 A B z w = auxDef_9986 (A.coeff 1) (A.coeff 0) (B.coeff 1) (B.coeff 0) z w := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hA, eq_X_add_C_of_natDegree_le_one hB]
  simp only [aux_sym_9266, auxDef_9986, eval_add, eval_mul, eval_C, eval_X]
  ring

private theorem aux_le_lem_7759 {G : ℕ → ℕ} (h : aux_sym_8606 G) (g : ℕ) :
    G^[2] g ≤ G^[5] g ∧ G^[4] g ≤ G^[5] g ∧ 2 * (10 + 1) * G^[3] g + 1 ≤ G^[5] g := by
  have h₃ : 1000 ≤ G^[3] g := h.up (h.aux_le_lem_4309 g) (by norm_num)
  have h₄ : 2 * (10 + 1) * G^[3] g ≤ G^[4] g := h.aux_sym_351 (by omega) le_rfl
  have h₁ : 1 ≤ G^[4] g := h.up (show 1 ≤ G^[3] g by omega) (by norm_num)
  exact ⟨h.aux_sym_3857 (by norm_num) le_rfl, h.aux_sym_3857 (by norm_num) le_rfl, h.aux_sym_266 h₄ h₁⟩

theorem aux_lem_28775 : auxDef_10790 := by
  classical
  intro G G' hG aux_sym_5102 hint h_step_25907 hquot aux_sym_2075 h_step_26664 g F _ _ τ T p hF hT hp hpT hpg
  have h_step_47354 : g ≤ G g := (hG.1.aux_sym_117 g).le
  have h_step_35702 : G g ≤ G (G g) := (hG.1.aux_sym_117 _).le
  obtain ⟨hN₂, h_step_31784, aux_sym_3331⟩ := aux_le_lem_7759 hG.1 g
  have h_step_30769 : ∀ i, ht (τ (p i)) ≤ g := fun i ↦ by rw [aux_sym_6345 F τ]; exact hpg i
  have h_step_35740 : Function.Injective fun i ↦ τ (p i) := τ.injective.comp hp
  obtain ⟨A, B, hAB, aux_sym_1012, h_step_14542, h_step_51502, h_step_16121, hL⟩ := hint g F p (fun i ↦ τ (p i)) hpg h_step_30769
  have hA : A ≠ 0 := by
    rintro rfl
    have hB := hAB.resolve_left (not_not.2 rfl)
    have h := poly_card_eq_zero_lem hB h_step_35740
    rw [Finset.filter_true_of_mem fun i _ ↦ by simpa [aux_sym_9266] using hL i,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨A', B', hAD, hBD, hunit⟩ := extract_gcd A B
  have h_step_48837 : (gcd A B).Monic := by
    rw [← normalize_gcd]
    exact monic_normalize fun h ↦ hA ((gcd_eq_zero_iff A B).1 h).1
  have hcop : IsCoprime A' B' := (gcd_isUnit_iff_isRelPrime.1 hunit).isCoprime
  generalize gcd A B = D at hAD hBD h_step_48837
  subst hAD hBD
  obtain ⟨hD0, h_step_17786⟩ := mul_ne_zero_iff.1 hA
  have h_step_23445 : D.natDegree + A'.natDegree ≤ 10 := by rw [← natDegree_mul hD0 h_step_17786]; exact aux_sym_1012
  have h_step_46571 : AuxNs3725 (G^[2] g) D := aux_sym_2075 (G g) F _ D hA h_step_51502 h_step_48837 (dvd_mul_right D A')
  have h_step_3319 : AuxNs3725 (G^[3] g) A' := h_step_26664 (G^[2] g) F D A' hD0 h_step_46571 (h_step_51502.mono h_step_35702)
  have h_step_42682 : AuxNs3725 (G^[3] g) B' := h_step_26664 (G^[2] g) F D B' hD0 h_step_46571 (h_step_16121.mono h_step_35702)
  have hfac : ∀ z w, aux_sym_9266 (D * A') (D * B') z w = D.eval w * aux_sym_9266 A' B' z w := by
    intro z w
    simp only [aux_sym_9266, eval_mul]
    ring
  have hcast : ((G^[5] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hG.le le_rfl (by norm_num)
  have hoff : ∀ z ∈ T, aux_sym_9266 (D * A') (D * B') z (τ z) ≠ 0 → ht z ≤ G^[5] g := by
    intro z hz h_step_51729
    refine (h_step_25907 (G g) F τ T p _ _ (hF.mono h_step_47354) hT hp hpT
      (fun i ↦ (hpg i).trans (by exact_mod_cast h_step_47354)) aux_sym_1012 h_step_14542 h_step_51502 h_step_16121 hL z hz h_step_51729).trans ?_
    exact_mod_cast hN₂
  have h_step_55135 : ∀ {P : F[X]} (z : F), P ≠ 0 → P.natDegree ≤ 10 → AuxNs3725 (G^[3] g) P →
      P.eval (τ z) = 0 → ht z ≤ G^[5] g := by
    intro P z hP aux_sym_8921 hPb hz
    rw [← aux_sym_6345 F τ z]
    exact (le_of_eval_lem_2 aux_sym_5102 hP aux_sym_8921 hPb hz).trans (by exact_mod_cast aux_sym_3331)
  have h_step_37322 : AuxNs3725 (G^[3] g) D := h_step_46571.mono (hG.1.aux_sym_117 _).le
  by_cases aux_sym_8921 : A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1
  · right
    refine ⟨A'.coeff 1, A'.coeff 0, B'.coeff 1, B'.coeff 0, ?_, ?_, fun z hz hc ↦ ?_⟩
    · by_contra h
      simp only [ne_eq, not_or, not_not] at h
      apply h_step_17786
      rw [eq_X_add_C_of_natDegree_le_one aux_sym_8921.1, h.1, h.2.1]
      simp
    · obtain ⟨e, he⟩ := eval_ne_zero_of_poly_lem hD0 (by omega) h_step_35740
      refine ⟨e, fun k ↦ ?_⟩
      have h := hL (e k)
      rw [hfac, coeff_eq_of_poly_lem_22 aux_sym_8921.1 aux_sym_8921.2] at h
      exact (mul_eq_zero.1 h).resolve_left (he k)
    · refine le_trans ?_ hcast
      by_cases h_step_51729 : aux_sym_9266 (D * A') (D * B') z (τ z) = 0
      · rw [hfac, coeff_eq_of_poly_lem_22 aux_sym_8921.1 aux_sym_8921.2] at h_step_51729
        exact h_step_55135 z hD0 (by omega) h_step_37322 ((mul_eq_zero.1 h_step_51729).resolve_right hc)
      · exact hoff z hz h_step_51729
  · left
    intro z hz
    refine le_trans ?_ hcast
    by_cases h_step_51729 : aux_sym_9266 (D * A') (D * B') z (τ z) = 0
    swap
    · exact hoff z hz h_step_51729
    rw [hfac] at h_step_51729
    by_cases hDz : D.eval (τ z) = 0
    · exact h_step_55135 z hD0 (by omega) h_step_37322 hDz
    by_cases h_step_15700 : A'.eval (τ z) = 0
    · exact h_step_55135 z h_step_17786 (by omega) h_step_3319 h_step_15700
    have hL' := (mul_eq_zero.1 h_step_51729).resolve_left hDz
    have hq := hquot (G^[3] g) F A' B' h_step_3319 h_step_42682 hcop (τ z) h_step_15700
    have h_step_50983 : B'.eval (τ z) / A'.eval (τ z) = -z := by
      rw [div_eq_iff h_step_15700]
      simp only [aux_sym_9266] at hL'
      linear_combination hL'
    rw [h_step_50983, aux_sym_1665, aux_sym_6345 F τ] at hq
    have h2 : 2 ≤ max A'.natDegree B'.natDegree :=
      (not_and_or.1 aux_sym_8921).elim (fun h ↦ le_max_of_le_left (by omega))
        fun h ↦ le_max_of_le_right (by omega)
    have h2' : (2 : ℝ) * ht z ≤ (max A'.natDegree B'.natDegree : ℕ) * ht z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (aux_sym_6339 z)
    have h4 : ((G (G^[3] g) : ℕ) : ℝ) ≤ G^[5] g := by exact_mod_cast h_step_31784
    linarith

end AuxNs3019.AuxNs1893
