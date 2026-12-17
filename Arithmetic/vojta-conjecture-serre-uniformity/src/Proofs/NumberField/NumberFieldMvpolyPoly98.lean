import Proofs.NumberField.NumberFieldFinrankLog39
import Proofs.NumberField.NumberFieldMvpolyPoly101

namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349
open aux_sym_10058

theorem of_number_field_mvpoly_lem_20 {cd cp : ℕ → ℕ → ℕ} {B : ℕ} (hD : auxDef_5118 cd) (hS : numberFieldMvpolyRingHomDef_15 cp)
    (hA : wittPrimeDef_9) {a N : ℕ} {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * fieldTermInternal F ≤ J → auxDef_7476 F (Fin 5) (Fin 2) 2 1 (aux_sym_1615 a N) B J) (ha : 1 ≤ a) (hN : 2 ≤ N)
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} {Λ L h : ℝ} {m₀ : 𝓞 F}
    {z : Fin 5 → 𝓞 F} (hID : MvpolyAlgHomCoeffStruct a N Λ G α β lam) (hΛ : Λ ≤ L) (aux_sym_9303 : 1 ≤ L)
    (h_step_26073 : AuxNs6790 a N L G h m₀ z)
    (hh : 4 * ((aux_sym_1615 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1)) * L ≤ h)
    (h_step_16030 : B * fieldTermInternal F ≤ 2 * h) : False := by
  have aux_sym_1930 := aux_le_lem_7265 a N
  have h_step_35499 : 16 * a ≤ aux_sym_1615 a N := by
    have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold aux_sym_1615
    nlinarith
  have hwk : a * N ^ 2 + 1 ≤ aux_sym_1615 a N := by
    have h1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) a
    unfold aux_sym_1615
    nlinarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (cd a N : ℝ) + cp a N := by positivity
  obtain ⟨aux_sym_5952, h_step_56133, h_step_27164, hca, hγ, h_step_19980⟩ := aux_le_lem_3654 (w := a * N ^ 2 + 1) (h := h) (L := L)
    (B := (B : ℝ)) (D := (cd a N : ℝ) + cp a N) ha h_step_35499 aux_sym_1930 hwk hB0 hD0 aux_sym_9303 hh
  obtain ⟨J, h_step_27322⟩ : ∃ J : ℝ, J = 8 * a * h := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h + L) / J := ⟨_, rfl⟩
  rw [← h_step_27322] at aux_sym_5952 h_step_27164 h_step_19980 hca hγ
  rw [← hc] at hca hγ
  have hc0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) aux_sym_5952.le
  have h_step_15598 : c * J = h + L := by rw [hc]; exact div_mul_cancel₀ _ aux_sym_5952.ne'
  have h_step_4841 : B * fieldTermInternal F ≤ J := by
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have aux_sym_8602 : 0 ≤ h := by linarith
    rw [h_step_27322]
    nlinarith
  obtain ⟨E₁, h_step_20940, h_step_17071, h_step_32901⟩ := hD a N F G α β lam Λ hID
  obtain ⟨E₂, h_step_26162, h_step_32463, h_step_26940⟩ := hS a N F G L h m₀ z (hID.toAuxStruct30.mono hΛ) h_step_26073
  have h_step_9538 := hC J h_step_4841
  have hz : ∀ l, aux_sym_2211 (z l) ≤ c * wt a l * J ∧ c * wt a l ≤ 1 / 4 := fun l => by
    refine ⟨?_, ?_⟩
    · calc aux_sym_2211 (z l) ≤ wt a l * (h + L) := h_step_26073.size l
        _ = c * wt a l * J := by rw [← h_step_15598]; ring
    · have := mul_le_mul_of_nonneg_left (aux_sym_6537 ha l) hc0
      linarith
  have hρ : ∀ i, numberFieldMvpolyCoeffDef_7 (aux_sym_1615 a N) B J (aux_sym_7793 G m₀ i) ∧ MvPolynomial.eval z (aux_sym_7793 G m₀ i) = 0 :=
    fun i => ⟨⟨(h_step_26073.rel i).1, fun m => le_trans (mul_le_mul_of_nonneg_left ((h_step_26073.rel i).2.1 m) hB0) h_step_27164⟩,
      (h_step_26073.rel i).2.2⟩
  have h_step_12597 : ∀ j < 1, (fun _ => aux_decl_457 a N + 1) j ≤ aux_sym_1615 a N ∧ z ((fun _ => (0 : Fin 5)) j) ≠ 0 ∧
      0 ≤ (fun _ => c * aux_decl_457 a N) j ∧ (fun _ => c * aux_decl_457 a N) j + 1 / (aux_sym_1615 a N : ℝ) ≤
        ((fun _ => aux_decl_457 a N + 1) j : ℕ) * (aux_sym_4393 (z ((fun _ => (0 : Fin 5)) j)) / J) := fun j _ => by
    refine ⟨aux_sym_1930, h_step_26073.ne.2, by positivity, le_trans hγ ?_⟩
    gcongr
    exact h_step_26073.norm
  have hMk : aux_sym_4393 (E₁ * E₂) ≤ aux_sym_1615 a N * J := by
    have h1 := aux_le_lem_10065 (E₁ * E₂)
    have h2 := aux_sym_5167.F.NumberFieldFinrankNs4.aux_lem_4545 E₁ E₂
    have h4 : 1 + Λ ≤ 1 + L := by linarith
    have h3 : (cd a N : ℝ) * (1 + Λ) ≤ cd a N * (1 + L) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    push_cast at h_step_19980 h_step_32463
    linarith
  obtain ⟨p, hp, σ, hu, hkp, h_step_12634⟩ := h_step_9538 z (aux_sym_7793 G m₀) (fun _ => 0) (fun _ => aux_decl_457 a N + 1)
    (fun l => c * wt a l) (fun _ => c * aux_decl_457 a N) (E₁ * E₂) hz hρ h_step_12597 (mul_ne_zero h_step_20940 h_step_26162) hMk
  rw [map_mul, IsUnit.mul_iff] at hu
  have h_step_41128 := h_step_32901 p σ hu.1 hkp
  obtain ⟨h_step_41516, aux_sym_3145, hxz, hx0, hm0⟩ := h_step_26940 p σ hu.2
  obtain ⟨Q, h_step_8187, h_step_37359, h_step_56023, h_step_42869⟩ := hA a N p hkp (G.map (MvPolynomial.map σ)) (σ m₀) (fun l => σ (z l))
    _ _ _ h_step_41516 h_step_41128 aux_sym_3145 hxz hx0 hm0 fun q => mvpoly_eval_eq_zero_of_ring_hom_lem σ m₀ z q (h_step_26073.rel q).2.2
  apply h_step_42869
  apply h_step_12634 Q
  simp only [aux_lem_14912] at h_step_56023
  exact mem_of_witt_mvpoly_lem_7 h_step_8187 (aux_mem_lem_2226 hc0 h_step_37359) h_step_56023

theorem aux_le_lem_8939 {cm aux_sym_8218 cd cp : ℕ → ℕ → ℕ} {B a N : ℕ} (hM : numberFieldPlaceMvpolyDef_35 cm) (hQ : aux_decl_720 aux_sym_8218)
    (hD : auxDef_5118 cd) (hS : numberFieldMvpolyRingHomDef_15 cp) (hA : wittPrimeDef_9) {F : Type} [Field F] [NumberField F]
    (hC : ∀ J : ℝ, B * fieldTermInternal F ≤ J → auxDef_7476 F (Fin 5) (Fin 2) 2 1 (aux_sym_1615 a N) B J) {G : (AuxStruct153 F)[X]} {α β : F}
    {lam : AuxStruct153 F} (h_step_10988 : AuxStruct29 a N G α β lam) {s t : F} (hst : G.eval₂ (MvPolynomial.eval ![1, t]) s = 0) :
    aux_sym_4157.ht t ≤ aux_sym_3671 cm aux_sym_8218 cd cp (fun _ => B) a N * (numberFieldDef_65 G α β lam + fieldTermInternal F) := by
  by_contra hlt
  rw [not_le, mul_add] at hlt
  have h_step_45680 := aux_le_lem_1374 a N
  have hBC : B + 1 ≤ aux_sym_3671 cm aux_sym_8218 cd cp (fun _ => B) a N := by
    unfold aux_sym_10058.aux_sym_3671
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hfe := (aux_le_lem_6563 (F := F))
  have h_step_53698 := aux_le_lem_3711 G α β lam
  obtain ⟨X, hX⟩ : ∃ X, X = numberFieldDef_65 G α β lam + aux_sym_7889 F := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ((aux_sym_8218 a N : ℝ) + 1) * ((cm a N : ℝ) + 1) * X := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (aux_sym_1615 a N : ℝ) * ((cd a N : ℝ) + cp a N + 1) * ((B : ℝ) + 1) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by linarith
  have aux_sym_7610 : (0 : ℝ) ≤ cm a N := Nat.cast_nonneg _
  have h_step_9736 : (0 : ℝ) ≤ aux_sym_8218 a N := Nat.cast_nonneg _
  have aux_sym_9303 : 1 ≤ L := by
    rw [hL]
    have : (1 : ℝ) ≤ ((aux_sym_8218 a N : ℝ) + 1) * ((cm a N : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith
  have hP1 : 1 ≤ P := by
    rw [hP]
    have h1 : (5 : ℝ) ≤ aux_sym_1615 a N := by exact_mod_cast h_step_45680
    have h2 : (1 : ℝ) ≤ (cd a N : ℝ) + cp a N + 1 := by
      have := (Nat.cast_nonneg (cd a N) : (0 : ℝ) ≤ _)
      have := (Nat.cast_nonneg (cp a N) : (0 : ℝ) ≤ _)
      linarith
    have h3 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ _)]
    have h4 := one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ aux_sym_1615 a N) h2
    exact one_le_mul_of_one_le_of_one_le h4 h3
  have h_step_16735 : (cm a N : ℝ) * X ≤ L := by
    rw [hL]
    nlinarith
  have h_step_436 : (aux_sym_8218 a N : ℝ) * ((cm a N : ℝ) * X + aux_sym_7889 F) ≤ L := by
    rw [hL]
    have : aux_sym_7889 F ≤ X := by linarith
    nlinarith
  have hCX : (aux_sym_3671 cm aux_sym_8218 cd cp (fun _ => B) a N : ℝ) * X = 8 * P * L := by
    rw [hP, hL]
    unfold aux_sym_10058.aux_sym_3671
    push_cast
    ring
  have h_step_21038 : (aux_sym_3671 cm aux_sym_8218 cd cp (fun _ => B) a N : ℝ) * aux_sym_7889 F ≤ aux_sym_3671 cm aux_sym_8218 cd cp (fun _ => B) a N * fieldTermInternal F :=
    mul_le_mul_of_nonneg_left (le_of_number_field_lem_14 F) (Nat.cast_nonneg _)
  have aux_sym_9176 : (0 : ℝ) ≤ aux_sym_3671 cm aux_sym_8218 cd cp (fun _ => B) a N := Nat.cast_nonneg _
  have h_step_16506 : (0 : ℝ) ≤ aux_sym_3671 cm aux_sym_8218 cd cp (fun _ => B) a N * numberFieldDef_65 G α β lam := mul_nonneg aux_sym_9176 h_step_53698
  have h_step_34892 : 8 * P * L < aux_sym_4157.ht t := by
    rw [← hCX, hX, mul_add]
    linarith
  have h_step_35806 : aux_sym_3671 cm aux_sym_8218 cd cp (fun _ => B) a N * fieldTermInternal F < aux_sym_4157.ht t := by linarith
  have hPL : L ≤ P * L := le_mul_of_one_le_left (by linarith) hP1
  rcases hM a N F G α β lam ((cm a N : ℝ) * X) h_step_10988 (by rw [hX]) s t hst with
    aux_sym_4595 | ⟨G', α', β', h_step_53604, s', t', hID, hres, hst', h_step_43670, hinf⟩
  · linarith
  obtain ⟨m₀, z, h_step_26073⟩ := hQ a N F G' s' t' ((cm a N : ℝ) * X) h_step_10988.a1 h_step_10988.N2 hID.toAuxStruct30 hres hst' hinf
  have h_step_45716 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (le_trans (Nat.le_succ _) hBC))
    (zero_le_one.trans (hfe.trans (le_of_number_field_lem_14 F)))
  exact of_number_field_mvpoly_lem_20 hD hS hA hC h_step_10988.a1 h_step_10988.N2 hID h_step_16735 aux_sym_9303 (h_step_26073.mono h_step_436)
    (by rw [← hP]; linarith) (by linarith)

end aux_sym_5167.AuxNs4750.AuxNs3829
