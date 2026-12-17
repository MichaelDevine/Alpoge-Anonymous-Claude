import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.Derivation.DerivationMvpolyMatrixLe3

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField Module Matrix aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_349
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_4157 (ht)
open Fintype (card)

namespace AuxNs1850

theorem aux_lem_2953 {σ : Type} {g X : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : aux_sym_388 g P) :
    aux_sym_270 X g P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hX g)⟩

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs4315 g q)
    (hg : g ≤ g') : AuxNs4315 g' q :=
  ⟨h.1.trans hg, fun k => aux_sym_6714 (h.2 k) hg⟩

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : aux_sym_6190 e t) (he : e ≤ e') :
    aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb he, hz⟩

theorem of_mvpoly_lem_436 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g g' : ℕ} (h : 𝒮.AuxNs32 ρ g) (hg : g ≤ g') : 𝒮.AuxNs32 ρ g' :=
  ⟨h.1.trans hg, of_mvpoly_poly_lem_7 h.2.1 hg, of_mvpoly_poly_lem_7 h.2.2.1 hg,
    fun l => of_mvpoly_poly_lem_7 (h.2.2.2.1 l) hg, fun i => aux_sym_6714 (h.2.2.2.2 i) hg⟩

theorem of_mvpoly_lem_370 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (h : 𝒮.AuxNs32 0 g) (hρ : ∀ i, aux_sym_388 g (ρ i)) : 𝒮.AuxNs32 ρ g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hρ⟩

theorem eq_of_mvpoly_lem_109 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (rename E P) = mvpolyCoeffSumDef_18 P := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem of_mvpoly_lem_136 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_270 X b P) :
    aux_sym_270 X b (rename E P) := by
  refine ⟨?_, (eq_of_mvpoly_lem_109 E P).le.trans h.2⟩
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]
  exact h.1

theorem aux_lem_7892 {F ι : Type} [Field F] {s r : ℕ} {x : ι → F} {A : Matrix (Fin s) ι F}
    {ν : Matrix (Fin r) ι F} {q q' : F → Prop} (h : AuxNs143 x A ν q) (hq : ∀ t, q t → q' t) : AuxNs143 x A ν q' := by
  obtain ⟨B, hB, aux_sym_6589⟩ := h
  exact ⟨B, hB, fun b y hy l => hq _ (aux_sym_6589 b y hy l)⟩

theorem of_number_field_matrix_lem_6 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ} {x : σ ⊕ ι → F}
    {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Λ Λ' : ℝ} (h : placeMatrixExpDef x V A Λ) (hΛ : Λ ≤ Λ') :
    placeMatrixExpDef x V A Λ' := by
  obtain ⟨r, Γ, m, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, Γ, m, h1, h2, h3.trans hΛ, h4,
    fun w => aux_lem_7892 (h5 w) fun t ht => ht.trans (Real.exp_le_exp.2 hΛ)⟩

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_le_lem_8956 (n : ℕ) : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have := Nat.one_le_two_pow (n := n)
  omega

theorem aux_le_lem_3475 (g : ℕ) : 2 + g ^ 2 ≤ 2 ^ (2 * g + 2) := by
  have h1 : g ^ 2 ≤ 2 ^ (2 * g) := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * g) := by rw [← pow_mul, mul_comm]
  have h2 := Nat.one_le_two_pow (n := 2 * g)
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

theorem aux_le_lem_623 {n g Q S : ℕ} (hn : n ≤ Q) (hg : g ≤ Q) (h_step_22712 : 8 * Q + 14 ≤ S) :
    3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) ≤ 2 ^ S := by
  calc 3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2))
      ≤ 2 ^ 2 * (2 ^ (n + 2)) ^ 5 * (2 ^ n * 2 ^ (2 * g + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (aux_le_lem_8956 n) 5))
          (Nat.mul_le_mul le_rfl (aux_le_lem_3475 g))
    _ = 2 ^ (2 + (n + 2) * 5 + (n + (2 * g + 2))) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_sum_le_of_card_lem {n g Q S X : ℕ} (hX : 2 ≤ X) (hn : n ≤ Q) (hg : g ≤ Q) (h_step_22712 : 8 * Q + 14 ≤ S) {γ : Type}
    [Fintype γ] (hγ : card γ ≤ g) (h : γ → ℝ) (hh : ∀ k, h k ≤ g * Real.log X) :
    3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k)) ≤ 2 ^ S * Real.log X := by
  have aux_sym_5417 : (1 : ℝ) / 2 ≤ Real.log X :=
    (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hsum : ∑ k, h k ≤ g * (g * Real.log X) := by
    calc ∑ k, h k ≤ ∑ _k : γ, (g * Real.log X) := Finset.sum_le_sum fun k _ => hh k
      _ = card γ * (g * Real.log X) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * Real.log X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by positivity)
  have h1 : 1 + ∑ k, h k ≤ ((2 + g ^ 2 : ℕ) : ℝ) * Real.log X := by push_cast; nlinarith
  have aux_sym_1276 : ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
    exact_mod_cast aux_le_lem_623 hn hg h_step_22712
  calc 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k))
      ≤ 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (((2 + g ^ 2 : ℕ) : ℝ) * Real.log X)) := by gcongr
    _ = ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) * Real.log X := by push_cast; ring
    _ ≤ ((2 ^ S : ℕ) : ℝ) * Real.log X := by gcongr
    _ = 2 ^ S * Real.log X := by push_cast; ring

theorem aux_le_lem_1643 (hF : auxDef_8382) (a L : ℕ) :
    (aux_sym_6031 ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L + aux_sym_4185 a 1 + 2 * aux_sym_4185 a 2)) ≤
      size (L + aux_sym_4185 a 1 + 3 * aux_sym_4185 a 2) := by
  have h0 := (hF ((a + 1) ^ (a + 1))).2.1 (9 ^ 5) (size (L + aux_sym_4185 a 1 + 2 * aux_sym_4185 a 2))
  refine h0.trans ?_
  clear h0
  generalize hi : 9 ^ 5 = i
  have hi' : i = 59049 := by rw [← hi]; norm_num
  subst hi'
  generalize hM : L + aux_sym_4185 a 1 + 2 * aux_sym_4185 a 2 = M
  have aux_sym_514 : aux_sym_4185 a 2 = 1000000 * ((a + 1) * (a + 1)) := by simp only [aux_sym_4185]; ring
  have hL2 : L + aux_sym_4185 a 1 + 3 * aux_sym_4185 a 2 = M + aux_sym_4185 a 2 := by omega
  rw [hL2]
  generalize hb : a + 1 = b at aux_sym_514 ⊢
  generalize hB : b * b = B at aux_sym_514
  have hb1 : 1 ≤ b := by omega
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.mul_pos hb1 hb1
  have h_step_51704 : b ^ b ≤ 2 ^ B := by
    calc b ^ b ≤ (2 ^ b) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
      _ = 2 ^ B := by rw [← pow_mul, hB]
  have h_step_18645 : B + 1 ≤ 2 ^ M := by
    have h4 : B + 1 ≤ M := by omega
    exact h4.trans (Nat.lt_two_pow_self (n := M)).le
  have hsize : b ^ b + 2 ≤ size M := by
    have h2 : 2 ^ B + 2 ≤ 2 ^ (B + 1) := by
      have h5 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB1
      rw [pow_succ]; rw [pow_one] at h5; omega
    exact (Nat.add_le_add_right h_step_51704 2).trans (h2.trans (Nat.pow_le_pow_right (by norm_num) h_step_18645))
  have hsum : b ^ b + size M + 2 ≤ 2 ^ 2 ^ (M + 1) := by
    have h3 : 2 ^ 2 ^ (M + 1) = size M * size M := by
      unfold size; rw [pow_succ, pow_mul, sq]
    rw [h3]
    have := aux_le_lem_3984 M
    nlinarith
  have hE : (b ^ b + 11) ^ (2 * 59049) ≤ 2 ^ ((B + 4) * (2 * 59049)) := by
    have aux_sym_10106 : b ^ b + 11 ≤ 2 ^ (B + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
      have := Nat.one_le_two_pow (n := B)
      omega
    exact (Nat.pow_le_pow_left aux_sym_10106 _).trans (by rw [← pow_mul])
  unfold size
  calc (b ^ b + 2 ^ 2 ^ M + 2) ^ (b ^ b + 11) ^ (2 * 59049)
      ≤ (2 ^ 2 ^ (M + 1)) ^ 2 ^ ((B + 4) * (2 * 59049)) :=
        (Nat.pow_le_pow_left hsum _).trans (Nat.pow_le_pow_right (by positivity) hE)
    _ = 2 ^ 2 ^ (M + 1 + (B + 4) * (2 * 59049)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ (M + aux_sym_4185 a 2) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [aux_sym_514]
        omega

theorem aux_le_lem_10198 (a : ℕ) : aux_sym_4185 a 1 + 3 * aux_sym_4185 a 2 + aux_sym_4185 a 3 + 2 ≤ aux_sym_4185 a 4 ∧ 1 ≤ aux_sym_4185 a 1 := by
  have h1 : 1000 ≤ aux_sym_4185 a 1 := by simp only [aux_sym_4185, pow_one]; omega
  have hk : ∀ k, 1000 * aux_sym_4185 a k ≤ aux_sym_4185 a (k + 1) := fun k => by
    rw [aux_eq_lem_7540]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 2 := hk 1
  have h3 : 1000 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := hk 2
  have h4 : 1000 * aux_sym_4185 a 3 ≤ aux_sym_4185 a 4 := hk 3
  omega

theorem aux_lem_15859 {F σ : Type} [Field F] {r s : ℕ} (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (e : Fin s ↪ σ)
    (x : σ ⊕ Fin r → F) (ξ : σ ⊕ Fin r → 𝒢.K) (h_step_33580 : 𝒢.z.val ∘ ξ = x) (h_step_50772 : ξ ∘ .inl ∘ e = 𝒢.T ∘ j) {X' B : ℕ}
    (hno : ¬ ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ aux_sym_270 X' (size B) H ∧ aeval (x ∘ .inl ∘ e) H = 0)
    {a Y L' k : ℕ} (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L') (hY : 2 ≤ Y) (hYX : Y ≤ X') (hk : L' + aux_sym_4185 a k ≤ B) :
    𝒢.AuxNs1374 a Y L' k := by
  refine ⟨hs, h_step_4123, hY, fun H hH aux_sym_4595 aux_sym_398 => hno ⟨rename j.symm H, ?_, ?_, ?_⟩⟩
  · exact fun h0 => hH (rename_injective _ j.symm.injective (by simpa using h0))
  · exact of_mvpoly_lem_136 j.symm (aux_lem_30828 (by omega) hYX (aux_sym_7553 hk) aux_sym_4595)
  · have h_step_55675 : (x ∘ .inl ∘ e) ∘ j.symm = 𝒢.z.val ∘ 𝒢.T := by
      funext i
      have h1 := congrFun h_step_50772 (j.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      simp only [Function.comp_apply, ← h_step_33580, h1]
    rw [aeval_rename, h_step_55675]
    exact aux_sym_398

end AuxNs1850

open AuxNs1850 in
theorem aux_sym_5840 : AuxNs1850 := by
  intro h_step_26971 _ h_step_17251 h_step_39645 h_step_29745 h_step_17875 h_step_53746 h_step_6948 h_step_21837
  intro F σ _ _ _ _ a X L r s e ρ P x V A hcard h_step_4123 hX hx hρ hT hA h_step_10671 hP S
  obtain ⟨h_step_8279, hc1⟩ := aux_le_lem_10198 a
  have h_step_35766 : card σ + r ≤ a := by omega
  obtain ⟨𝒢, j, ξ, hU, h_step_33580, h_step_50772, h_step_6532, hrows⟩ :=
    h_step_17251 F σ a X L r s e ρ P x V A h_step_35766 h_step_4123 hX hx (fun i => aux_lem_2953 hX (hρ i)) hT hA h_step_10671 hP
  by_cases hrel : ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ aux_sym_270 (X ^ 2 ^ S) S H ∧ aeval (x ∘ .inl ∘ e) H = 0
  · exact Or.inr (Or.inl hrel)
  have aux_sym_7598 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  have hss : 𝒢.s = s := by simpa using (Fintype.card_congr j).symm
  have hsa : 𝒢.s ≤ a := by omega
  have h_step_26865 : X ≤ X ^ 2 ^ S := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos S)) X
  have hX' : 2 ≤ X ^ 2 ^ S := hX.trans h_step_26865
  have ready : ∀ {Y L' k : ℕ}, a ≤ L' → 2 ≤ Y → Y ≤ X ^ 2 ^ S → L' + aux_sym_4185 a k ≤ L + aux_sym_4185 a 4 →
      𝒢.AuxNs1374 a Y L' k :=
    fun h_step_23104 hY hYX hk => aux_lem_15859 𝒢 j e x ξ h_step_33580 h_step_50772 hrel hsa h_step_23104 hY hYX hk
  obtain ⟨L1, aux_sym_9303⟩ : ∃ L1, L1 = L + aux_sym_4185 a 1 := ⟨_, rfl⟩
  have h_step_46920 : 𝒢.AuxNs1374 a X L 3 := ready h_step_4123 hX h_step_26865 (by omega)
  have h_step_15893 : 𝒢.AuxNs1374 a X L1 2 := ready (by omega) hX h_step_26865 (by omega)
  have h_step_7371 : 𝒢.AuxNs1374 a (X ^ 2 ^ S) (L1 + 3 * aux_sym_4185 a 2) 3 := ready (by omega) hX' le_rfl (by omega)
  have aux_sym_8118 : 𝒢.AuxNs220 a X L1 ξ := by rw [aux_sym_9303]; exact hU
  obtain ⟨γ, _, 𝒮, c, ϑ, h_step_40194, hc, aux_sym_4395, hgen, hvalid⟩ := h_step_39645 F σ 𝒢 a X L1 s r e j ξ h_step_15893 aux_sym_8118 h_step_50772
  have hg2 : size (L1 + 2 * aux_sym_4185 a 2) ≤ size (L1 + 3 * aux_sym_4185 a 2) := aux_sym_7553 (by omega)
  have h_step_54353 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h_step_46413 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_step_43214 : Real.log ((X ^ 2 ^ S : ℕ) : ℝ) = 2 ^ S * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_step_19400 : Real.log X ≤ Real.log ((X ^ 2 ^ S : ℕ) : ℝ) :=
    Real.log_le_log h_step_54353 (by exact_mod_cast h_step_26865)
  obtain ⟨hreg, h_step_40667, h_step_44231, h_step_26873⟩ := h_step_29745 F γ σ 𝒢 a (X ^ 2 ^ S) (L1 + 3 * aux_sym_4185 a 2) s r j ξ 𝒮 c ϑ h_step_7371
    (𝒢.aux_lem_209 le_rfl (by omega) h_step_26865 (by omega) aux_sym_8118) (of_mvpoly_lem_436 h_step_40194 hg2)
    (fun k => (hc k).trans (mul_le_mul (by exact_mod_cast hg2) h_step_19400 h_step_46413 (Nat.cast_nonneg _)))
    (𝒢.aux_sym_8761 (by omega) h_step_26865 le_rfl aux_sym_4395) hgen
  have ht' : (x ∘ .inl) ∘ e = 𝒢.z.val ∘ 𝒢.T ∘ j := by
    funext i
    rw [← h_step_33580]
    exact congrArg 𝒢.z.val (congrFun h_step_50772 i)
  have hcx : 𝒮.aux_sym_271 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = x := h_step_40667.trans h_step_33580
  have h_step_54951 : L ≤ L1 + 2 * aux_sym_4185 a 2 := by omega
  have hfin : finrank ℚ F ≤ size (L1 + 2 * aux_sym_4185 a 2) :=
    (by omega : finrank ℚ F ≤ L).trans ((aux_le_lem_131 L).trans (aux_sym_7553 h_step_54951))
  have aux_sym_5406 : (card σ + r + 1) ^ (card σ + 1) ≤ (a + 1) ^ (a + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h_step_32816 : 𝒮.AuxNs32 ρ (size (L1 + 2 * aux_sym_4185 a 2)) :=
    of_mvpoly_lem_370 h_step_40194 fun i => aux_sym_6714 (hρ i) (aux_sym_7553 h_step_54951)
  have h_step_30317 : 𝒮.AuxNs315 (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) := by rw [ht']; exact hreg
  have h_step_47792 : 𝒮.aux_sym_271 (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) ∘ .inl = x ∘ .inl := by
    rw [ht', hcx]
  have h_step_16473 : (aux_sym_6031 ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * aux_sym_4185 a 2)) ≤ size (L1 + 3 * aux_sym_4185 a 2) := by
    rw [aux_sym_9303]; exact aux_le_lem_1643 h_step_26971 a L
  have h_step_22712 : size (L1 + 3 * aux_sym_4185 a 2) ≤ S := aux_sym_7553 (by omega)
  rcases h_step_53746 ((a + 1) ^ (a + 1)) F γ σ s r (size (L1 + 2 * aux_sym_4185 a 2)) e 𝒮 ρ c (x ∘ .inl) (𝒢.z.val ϑ) hfin aux_sym_5406
    h_step_32816 (hvalid ρ h_step_6532) h_step_30317 h_step_47792 with hex | hw
  · exact Or.inl (aux_lem_7501 hex (Nat.pow_le_pow_right (by norm_num) (h_step_16473.trans h_step_22712)))
  refine Or.inr (Or.inr ?_)
  generalize (aux_sym_6031 ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * aux_sym_4185 a 2)) = n at hw h_step_16473
  have h_step_1239 : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => aux_sym_6339 (c k)
  have h1 : (1 : ℝ) ≤ 2 ^ n * (1 + ∑ k, ht (c k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  obtain ⟨z, h_step_20032, hsome, h_step_16375⟩ := h_step_6948 γ σ s r _ 𝒮 ρ c _ h1 hw
  have hQ : 4 ≤ size (L1 + 3 * aux_sym_4185 a 2) := by
    have := aux_sym_7553 (show 1 ≤ L1 + 3 * aux_sym_4185 a 2 by omega)
    simpa [size] using this
  have h_step_53135 : size (L1 + 3 * aux_sym_4185 a 2) ^ 4 ≤ S := by
    have h4 : size (L1 + 3 * aux_sym_4185 a 2) ^ 4 = size (L1 + 3 * aux_sym_4185 a 2 + 2) := by
      generalize L1 + 3 * aux_sym_4185 a 2 = M
      unfold size; rw [pow_add, ← pow_mul]; norm_num
    rw [h4]; exact aux_sym_7553 (by omega)
  have h_step_504 : 64 * size (L1 + 3 * aux_sym_4185 a 2) ≤ size (L1 + 3 * aux_sym_4185 a 2) ^ 4 := by
    calc 64 * size (L1 + 3 * aux_sym_4185 a 2) = 4 ^ 3 * size (L1 + 3 * aux_sym_4185 a 2) := by norm_num
      _ ≤ size (L1 + 3 * aux_sym_4185 a 2) ^ 3 * size (L1 + 3 * aux_sym_4185 a 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 3)
      _ = size (L1 + 3 * aux_sym_4185 a 2) ^ 4 := by ring
  have h_step_42742 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤ 2 ^ S * Real.log X := by
    have h_step_39348 : 8 * size (L1 + 3 * aux_sym_4185 a 2) + 14 ≤ S := by omega
    have hb := log_sum_le_of_card_lem hX h_step_16473 hg2 h_step_39348 h_step_40194.1 (fun k => ht (c k)) hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb
  have h_step_24673 : 0 ≤ 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) :=
    mul_nonneg (by positivity) (by linarith)
  have h_step_46660 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤
      size (L1 + 3 * aux_sym_4185 a 2) * Real.log ((X ^ 2 ^ S : ℕ) : ℝ) := by
    rw [h_step_43214]
    have h_step_8187 : (1 : ℝ) ≤ size (L1 + 3 * aux_sym_4185 a 2) := by exact_mod_cast (by omega : 1 ≤ size (L1 + 3 * aux_sym_4185 a 2))
    have hS0 : 0 ≤ (2 : ℝ) ^ S * Real.log X := mul_nonneg (pow_nonneg (by norm_num) _) h_step_46413
    calc _ ≤ (2 : ℝ) ^ S * Real.log X := h_step_42742
      _ = 1 * ((2 : ℝ) ^ S * Real.log X) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_8187 hS0
  have h_step_16811 := h_step_17875 𝒢.K γ σ s r 𝒮 c (𝒢.T ∘ j) ϑ ξ z hgen hsome
  have h_step_48141 := h_step_26873 z (fun b k => (h_step_20032 b k).trans h_step_46660) h_step_16811
  have hC := h_step_21837 F γ σ s r e 𝒮 ρ (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ)
    (fun b k => (z b k : F)) V A _ h_step_24673 (by rw [hcx]; exact hx) (by rw [hcx]; exact hT) h_step_10671
    (fun i l => by rw [h_step_44231 i l, hrows h_step_46920 i, hcx, ← h_step_33580]; rfl) h_step_48141 (fun b => h_step_16375 F _ _ hreg b)
  rw [hcx] at hC
  exact of_number_field_matrix_lem_6 hC h_step_42742

end aux_sym_5167.V.AuxNs1303
