import Proofs.WittSubspace.SharpFormCombinatoricsGraphNs10
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial NumberField Module Matrix Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.WittSubspaceNs70
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open AbcStatement (ht)
open Fintype (card)

namespace AbelianHeightsNs148

theorem polynomial_rings_prop_of_mvpoly_poly_lem_112 {σ : Type} {g X : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : Bounded2 g P) :
    ConvexMeasurePermNs X g P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hX g)⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : PolynomialRingsNs1488 g q)
    (hg : g ≤ g') : PolynomialRingsNs1488 g' q :=
  ⟨h.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 k) hg⟩

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb he, hz⟩

theorem abelian_heights_prop_of_mvpoly_poly_lem_98 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g g' : ℕ} (h : 𝒮.PolynomialRingsNs10 ρ g) (hg : g ≤ g') : 𝒮.PolynomialRingsNs10 ρ g' :=
  ⟨h.1.trans hg, witt_subspace_prop_of_mvpoly_poly_lem_18 h.2.1 hg, witt_subspace_prop_of_mvpoly_poly_lem_18 h.2.2.1 hg,
    fun l => witt_subspace_prop_of_mvpoly_poly_lem_18 (h.2.2.2.1 l) hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2.2.2 i) hg⟩

theorem abelian_heights_prop_of_mvpoly_poly_lem_84 {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (h : 𝒮.PolynomialRingsNs10 0 g) (hρ : ∀ i, Bounded2 g (ρ i)) : 𝒮.PolynomialRingsNs10 ρ g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hρ⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_498 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (rename E P) = mvpolyPolySuppDef_48 P := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_366 {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X b P) :
    ConvexMeasurePermNs X b (rename E P) := by
  refine ⟨?_, (polynomial_rings_eq_of_mvpoly_poly_lem_498 E P).le.trans h.2⟩
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]
  exact h.1

theorem core_arithmetic_eq_lem_6108 {F ι : Type} [Field F] {s r : ℕ} {x : ι → F} {A : Matrix (Fin s) ι F}
    {ν : Matrix (Fin r) ι F} {q q' : F → Prop} (h : CombinatoricsGraphNs10 x A ν q) (hq : ∀ t, q t → q' t) : CombinatoricsGraphNs10 x A ν q' := by
  obtain ⟨B, hB, core_arithmetic_eq_lem_15176⟩ := h
  exact ⟨B, hB, fun b y hy l => hq _ (core_arithmetic_eq_lem_15176 b y hy l)⟩

theorem abelian_heights_prop_of_matrix_lem_14 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ} {x : σ ⊕ ι → F}
    {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Λ Λ' : ℝ} (h : IsInfPlaceFinPlaceMatrixExistsPred4 x V A Λ) (hΛ : Λ ≤ Λ') :
    IsInfPlaceFinPlaceMatrixExistsPred4 x V A Λ' := by
  obtain ⟨r, Γ, m, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, Γ, m, h1, h2, h3.trans hΛ, h4,
    fun w => core_arithmetic_eq_lem_6108 (h5 w) fun t ht => ht.trans (Real.exp_le_exp.2 hΛ)⟩

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem abelian_heights_le_lem_998 (n : ℕ) : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have := Nat.one_le_two_pow (n := n)
  omega

theorem abelian_heights_le_lem_432 (g : ℕ) : 2 + g ^ 2 ≤ 2 ^ (2 * g + 2) := by
  have h1 : g ^ 2 ≤ 2 ^ (2 * g) := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * g) := by rw [← pow_mul, mul_comm]
  have h2 := Nat.one_le_two_pow (n := 2 * g)
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

theorem abelian_heights_le_lem_78 {n g Q S : ℕ} (hn : n ≤ Q) (hg : g ≤ Q) (h_lt_hyp_898 : 8 * Q + 14 ≤ S) :
    3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) ≤ 2 ^ S := by
  calc 3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2))
      ≤ 2 ^ 2 * (2 ^ (n + 2)) ^ 5 * (2 ^ n * 2 ^ (2 * g + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (abelian_heights_le_lem_998 n) 5))
          (Nat.mul_le_mul le_rfl (abelian_heights_le_lem_432 g))
    _ = 2 ^ (2 + (n + 2) * 5 + (n + (2 * g + 2))) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_sum_le_lem_82 {n g Q S X : ℕ} (hX : 2 ≤ X) (hn : n ≤ Q) (hg : g ≤ Q) (h_lt_hyp_898 : 8 * Q + 14 ≤ S) {γ : Type}
    [Fintype γ] (hγ : card γ ≤ g) (h : γ → ℝ) (hh : ∀ k, h k ≤ g * Real.log X) :
    3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k)) ≤ 2 ^ S * Real.log X := by
  have diff_on_diff_exists_lem_8 : (1 : ℝ) / 2 ≤ Real.log X :=
    (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hsum : ∑ k, h k ≤ g * (g * Real.log X) := by
    calc ∑ k, h k ≤ ∑ _k : γ, (g * Real.log X) := Finset.sum_le_sum fun k _ => hh k
      _ = card γ * (g * Real.log X) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * Real.log X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by positivity)
  have h1 : 1 + ∑ k, h k ≤ ((2 + g ^ 2 : ℕ) : ℝ) * Real.log X := by push_cast; nlinarith
  have log_height_abs_le_lem : ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
    exact_mod_cast abelian_heights_le_lem_78 hn hg h_lt_hyp_898
  calc 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k))
      ≤ 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (((2 + g ^ 2 : ℕ) : ℝ) * Real.log X)) := by gcongr
    _ = ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) * Real.log X := by push_cast; ring
    _ ≤ ((2 ^ S : ℕ) : ℝ) * Real.log X := by gcongr
    _ = 2 ^ S * Real.log X := by push_cast; ring

theorem abelian_heights_le_lem_216 (hF : IsCoreArithmeticLePred296) (a L : ℕ) :
    (coreArithmeticDef_1626 ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L + sumDef_256 a 1 + 2 * sumDef_256 a 2)) ≤
      size (L + sumDef_256 a 1 + 3 * sumDef_256 a 2) := by
  have h0 := (hF ((a + 1) ^ (a + 1))).2.1 (9 ^ 5) (size (L + sumDef_256 a 1 + 2 * sumDef_256 a 2))
  refine h0.trans ?_
  clear h0
  generalize hi : 9 ^ 5 = i
  have hi' : i = 59049 := by rw [← hi]; norm_num
  subst hi'
  generalize hM : L + sumDef_256 a 1 + 2 * sumDef_256 a 2 = M
  have norm_le_lem_26 : sumDef_256 a 2 = 1000000 * ((a + 1) * (a + 1)) := by simp only [sumDef_256]; ring
  have hL2 : L + sumDef_256 a 1 + 3 * sumDef_256 a 2 = M + sumDef_256 a 2 := by omega
  rw [hL2]
  generalize hb : a + 1 = b at norm_le_lem_26 ⊢
  generalize hB : b * b = B at norm_le_lem_26
  have hb1 : 1 ≤ b := by omega
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.mul_pos hb1 hb1
  have h_ne_zero_hyp_1932 : b ^ b ≤ 2 ^ B := by
    calc b ^ b ≤ (2 ^ b) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
      _ = 2 ^ B := by rw [← pow_mul, hB]
  have h_card_le_hyp_130 : B + 1 ≤ 2 ^ M := by
    have h4 : B + 1 ≤ M := by omega
    exact h4.trans (Nat.lt_two_pow_self (n := M)).le
  have hsize : b ^ b + 2 ≤ size M := by
    have h2 : 2 ^ B + 2 ≤ 2 ^ (B + 1) := by
      have h5 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB1
      rw [pow_succ]; rw [pow_one] at h5; omega
    exact (Nat.add_le_add_right h_ne_zero_hyp_1932 2).trans (h2.trans (Nat.pow_le_pow_right (by norm_num) h_card_le_hyp_130))
  have hsum : b ^ b + size M + 2 ≤ 2 ^ 2 ^ (M + 1) := by
    have h3 : 2 ^ 2 ^ (M + 1) = size M * size M := by
      unfold size; rw [pow_succ, pow_mul, sq]
    rw [h3]
    have := polynomial_rings_le_lem_734 M
    nlinarith
  have hE : (b ^ b + 11) ^ (2 * 59049) ≤ 2 ^ ((B + 4) * (2 * 59049)) := by
    have core_arithmetic_eq_lem_23628 : b ^ b + 11 ≤ 2 ^ (B + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
      have := Nat.one_le_two_pow (n := B)
      omega
    exact (Nat.pow_le_pow_left core_arithmetic_eq_lem_23628 _).trans (by rw [← pow_mul])
  unfold size
  calc (b ^ b + 2 ^ 2 ^ M + 2) ^ (b ^ b + 11) ^ (2 * 59049)
      ≤ (2 ^ 2 ^ (M + 1)) ^ 2 ^ ((B + 4) * (2 * 59049)) :=
        (Nat.pow_le_pow_left hsum _).trans (Nat.pow_le_pow_right (by positivity) hE)
    _ = 2 ^ 2 ^ (M + 1 + (B + 4) * (2 * 59049)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ (M + sumDef_256 a 2) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [norm_le_lem_26]
        omega

theorem sum_le_lem_1490 (a : ℕ) : sumDef_256 a 1 + 3 * sumDef_256 a 2 + sumDef_256 a 3 + 2 ≤ sumDef_256 a 4 ∧ 1 ≤ sumDef_256 a 1 := by
  have h1 : 1000 ≤ sumDef_256 a 1 := by simp only [sumDef_256, pow_one]; omega
  have hk : ∀ k, 1000 * sumDef_256 a k ≤ sumDef_256 a (k + 1) := fun k => by
    rw [polynomial_rings_le_lem_880]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * sumDef_256 a 1 ≤ sumDef_256 a 2 := hk 1
  have h3 : 1000 * sumDef_256 a 2 ≤ sumDef_256 a 3 := hk 2
  have h4 : 1000 * sumDef_256 a 3 ≤ sumDef_256 a 4 := hk 3
  omega

theorem matrix_linear_prop_lem_1150 {F σ : Type} [Field F] {r s : ℕ} (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (e : Fin s ↪ σ)
    (x : σ ⊕ Fin r → F) (ξ : σ ⊕ Fin r → 𝒢.K) (h_step_hyp_38032 : 𝒢.z.val ∘ ξ = x) (h_step_hyp_57360 : ξ ∘ .inl ∘ e = 𝒢.T ∘ j) {X' B : ℕ}
    (hno : ¬ ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ ConvexMeasurePermNs X' (size B) H ∧ aeval (x ∘ .inl ∘ e) H = 0)
    {a Y L' k : ℕ} (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L') (hY : 2 ≤ Y) (hYX : Y ≤ X') (hk : L' + sumDef_256 a k ≤ B) :
    𝒢.SchemesCurvesNs180 a Y L' k := by
  refine ⟨hs, h_lt_hyp_154, hY, fun H hH polynomial_rings_eq_of_mvpoly_poly_lem_560 matrix_linear_eq_of_mvpoly_poly_lem_12 => hno ⟨rename j.symm H, ?_, ?_, ?_⟩⟩
  · exact fun h0 => hH (rename_injective _ j.symm.injective (by simpa using h0))
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_366 j.symm (core_arithmetic_le_lem_6308 (by omega) hYX (polynomial_rings_le_lem_1326 hk) polynomial_rings_eq_of_mvpoly_poly_lem_560)
  · have h_eq_hyp_9734 : (x ∘ .inl ∘ e) ∘ j.symm = 𝒢.z.val ∘ 𝒢.T := by
      funext i
      have h1 := congrFun h_step_hyp_57360 (j.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      simp only [Function.comp_apply, ← h_step_hyp_38032, h1]
    rw [aeval_rename, h_eq_hyp_9734]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12

end AbelianHeightsNs148

open AbelianHeightsNs148 in
theorem abelian_heights_eq_lem_1688 : AbelianHeightsNs148 := by
  intro h_step_hyp_30558 _ h_step_hyp_19494 h_step_hyp_44906 h_step_hyp_33766 h_step_hyp_20206 h_step_hyp_60730 h_step_hyp_7896 h_step_hyp_24678
  intro F σ _ _ _ _ a X L r s e ρ P x V A hcard h_lt_hyp_154 hX hx hρ hT hA h_step_hyp_12108 hP S
  obtain ⟨h_eq_hyp_1426, hc1⟩ := sum_le_lem_1490 a
  have h_step_hyp_40506 : card σ + r ≤ a := by omega
  obtain ⟨𝒢, j, ξ, hU, h_step_hyp_38032, h_step_hyp_57360, h_step_hyp_7446, hrows⟩ :=
    h_step_hyp_19494 F σ a X L r s e ρ P x V A h_step_hyp_40506 h_lt_hyp_154 hX hx (fun i => polynomial_rings_prop_of_mvpoly_poly_lem_112 hX (hρ i)) hT hA h_step_hyp_12108 hP
  by_cases hrel : ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ ConvexMeasurePermNs (X ^ 2 ^ S) S H ∧ aeval (x ∘ .inl ∘ e) H = 0
  · exact Or.inr (Or.inl hrel)
  have artin_galois_eq_lem_7136 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  have hss : 𝒢.s = s := by simpa using (Fintype.card_congr j).symm
  have hsa : 𝒢.s ≤ a := by omega
  have h_step_hyp_30444 : X ≤ X ^ 2 ^ S := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos S)) X
  have hX' : 2 ≤ X ^ 2 ^ S := hX.trans h_step_hyp_30444
  have ready : ∀ {Y L' k : ℕ}, a ≤ L' → 2 ≤ Y → Y ≤ X ^ 2 ^ S → L' + sumDef_256 a k ≤ L + sumDef_256 a 4 →
      𝒢.SchemesCurvesNs180 a Y L' k :=
    fun h_le_hyp_6424 hY hYX hk => matrix_linear_prop_lem_1150 𝒢 j e x ξ h_step_hyp_38032 h_step_hyp_57360 hrel hsa h_le_hyp_6424 hY hYX hk
  obtain ⟨L1, val_fld_5668⟩ : ∃ L1, L1 = L + sumDef_256 a 1 := ⟨_, rfl⟩
  have h_step_hyp_52996 : 𝒢.SchemesCurvesNs180 a X L 3 := ready h_lt_hyp_154 hX h_step_hyp_30444 (by omega)
  have h_step_hyp_17994 : 𝒢.SchemesCurvesNs180 a X L1 2 := ready (by omega) hX h_step_hyp_30444 (by omega)
  have h_step_hyp_8380 : 𝒢.SchemesCurvesNs180 a (X ^ 2 ^ S) (L1 + 3 * sumDef_256 a 2) 3 := ready (by omega) hX' le_rfl (by omega)
  have val_fld_4958 : 𝒢.WittSubspaceNs36 a X L1 ξ := by rw [val_fld_5668]; exact hU
  obtain ⟨γ, _, 𝒮, c, ϑ, h_step_hyp_45532, hc, val_fld_2606, hgen, hvalid⟩ := h_step_hyp_44906 F σ 𝒢 a X L1 s r e j ξ h_step_hyp_17994 val_fld_4958 h_step_hyp_57360
  have hg2 : size (L1 + 2 * sumDef_256 a 2) ≤ size (L1 + 3 * sumDef_256 a 2) := polynomial_rings_le_lem_1326 (by omega)
  have h_step_hyp_61424 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h_log_le_hyp_998 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_log_hyp_418 : Real.log ((X ^ 2 ^ S : ℕ) : ℝ) = 2 ^ S * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_log_le_hyp_386 : Real.log X ≤ Real.log ((X ^ 2 ^ S : ℕ) : ℝ) :=
    Real.log_le_log h_step_hyp_61424 (by exact_mod_cast h_step_hyp_30444)
  obtain ⟨hreg, h_step_hyp_46074, h_step_hyp_49996, h_mem_hyp_2074⟩ := h_step_hyp_33766 F γ σ 𝒢 a (X ^ 2 ^ S) (L1 + 3 * sumDef_256 a 2) s r j ξ 𝒮 c ϑ h_step_hyp_8380
    (𝒢.witt_subspace_eq_lem_12 le_rfl (by omega) h_step_hyp_30444 (by omega) val_fld_4958) (abelian_heights_prop_of_mvpoly_poly_lem_98 h_step_hyp_45532 hg2)
    (fun k => (hc k).trans (mul_le_mul (by exact_mod_cast hg2) h_log_le_hyp_386 h_log_le_hyp_998 (Nat.cast_nonneg _)))
    (𝒢.polynomial_rings_le_lem_1544 (by omega) h_step_hyp_30444 le_rfl val_fld_2606) hgen
  have ht' : (x ∘ .inl) ∘ e = 𝒢.z.val ∘ 𝒢.T ∘ j := by
    funext i
    rw [← h_step_hyp_38032]
    exact congrArg 𝒢.z.val (congrFun h_step_hyp_57360 i)
  have hcx : 𝒮.artinGaloisDef_50 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = x := h_step_hyp_46074.trans h_step_hyp_38032
  have h_ideal_mem_hyp_64 : L ≤ L1 + 2 * sumDef_256 a 2 := by omega
  have hfin : finrank ℚ F ≤ size (L1 + 2 * sumDef_256 a 2) :=
    (by omega : finrank ℚ F ≤ L).trans ((abelian_heights_le_lem_18 L).trans (polynomial_rings_le_lem_1326 h_ideal_mem_hyp_64))
  have deriv_coeff_nat_deg_le_lem_6 : (card σ + r + 1) ^ (card σ + 1) ≤ (a + 1) ^ (a + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h_step_hyp_37162 : 𝒮.PolynomialRingsNs10 ρ (size (L1 + 2 * sumDef_256 a 2)) :=
    abelian_heights_prop_of_mvpoly_poly_lem_84 h_step_hyp_45532 fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (hρ i) (polynomial_rings_le_lem_1326 h_ideal_mem_hyp_64)
  have h_step_hyp_34394 : 𝒮.Regular2 (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) := by rw [ht']; exact hreg
  have h_eq_hyp_8326 : 𝒮.artinGaloisDef_50 (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) ∘ .inl = x ∘ .inl := by
    rw [ht', hcx]
  have h_le_hyp_4534 : (coreArithmeticDef_1626 ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * sumDef_256 a 2)) ≤ size (L1 + 3 * sumDef_256 a 2) := by
    rw [val_fld_5668]; exact abelian_heights_le_lem_216 h_step_hyp_30558 a L
  have h_lt_hyp_898 : size (L1 + 3 * sumDef_256 a 2) ≤ S := polynomial_rings_le_lem_1326 (by omega)
  rcases h_step_hyp_60730 ((a + 1) ^ (a + 1)) F γ σ s r (size (L1 + 2 * sumDef_256 a 2)) e 𝒮 ρ c (x ∘ .inl) (𝒢.z.val ϑ) hfin deriv_coeff_nat_deg_le_lem_6
    h_step_hyp_37162 (hvalid ρ h_step_hyp_7446) h_step_hyp_34394 h_eq_hyp_8326 with hex | hw
  · exact Or.inl (abelian_heights_prop_lem_178 hex (Nat.pow_le_pow_right (by norm_num) (h_le_hyp_4534.trans h_lt_hyp_898)))
  refine Or.inr (Or.inr ?_)
  generalize (coreArithmeticDef_1626 ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * sumDef_256 a 2)) = n at hw h_le_hyp_4534
  have h_step_hyp_1454 : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => log_height_le_lem_88 (c k)
  have h1 : (1 : ℝ) ≤ 2 ^ n * (1 + ∑ k, ht (c k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  obtain ⟨z, h_step_hyp_22656, hsome, h_step_hyp_18522⟩ := h_step_hyp_7896 γ σ s r _ 𝒮 ρ c _ h1 hw
  have hQ : 4 ≤ size (L1 + 3 * sumDef_256 a 2) := by
    have := polynomial_rings_le_lem_1326 (show 1 ≤ L1 + 3 * sumDef_256 a 2 by omega)
    simpa [size] using this
  have h_le_hyp_14684 : size (L1 + 3 * sumDef_256 a 2) ^ 4 ≤ S := by
    have h4 : size (L1 + 3 * sumDef_256 a 2) ^ 4 = size (L1 + 3 * sumDef_256 a 2 + 2) := by
      generalize L1 + 3 * sumDef_256 a 2 = M
      unfold size; rw [pow_add, ← pow_mul]; norm_num
    rw [h4]; exact polynomial_rings_le_lem_1326 (by omega)
  have h_le_hyp_118 : 64 * size (L1 + 3 * sumDef_256 a 2) ≤ size (L1 + 3 * sumDef_256 a 2) ^ 4 := by
    calc 64 * size (L1 + 3 * sumDef_256 a 2) = 4 ^ 3 * size (L1 + 3 * sumDef_256 a 2) := by norm_num
      _ ≤ size (L1 + 3 * sumDef_256 a 2) ^ 3 * size (L1 + 3 * sumDef_256 a 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 3)
      _ = size (L1 + 3 * sumDef_256 a 2) ^ 4 := by ring
  have h_step_hyp_48318 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤ 2 ^ S * Real.log X := by
    have h_step_hyp_44554 : 8 * size (L1 + 3 * sumDef_256 a 2) + 14 ≤ S := by omega
    have hb := log_sum_le_lem_82 hX h_le_hyp_4534 hg2 h_step_hyp_44554 h_step_hyp_45532.1 (fun k => ht (c k)) hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb
  have h_le_hyp_6862 : 0 ≤ 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) :=
    mul_nonneg (by positivity) (by linarith)
  have h_eq_hyp_8132 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤
      size (L1 + 3 * sumDef_256 a 2) * Real.log ((X ^ 2 ^ S : ℕ) : ℝ) := by
    rw [h_log_hyp_418]
    have h_step_hyp_9322 : (1 : ℝ) ≤ size (L1 + 3 * sumDef_256 a 2) := by exact_mod_cast (by omega : 1 ≤ size (L1 + 3 * sumDef_256 a 2))
    have hS0 : 0 ≤ (2 : ℝ) ^ S * Real.log X := mul_nonneg (pow_nonneg (by norm_num) _) h_log_le_hyp_998
    calc _ ≤ (2 : ℝ) ^ S * Real.log X := h_step_hyp_48318
      _ = 1 * ((2 : ℝ) ^ S * Real.log X) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h_step_hyp_9322 hS0
  have h_submodule_mem_hyp_28 := h_step_hyp_20206 𝒢.K γ σ s r 𝒮 c (𝒢.T ∘ j) ϑ ξ z hgen hsome
  have h_eq_hyp_8408 := h_mem_hyp_2074 z (fun b k => (h_step_hyp_22656 b k).trans h_eq_hyp_8132) h_submodule_mem_hyp_28
  have hC := h_step_hyp_24678 F γ σ s r e 𝒮 ρ (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ)
    (fun b k => (z b k : F)) V A _ h_le_hyp_6862 (by rw [hcx]; exact hx) (by rw [hcx]; exact hT) h_step_hyp_12108
    (fun i l => by rw [h_step_hyp_49996 i l, hrows h_step_hyp_52996 i, hcx, ← h_step_hyp_38032]; rfl) h_eq_hyp_8408 (fun b => h_step_hyp_18522 F _ _ hreg b)
  rw [hcx] at hC
  exact abelian_heights_prop_of_matrix_lem_14 hC h_step_hyp_48318

end Arithmetic2.V.SharpForm
