module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338
public import Proofs.WittSubspace.WittSubspaceNs38Bounded2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38

namespace AbelianHeightsNs26

theorem witt_subspace_eq_of_mvpoly_poly_lem_22 {γ ι S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (c : γ → ℤ) (x : ι → S)
    (F : MvPolynomial (γ ⊕ ι) ℤ) : φ (mvpolyPolyDef_454 c x F) = mvpolyPolyDef_454 c (fun i => φ (x i)) F := by
  simp only [mvpolyPolyDef_454, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem witt_subspace_eq_of_mvpoly_poly_lem_412 {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_454 c (fun i => (t i : K)) F = ((mvpolyPolyDef_454 c t F : ℚ) : K) := by
  have h := witt_subspace_eq_of_mvpoly_poly_lem_22 (Rat.castHom K) c t F
  simp only [Rat.coe_castHom] at h
  exact h.symm

theorem abelian_heights_eq_of_mvpoly_poly_lem_64 {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (y : K) :
    zmodDef_250 c (fun i => (t i : K)) y P = (P.map (mvpolyPolyDef_454 c t)).eval₂ (Rat.castHom K) y := by
  rw [zmodDef_250, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => by simp only [RingHom.comp_apply, Rat.coe_castHom]; exact witt_subspace_eq_of_mvpoly_poly_lem_412 c t F

theorem supp_coeff_le_of_mvpoly_poly_lem_44 {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℝ) {V : ℝ} (hV : 1 ≤ V) (hx : ∀ i, |x i| ≤ V)
    {g : ℕ} (hg : F.totalDegree ≤ g) :
    |eval₂ (Int.castRingHom ℝ) x F| ≤ (∑ a ∈ F.support, ((F.coeff a).natAbs : ℝ)) * V ^ g := by
  rw [MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  have h1 : |(Int.castRingHom ℝ) (F.coeff a)| = ((F.coeff a).natAbs : ℝ) := by
    simp only [eq_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  calc ∏ i ∈ a.support, |x i ^ a i| ≤ ∏ i ∈ a.support, V ^ a i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = V ^ ∑ i ∈ a.support, a i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ V ^ g := pow_le_pow_right₀ hV hle

theorem abelian_heights_eq_of_mvpoly_poly_lem_86 {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℚ) (d : ℕ)
    (hx : ∀ i, ∃ z : ℤ, (d : ℚ) * x i = z) {g : ℕ} (hg : F.totalDegree ≤ g) :
    ∃ z : ℤ, (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F = z := by
  suffices h : (d : ℚ) ^ g * eval₂ (Int.castRingHom ℚ) x F ∈ (Int.castRingHom ℚ).range by
    obtain ⟨z, hz⟩ := RingHom.mem_range.1 h
    exact ⟨z, by rw [← hz]; simp⟩
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Subring.sum_mem _ fun a ha => ?_
  have hle : ∑ i ∈ a.support, a i ≤ g := (le_totalDegree ha).trans hg
  have key : (d : ℚ) ^ g * ((Int.castRingHom ℚ) (F.coeff a) * ∏ i ∈ a.support, x i ^ a i) =
      (F.coeff a : ℚ) * (d : ℚ) ^ (g - ∑ i ∈ a.support, a i) * ∏ i ∈ a.support, ((d : ℚ) * x i) ^ a i := by
    rw [Finset.prod_congr rfl fun i _ => mul_pow (d : ℚ) (x i) (a i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
    simp only [eq_intCast]
    ring
  rw [key]
  refine Subring.mul_mem _ (Subring.mul_mem _ (RingHom.mem_range.2 ⟨F.coeff a, by simp⟩)
    (Subring.pow_mem _ (RingHom.mem_range.2 ⟨(d : ℤ), by simp⟩) _)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  obtain ⟨z, hz⟩ := hx i
  exact RingHom.mem_range.2 ⟨z, by simp [hz]⟩

theorem abelian_heights_prop_of_poly_coeff_lem_2 {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) (hP : P.Monic) (D : ℕ)
    (hD : ∀ j < P.natDegree, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (val_fld_2606 : P.eval₂ (Rat.castHom L) ϑ = 0) : IsIntegral ℤ ((D : L) * ϑ) := by
  have hlift : Polynomial.scaleRoots P (D : ℚ) ∈ Polynomial.lifts (Int.castRingHom ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy j P.natDegree with hj | hj | hj
    · obtain ⟨z, hz⟩ := hD j hj
      obtain ⟨m, hm⟩ : ∃ m, P.natDegree - j = m + 1 := ⟨P.natDegree - j - 1, by omega⟩
      refine ⟨z * (D : ℤ) ^ m, ?_⟩
      rw [hm, pow_succ]
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [← hz]
      ring
    · subst hj
      rw [Polynomial.coeff_natDegree, hP.leadingCoeff]
      exact ⟨1, by simp⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      exact ⟨0, by simp⟩
  obtain ⟨Q, hQ, -, h_eq_hyp_5318⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff _).2 hP)
  refine ⟨Q, h_eq_hyp_5318, ?_⟩
  have h1 : algebraMap ℤ L = (Rat.castHom L).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
  rw [h1, ← Polynomial.eval₂_map, hQ]
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := P) (Rat.castHom L) ϑ (D : ℚ)
  rw [val_fld_2606, mul_zero] at h2
  have h3 : (Rat.castHom L) (D : ℚ) = (D : L) := by simp
  rwa [h3] at h2

theorem abelian_heights_prop_of_poly_coeff_lem_4 {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) {b : ℕ}
    (hP : P.natDegree ≤ b) (D : ℕ) (hc : ∀ j, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (val_fld_2606 : IsIntegral ℤ ((D : L) * ϑ)) : IsIntegral ℤ ((D : L) ^ (b + 1) * P.eval₂ (Rat.castHom L) ϑ) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have h_step_hyp_15650 : j ≤ b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hP
  obtain ⟨z, hz⟩ := hc j
  have hz' : (D : L) * (P.coeff j : L) = (z : L) := by
    have := congrArg (fun q : ℚ => (q : L)) hz
    push_cast at this
    exact this
  have key : (D : L) ^ (b + 1) * ((Rat.castHom L) (P.coeff j) * ϑ ^ j) =
      (z : L) * (D : L) ^ (b - j) * ((D : L) * ϑ) ^ j := by
    rw [← hz', mul_pow]
    conv_lhs => rw [show b + 1 = 1 + (b - j) + j by omega, pow_add, pow_add]
    simp only [Rat.coe_castHom]
    ring
  rw [key]
  have hzI : IsIntegral ℤ (z : L) := by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L z))
  have h_eq_hyp_4562 : IsIntegral ℤ (D : L) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (D : ℤ)))
  exact (hzI.mul (h_eq_hyp_4562.pow _)).mul (val_fld_2606.pow _)

theorem norm_le_of_sum_lem_26 (P : Polynomial ℚ) (hP : P.Monic) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j < P.natDegree, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ) (hθ : P.eval₂ (Rat.castHom ℂ) θ = 0) :
    ‖θ‖ ≤ M + 1 := by
  have hQ : (P.map (Rat.castHom ℂ)).Monic := hP.map _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (P.map (Rat.castHom ℂ)).IsRoot θ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hθ
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hQ.ne_zero witt_subspace_prop_of_mvpoly_poly_lem_138
  have hsup : (Finset.range (P.map (Rat.castHom ℂ)).natDegree).sup (fun j => ‖(P.map (Rat.castHom ℂ)).coeff j‖₊) ≤
      M.toNNReal := by
    refine Finset.sup_le fun j hj => ?_
    rw [hP.natDegree_map, Finset.mem_range] at hj
    rw [Real.le_toNNReal_iff_coe_le hM, coe_nnnorm, Polynomial.coeff_map, Rat.coe_castHom, Complex.norm_ratCast]
    exact hc j hj
  have hb : Polynomial.cauchyBound (P.map (Rat.castHom ℂ)) ≤ M.toNNReal + 1 := by
    unfold Polynomial.cauchyBound
    rw [hQ.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add hsup le_rfl
  have h2 := NNReal.coe_lt_coe.2 (h.trans_le hb)
  push_cast [Real.coe_toNNReal _ hM] at h2
  exact h2.le

theorem mvpoly_poly_norm_exists_lem_10 (P : Polynomial ℚ) {M R : ℝ} (hR : 1 ≤ R) (hc : ∀ j, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ)
    (hθ : ‖θ‖ ≤ R) : ‖P.eval₂ (Rat.castHom ℂ) θ‖ ≤ (P.natDegree + 1) * (M * R ^ P.natDegree) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (P.natDegree + 1),
      ‖(Rat.castHom ℂ) (P.coeff i) * θ ^ i‖ ≤ M * R ^ P.natDegree := by
    intro i hi
    rw [norm_mul, norm_pow, Rat.coe_castHom, Complex.norm_ratCast]
    have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact mul_le_mul (hc i) ((pow_le_pow_left₀ (norm_nonneg _) hθ i).trans (pow_le_pow_right₀ hR hi'))
      (by positivity) ((abs_nonneg _).trans (hc i))
  refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem exp_abs_le_lem_8 {x : ℤ} {J : ℝ} (h : artinGaloisDef x ≤ J) : |(x : ℝ)| ≤ Real.exp J := by
  simp only [artinGaloisDef] at h
  have hpos : (0 : ℝ) < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 h)

theorem exp_abs_le_of_log_height_lem {q : ℚ} {B : ℝ} (h : Height.logHeight₁ q ≤ B) :
    |(q : ℝ)| ≤ Real.exp B ∧ (q.den : ℝ) ≤ Real.exp B := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le q.den_pos (le_max_right _ _))
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  rw [Nat.cast_max, max_le_iff] at hmax
  refine ⟨le_trans ?_ hmax.1, hmax.2⟩
  rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (Nat.one_le_cast.2 q.den_pos)

end AbelianHeightsNs26

open AbelianHeightsNs26

def IsAbelianHeightsLePred34 (b : ℕ) : ℕ :=
  (b * b * b + (b + b * b) + b * b * b * b) + (b + ((b + b * b) + (b + b * b + 1) * b) + b * b * b)

theorem abelian_heights_ne_zero_of_log_height_lem {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) {k b : ℕ} (hk : 0 < k) (abs_eq_lem_1206 : k ≤ b)
    (finrank_le_lem_260 : s ≤ b) (hdl : Bounded2 b 𝓜.dl) (hW : PolynomialRingsNs1488 b 𝓜.W) (h_le_hyp_4608 : ∀ f, PolynomialRingsNs1488 b (𝓜.el f))
    {J : ℝ} {κ : γ → ℤ} {t : Fin s → ℚ} {L : Type} [Field L] [NumberField L] {ϑ : L} (matrix_eq_zero_lem_168 : 1 ≤ J)
    (hκ : ∀ g, artinGaloisDef (κ g) ≤ J) (ht : ∀ i, Height.logHeight₁ (t i) ≤ k * J) (h_step_hyp_31108 : mvpolyPolyDef_454 κ t 𝓜.dl ≠ 0)
    (val_fld_2606 : zmodDef_250 κ (fun i => (t i : L)) ϑ 𝓜.W = 0) :
    ∃ v : ℤ, v ≠ 0 ∧ artinGaloisDef v ≤ IsAbelianHeightsLePred34 b * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (IsAbelianHeightsLePred34 b * J) := by
  have val_fld_1674 : 2 ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
  have val_fld_2826 : 1 ≤ Real.exp J := by linarith
  have h_step_hyp_34100 : ∀ g, |((κ g : ℤ) : ℝ)| ≤ Real.exp J ^ b := fun g =>
    (exp_abs_le_lem_8 (hκ g)).trans (le_self_pow₀ val_fld_2826 (by omega))
  have val_prod_le_lem_4 : ∀ i, |((t i : ℚ) : ℝ)| ≤ Real.exp J ^ b ∧ ((t i).den : ℝ) ≤ Real.exp J ^ k := by
    intro i
    have h := exp_abs_le_of_log_height_lem (ht i)
    rw [Real.exp_nat_mul] at h
    exact ⟨h.1.trans (pow_le_pow_right₀ val_fld_2826 abs_eq_lem_1206), h.2⟩
  have hx : ∀ v, |Sum.elim (fun g => ((κ g : ℤ) : ℝ)) (fun i => ((t i : ℚ) : ℝ)) v| ≤ Real.exp J ^ b := by
    rintro (g | i)
    · exact h_step_hyp_34100 g
    · exact (val_prod_le_lem_4 i).1
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, Bounded2 b F →
      |((mvpolyPolyDef_454 κ t F : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := by
    intro F hF
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_412]
    simp only [mvpolyPolyDef_454, coe_eval₂Hom]
    refine (supp_coeff_le_of_mvpoly_poly_lem_44 F _ (one_le_pow₀ val_fld_2826) hx hF.1).trans ?_
    rw [pow_add, ← pow_mul]
    gcongr
    have h2 : ((∑ a ∈ F.support, (F.coeff a).natAbs : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 hF.2
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) val_fld_1674 b)
  set CombinatoricsGraphNs1088 : ℕ := ∏ i, (t i).den with h_step_hyp_21188
  have h_ne_zero_hyp_178 : CombinatoricsGraphNs1088 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (t i).den_nz
  have h_tot_deg_le_hyp_6 : (CombinatoricsGraphNs1088 : ℝ) ≤ Real.exp J ^ (b * b) := by
    rw [h_step_hyp_21188, Nat.cast_prod]
    calc ∏ i, ((t i).den : ℝ) ≤ ∏ _i : Fin s, Real.exp J ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (val_prod_le_lem_4 i).2
      _ = Real.exp J ^ (k * s) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ Real.exp J ^ (b * b) := pow_le_pow_right₀ val_fld_2826 (Nat.mul_le_mul abs_eq_lem_1206 finrank_le_lem_260)
  have hxq : ∀ v, ∃ z : ℤ, (CombinatoricsGraphNs1088 : ℚ) * Sum.elim (fun g => ((κ g : ℤ) : ℚ)) t v = z := by
    rintro (g | i)
    · exact ⟨CombinatoricsGraphNs1088 * κ g, by push_cast; rfl⟩
    · obtain ⟨r, hr⟩ : (t i).den ∣ CombinatoricsGraphNs1088 := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨r * (t i).num, ?_⟩
      simp only [Sum.elim_inr]
      rw [hr]
      push_cast
      rw [← Rat.mul_den_eq_num (t i)]
      ring
  have h_closed_hyp_114 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, F.totalDegree ≤ b →
      ∃ z : ℤ, ((CombinatoricsGraphNs1088 ^ b : ℕ) : ℚ) * mvpolyPolyDef_454 κ t F = z := by
    intro F hF
    obtain ⟨z, hz⟩ := abelian_heights_eq_of_mvpoly_poly_lem_86 F _ CombinatoricsGraphNs1088 hxq hF
    exact ⟨z, by push_cast; simpa [mvpolyPolyDef_454] using hz⟩
  have hD : ((CombinatoricsGraphNs1088 ^ b : ℕ) : ℝ) ≤ Real.exp J ^ (b * b * b) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_tot_deg_le_hyp_6 b
  obtain ⟨z, hz⟩ := h_closed_hyp_114 𝓜.dl hdl.1
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    have hD0 : ((CombinatoricsGraphNs1088 ^ b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ h_ne_zero_hyp_178)
    exact mul_ne_zero hD0 h_step_hyp_31108 (by simpa using hz)
  have h_mem_hyp_2100 : (z : ℝ) = ((CombinatoricsGraphNs1088 ^ b : ℕ) : ℝ) * ((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this ⊢
    linarith
  have matrix_linear_eq_lem_13028 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h_step_hyp_21172
  have hzb : |(z : ℝ)| ≤ Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b) := by
    rw [h_mem_hyp_2100, abs_mul, Nat.abs_cast]
    exact mul_le_mul hD (supp_coeff_le_of_mvpoly_poly_lem_80 _ hdl) (abs_nonneg _) (by positivity)
  have h_step_hyp_24494 : (𝓜.W.map (mvpolyPolyDef_454 κ t)).Monic := 𝓜.monic.1.map _
  have h_step_hyp_13212 : (𝓜.W.map (mvpolyPolyDef_454 κ t)).eval₂ (Rat.castHom L) ϑ = 0 := by rw [← abelian_heights_eq_of_mvpoly_poly_lem_64]; exact val_fld_2606
  have h_step_hyp_40776 : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), PolynomialRingsNs1488 b P → ∀ j,
      |(((P.map (mvpolyPolyDef_454 κ t)).coeff j : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact supp_coeff_le_of_mvpoly_poly_lem_80 _ (hP.2 j)
  have h_step_hyp_21490 : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), PolynomialRingsNs1488 b P → ∀ j,
      ∃ z : ℤ, ((CombinatoricsGraphNs1088 ^ b : ℕ) : ℚ) * (P.map (mvpolyPolyDef_454 κ t)).coeff j = z := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact h_closed_hyp_114 _ (hP.2 j).1
  have h_step_hyp_29278 : IsIntegral ℤ (((CombinatoricsGraphNs1088 ^ b : ℕ) : L) * ϑ) :=
    abelian_heights_prop_of_poly_coeff_lem_2 _ h_step_hyp_24494 _ (fun j _ => h_step_hyp_21490 _ hW j) ϑ h_step_hyp_13212
  have h_step_hyp_50328 : ((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 h_step_hyp_31108
  have zmodDef_48 : ∀ a, 𝓜.val κ t ϑ a =
      ((𝓜.el a).map (mvpolyPolyDef_454 κ t)).eval₂ (Rat.castHom L) ϑ / ((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : L) := fun a => by
    simp only [ArtinGaloisNs80.val]
    rw [abelian_heights_eq_of_mvpoly_poly_lem_64, witt_subspace_eq_of_mvpoly_poly_lem_412]
  set v : ℤ := z * ((CombinatoricsGraphNs1088 ^ b : ℕ) : ℤ) ^ b with h_step_hyp_56988
  have abs_sum_le_lem_246 : v ≠ 0 := mul_ne_zero h_step_hyp_21172 (pow_ne_zero _ (by exact_mod_cast pow_ne_zero _ h_ne_zero_hyp_178))
  have hvb : |(v : ℝ)| ≤ Real.exp J ^ IsAbelianHeightsLePred34 b := by
    rw [h_step_hyp_56988]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (CombinatoricsGraphNs1088 : ℝ) ^ b)]
    have hD' : ((CombinatoricsGraphNs1088 : ℝ) ^ b) ≤ Real.exp J ^ (b * b * b) := by exact_mod_cast hD
    calc |(z : ℝ)| * ((CombinatoricsGraphNs1088 : ℝ) ^ b) ^ b ≤
          (Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b)) * (Real.exp J ^ (b * b * b)) ^ b := by
          gcongr
      _ = Real.exp J ^ (b * b * b + (b + b * b) + b * b * b * b) := by ring
      _ ≤ Real.exp J ^ IsAbelianHeightsLePred34 b := pow_le_pow_right₀ val_fld_2826 (by unfold IsAbelianHeightsLePred34; exact Nat.le_add_right _ _)
  refine ⟨v, abs_sum_le_lem_246, ?_, fun a => ⟨?_, fun τ => ?_⟩⟩
  ·
    simp only [artinGaloisDef]
    have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs abs_sum_le_lem_246
    rw [max_eq_right h1]
    calc Real.log |(v : ℝ)| ≤ Real.log (Real.exp J ^ IsAbelianHeightsLePred34 b) := Real.log_le_log (by linarith) hvb
      _ = IsAbelianHeightsLePred34 b * J := by rw [Real.log_pow, Real.log_exp]
  ·
    have heq : (v : L) * 𝓜.val κ t ϑ a =
        ((CombinatoricsGraphNs1088 ^ b : ℕ) : L) ^ (b + 1) * ((𝓜.el a).map (mvpolyPolyDef_454 κ t)).eval₂ (Rat.castHom L) ϑ := by
      have h_mem_hyp_3538 : (z : L) = ((CombinatoricsGraphNs1088 ^ b : ℕ) : L) * ((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : L) := by
        have := congrArg (fun q : ℚ => (q : L)) hz
        push_cast at this ⊢
        exact this.symm
      rw [zmodDef_48, h_step_hyp_56988]
      push_cast
      push_cast at h_mem_hyp_3538
      rw [h_mem_hyp_3538]
      field_simp
      ring
    rw [heq]
    exact abelian_heights_prop_of_poly_coeff_lem_4 _ ((Polynomial.natDegree_map_le).trans (h_le_hyp_4608 a).1) _ (h_step_hyp_21490 _ (h_le_hyp_4608 a)) ϑ h_step_hyp_29278
  ·
    have hτ : τ.comp (Rat.castHom L) = Rat.castHom ℂ := RingHom.ext_rat _ _
    have hθ : (𝓜.W.map (mvpolyPolyDef_454 κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ) = 0 := by
      have := congrArg τ h_step_hyp_13212
      rw [Polynomial.hom_eval₂, map_zero, hτ] at this
      exact this
    have hM : (0 : ℝ) ≤ Real.exp J ^ (b + b * b) := by positivity
    have hM1 : (1 : ℝ) ≤ Real.exp J ^ (b + b * b) := one_le_pow₀ val_fld_2826
    have h_step_hyp_32730 := norm_le_of_sum_lem_26 _ h_step_hyp_24494 hM (fun j _ => h_step_hyp_40776 _ hW j) (τ ϑ) hθ
    have hR : Real.exp J ^ (b + b * b) + 1 ≤ Real.exp J ^ (b + b * b + 1) := by
      rw [pow_succ]
      nlinarith
    have IsPolyCoeffNatDegLePred6 : ((𝓜.el a).map (mvpolyPolyDef_454 κ t)).natDegree ≤ b := (Polynomial.natDegree_map_le).trans (h_le_hyp_4608 a).1
    have h_eq_hyp_1938 := mvpoly_poly_norm_exists_lem_10 ((𝓜.el a).map (mvpolyPolyDef_454 κ t)) (by linarith) (h_step_hyp_40776 _ (h_le_hyp_4608 a)) (τ ϑ) h_step_hyp_32730
    have hb1 : ((b : ℝ) + 1) ≤ Real.exp J ^ b := by
      have h2b : ((b + 1 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self
      push_cast at h2b
      exact h2b.trans (pow_le_pow_left₀ (by norm_num) val_fld_1674 b)
    set PolynomialRingsNs1260 : ℝ := Real.exp J ^ b * (Real.exp J ^ (b + b * b) * (Real.exp J ^ (b + b * b + 1)) ^ b) with h_step_hyp_32294
    have hPb : ‖((𝓜.el a).map (mvpolyPolyDef_454 κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ PolynomialRingsNs1260 := by
      refine h_eq_hyp_1938.trans ?_
      have core_arithmetic_eq_lem_3242 : (((𝓜.el a).map (mvpolyPolyDef_454 κ t)).natDegree : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (((𝓜.el a).map (mvpolyPolyDef_454 κ t)).natDegree : ℝ) ≤ b := by exact_mod_cast IsPolyCoeffNatDegLePred6
        linarith
      have h_step_hyp_29856 : (Real.exp J ^ (b + b * b) + 1) ^ ((𝓜.el a).map (mvpolyPolyDef_454 κ t)).natDegree ≤
          (Real.exp J ^ (b + b * b + 1)) ^ b :=
        (pow_le_pow_right₀ (by linarith) IsPolyCoeffNatDegLePred6).trans (pow_le_pow_left₀ (by positivity) hR b)
      rw [h_step_hyp_32294]
      gcongr
      exact core_arithmetic_eq_lem_3242.trans hb1
    have h_norm_hyp_68 : ‖(((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : ℂ))‖ = |((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : ℝ)| := Complex.norm_ratCast _
    have h_abs_lt_hyp_34 : 0 < |((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 h_step_hyp_31108)
    have h_abs_hyp_14 : |(z : ℝ)| = ((CombinatoricsGraphNs1088 ^ b : ℕ) : ℝ) * |((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : ℝ)| := by
      rw [h_mem_hyp_2100, abs_mul, Nat.abs_cast]
    rw [zmodDef_48, map_div₀, Polynomial.hom_eval₂, hτ, map_ratCast, norm_div, h_norm_hyp_68, div_le_iff₀ h_abs_lt_hyp_34,
      Real.exp_nat_mul]
    have h_le_hyp_12104 : 0 ≤ PolynomialRingsNs1260 := by positivity
    calc ‖((𝓜.el a).map (mvpolyPolyDef_454 κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ PolynomialRingsNs1260 := hPb
      _ ≤ PolynomialRingsNs1260 * |(z : ℝ)| := le_mul_of_one_le_right h_le_hyp_12104 matrix_linear_eq_lem_13028
      _ = (PolynomialRingsNs1260 * ((CombinatoricsGraphNs1088 ^ b : ℕ) : ℝ)) * |((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : ℝ)| := by rw [h_abs_hyp_14]; ring
      _ ≤ Real.exp J ^ IsAbelianHeightsLePred34 b * |((mvpolyPolyDef_454 κ t 𝓜.dl : ℚ) : ℝ)| := by
        gcongr
        calc PolynomialRingsNs1260 * ((CombinatoricsGraphNs1088 ^ b : ℕ) : ℝ) ≤ PolynomialRingsNs1260 * Real.exp J ^ (b * b * b) := by gcongr
          _ = Real.exp J ^ (b + ((b + b * b) + (b + b * b + 1) * b) + b * b                * b) := by rw [h_step_hyp_32294]; ring
          _ ≤ Real.exp J ^ IsAbelianHeightsLePred34 b := pow_le_pow_right₀ val_fld_2826 (by unfold               IsAbelianHeightsLePred34; exact Nat.le_add_left _ _)

theorem polynomial_rings_lt_lem_110 : PolynomialRingsNs2050 := by
  intro γ Φ B _ _ s 𝓜 k hk
  obtain ⟨b, hsk, hdl, hW, h_le_hyp_4608⟩ := ((Filter.eventually_ge_atTop (s + k)).and ((mvpoly_poly_supp_eventually_lem_6 𝓜.dl).and
    ((poly_supp_eventually_of_mvpoly_lem 𝓜.W).and (Filter.eventually_all.2 fun f => poly_supp_eventually_of_mvpoly_lem (𝓜.el f))))).exists
  refine ⟨IsAbelianHeightsLePred34 b, 1, fun J κ t L _ _ ϑ matrix_eq_zero_lem_168 hκ _ ht h_step_hyp_31108 val_fld_2606 => ?_⟩
  exact abelian_heights_ne_zero_of_log_height_lem 𝓜 hk (by omega) (by omega) hdl hW h_le_hyp_4608 (by exact_mod_cast matrix_eq_zero_lem_168) hκ ht h_step_hyp_31108 val_fld_2606

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
