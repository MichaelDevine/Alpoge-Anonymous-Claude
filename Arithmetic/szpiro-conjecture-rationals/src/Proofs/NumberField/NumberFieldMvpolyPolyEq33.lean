module
public import Proofs.Galois.GaloisNumberFieldMvpoly6
public import Proofs.WittVector.WittGaloisNumberField

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs239

namespace NumberFieldMvpolyNs2

theorem eq_of_mvpoly_ring_hom_lem_2 {γ ι S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (c : γ → ℤ) (x : ι → S)
    (F : MvPolynomial (γ ⊕ ι) ℤ) : φ (aux_sym_3563 c x F) = aux_sym_3563 c (fun i => φ (x i)) F := by
  simp only [aux_sym_3563, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem eq_of_mvpoly_lem_251 {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_3563 c (fun i => (t i : K)) F = ((aux_sym_3563 c t F : ℚ) : K) := by
  have h := eq_of_mvpoly_ring_hom_lem_2 (Rat.castHom K) c t F
  simp only [Rat.coe_castHom] at h
  exact h.symm

theorem eval_eq_of_mvpoly_poly_lem_9 {γ ι K : Type} [Field K] [CharZero K] (c : γ → ℤ) (t : ι → ℚ)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (y : K) :
    aux_sym_7206 c (fun i => (t i : K)) y P = (P.map (aux_sym_3563 c t)).eval₂ (Rat.castHom K) y := by
  rw [aux_sym_7206, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => by simp only [RingHom.comp_apply, Rat.coe_castHom]; exact eq_of_mvpoly_lem_251 c t F

theorem coeff_eval_le_of_mvpoly_lem {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℝ) {V : ℝ} (hV : 1 ≤ V) (hx : ∀ i, |x i| ≤ V)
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

theorem eval_eq_of_mvpoly_lem_54 {ι : Type} (F : MvPolynomial ι ℤ) (x : ι → ℚ) (d : ℕ)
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

theorem of_poly_coeff_lem_39 {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) (hP : P.Monic) (D : ℕ)
    (hD : ∀ j < P.natDegree, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (aux_sym_4395 : P.eval₂ (Rat.castHom L) ϑ = 0) : IsIntegral ℤ ((D : L) * ϑ) := by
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
  obtain ⟨Q, hQ, -, h_step_30683⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift ((Polynomial.monic_scaleRoots_iff _).2 hP)
  refine ⟨Q, h_step_30683, ?_⟩
  have h1 : algebraMap ℤ L = (Rat.castHom L).comp (Int.castRingHom ℚ) := RingHom.ext_int _ _
  rw [h1, ← Polynomial.eval₂_map, hQ]
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := P) (Rat.castHom L) ϑ (D : ℚ)
  rw [aux_sym_4395, mul_zero] at h2
  have h3 : (Rat.castHom L) (D : ℚ) = (D : L) := by simp
  rwa [h3] at h2

theorem eval_of_poly_coeff_lem_5 {L : Type} [Field L] [CharZero L] (P : Polynomial ℚ) {b : ℕ}
    (hP : P.natDegree ≤ b) (D : ℕ) (hc : ∀ j, ∃ z : ℤ, (D : ℚ) * P.coeff j = z) (ϑ : L)
    (aux_sym_4395 : IsIntegral ℤ ((D : L) * ϑ)) : IsIntegral ℤ ((D : L) ^ (b + 1) * P.eval₂ (Rat.castHom L) ϑ) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have h_step_13812 : j ≤ b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hP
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
  have h_step_26455 : IsIntegral ℤ (D : L) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (D : ℤ)))
  exact (hzI.mul (h_step_26455.pow _)).mul (aux_sym_4395.pow _)

theorem norm_le_of_complex_lem_113 (P : Polynomial ℚ) (hP : P.Monic) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j < P.natDegree, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ) (hθ : P.eval₂ (Rat.castHom ℂ) θ = 0) :
    ‖θ‖ ≤ M + 1 := by
  have hQ : (P.map (Rat.castHom ℂ)).Monic := hP.map _
  have aux_sym_5102 : (P.map (Rat.castHom ℂ)).IsRoot θ := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hθ
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hQ.ne_zero aux_sym_5102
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

theorem norm_eval_le_of_complex_lem_2 (P : Polynomial ℚ) {M R : ℝ} (hR : 1 ≤ R) (hc : ∀ j, |(P.coeff j : ℝ)| ≤ M) (θ : ℂ)
    (hθ : ‖θ‖ ≤ R) : ‖P.eval₂ (Rat.castHom ℂ) θ‖ ≤ (P.natDegree + 1) * (M * R ^ P.natDegree) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  have h_step_12338 : ∀ i ∈ Finset.range (P.natDegree + 1),
      ‖(Rat.castHom ℂ) (P.coeff i) * θ ^ i‖ ≤ M * R ^ P.natDegree := by
    intro i hi
    rw [norm_mul, norm_pow, Rat.coe_castHom, Complex.norm_ratCast]
    have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact mul_le_mul (hc i) ((pow_le_pow_left₀ (norm_nonneg _) hθ i).trans (pow_le_pow_right₀ hR hi'))
      (by positivity) ((abs_nonneg _).trans (hc i))
  refine (Finset.sum_le_sum h_step_12338).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem exp_le_lem_63 {x : ℤ} {J : ℝ} (h : aux_sym_17 x ≤ J) : |(x : ℝ)| ≤ Real.exp J := by
  simp only [aux_sym_17] at h
  have hpos : (0 : ℝ) < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 h)

theorem exp_le_lem_205 {q : ℚ} {B : ℝ} (h : Height.logHeight₁ q ≤ B) :
    |(q : ℝ)| ≤ Real.exp B ∧ (q.den : ℝ) ≤ Real.exp B := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le q.den_pos (le_max_right _ _))
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  rw [Nat.cast_max, max_le_iff] at hmax
  refine ⟨le_trans ?_ hmax.1, hmax.2⟩
  rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (Nat.one_le_cast.2 q.den_pos)

end NumberFieldMvpolyNs2

open NumberFieldMvpolyNs2

def auxDef_4138 (b : ℕ) : ℕ :=
  (b * b * b + (b + b * b) + b * b * b * b) + (b + ((b + b * b) + (b + b * b + 1) * b) + b * b * b)

theorem ring_hom_complex_ne_zero_of_number_field_lem {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) {k b : ℕ} (hk : 0 < k) (aux_sym_8713 : k ≤ b)
    (aux_sym_8090 : s ≤ b) (hdl : aux_sym_388 b 𝓜.dl) (hW : AuxNs4315 b 𝓜.W) (h_step_16731 : ∀ f, AuxNs4315 b (𝓜.el f))
    {J : ℝ} {κ : γ → ℤ} {t : Fin s → ℚ} {L : Type} [Field L] [NumberField L] {ϑ : L} (aux_sym_5952 : 1 ≤ J)
    (hκ : ∀ g, aux_sym_17 (κ g) ≤ J) (ht : ∀ i, Height.logHeight₁ (t i) ≤ k * J) (h_step_27451 : aux_sym_3563 κ t 𝓜.dl ≠ 0)
    (aux_sym_4395 : aux_sym_7206 κ (fun i => (t i : L)) ϑ 𝓜.W = 0) :
    ∃ v : ℤ, v ≠ 0 ∧ aux_sym_17 v ≤ auxDef_4138 b * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (auxDef_4138 b * J) := by
  have aux_sym_2947 : 2 ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
  have aux_sym_4735 : 1 ≤ Real.exp J := by linarith
  have h_step_30057 : ∀ g, |((κ g : ℤ) : ℝ)| ≤ Real.exp J ^ b := fun g =>
    (exp_le_lem_63 (hκ g)).trans (le_self_pow₀ aux_sym_4735 (by omega))
  have aux_sym_8993 : ∀ i, |((t i : ℚ) : ℝ)| ≤ Real.exp J ^ b ∧ ((t i).den : ℝ) ≤ Real.exp J ^ k := by
    intro i
    have h := exp_le_lem_205 (ht i)
    rw [Real.exp_nat_mul] at h
    exact ⟨h.1.trans (pow_le_pow_right₀ aux_sym_4735 aux_sym_8713), h.2⟩
  have hx : ∀ v, |Sum.elim (fun g => ((κ g : ℤ) : ℝ)) (fun i => ((t i : ℚ) : ℝ)) v| ≤ Real.exp J ^ b := by
    rintro (g | i)
    · exact h_step_30057 g
    · exact (aux_sym_8993 i).1
  have aux_sym_7917 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, aux_sym_388 b F →
      |((aux_sym_3563 κ t F : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := by
    intro F hF
    rw [← eq_of_mvpoly_lem_251]
    simp only [aux_sym_3563, coe_eval₂Hom]
    refine (coeff_eval_le_of_mvpoly_lem F _ (one_le_pow₀ aux_sym_4735) hx hF.1).trans ?_
    rw [pow_add, ← pow_mul]
    gcongr
    have h2 : ((∑ a ∈ F.support, (F.coeff a).natAbs : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 hF.2
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) aux_sym_2947 b)
  set aux_sym_10849 : ℕ := ∏ i, (t i).den with h_step_18739
  have h_step_5438 : aux_sym_10849 ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (t i).den_nz
  have h_step_3918 : (aux_sym_10849 : ℝ) ≤ Real.exp J ^ (b * b) := by
    rw [h_step_18739, Nat.cast_prod]
    calc ∏ i, ((t i).den : ℝ) ≤ ∏ _i : Fin s, Real.exp J ^ k :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (aux_sym_8993 i).2
      _ = Real.exp J ^ (k * s) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      _ ≤ Real.exp J ^ (b * b) := pow_le_pow_right₀ aux_sym_4735 (Nat.mul_le_mul aux_sym_8713 aux_sym_8090)
  have hxq : ∀ v, ∃ z : ℤ, (aux_sym_10849 : ℚ) * Sum.elim (fun g => ((κ g : ℤ) : ℚ)) t v = z := by
    rintro (g | i)
    · exact ⟨aux_sym_10849 * κ g, by push_cast; rfl⟩
    · obtain ⟨r, hr⟩ : (t i).den ∣ aux_sym_10849 := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      refine ⟨r * (t i).num, ?_⟩
      simp only [Sum.elim_inr]
      rw [hr]
      push_cast
      rw [← Rat.mul_den_eq_num (t i)]
      ring
  have h_step_47618 : ∀ F : MvPolynomial (γ ⊕ Fin s) ℤ, F.totalDegree ≤ b →
      ∃ z : ℤ, ((aux_sym_10849 ^ b : ℕ) : ℚ) * aux_sym_3563 κ t F = z := by
    intro F hF
    obtain ⟨z, hz⟩ := eval_eq_of_mvpoly_lem_54 F _ aux_sym_10849 hxq hF
    exact ⟨z, by push_cast; simpa [aux_sym_3563] using hz⟩
  have hD : ((aux_sym_10849 ^ b : ℕ) : ℝ) ≤ Real.exp J ^ (b * b * b) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_3918 b
  obtain ⟨z, hz⟩ := h_step_47618 𝓜.dl hdl.1
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    have hD0 : ((aux_sym_10849 ^ b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ h_step_5438)
    exact mul_ne_zero hD0 h_step_27451 (by simpa using hz)
  have h_step_27280 : (z : ℝ) = ((aux_sym_10849 ^ b : ℕ) : ℝ) * ((aux_sym_3563 κ t 𝓜.dl : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hz
    push_cast at this ⊢
    linarith
  have aux_sym_10234 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h_step_18726
  have hzb : |(z : ℝ)| ≤ Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b) := by
    rw [h_step_27280, abs_mul, Nat.abs_cast]
    exact mul_le_mul hD (aux_sym_7917 _ hdl) (abs_nonneg _) (by positivity)
  have h_step_21689 : (𝓜.W.map (aux_sym_3563 κ t)).Monic := 𝓜.monic.1.map _
  have h_step_11649 : (𝓜.W.map (aux_sym_3563 κ t)).eval₂ (Rat.castHom L) ϑ = 0 := by rw [← eval_eq_of_mvpoly_poly_lem_9]; exact aux_sym_4395
  have h_step_36023 : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), AuxNs4315 b P → ∀ j,
      |(((P.map (aux_sym_3563 κ t)).coeff j : ℚ) : ℝ)| ≤ Real.exp J ^ (b + b * b) := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact aux_sym_7917 _ (hP.2 j)
  have h_step_19006 : ∀ P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), AuxNs4315 b P → ∀ j,
      ∃ z : ℤ, ((aux_sym_10849 ^ b : ℕ) : ℚ) * (P.map (aux_sym_3563 κ t)).coeff j = z := fun P hP j => by
    rw [Polynomial.coeff_map]
    exact h_step_47618 _ (hP.2 j).1
  have h_step_25856 : IsIntegral ℤ (((aux_sym_10849 ^ b : ℕ) : L) * ϑ) :=
    of_poly_coeff_lem_39 _ h_step_21689 _ (fun j _ => h_step_19006 _ hW j) ϑ h_step_11649
  have h_step_44546 : ((aux_sym_3563 κ t 𝓜.dl : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 h_step_27451
  have aux_sym_1515 : ∀ a, 𝓜.val κ t ϑ a =
      ((𝓜.el a).map (aux_sym_3563 κ t)).eval₂ (Rat.castHom L) ϑ / ((aux_sym_3563 κ t 𝓜.dl : ℚ) : L) := fun a => by
    simp only [AuxNs400.val]
    rw [eval_eq_of_mvpoly_poly_lem_9, eq_of_mvpoly_lem_251]
  set v : ℤ := z * ((aux_sym_10849 ^ b : ℕ) : ℤ) ^ b with h_step_50439
  have aux_sym_10642 : v ≠ 0 := mul_ne_zero h_step_18726 (pow_ne_zero _ (by exact_mod_cast pow_ne_zero _ h_step_5438))
  have hvb : |(v : ℝ)| ≤ Real.exp J ^ auxDef_4138 b := by
    rw [h_step_50439]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (aux_sym_10849 : ℝ) ^ b)]
    have hD' : ((aux_sym_10849 : ℝ) ^ b) ≤ Real.exp J ^ (b * b * b) := by exact_mod_cast hD
    calc |(z : ℝ)| * ((aux_sym_10849 : ℝ) ^ b) ^ b ≤
          (Real.exp J ^ (b * b * b) * Real.exp J ^ (b + b * b)) * (Real.exp J ^ (b * b * b)) ^ b := by
          gcongr
      _ = Real.exp J ^ (b * b * b + (b + b * b) + b * b * b * b) := by ring
      _ ≤ Real.exp J ^ auxDef_4138 b := pow_le_pow_right₀ aux_sym_4735 (by unfold auxDef_4138; exact Nat.le_add_right _ _)
  refine ⟨v, aux_sym_10642, ?_, fun a => ⟨?_, fun τ => ?_⟩⟩
  ·
    simp only [aux_sym_17]
    have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs aux_sym_10642
    rw [max_eq_right h1]
    calc Real.log |(v : ℝ)| ≤ Real.log (Real.exp J ^ auxDef_4138 b) := Real.log_le_log (by linarith) hvb
      _ = auxDef_4138 b * J := by rw [Real.log_pow, Real.log_exp]
  ·
    have heq : (v : L) * 𝓜.val κ t ϑ a =
        ((aux_sym_10849 ^ b : ℕ) : L) ^ (b + 1) * ((𝓜.el a).map (aux_sym_3563 κ t)).eval₂ (Rat.castHom L) ϑ := by
      have h_step_45742 : (z : L) = ((aux_sym_10849 ^ b : ℕ) : L) * ((aux_sym_3563 κ t 𝓜.dl : ℚ) : L) := by
        have := congrArg (fun q : ℚ => (q : L)) hz
        push_cast at this ⊢
        exact this.symm
      rw [aux_sym_1515, h_step_50439]
      push_cast
      push_cast at h_step_45742
      rw [h_step_45742]
      field_simp
      ring
    rw [heq]
    exact eval_of_poly_coeff_lem_5 _ ((Polynomial.natDegree_map_le).trans (h_step_16731 a).1) _ (h_step_19006 _ (h_step_16731 a)) ϑ h_step_25856
  ·
    have hτ : τ.comp (Rat.castHom L) = Rat.castHom ℂ := RingHom.ext_rat _ _
    have hθ : (𝓜.W.map (aux_sym_3563 κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ) = 0 := by
      have := congrArg τ h_step_11649
      rw [Polynomial.hom_eval₂, map_zero, hτ] at this
      exact this
    have hM : (0 : ℝ) ≤ Real.exp J ^ (b + b * b) := by positivity
    have hM1 : (1 : ℝ) ≤ Real.exp J ^ (b + b * b) := one_le_pow₀ aux_sym_4735
    have h_step_28844 := norm_le_of_complex_lem_113 _ h_step_21689 hM (fun j _ => h_step_36023 _ hW j) (τ ϑ) hθ
    have hR : Real.exp J ^ (b + b * b) + 1 ≤ Real.exp J ^ (b + b * b + 1) := by
      rw [pow_succ]
      nlinarith
    have aux_sym_8921 : ((𝓜.el a).map (aux_sym_3563 κ t)).natDegree ≤ b := (Polynomial.natDegree_map_le).trans (h_step_16731 a).1
    have h_step_10947 := norm_eval_le_of_complex_lem_2 ((𝓜.el a).map (aux_sym_3563 κ t)) (by linarith) (h_step_36023 _ (h_step_16731 a)) (τ ϑ) h_step_28844
    have hb1 : ((b : ℝ) + 1) ≤ Real.exp J ^ b := by
      have h2b : ((b + 1 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self
      push_cast at h2b
      exact h2b.trans (pow_le_pow_left₀ (by norm_num) aux_sym_2947 b)
    set aux_sym_5800 : ℝ := Real.exp J ^ b * (Real.exp J ^ (b + b * b) * (Real.exp J ^ (b + b * b + 1)) ^ b) with h_step_28472
    have hPb : ‖((𝓜.el a).map (aux_sym_3563 κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ aux_sym_5800 := by
      refine h_step_10947.trans ?_
      have aux_sym_1538 : (((𝓜.el a).map (aux_sym_3563 κ t)).natDegree : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (((𝓜.el a).map (aux_sym_3563 κ t)).natDegree : ℝ) ≤ b := by exact_mod_cast aux_sym_8921
        linarith
      have h_step_26370 : (Real.exp J ^ (b + b * b) + 1) ^ ((𝓜.el a).map (aux_sym_3563 κ t)).natDegree ≤
          (Real.exp J ^ (b + b * b + 1)) ^ b :=
        (pow_le_pow_right₀ (by linarith) aux_sym_8921).trans (pow_le_pow_left₀ (by positivity) hR b)
      rw [h_step_28472]
      gcongr
      exact aux_sym_1538.trans hb1
    have h_step_22493 : ‖(((aux_sym_3563 κ t 𝓜.dl : ℚ) : ℂ))‖ = |((aux_sym_3563 κ t 𝓜.dl : ℚ) : ℝ)| := Complex.norm_ratCast _
    have h_step_52146 : 0 < |((aux_sym_3563 κ t 𝓜.dl : ℚ) : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 h_step_27451)
    have h_step_3577 : |(z : ℝ)| = ((aux_sym_10849 ^ b : ℕ) : ℝ) * |((aux_sym_3563 κ t 𝓜.dl : ℚ) : ℝ)| := by
      rw [h_step_27280, abs_mul, Nat.abs_cast]
    rw [aux_sym_1515, map_div₀, Polynomial.hom_eval₂, hτ, map_ratCast, norm_div, h_step_22493, div_le_iff₀ h_step_52146,
      Real.exp_nat_mul]
    have h_step_43540 : 0 ≤ aux_sym_5800 := by positivity
    calc ‖((𝓜.el a).map (aux_sym_3563 κ t)).eval₂ (Rat.castHom ℂ) (τ ϑ)‖ ≤ aux_sym_5800 := hPb
      _ ≤ aux_sym_5800 * |(z : ℝ)| := le_mul_of_one_le_right h_step_43540 aux_sym_10234
      _ = (aux_sym_5800 * ((aux_sym_10849 ^ b : ℕ) : ℝ)) * |((aux_sym_3563 κ t 𝓜.dl : ℚ) : ℝ)| := by rw [h_step_3577]; ring
      _ ≤ Real.exp J ^ auxDef_4138 b * |((aux_sym_3563 κ t 𝓜.dl : ℚ) : ℝ)| := by
        gcongr
        calc aux_sym_5800 * ((aux_sym_10849 ^ b : ℕ) : ℝ) ≤ aux_sym_5800 * Real.exp J ^ (b * b * b) := by gcongr
          _ = Real.exp J ^ (b + ((b + b * b) + (b + b * b + 1) * b) + b * b                * b) := by rw [h_step_28472]; ring
          _ ≤ Real.exp J ^ auxDef_4138 b := pow_le_pow_right₀ aux_sym_4735 (by unfold               auxDef_4138; exact Nat.le_add_left _ _)

theorem aux_lem_12422 : AuxNs6102 := by
  intro γ Φ B _ _ s 𝓜 k hk
  obtain ⟨b, hsk, hdl, hW, h_step_16731⟩ := ((Filter.eventually_ge_atTop (s + k)).and ((eventually_filter_of_mvpoly_lem_5 𝓜.dl).and
    ((eventually_filter_of_mvpoly_lem_4 𝓜.W).and (Filter.eventually_all.2 fun f => eventually_filter_of_mvpoly_lem_4 (𝓜.el f))))).exists
  refine ⟨auxDef_4138 b, 1, fun J κ t L _ _ ϑ aux_sym_5952 hκ _ ht h_step_27451 aux_sym_4395 => ?_⟩
  exact ring_hom_complex_ne_zero_of_number_field_lem 𝓜 hk (by omega) (by omega) hdl hW h_step_16731 (by exact_mod_cast aux_sym_5952) hκ ht h_step_27451 aux_sym_4395

end aux_sym_5167.aux_sym_10678.AuxNs5246
