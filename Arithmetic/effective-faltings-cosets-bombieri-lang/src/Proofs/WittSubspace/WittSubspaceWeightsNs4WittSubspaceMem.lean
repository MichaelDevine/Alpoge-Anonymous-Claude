module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceWeightNs10.Core

namespace WittSubspaceNs274

theorem witt_subspace_mem_lem_182 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (h : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem core_arithmetic_le_lem_42 {σ : Type} {κ κ' m : ℕ} {J : ℝ} {t : σ → ℚ} (h : MatrixLinearNs100 κ m J t) (hκ : κ ≤ κ') :
    MatrixLinearNs100 κ' m J t := by
  obtain ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6, matrix_linear_eq_lem_10524⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  exact ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6.trans hκ, matrix_linear_eq_lem_10524⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem mvpoly_poly_prop_lem_340 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) :
    (mvpolyPolyDef_454 c x).comp (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom =
      mvpolyPolyDef_454 c (fun i => x (e i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [mvpolyPolyDef_454]
  · rintro (g | i) <;> simp [mvpolyPolyDef_454]

theorem mvpoly_poly_eq_lem_1184 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    zmodDef_250 c x Θ (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom) =
      zmodDef_250 c (fun i => x (e i)) Θ a := by
  rw [zmodDef_250, Polynomial.eval₂_map, mvpoly_poly_prop_lem_340, zmodDef_250]

theorem mvpoly_poly_eq_lem_2232 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom).map
      (mvpolyPolyDef_454 c x) = a.map (mvpolyPolyDef_454 c fun i => x (e i)) := by
  rw [Polynomial.map_map, mvpoly_poly_prop_lem_340]

theorem mvpoly_poly_eq_zero_lem_58 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) : zmodDef_250 c x Θ 0 = 0 := by
  simp [zmodDef_250]

theorem witt_subspace_eq_of_mvpoly_poly_lem_412 {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mvpolyPolyDef_454 c (fun i => ((t i : ℚ) : L)) P = ((mvpolyPolyDef_454 c t P : ℚ) : L) := by
  have h : (Rat.castHom L).comp (mvpolyPolyDef_454 c t) = mvpolyPolyDef_454 c (fun i => ((t i : ℚ) : L)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyPolyDef_454]
    · rintro (g | i) <;> simp [mvpolyPolyDef_454]
  exact (RingHom.congr_fun h P).symm

theorem witt_subspace_eq_lem_1376 {L : Type} [Field L] {u : L} (hu : u ≠ 0) (z : ℤ) :
    u ^ z = u ^ z.toNat / u ^ (-z).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg z]
  rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast]

theorem padic_val_le_of_prime_lem_14 {q : ℕ} [Fact q.Prime] {v z : ℤ} {x : ℚ} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hq : ¬ (q : ℤ) ∣ v) (hz : (z : ℚ) = v * x) : 0 ≤ padicValRat q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h_step_hyp_21172 : z ≠ 0 := by
    rintro rfl
    simp [core_arithmetic_eq_lem_15176, hx] at hz
  have hx' : x = z / v := by
    rw [hz]
    field_simp
  rw [hx', padicValRat.div (by exact_mod_cast h_step_hyp_21172) (by exact_mod_cast core_arithmetic_eq_lem_15176), padicValRat.of_int,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hq]
  simp

theorem log_sum_le_of_prime_lem_44 (hM : PadicValLogPrimeStruct4) {v : ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) {Ps : Finset Nat.Primes}
    (hPs : ∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) : ∑ q ∈ Ps, Real.log (q : ℕ) ≤ artinGaloisDef v := by
  obtain ⟨Ps', -, h_step_hyp_36476, hsum, -, -⟩ := hM Unit v (fun _ => ()) (fun _ => 0) core_arithmetic_eq_lem_15176 (fun _ _ => Nat.zero_le _)
  have hP : Ps' = Ps := Finset.ext fun q => (h_step_hyp_36476 q).trans (hPs q).symm
  rw [← hP, ← hsum]
  refine Finset.sum_le_sum fun q hq => ?_
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have h1 : 1 ≤ padicValInt q v :=
    one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr core_arithmetic_eq_lem_15176) (Int.natCast_dvd.mp ((h_step_hyp_36476 q).mp hq))
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  calc Real.log (q : ℕ) = 1 * Real.log (q : ℕ) := (one_mul _).symm
    _ ≤ (padicValInt q v : ℝ) * Real.log (q : ℕ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) diff_on_diff_exists_lem_8

theorem witt_subspace_prop_lem_470 {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B} {𝒜 : wittSubspaceDef_950 γ Φ B s A}
    (h : IsWittSubspaceEqPred1530 𝓜 l c W D₀ 𝒜) {cp : γ → ℤ} (hH : 𝓜.MatrixLinearNs622 cp) : 𝒜.MatrixLinearNs622 cp := by
  obtain ⟨-, hW, hnone, hsome, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  intro S _ x Θ hD h_prod_ne_zero_hyp_6
  obtain ⟨hD', -⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 cp S x Θ
  have hdl := (hD'.mp hD).1
  rw [hW, mvpoly_poly_eq_lem_1184] at h_prod_ne_zero_hyp_6
  obtain ⟨diff_deriv_eq_lem_12, hinv, -⟩ := hH S (fun i => x (.inl i)) Θ
    (fun f => ↑hdl.unit⁻¹ * zmodDef_250 cp (fun i => x (.inl i)) Θ (𝓜.el f)) hdl h_prod_ne_zero_hyp_6
    (fun f => by rw [← mul_assoc, hdl.mul_val_inv, one_mul])
  refine ⟨?_, ?_⟩
  · rw [hW, Polynomial.derivative_map, mvpoly_poly_eq_lem_1184]
    exact diff_deriv_eq_lem_12
  · rintro f (_ | i)
    · rw [(hnone f).1, (hnone f).2, mvpoly_poly_eq_zero_lem_58]
      simp [zmodDef_250]
    · rw [(hsome f i).1, (hsome f i).2, mvpoly_poly_eq_lem_1184, mvpoly_poly_eq_lem_1184]
      exact (hinv _).2

theorem witt_subspace_prop_lem_396 {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ B} {𝒜 : wittSubspaceDef_950 γ Φ B s A}
    (h : IsWittSubspaceEqPred1530 𝓜 l c W D₀ 𝒜) (cp : γ → ℤ) (t : Fin s → ℚ) (a : WittSubspaceNs338 B s A × Bool → ℚ)
    {L : Type} [Field L] [NumberField L] (ϑ : L) (hdl : mvpolyPolyDef_454 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0)
    (ha : ∀ n, a n ≠ 0) (f : WittSubspaceNs338 B s A) :
    (∀ P : L → Prop, ((∀ y, P ((a (f, true) : L) * 𝓜.val cp t ϑ y)) ∧ P (a (f, true) : L) ∧
        P (a (f, false) : L) ∧ ∀ i, P ((a (f, false) : L) ^ (f.mvpolyPolyIdealDef_196 i + f.expDef_4) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i))) ∧
          P (𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.mvpolyPolyIdealDef_196 i))) →
      (∀ i, P (𝒜.artinGaloisDef_864 cp (Sum.elim t a) ϑ f i)) ∧ ∀ i, P (𝒜.artinGaloisDef_98 cp (Sum.elim t a) ϑ f i)) ∧
    𝒜.wittSubspaceDef_30 cp (Sum.elim t a) ϑ f =
      𝓜.val cp t ϑ (𝓜.absDef_232 f.1) ^ l / ((a (f, true) : L) ^ D₀ * (a (f, false) : L) ^ f.sumDef_144 l c W) ∧
    𝒜.convexMeasureDef_152 cp (Sum.elim t a) ϑ f none = 0 ∧
    ∀ i, 𝒜.convexMeasureDef_152 cp (Sum.elim t a) ϑ f (some i) = mvpolyPolyDef_454 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl * 𝓜.val cp t ϑ (𝓜.fr f.1 i) := by
  obtain ⟨-, -, hnone, hsome, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  obtain ⟨hD, hf⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 cp L (WittSubspaceNs1056.IsConvexMeasureExistsPred2 (Sum.elim t a) L) ϑ
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := hf f
  have hu : ((a (f, false) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hϖ : ((a (f, true) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hD0 : mvpolyPolyDef_454 cp (WittSubspaceNs1056.IsConvexMeasureExistsPred2 (Sum.elim t a) L) 𝒜.D ≠ 0 :=
    (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr (ha n))⟩).ne_zero
  simp only [WittSubspaceNs1056.IsConvexMeasureExistsPred2, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 hD0
  have hxi : ∀ i, 𝒜.convexMeasureDef_152 cp (Sum.elim t a) ϑ f (some i) = zmodDef_250 cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)) := by
    intro i
    rw [WittSubspaceNs1056.convexMeasureDef_152, (hsome f i).2, mvpoly_poly_eq_lem_1184]
    rfl
  have hy1 : ∀ y, 𝒜.artinGaloisDef_864 cp (Sum.elim t a) ϑ f (.inl y) = (a (f, true) : L) * 𝓜.val cp t ϑ y := by
    intro y
    simp only [WittSubspaceNs1056.artinGaloisDef_864, WittSubspaceNs1056.IsConvexMeasureExistsPred2, ArtinGaloisNs80.val]
    rw [div_eq_iff hD0]
    field_simp
    linear_combination h1 y
  have hy2 : 𝒜.artinGaloisDef_864 cp (Sum.elim t a) ϑ f (.inr (.inl ())) = (a (f, true) : L) := by
    simp only [WittSubspaceNs1056.artinGaloisDef_864, WittSubspaceNs1056.IsConvexMeasureExistsPred2]
    rw [div_eq_iff hD0, h2]
    ring
  have h_eq_hyp_7082 : ∀ i, 𝒜.artinGaloisDef_864 cp (Sum.elim t a) ϑ f (.inr (.inr i)) =
      (a (f, false) : L) ^ (f.mvpolyPolyIdealDef_196 i + f.expDef_4) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i)) := by
    intro i
    simp only [WittSubspaceNs1056.artinGaloisDef_864, WittSubspaceNs1056.IsConvexMeasureExistsPred2, ArtinGaloisNs80.val]
    rw [witt_subspace_eq_lem_1376 hu, div_eq_iff hD0]
    field_simp
    linear_combination h3 i
  have matrix_linear_eq_lem_13028 : 𝒜.artinGaloisDef_98 cp (Sum.elim t a) ϑ f none = (a (f, false) : L) := by
    simp only [WittSubspaceNs1056.artinGaloisDef_98, WittSubspaceNs1056.convexMeasureDef_152, (hnone f).2, mvpoly_poly_eq_zero_lem_58, WittSubspaceNs1056.IsConvexMeasureExistsPred2]
    rw [div_eq_iff hD0, h5]
    ring
  have hz2 : ∀ i, 𝒜.artinGaloisDef_98 cp (Sum.elim t a) ϑ f (some i) =
      𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.mvpolyPolyIdealDef_196 i) := by
    intro i
    rw [WittSubspaceNs1056.artinGaloisDef_98, hxi]
    simp only [WittSubspaceNs1056.IsConvexMeasureExistsPred2, ArtinGaloisNs80.val]
    rw [witt_subspace_eq_lem_1376 hu, neg_neg, div_eq_iff hD0]
    field_simp
    linear_combination core_arithmetic_eq_lem_23628 i (zmodDef_250 cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)))
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, ?_, fun i => ?_⟩
  · rintro (y | ⟨⟩ | i)
    · rw [hy1]
      exact hP.1 y
    · rw [hy2]
      exact hP.2.1
    · rw [h_eq_hyp_7082]
      exact (hP.2.2.2 i).1
  · rintro (_ | i)
    · rw [matrix_linear_eq_lem_13028]
      exact hP.2.2.1
    · rw [hz2]
      exact (hP.2.2.2 i).2
  · simp only [WittSubspaceNs1056.wittSubspaceDef_30, WittSubspaceNs1056.IsConvexMeasureExistsPred2, ArtinGaloisNs80.val]
    rw [div_pow, div_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ hdl) (mul_ne_zero (pow_ne_zero _ hϖ)
      (pow_ne_zero _ hu))), div_mul_eq_mul_div, div_eq_iff hD0]
    linear_combination h4
  · simp only [WittSubspaceNs1056.convexMeasureDef_152, (hnone f).2, mvpoly_poly_eq_zero_lem_58]
  · rw [hxi, ArtinGaloisNs80.val]
    field_simp

theorem abelian_heights_le_lem_226 (J X h_step_hyp_14864 : ℝ) (k k' l D₀ c s C₁ W A dg : ℕ) (hk : 0 < k)
    (hl : l = k * ((2 * D₀ + c + s + 3) * C₁ + 3)) (hk' : 1 ≤ k') (h_lt_hyp_1466 : 0 ≤ J)
    (h_eq_hyp_6070 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * h_step_hyp_14864 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (h_step_hyp_14864 + (dg : ℝ) ^ 2) := by
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h_le_hyp_7752 : (k : ℝ) * (J / k) = J := by field_simp
  have h_diff_on_diff_hyp_36 : (l : ℝ) * (J / k) ≤ l * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
  have h_le_hyp_4776 : (l : ℝ) * (J / k) = (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) + 3 * J := by
    calc (l : ℝ) * (J / k) = ((2 * (D₀ : ℝ) + c + s + 3) * C₁ + 3) * ((k : ℝ) * (J / k)) := by
          rw [hl]
          push_cast
          ring
      _ = _ := by
          rw [h_le_hyp_7752]
          ring
  have h_le_hyp_572 : J / k' ≤ J := div_le_self h_lt_hyp_1466 (by exact_mod_cast hk')
  have hA : (A : ℝ) * (h_step_hyp_14864 + (dg : ℝ) ^ 2) = A * h_step_hyp_14864 + A * dg ^ 2 := by ring
  linarith

end WittSubspaceNs274

open WittSubspaceNs274 in
theorem witt_subspace_eq_lem_2446 : IsWittSubspaceEqPred118 := by
  intro h_step_hyp_7626 hCF val_fld_6544 h_step_hyp_31332 hM h_step_hyp_44288
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨c, D₀, hc, h_eq_hyp_862⟩ := hCF γ Φ B s 𝓜 hs
  obtain ⟨C₁, J₁, h_step_hyp_62958⟩ := val_fld_6544 γ Φ B s 𝓜 k hk
  set l : ℕ := k * ((2 * D₀ + c + s + 3) * C₁ + 3) with hl
  set W : ℕ := 2 ^ l * s * (l + c) + c with hW
  set dg : ℕ := k + 1 + 𝓜.W.natDegree + ∑ f, (𝓜.mp f).natDegree with matrix_linear_eq_lem_5466
  obtain ⟨C, h_step_hyp_14444⟩ := h_step_hyp_44288 dg (2 ^ l + 1) (Nat.succ_pos _)
  set A : ℕ := W + C * (4 * W + 1) with hA
  set k' : ℕ := k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W with hk'
  have h_prod_ne_zero_hyp_6 : 0 < W := Nat.lt_of_lt_of_le hc (Nat.le_add_left _ _)
  choose 𝒜 h_step_hyp_63300 h𝒜 using fun artin_galois_mem_lem_526 : WittSubspaceNs338 B s A => h_step_hyp_7626 γ Φ B s A l c W D₀ 𝓜 artin_galois_mem_lem_526
  have h_nat_deg_eq_hyp_34 : ∀ artin_galois_mem_lem_526, (𝒜 artin_galois_mem_lem_526).W.natDegree ≤ dg := by
    intro artin_galois_mem_lem_526
    obtain ⟨-, h_step_hyp_38784, -, -, -⟩ := h𝒜 artin_galois_mem_lem_526
    rw [h_step_hyp_38784]
    exact Polynomial.natDegree_map_le.trans (by omega)
  have h_step_hyp_14150 : ∀ artin_galois_mem_lem_526 f i, ((𝒜 artin_galois_mem_lem_526).witt_subspace_eq_lem_2366 f i).natDegree ≤ dg := by
    intro artin_galois_mem_lem_526 f i
    obtain ⟨-, -, hnone, hsome, -⟩ := h𝒜 artin_galois_mem_lem_526
    rcases i with _ | i
    · rw [(hnone f).1, Polynomial.natDegree_X]
      omega
    · rw [(hsome f i).1]
      refine Polynomial.natDegree_map_le.trans ?_
      have := Finset.single_le_sum (f := fun g => (𝓜.mp g).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (𝓜.fr f.1 i))
      omega
  choose h_step_hyp_51154 h_step_hyp_25028 using fun artin_galois_mem_lem_526 => h_step_hyp_14444 γ (Fin s) (WittSubspaceNs338 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s))
    (WittSubspaceNs338 B s A) (𝒜 artin_galois_mem_lem_526) (4 * W) k' (by omega) (h_nat_deg_eq_hyp_34 artin_galois_mem_lem_526) (h_step_hyp_14150 artin_galois_mem_lem_526)
  refine ⟨∑ artin_galois_mem_lem_526, h_step_hyp_51154 artin_galois_mem_lem_526, fun m => ?_⟩
  choose h_step_hyp_31296 CoreArithmeticNs2378 h_le_hyp_6572 using fun artin_galois_mem_lem_526 => h_step_hyp_25028 artin_galois_mem_lem_526 m
  refine ⟨J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ artin_galois_mem_lem_526, h_step_hyp_31296 artin_galois_mem_lem_526, A + 1 + ∑ artin_galois_mem_lem_526, CoreArithmeticNs2378 artin_galois_mem_lem_526, ?_⟩
  intro J cp t E matrix_eq_zero_lem_168 hQ h_step_hyp_908 ht hdl hsep hE h_le_hyp_1350 L _ _ _ ϑ w β τ βi hcard h_step_hyp_25882 h_step_hyp_60702 h_step_hyp_4764 hw h_eq_hyp_1620
  have combinatorics_graph_ne_zero_lem_98 : ∀ x : ℤ, 0 ≤ artinGaloisDef x := fun x => Real.log_nonneg (le_max_left _ _)
  have h_le_hyp_12792 : ∀ artin_galois_mem_lem_526, h_step_hyp_31296 artin_galois_mem_lem_526 ≤ J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ artin_galois_mem_lem_526, h_step_hyp_31296 artin_galois_mem_lem_526 := fun artin_galois_mem_lem_526 =>
    (Finset.single_le_sum (f := h_step_hyp_31296) (fun _ _ => Nat.zero_le _) (Finset.mem_univ artin_galois_mem_lem_526)).trans (Nat.le_add_left _ _)
  have h_mem_hyp_1032 : ∀ artin_galois_mem_lem_526, CoreArithmeticNs2378 artin_galois_mem_lem_526 ≤ A + 1 + ∑ artin_galois_mem_lem_526, CoreArithmeticNs2378 artin_galois_mem_lem_526 := fun artin_galois_mem_lem_526 =>
    (Finset.single_le_sum (f := CoreArithmeticNs2378) (fun _ _ => Nat.zero_le _) (Finset.mem_univ artin_galois_mem_lem_526)).trans (Nat.le_add_left _ _)
  have hJ' : (D₀ : ℝ) + W + A * dg ^ 2 + J₁ + 1 ≤ J := by
    refine le_trans ?_ matrix_eq_zero_lem_168
    push_cast
    have : (0 : ℝ) ≤ ∑ artin_galois_mem_lem_526, (h_step_hyp_31296 artin_galois_mem_lem_526 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hpos : (0 : ℝ) ≤ D₀ + W + A * dg ^ 2 := by positivity
  have h_le_hyp_392 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have hJ₁ : (J₁ : ℝ) ≤ J := by linarith
  have h_eq_hyp_6070 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J := by linarith
  have h_step_hyp_9322 : (1 : ℝ) ≤ ((A + 1 + ∑ artin_galois_mem_lem_526, CoreArithmeticNs2378 artin_galois_mem_lem_526 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 1 + ∑ artin_galois_mem_lem_526, CoreArithmeticNs2378 artin_galois_mem_lem_526 by omega)
  have h_eq_hyp_7572 : (A : ℝ) ≤ ((A + 1 + ∑ artin_galois_mem_lem_526, CoreArithmeticNs2378 artin_galois_mem_lem_526 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ A + 1 + ∑ artin_galois_mem_lem_526, CoreArithmeticNs2378 artin_galois_mem_lem_526 by omega)
  have h_step_hyp_12322 : ∀ g, artinGaloisDef (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right h_step_hyp_9322 (combinatorics_graph_ne_zero_lem_98 (cp g))) (hQ g)
  have h_step_hyp_7626 : (A : ℝ) * artinGaloisDef E ≤ J := (mul_le_mul_of_nonneg_right h_eq_hyp_7572 (combinatorics_graph_ne_zero_lem_98 E)).trans h_le_hyp_1350
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have h_le_hyp_12630 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have h_step_hyp_24988 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have h_step_hyp_50328 : mvpolyPolyDef_454 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [witt_subspace_eq_of_mvpoly_poly_lem_412]
    exact_mod_cast hdl
  obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, -, -⟩ := h_step_hyp_908 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr h_step_hyp_50328) h_step_hyp_4764 (fun f => by rw [ArtinGaloisNs80.val]; field_simp)
  have h_ne_zero_hyp_116 : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, abs_sum_le_lem_246, h_step_hyp_5540, h_mem_hyp_2982⟩ := h_step_hyp_62958 J cp t L ϑ hJ₁ h_step_hyp_12322 h_step_hyp_908 ht hdl h_step_hyp_4764
  obtain ⟨a, Ps, cls, artin_galois_mem_lem_526, ha, hPs, h_mem_hyp_1784, hfi, hineq⟩ := h_step_hyp_31332 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.absDef_232 w β τ βi v E ((C₁ : ℝ) * J) hs h_prod_ne_zero_hyp_6 le_rfl abs_sum_le_lem_246 hE h_step_hyp_5540
    (fun y => ⟨(hinv y).1, (h_mem_hyp_2982 y).1, (h_mem_hyp_2982 y).2 τ⟩) hw
  beta_reduce at h_mem_hyp_1784 hfi hineq
  obtain ⟨h_step_hyp_41694, h_step_hyp_38784, hnone, hsome, -⟩ := h𝒜 artin_galois_mem_lem_526
  have h_step_hyp_30842 := fun f => witt_subspace_prop_lem_396 (h𝒜 artin_galois_mem_lem_526) cp t a ϑ h_step_hyp_50328 (fun n => (ha n).1) f
  have hif : ∀ f : WittSubspaceNs338 B s A, (if (𝒜 artin_galois_mem_lem_526).schemes_curves_eq_lem_2522 f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 artin_galois_mem_lem_526).schemes_curves_eq_lem_2522 f
    · simp [(h_step_hyp_41694 f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(h_step_hyp_41694 f).mpr h0] at hb
      simp [this]
  refine core_arithmetic_le_lem_42 (h_le_hyp_6572 artin_galois_mem_lem_526 J cp (Sum.elim t a) 1 ?_ ?_ (witt_subspace_prop_lem_470 (h𝒜 artin_galois_mem_lem_526) h_step_hyp_908) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (Finset.single_le_sum (f := h_step_hyp_51154) (fun _ _ => Nat.zero_le _) (Finset.mem_univ artin_galois_mem_lem_526))
  · exact (by exact_mod_cast h_le_hyp_12792 artin_galois_mem_lem_526 : (h_step_hyp_31296 artin_galois_mem_lem_526 : ℝ) ≤ _).trans matrix_eq_zero_lem_168
  · exact fun g => (mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_hyp_1032 artin_galois_mem_lem_526) (combinatorics_graph_ne_zero_lem_98 _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' h_lt_hyp_1466)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right h_step_hyp_24988 h_lt_hyp_1466
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h𝒜 artin_galois_mem_lem_526
    obtain ⟨hD, -⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, mvpoly_poly_eq_lem_2232]
      exact hsep _
  · exact (le_of_eq (by simp [artinGaloisDef] : artinGaloisDef 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_1466)
  · rw [h_step_hyp_38784, mvpoly_poly_eq_lem_2232]
    exact h_step_hyp_25882
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, mvpoly_poly_eq_lem_2232]
      exact h_step_hyp_60702 _
  · rw [h_step_hyp_38784, mvpoly_poly_eq_lem_1184]
    exact h_step_hyp_4764
  · intro f
    rw [(h_step_hyp_30842 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (h_ne_zero_hyp_116 _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (h_mem_hyp_2982 (𝓜.fr 𝓜.root i)).1
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138 i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padic_val_le_of_prime_lem_14 abs_sum_le_lem_246 (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (log_sum_le_of_prime_lem_44 hM abs_sum_le_lem_246 hPs).trans (h_step_hyp_5540.trans (mul_le_mul_of_nonneg_right h_le_hyp_12630 h_lt_hyp_1466))
  · intro q hq
    obtain ⟨hβ, zmodZmodDef_176, h_step_hyp_23306⟩ := h_mem_hyp_1784 q hq
    have hyz := (h_step_hyp_30842 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) zmodZmodDef_176
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, h_exp_le_hyp_114⟩ := h_step_hyp_23306 ((h_step_hyp_41694 (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(h_step_hyp_30842 (cls q)).2.2.1, map_zero]
    · rw [(h_step_hyp_30842 (cls q)).2.2.2 j, hβ, witt_subspace_eq_of_mvpoly_poly_lem_412, map_mul, map_ratCast, (hw q).2 h_exp_le_hyp_114 j g hg]
  · rw [h_step_hyp_63300 artin_galois_mem_lem_526]
    intro i
    have hn := ((h_step_hyp_30842 artin_galois_mem_lem_526).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_lt_hyp_1466
  · rw [h_step_hyp_63300 artin_galois_mem_lem_526]
    intro i
    have hn := ((h_step_hyp_30842 artin_galois_mem_lem_526).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact h_lt_hyp_1466
  · rw [h_step_hyp_63300 artin_galois_mem_lem_526]
    simp only [fun f => (h_step_hyp_30842 f).2.1, hif]
    refine le_trans ?_ hineq
    exact abelian_heights_le_lem_226 J _ (artinGaloisDef E) k k' l D₀ c s C₁ W A dg hk hl (by omega) h_lt_hyp_1466 h_eq_hyp_6070 h_step_hyp_7626 h_eq_hyp_1620
  · intro p _ hp _
    obtain ⟨Q₀, R, h_ne_zero_hyp_604, h_step_hyp_24324, hR⟩ := h_eq_hyp_862 l A (𝒜 artin_galois_mem_lem_526) (h𝒜 artin_galois_mem_lem_526) cp h_step_hyp_908 p (by omega) (by omega)
    refine ⟨Q₀, R, h_ne_zero_hyp_604, witt_subspace_mem_lem_182 h_step_hyp_24324 (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨witt_subspace_mem_lem_182 (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
