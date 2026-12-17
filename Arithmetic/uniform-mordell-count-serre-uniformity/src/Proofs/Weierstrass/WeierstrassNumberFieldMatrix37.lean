module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def auxDef_12558 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma det_eq_of_matrix_lem {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    auxDef_12558 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * auxDef_12558 x y := by
  simp [auxDef_12558, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma aux_eq_lem_11753 {R : Type} [CommRing R] (l s c : R) (u b : Fin 2 → R) :
    auxDef_12558 (l • u) (s • b + c • u) = l * s * auxDef_12558 u b := by
  simp [auxDef_12558]
  ring

private lemma of_prime_lem_127 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, auxDef_9115 p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h_step_54981 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h_step_21241 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold auxDef_9115
  rcases h_step_21241 with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma of_ring_hom_zmod_lem_4 {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have aux_sym_5406 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [aux_sym_5406, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [aux_sym_5406, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma ring_hom_complex_nonempty_of_number_field_lem (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma eq_of_zmod_lem_249 {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (r : ZMod p) (z : Fin 2 → ZMod p) :
    φ (r • z) = r.val • φ z := by
  rw [← map_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

private lemma eq_zero_of_zmod_lem_24 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma aux_sym_1394 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (hx : x ≠ 0) (h : w.valuation F x < 1) : 0 < aux_sym_7900 w x := by
  have h0 : w.valuation F x ≠ 0 := by simpa using hx
  have : WithZero.log (w.valuation F x) < WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
    (WithZero.log_lt_log h0 one_ne_zero).2 h
  simp only [WithZero.log_one] at this
  unfold aux_sym_7900
  omega

theorem aux_lem_7044 : auxDef_12920 := by
  classical
  intro h_step_22974 h_step_17311 hTS h_step_25124 h_step_33883 F _ _ W p _ w e hΔ h_step_44895 hwp he h_step_52772 S hS
  have hp : p.Prime := Fact.out
  obtain ⟨n, s₀, k, hType⟩ := of_prime_lem_127 p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := h_step_25124 p (by omega)
  obtain ⟨ι⟩ := ring_hom_complex_nonempty_of_number_field_lem F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h1728 : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h1728).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, aux_sym_3024, -⟩ := h_step_33883 _ _ hc
  obtain ⟨e', f, ζ, aux_sym_7719, -, hζ, hact⟩ := h_step_17311 F W p n s₀ k κ ρ ι τ μ hΔ h_step_44895 hType hκ hρ aux_sym_3024
  have hprim : IsPrimitiveRoot ζ p := of_ring_hom_zmod_lem_4 p ι ζ hζ
  obtain ⟨v, D, u', h_step_36498, hu', h_step_28292, hD, h_step_9405⟩ := h_step_22974 F W p w e' hΔ (by omega) hwp aux_sym_7719 h_step_52772
  obtain ⟨σ, h_step_22761, t, g, htS, h_step_44511⟩ : ∃ σ ∈ D, ∃ (t : ZMod p) (g : SL(2, ZMod p)), t ∉ S ∧
      ∀ a, aux_sym_5431 W σ (e' a) = e' (![a 0, t * a 1] ᵥ* g.1) := by
    by_contra hcon
    push Not at hcon
    have hsub : {y | ∃ σ ∈ D, σ ζ = y} ⊆
        ((S.image fun t : ZMod p => ζ ^ t.val : Finset (AlgebraicClosure F)) :
          Set (AlgebraicClosure F)) := by
      rintro y ⟨σ, hσ, rfl⟩
      obtain ⟨t, g, h1, h2, -⟩ := hact σ
      rw [Finset.coe_image]
      refine ⟨t, ?_, h1.symm⟩
      by_contra htS
      obtain ⟨a, ha⟩ := hcon σ hσ t g htS
      exact ha (h2 a)
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (S.image fun t : ZMod p => ζ ^ t.val).card ≤ S.card := Finset.card_image_le
    have h3 := h_step_9405 ζ hprim
    have h4 : finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard ≤ finrank ℚ F * S.card :=
      Nat.mul_le_mul_left _ (h1.trans h2)
    omega
  obtain ⟨s, hs, hsa⟩ := hD σ h_step_22761
  have aux_sym_7047 : ∀ a, ∃ c : ZMod p, ![a 0, t * a 1] ᵥ* g.1 = s • a + c • u' := by
    intro a
    obtain ⟨c, hc⟩ := hsa a
    exact ⟨c, aux_sym_7719.1 ((h_step_44511 a).symm.trans hc)⟩
  obtain ⟨aux_sym_1945, hcu⟩ := aux_sym_7047 u'
  have hlu : ![u' 0, t * u' 1] ᵥ* g.1 = (s + aux_sym_1945) • u' := by rw [hcu, add_smul]
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ZMod p, auxDef_12558 u' b ≠ 0 := by
    by_cases h1 : u' 1 = 0
    · have h0 : u' 0 ≠ 0 := by
        intro h0
        apply hu'
        funext i
        fin_cases i <;> simp [h0, h1]
      exact ⟨![0, 1], by simpa [auxDef_12558] using h0⟩
    · exact ⟨![1, 0], by simpa [auxDef_12558] using h1⟩
  obtain ⟨aux_sym_3044, hcb⟩ := aux_sym_7047 b
  have aux_sym_6395 := det_eq_of_matrix_lem t g.1 u' b
  rw [hlu, hcb, aux_eq_lem_11753, Matrix.SpecialLinearGroup.det_coe, one_mul] at aux_sym_6395
  have hls : (s + aux_sym_1945) * s = t := mul_right_cancel₀ hb aux_sym_6395
  have aux_sym_4074 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hlt : s + aux_sym_1945 = t * s := by rw [← hls, mul_assoc, aux_sym_4074, mul_one]
  have h_step_30331 : ∀ x, p • e' x = 0 := fun x => by rw [← map_nsmul, eq_zero_of_zmod_lem_24, map_zero]
  obtain ⟨u, hu⟩ := he.2 _ (h_step_30331 u')
  refine ⟨σ, u, t, s, ?_, htS, hs, ?_, ?_, ?_⟩
  · rintro rfl
    apply hu'
    apply aux_sym_7719.1
    rw [← hu, map_zero, map_zero]
  · rw [hu, h_step_44511, hlu, hlt, eq_of_zmod_lem_249, eq_of_zmod_lem_249 e, hu]
  · intro a
    have aux_sym_7163 : p • e a = 0 := by rw [← map_nsmul, eq_zero_of_zmod_lem_24, map_zero]
    obtain ⟨x, hx⟩ := aux_sym_7719.2 _ aux_sym_7163
    obtain ⟨c, hc⟩ := hsa x
    refine ⟨c, ?_⟩
    rw [← hx, hc]
    simp only [map_add, eq_of_zmod_lem_249, hx, hu]
  · intro x y hx hy
    rw [hu]
    set r := weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p (e' u')
    obtain ⟨hna, -, aux_sym_1515, -, -⟩ := h_step_36498
    have hN : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
      have h0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
      have h1 : Ideal.absNorm w.asIdeal ≠ 1 :=
        Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)
    have h_step_7824 : ∀ z : F, w.valuation F z < 1 → v (algebraMap F _ z) < 1 := by
      intro z hz
      by_cases h_step_18726 : z = 0
      · simp [h_step_18726]
      rw [aux_sym_1515 z h_step_18726]
      exact zpow_lt_one_of_neg₀ hN (by linarith [aux_sym_1394 w z h_step_18726 hz])
    have hpos : 0 < aux_sym_7900 w (p : F) :=
      aux_sym_1394 w _ (Nat.cast_ne_zero.mpr hp.ne_zero) hwp
    have h_step_23042 : aux_sym_7900 w (aux_sym_4971 W) < 0 := by
      by_contra hj
      push Not at hj
      have : (0 : ℤ) < (p : ℤ) ^ 2 - 1 := by
        have : (20 : ℤ) ≤ p := by exact_mod_cast h_step_44895
        nlinarith
      nlinarith
    have hj0 : aux_sym_4971 W ≠ 0 := by
      intro h
      rw [h] at h_step_23042
      simp [aux_sym_7900] at h_step_23042
    have h_step_20349 : 1 < v (algebraMap F _ (aux_sym_4971 W)) := by
      rw [aux_sym_1515 _ hj0]
      exact one_lt_zpow₀ hN (by linarith)
    have h_step_714 : 1 < v r := by
      have : v (algebraMap F _ (aux_sym_4971 W)) ≤ v (algebraMap F _ (aux_sym_4971 W)) ^ (p - 1) :=
        le_self_pow₀ h_step_20349.le (by omega)
      linarith
    intro heq
    have aux_sym_4352 : r ^ 2 = algebraMap F _ x * r + -algebraMap F _ y := by linear_combination heq
    have hle := hna (algebraMap F _ x * r) (-algebraMap F _ y)
    rw [← aux_sym_4352, map_pow, map_mul, v.map_neg] at hle
    have hx' := h_step_7824 x hx
    have hy' := h_step_7824 y hy
    have h0 : 0 ≤ v (algebraMap F _ x) := v.nonneg _
    rcases le_max_iff.1 hle with h | h
    · nlinarith
    · nlinarith

end AuxNs3019
