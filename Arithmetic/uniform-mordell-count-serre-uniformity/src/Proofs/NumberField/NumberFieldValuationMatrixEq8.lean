module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix35

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

section AuxNs6470

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem aux_eq_lem_12797 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 w (x * y) = aux_sym_7900 w x + aux_sym_7900 w y := by
  simp only [aux_sym_7900, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem aux_eq_lem_3675 (x : L) (n : ℕ) : aux_sym_7900 w (x ^ n) = n * aux_sym_7900 w x := by
  simp only [aux_sym_7900, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem aux_eq_lem_15283 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 w (x / y) = aux_sym_7900 w x - aux_sym_7900 w y := by
  simp only [aux_sym_7900, map_div₀]
  rw [WithZero.log_div ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem aux_eq_zero_lem_701 : aux_sym_7900 w (0 : L) = 0 := by
  simp [aux_sym_7900]

private theorem aux_le_lem_1106 (n : ℕ) : 0 ≤ aux_sym_7900 w (n : L) := by
  have h1 : w.valuation L (n : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (n : 𝓞 L)
    simpa using this
  unfold aux_sym_7900
  by_cases h0 : w.valuation L (n : L) = 0
  · simp [h0]
  · have := (WithZero.log_le_iff_le_exp h0 (a := (0 : ℤ))).mpr (by simpa using h1)
    omega

private theorem aux_le_lem_8622 {y C D : L} (hy : y ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3) :
    -aux_sym_7900 w y ≤ 3 * max (-aux_sym_7900 w C) (-aux_sym_7900 w D) := by
  have hy' := (Valuation.ne_zero_iff (w.valuation L)).mpr hy
  have hC' := (Valuation.ne_zero_iff (w.valuation L)).mpr hC
  have hD' := (Valuation.ne_zero_iff (w.valuation L)).mpr hD
  have hmono : Monotone (WithZero.exp : ℤ → WithZero (Multiplicative ℤ)) := fun a b hab => WithZero.exp_le_exp.mpr hab
  simp only [aux_sym_7900, neg_neg]
  rw [WithZero.log_le_iff_le_exp hy', show (3 : ℤ) * max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) = (3 : ℕ) • max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) by simp, WithZero.exp_nsmul, hmono.map_max,
    WithZero.exp_log hC', WithZero.exp_log hD']
  exact h

end AuxNs6470

section Transport

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem le_of_nnreal_lem_157 (hb : (1 : NNReal) < 2) {y C D : L}
    (h : w.adicAbv hb y ≤ max (w.adicAbv hb C) (w.adicAbv hb D) ^ 3) :
    w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3 := by
  have hm := WithZeroMulInt.toNNReal_strictMono hb
  rw [← hm.le_iff_le, map_pow, hm.monotone.map_max]
  have h' : ((w.adicAbvDef hb y : NNReal) : ℝ) ≤
      ((max (w.adicAbvDef hb C) (w.adicAbvDef hb D) ^ 3 : NNReal) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'

private theorem eq_of_ring_hom_complex_lem_81 (ι : L →+* ℂ) (A : AbsoluteValue L ℝ) (hA : IsNonarchimedean A) :
    ∃ v : AbsoluteValue ι.fieldRange ℝ, IsNonarchimedean v ∧
      ∀ t, v (ι.rangeRestrictFieldEquiv t) = A t := by
  let e := ι.rangeRestrictFieldEquiv
  refine ⟨{ toFun := fun a => A (e.symm a)
            map_mul' := fun a b => by simp
            nonneg' := fun a => A.nonneg _
            eq_zero' := fun a => by simp
            add_le' := fun a b => by simpa using A.add_le (e.symm a) (e.symm b) }, ?_, ?_⟩
  · intro a b
    simpa using hA (e.symm a) (e.symm b)
  · intro t
    simp [e]

omit [NumberField L] in
private theorem alg_hom_eq_of_ring_hom_prime_lem {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {c : ℂ} (hc : c ∈ aux_sym_540 p) :
    ∃ r : 𝓞 L, ι (algebraMap (𝓞 L) L r) = c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hle : aux_sym_540 p ≤ (ι.comp (algebraMap (𝓞 L) L)).range := by
    unfold aux_sym_540
    rw [Subring.closure_le, Set.singleton_subset_iff]
    have hι := hζ.map_of_injective ι.injective
    have aux_sym_5406 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one aux_sym_5406
    refine ⟨hζ.toInteger ^ i, ?_⟩
    simp only [RingHom.comp_apply, map_pow, ← hi]
    rfl
  obtain ⟨r, hr⟩ := hle hc
  exact ⟨r, hr⟩

end Transport

private theorem eq_of_matrix_zmod_lem_77 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    matrixZmodComplexDef_8 ρ J (aux_sym_4133 κ s τ) x = ModularForm.eta τ ^ s * matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) x := by
  simp only [matrixZmodComplexDef_8, Finset.sum_apply, aux_sym_9481, aux_sym_4133, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => by ring

theorem aux_lem_26572 : auxDef_6331 := by
  intro h_step_35080 h_step_50015 F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp hT hS hW hcyc hz w x
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι, τ, μ, aux_sym_3024, h_step_21231⟩ := hz
  obtain ⟨g, hg, h_step_36023⟩ := h_step_50015 p n s k κ ρ J x hp hT hS hW
  have hk : 2 * k = s + 3 := by rcases hT with ⟨-, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ <;> rfl
  have h_step_39509 : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).mpr hΔ
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hzx : z x = 0
  · rw [hzx, zero_pow (by norm_num), zero_div, aux_eq_zero_lem_701]
    have h1 := aux_le_lem_1106 w p
    have h2 := min_le_left (0 : ℤ) (aux_sym_7900 w (algebraMap F L (aux_sym_4971 W)))
    omega
  have h_step_54512 : ι (algebraMap F L W.Δ) = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h1
    rw [aux_sym_3024.2.1, aux_sym_3024.2.2] at h1
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    linear_combination h1 / 1728
  have hy : ι ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) = μ ^ (12 * 3) * g τ := by
    have hd : ModularForm.discriminant τ = ModularForm.eta τ ^ 24 := rfl
    have hden : μ ^ 12 * ModularForm.eta τ ^ 24 ≠ 0 := by
      rw [← hd, ← h_step_54512]
      exact (map_ne_zero ι).mpr h_step_39509
    have hμ : (μ ^ k) ^ 24 = (μ ^ 12) ^ s * μ ^ 36 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, map_natCast, h_step_21231, eq_of_matrix_zmod_lem_77, h_step_54512, hd,
      hg, div_eq_iff (pow_ne_zero _ hden), mul_pow, mul_pow, hμ]
    ring
  have hb : (1 : NNReal) < 2 := by norm_num
  obtain ⟨v, aux_sym_6589, h_step_45439⟩ := eq_of_ring_hom_complex_lem_81 ι (w.adicAbv hb) (w.isNonarchimedean_adicAbv hb)
  have hcoe : ∀ t, ((ι.rangeRestrictFieldEquiv t : ι.fieldRange) : ℂ) = ι t := fun t => rfl
  obtain ⟨h_step_1104, -⟩ := h_step_35080 p 3 g ι.fieldRange v τ μ (ι.rangeRestrictFieldEquiv (algebraMap F L W.c₄ ^ 3))
    (ι.rangeRestrictFieldEquiv (algebraMap F L W.Δ)) (Fact.out : p.Prime).one_lt.le aux_sym_6589 aux_sym_3024.1
    (by rw [hcoe, map_pow, aux_sym_3024.2.1]; ring) (by rw [hcoe, h_step_54512]) (by
      intro γ i
      obtain ⟨r, hr⟩ := alg_hom_eq_of_ring_hom_prime_lem ι (IsCyclotomicExtension.zeta_spec p F L) (h_step_36023 γ i)
      refine ⟨ι.rangeRestrictFieldEquiv (algebraMap _ L r), by rw [hcoe, hr], ?_⟩
      rw [h_step_45439, HeightOneSpectrum.adicAbv_of_algebraMap]
      exact w.intAdicAbv_le_one hb r)
  have hle := h_step_1104 (ι.rangeRestrictFieldEquiv ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s))
    (by rw [hcoe, hy])
  rw [h_step_45439, h_step_45439, h_step_45439] at hle
  have hV := le_of_nnreal_lem_157 w hb hle
  have h_step_48803 : (p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ h_step_39509)
  have h_step_29871 : aux_sym_7900 w ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) =
      144 * aux_sym_7900 w (p : L) + 24 * aux_sym_7900 w (z x) - s * aux_sym_7900 w (algebraMap F L W.Δ) := by
    rw [aux_eq_lem_15283 w (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ h_step_39509),
      aux_eq_lem_12797 w (pow_ne_zero _ hpL) (pow_ne_zero _ hzx), aux_eq_lem_3675, aux_eq_lem_3675, aux_eq_lem_3675]
    push_cast
    ring
  have h_step_23859 : aux_sym_7900 w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k)) =
      24 * aux_sym_7900 w (z x) - (s + 3) * aux_sym_7900 w (algebraMap F L W.Δ) := by
    rw [aux_eq_lem_15283 w (pow_ne_zero _ hzx) (pow_ne_zero _ h_step_39509), aux_eq_lem_3675, aux_eq_lem_3675, hk]
    push_cast
    ring
  rw [h_step_23859]
  by_cases h_step_8279 : W.c₄ = 0
  · have hj : aux_sym_7900 w (algebraMap F L (aux_sym_4971 W)) = 0 := by
      simp [aux_sym_4971, h_step_8279, aux_eq_zero_lem_701]
    have h0 : w.valuation L (algebraMap F L W.c₄ ^ 3) = 0 := by simp [h_step_8279]
    rw [h0, max_eq_right zero_le, ← max_self (w.valuation L (algebraMap F L W.Δ))] at hV
    have h := aux_le_lem_8622 w h_step_48803 h_step_39509 h_step_39509 hV
    rw [h_step_29871, max_self] at h
    rw [hj, min_self]
    linarith
  · have h_step_40914 : algebraMap F L W.c₄ ≠ 0 := (map_ne_zero _).mpr h_step_8279
    have hj : aux_sym_7900 w (algebraMap F L (aux_sym_4971 W)) =
        3 * aux_sym_7900 w (algebraMap F L W.c₄) - aux_sym_7900 w (algebraMap F L W.Δ) := by
      rw [aux_sym_4971, map_div₀, map_pow, aux_eq_lem_15283 w (pow_ne_zero _ h_step_40914) h_step_39509, aux_eq_lem_3675]
      push_cast
      ring
    have h := aux_le_lem_8622 w h_step_48803 (pow_ne_zero _ h_step_40914) h_step_39509 hV
    rw [h_step_29871, aux_eq_lem_3675, max_neg_neg] at h
    rw [hj]
    push_cast at h
    rcases min_cases (3 * aux_sym_7900 w (algebraMap F L W.c₄)) (aux_sym_7900 w (algebraMap F L W.Δ)) with h1 | h1 <;>
      rcases min_cases (0 : ℤ) (3 * aux_sym_7900 w (algebraMap F L W.c₄) - aux_sym_7900 w (algebraMap F L W.Δ))
        with h2 | h2 <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end aux_sym_5167.AuxNs105.aux_sym_66
