module
public import Proofs.Galois.GaloisIntermediateFieldNumberField34
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldNeZero

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_38747

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma aux_eq_lem_12797 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 u (x * y) = aux_sym_7900 u x + aux_sym_7900 u y := by
  simp only [aux_sym_7900, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma aux_eq_lem_3675 (x : K) (n : ℕ) : aux_sym_7900 u (x ^ n) = n * aux_sym_7900 u x := by
  simp [aux_sym_7900, WithZero.log_pow]

private lemma aux_eq_zero_lem_2031 {x : K} (h : u.valuation K x = 1) : aux_sym_7900 u x = 0 := by
  simp [aux_sym_7900, h]

private lemma aux_eq_lem_10057 {x : K} (hx : x ≠ 0) (h : aux_sym_7900 u x = 0) :
    u.valuation K x = 1 := by
  have aux_sym_6589 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [aux_sym_7900] using h
  rw [← WithZero.exp_log aux_sym_6589, hl, WithZero.exp_zero]

private lemma aux_lt_lem_619 {x : K} (h : 0 < aux_sym_7900 u x) : u.valuation K x < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [aux_sym_7900] at h
  have aux_sym_6589 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) < 0 := by simp only [aux_sym_7900] at h; omega
  rwa [WithZero.log_lt_iff_lt_exp aux_sym_6589, WithZero.exp_zero] at hl

private lemma aux_sym_5099 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

private lemma aux_eq_lem_12369 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma eq_of_prime_lem_59 {p : ℕ} [Fact p.Prime] (h : aux_sym_7900 u (6 * p : K) = 0) :
    u.valuation K p = 1 ∧ u.valuation K 1728 = 1 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_step_14477 : u.valuation K (6 * p) = 1 :=
    aux_eq_lem_10057 u (mul_ne_zero (by norm_num) hp0) h
  have h_step_30577 : u.valuation K 6 ≤ 1 := by exact_mod_cast aux_sym_5099 u 6
  have h_step_31538 : u.valuation K 2 ≤ 1 := by exact_mod_cast aux_sym_5099 u 2
  have h_step_43518 : u.valuation K 3 ≤ 1 := by exact_mod_cast aux_sym_5099 u 3
  rw [map_mul] at h_step_14477
  have aux_sym_10106 : u.valuation K 6 = 1 := aux_eq_lem_12369 h_step_30577 (aux_sym_5099 u p) h_step_14477
  have h2 : u.valuation K 2 = 1 := by
    refine aux_eq_lem_12369 h_step_31538 h_step_43518 ?_
    rw [← map_mul]
    norm_num [aux_sym_10106]
  refine ⟨aux_eq_lem_12369 (aux_sym_5099 u p) h_step_30577 (by rw [mul_comm]; exact h_step_14477), ?_⟩
  have : (1728 : K) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, aux_sym_10106, h2]
  simp

private lemma aux_eq_lem_11017 {j : K} (h1728 : u.valuation K 1728 = 1) (hj : 0 < aux_sym_7900 u j) :
    u.valuation K (j - 1728) = 1 := by
  rw [Valuation.map_sub_eq_of_lt_right _ (by rw [h1728]; exact aux_lt_lem_619 u hj),
    h1728]

private lemma aux_eq_lem_12656 {j : K} (h1728 : u.valuation K 1728 = 1)
    (hj : 0 < aux_sym_7900 u (j - 1728)) : u.valuation K j = 1 := by
  have : j = (j - 1728) + 1728 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h1728]; exact aux_lt_lem_619 u hj),
    h1728]

private lemma aux_eq_lem_1881 {x : K} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    u.valuation K x = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hn] at hx
  have aux_sym_6589 : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hl : n • WithZero.log (u.valuation K x) = 0 := by
    rw [← WithZero.log_pow, ← map_pow, hx, map_one, WithZero.log_one]
  have h_step_17229 : WithZero.log (u.valuation K x) = 0 := by
    simpa [hn] using hl
  rw [← WithZero.exp_log aux_sym_6589, h_step_17229, WithZero.exp_zero]

private lemma aux_eq_lem_7645 {p : ℕ} (hp : p ≠ 0) {μ : K} (hμ : μ ^ p = 1) (hμ1 : μ ≠ 1)
    (hpu : u.valuation K p = 1) : u.valuation K (μ - 1) = 1 := by
  have hg : ∑ i ∈ Finset.range p, μ ^ i = 0 := by
    have := geom_sum_mul μ p
    rw [hμ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hμ1)
  have hsum : (p : K) = ∑ i ∈ Finset.range p, (1 - μ ^ i) := by
    rw [Finset.sum_sub_distrib, hg]
    simp
  have h_step_22516 : ∀ i, u.valuation K (∑ j ∈ Finset.range i, μ ^ j) ≤ 1 := fun i =>
    Valuation.map_sum_le _ fun j _ => by rw [map_pow, aux_eq_lem_1881 u hp hμ, one_pow]
  have h_step_12338 : ∀ i ∈ Finset.range p, u.valuation K (1 - μ ^ i) ≤ u.valuation K (μ - 1) := by
    intro i _
    have : 1 - μ ^ i = -((∑ j ∈ Finset.range i, μ ^ j) * (μ - 1)) := by
      rw [geom_sum_mul]; ring
    rw [this, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left' (h_step_22516 i)
  have aux_sym_1561 : 1 ≤ u.valuation K (μ - 1) := by
    rw [← hpu, hsum]
    exact Valuation.map_sum_le _ h_step_12338
  refine le_antisymm ?_ aux_sym_1561
  calc u.valuation K (μ - 1) ≤ max (u.valuation K μ) (u.valuation K 1) := Valuation.map_sub _ _ _
    _ = 1 := by rw [aux_eq_lem_1881 u hp hμ, map_one, max_self]

end h_step_38747


section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma aux_lem_9771 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma matrix_zmod_exists_of_alg_hom_lem {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : aux_decl_720 F L W p ι ζ) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), AuxNs2996 P.e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ a, ∃ b, P.e b = φ (P.e a) := fun a => by
    refine P.fld_1920 _ ?_
    rw [← map_nsmul, ← map_nsmul]
    have : p • a = 0 := by
      ext i
      simp
    rw [this, map_zero, map_zero]
  choose g hg using hmem
  let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := P.aux_sym_8880 (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => P.aux_sym_8880 (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨LinearMap.toMatrix' (G.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg a).symm

end Torsion

private lemma eq_of_weierstrass_lem_97 {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = aux_sym_4971 W ^ 4 * (aux_sym_4971 W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : aux_sym_4971 W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [aux_sym_4971, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, aux_sym_4971]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem matrix_alg_hom_ne_of_weierstrass_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (aux_sym_7253 : zmodDef_293) (h_step_18403 : zmodComplexDef_18)
    (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569) (aux_sym_5952 : auxDef_3268)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (aux_sym_6589 : (0 < aux_sym_7900 v (aux_sym_4971 W) ∧ ¬ (3 : ℤ) ∣ aux_sym_7900 v (aux_sym_4971 W)) ∨
      (0 < aux_sym_7900 v (aux_sym_4971 W - 1728) ∧ ¬ (2 : ℤ) ∣ aux_sym_7900 v (aux_sym_4971 W - 1728))) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), AuxNs3302 w σ ∧
      AuxNs2996 P.e σ M ∧ ∀ s : ZMod p, M ≠ s • 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_step_6010 := (eq_of_prime_lem_59 v h_step_35262).2
  have h_step_33581 : aux_sym_7900 w (6 * p : L) = 0 := by
    have := alg_hom_eq_lem_345 hwv (6 * p : F)
    rw [h_step_35262, mul_zero, map_mul, map_natCast, map_ofNat] at this
    exact this
  obtain ⟨h_step_38512, h_step_18655⟩ := eq_of_prime_lem_59 w h_step_33581
  have hj0 : 0 ≤ aux_sym_7900 v (aux_sym_4971 W) := by
    rcases aux_sym_6589 with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.le
    · rw [aux_eq_zero_lem_2031 v (aux_eq_lem_12656 v h_step_6010 h)]
  obtain ⟨a, -, ha⟩ := alg_hom_zmod_ne_zero_of_weierstrass_lem_2 h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 aux_sym_5952 hΔ hp
    hζ P hwv h_step_35262 hj0
  obtain ⟨X, hX⟩ : ∃ X : (Fin 2 → ZMod p) → L,
      X = fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 := ⟨_, rfl⟩
  obtain ⟨aux_sym_3518, h_step_316⟩ : ∃ aux_sym_3518 : L, aux_sym_3518 = algebraMap F L (aux_sym_4971 W) := ⟨_, rfl⟩
  have he0 : 0 < auxDef_3039 (F := F) w := Ideal.ramificationIdx_pos _ _
  have hY : w.valuation L (X a ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by rw [hX]; exact ha
  have h_step_33655 : X a ^ 12 / algebraMap F L W.Δ ^ 2 ≠ 0 := fun h => by
    rw [h, map_zero] at hY
    exact zero_ne_one hY
  set ξ := algebraMap F L (W.c₄ * W.c₆ / W.Δ) * X a with hξ
  have aux_sym_5406 : ξ ^ 12 = aux_sym_3518 ^ 4 * (aux_sym_3518 - 1728) ^ 6 * (X a ^ 12 / algebraMap F L W.Δ ^ 2) := by
    rw [hξ, mul_pow, ← map_pow, eq_of_weierstrass_lem_97 W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, h_step_316]
    ring
  have h12 : aux_sym_3518 ≠ 0 → aux_sym_3518 - 1728 ≠ 0 →
      12 * aux_sym_7900 w ξ = 4 * aux_sym_7900 w aux_sym_3518 + 6 * aux_sym_7900 w (aux_sym_3518 - 1728) := fun h0 h1 => by
    have := aux_eq_lem_3675 w ξ 12
    rw [aux_sym_5406, aux_eq_lem_12797 w (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)) h_step_33655,
      aux_eq_lem_12797 w (pow_ne_zero _ h0) (pow_ne_zero _ h1), aux_eq_lem_3675, aux_eq_lem_3675,
      aux_eq_zero_lem_2031 w hY] at this
    push_cast at this
    linarith
  have h_step_22107 : ¬ (auxDef_3039 (F := F) w : ℤ) ∣ aux_sym_7900 w ξ := by
    rintro ⟨k, hk⟩
    have he : (auxDef_3039 (F := F) w : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    rcases aux_sym_6589 with ⟨hpos, h3⟩ | ⟨hpos, h2⟩
    · have h_step_26083 : aux_sym_7900 w aux_sym_3518 = auxDef_3039 (F := F) w * aux_sym_7900 v (aux_sym_4971 W) := by
        rw [h_step_316]; exact alg_hom_eq_lem_345 hwv _
      have h_step_32107 : 0 < aux_sym_7900 w aux_sym_3518 := by rw [h_step_26083]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := aux_eq_lem_11017 w h_step_18655 h_step_32107
      have h0 : aux_sym_3518 ≠ 0 := by
        rintro rfl
        simp [aux_sym_7900] at h_step_32107
      have h1 : aux_sym_3518 - 1728 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have := h12 h0 h1
      rw [aux_eq_zero_lem_2031 w hj1, h_step_26083, hk] at this
      refine h3 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
    · have h_step_26083 : aux_sym_7900 w (aux_sym_3518 - 1728) =
          auxDef_3039 (F := F) w * aux_sym_7900 v (aux_sym_4971 W - 1728) := by
        rw [← alg_hom_eq_lem_345 hwv, map_sub, map_ofNat, h_step_316]
      have h_step_32107 : 0 < aux_sym_7900 w (aux_sym_3518 - 1728) := by
        rw [h_step_26083]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := aux_eq_lem_12656 w h_step_18655 h_step_32107
      have h0 : aux_sym_3518 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have h1 : aux_sym_3518 - 1728 ≠ 0 := by
        intro h
        rw [h] at h_step_32107
        simp [aux_sym_7900] at h_step_32107
      have := h12 h0 h1
      rw [aux_eq_zero_lem_2031 w hj1, h_step_26083, hk] at this
      refine h2 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
  obtain ⟨σ, hσ, aux_sym_4717⟩ := alg_hom_ne_of_galois_lem hwv ξ h_step_22107
  obtain ⟨M, hM⟩ := matrix_zmod_exists_of_alg_hom_lem P σ
  refine ⟨σ, M, hσ, hM, fun s hs => ?_⟩
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have h_step_37412 : w.valuation L ζ = 1 := aux_eq_lem_1881 w hp0 hζ1
  have h_step_4326 : σ ζ = ζ := by
    by_contra aux_sym_8036
    have aux_sym_4691 : ζ ≠ 0 := hζ.ne_zero hp0
    have hμ : (σ ζ * ζ⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hζ1, map_one, inv_one, mul_one]
    have hμ1 : σ ζ * ζ⁻¹ ≠ 1 := fun h => aux_sym_8036 (by rwa [mul_inv_eq_one₀ aux_sym_4691] at h)
    have hdiff : σ ζ - ζ = ζ * (σ ζ * ζ⁻¹ - 1) := by
      field_simp
    have hlt := hσ ζ h_step_37412.le
    rw [hdiff, map_mul, h_step_37412, one_mul, aux_eq_lem_7645 w hp0 hμ hμ1 h_step_38512] at hlt
    exact lt_irrefl _ hlt
  have aux_sym_6395 : M.det = 1 := by
    have hc := P.cyclotomic σ M hM
    rw [h_step_4326] at hc
    have aux_sym_1515 : M.det.val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).one_lt (by rw [pow_one]; exact hc.symm)
    rw [← ZMod.natCast_zmod_val M.det, aux_sym_1515, Nat.cast_one]
  rw [hs, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, sq] at aux_sym_6395
  have h_step_29088 : M.mulVec a = a ∨ M.mulVec a = -a := by
    rcases mul_self_eq_one_iff.1 aux_sym_6395 with rfl | rfl
    · left
      simp [hs]
    · right
      funext i
      fin_cases i <;> simp [hs]
  apply aux_sym_4717
  have h_step_52860 : σ (X a) = X (M.mulVec a) := by
    rw [hX]
    simp only
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← aux_lem_9771 σ, hM a]
  rw [hξ, map_mul, AlgEquiv.commutes, h_step_52860]
  rcases h_step_29088 with h | h
  · rw [h]
  · rw [h, hX]
    simp


end AuxNs3019
