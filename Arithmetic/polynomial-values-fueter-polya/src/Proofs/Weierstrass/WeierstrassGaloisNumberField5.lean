module
public import Proofs.NumberField.NumberFieldMvpolyMatrixIff2
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
public import Proofs.Galois.GaloisNumberFieldMatrix5
public import Proofs.Weierstrass.WeierstrassGaloisNumberField32
public import Proofs.Weierstrass.WeierstrassGaloisNumberField29
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma zmod_complex_lem_16 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have aux_sym_5406 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [aux_sym_5406, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [aux_sym_5406, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma ring_hom_eq_of_prime_complex_lem {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∃ κ : aux_sym_540 p →+* L, ∀ z, ι (κ z) = z := by
  have hι : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one (zmod_complex_lem_16 p).pow_eq_one
  have hle : aux_sym_540 p ≤ ι.range := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hle z))

private lemma aux_eq_zero_lem_734 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have h_step_2164 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 h_step_2164)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma aux_eq_lem_12659 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ}
    (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra aux_sym_8036
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 aux_sym_8036)
  have h_step_25833 : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have h_step_12338 : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg h_step_25833 j
    exact le_add_of_nonneg_left this
  have h_step_25190 : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν h_step_12338
  rw [h_step_25190, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma eq_of_ring_hom_zmod_lem_3 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ : ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z)) {p : ℕ} [Fact p.Prime]
    (hν : ν (p : Ω) = 0) {ω : Ω} (hω : IsPrimitiveRoot ω p) {x₁ x₂ : Ω} {n₁ n₂ : ℕ} {l : ℝ}
    (hx₁ : ν x₁ = ((l * n₁ : ℝ) : WithTop ℝ)) (hx₂ : ν x₂ = ((l * n₂ : ℝ) : WithTop ℝ))
    {c₁ c₂ : ZMod p} (h₁ : σ' x₁ = ω ^ c₁.val * x₁) (h₂ : σ' x₂ = ω ^ c₂.val * x₂) :
    c₁ * n₂ = c₂ * n₁ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_step_31700 : x₂ ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hx₂
    exact WithTop.top_ne_coe hx₂
  have h_step_2164 : ω ≠ 0 := hω.ne_zero hp.ne'
  set y := x₁ ^ n₂ * (x₂ ^ n₁)⁻¹ with h_step_54288
  have hy : ν y = 0 := by
    have h_step_28589 : x₁ ≠ 0 := by
      intro h
      rw [h, AddValuation.map_zero] at hx₁
      exact WithTop.top_ne_coe hx₁
    have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ h_step_28589) (inv_ne_zero (pow_ne_zero _ h_step_31700))
    have hmul : ν y + ν (x₂ ^ n₁) = ν (x₁ ^ n₂) := by
      rw [← AddValuation.map_mul, h_step_54288, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_step_31700),
        mul_one]
    rw [AddValuation.map_pow, AddValuation.map_pow, hx₁, hx₂, ← WithTop.coe_nsmul,
      ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hmul
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hy0)
    rw [← hd, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
    rw [← hd, WithTop.coe_eq_zero]
    linear_combination hmul
  set η := ω ^ (c₁.val * n₂) * (ω ^ (c₂.val * n₁))⁻¹ with h_step_4823
  have h_step_10138 : σ' y - y = (η - 1) * y := by
    rw [h_step_54288, h_step_4823, map_mul, map_inv₀, map_pow, map_pow, h₁, h₂]
    field_simp
    ring
  have hpos := hσ y (le_of_eq hy.symm)
  rw [h_step_10138, AddValuation.map_mul, hy, add_zero] at hpos
  have h_step_45051 : η ^ p = 1 := by
    rw [h_step_4823, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ p, mul_comm _ p, pow_mul ω p,
      pow_mul ω p, hω.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
  have h_step_21851 := aux_eq_lem_12659 ν hν h_step_45051 hpos
  rw [h_step_4823, mul_inv_eq_one₀ (pow_ne_zero _ h_step_2164)] at h_step_21851
  have hdvd : p ∣ c₁.val * n₂ + (p - 1) * (c₂.val * n₁) := by
    have hb : c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = p * (c₂.val * n₁) := by
      calc c₂.val * n₁ + (p - 1) * (c₂.val * n₁) = (1 + (p - 1)) * (c₂.val * n₁) := by ring
        _ = p * (c₂.val * n₁) := by rw [Nat.add_sub_cancel' hp]
    rw [← hω.pow_eq_one_iff_dvd, pow_add, h_step_21851, ← pow_add, hb, pow_mul, hω.pow_eq_one, one_pow]
  have h0 := (ZMod.natCast_eq_zero_iff _ p).2 hdvd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_one] at h0
  linear_combination h0

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma eq_zero_of_alg_hom_lem_11 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : algHomComapDef_4 w v) {p : ℕ} (hp : p ≠ 0) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0) {Ω : Type}
    [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((aux_sym_7900 w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have aux_sym_10106 : v.valuation F (6 * p : F) = 1 := by
    have aux_sym_8036 : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold aux_sym_7900 at h_step_35262
    rw [← WithZero.exp_log aux_sym_8036, neg_eq_zero.1 h_step_35262, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have h_step_25839 : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have h_step_40064 : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h_step_25839
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, aux_sym_10106] at this
    exact lt_irrefl _ this
  have h_step_55573 : aux_sym_7900 v (p : F) = 0 := by
    unfold aux_sym_7900
    rw [h_step_40064, WithZero.log_one, neg_zero]
  have h_step_33430 : aux_sym_7900 w (p : L) = 0 := by
    have := alg_hom_eq_lem_345 hwv (p : F)
    rwa [map_natCast, h_step_55573, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, h_step_33430, Int.cast_zero, WithTop.coe_zero] at this

theorem matrix_det_ne_zero_of_weierstrass_lem_4
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_23143 : valuationMvpolyPolyDef_2) (h_step_8187 : polyIdealAlgHomDef_3)
    (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_step_12010 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : aux_decl_720 F L W₁ p ι ζ)
    (P₂ : aux_decl_720 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v)
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (h₁ : 0 < -aux_sym_7900 v (aux_sym_4971 W₁) ∧ -aux_sym_7900 v (aux_sym_4971 W₁) < p)
    (h₂ : 0 < -aux_sym_7900 v (aux_sym_4971 W₂) ∧ -aux_sym_7900 v (aux_sym_4971 W₂) < p)
    (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hσ : AuxNs3302 w σ)
    (hM₁ : AuxNs2996 P₁.e σ M₁) (hM₂ : AuxNs2996 P₂.e σ M₂) (Λ : ℝ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (ν : AddValuation Ω (WithTop ℝ))
      (κ : aux_sym_540 p →+* Ω) (x₁ x₂ : Ω) (g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZMod p))
      (ε₁ ε₂ r₁ r₂ : ZMod p) (D₀ : ℕ),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((aux_sym_7900 w y : ℝ) : WithTop ℝ)) ∧
      (∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) ∧
      ν x₁ = (((auxDef_3039 (F := F) w : ℝ) * (-aux_sym_7900 v (aux_sym_4971 W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      ν x₂ = (((auxDef_3039 (F := F) w : ℝ) * (-aux_sym_7900 v (aux_sym_4971 W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) ∧
      g₁.det = 1 ∧ g₂.det = 1 ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      M₁ = ε₁ • (g₁ * !![1, r₁; 0, 1] * g₁⁻¹) ∧ M₂ = ε₂ • (g₂ * !![1, r₂; 0, 1] * g₂⁻¹) ∧
      r₁ * ((-aux_sym_7900 v (aux_sym_4971 W₂) : ℤ) : ZMod p) = r₂ * ((-aux_sym_7900 v (aux_sym_4971 W₁) : ℤ) : ZMod p) ∧
      ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          ringHomPrimeFinsetDef κ (fun a b => ∑ i, ∑ i', m (g₂⁻¹ * ψ * g₁) i i' * β i a * β i' b)
            x₁ x₂ D) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨κ, hκ⟩ := ring_hom_eq_of_prime_complex_lem (ι := ι) hζ
  obtain ⟨Ω, _, _, _, ν, σ', hν, h_step_19560, h_step_17498, h_step_5365⟩ := ring_hom_alg_hom_ne_zero_lem_5 hσ
  obtain ⟨Λ₁, h_step_23900⟩ := alg_hom_subring_eq_of_weierstrass_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_23143
    h_step_8187 h_step_22712 h_step_21208 hΔ₁ hp hζ P₁ hwv h_step_35262 h₁ σ hσ M₁ hM₁ ν hν σ' h_step_19560 h_step_17498 κ hκ
  obtain ⟨Λ₂, h_step_42910⟩ := alg_hom_subring_eq_of_weierstrass_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_23143
    h_step_8187 h_step_22712 h_step_21208 h_step_12010 hp hζ P₂ hwv h_step_35262 h₂ σ hσ M₂ hM₂ ν hν σ' h_step_19560 h_step_17498 κ hκ
  obtain ⟨h_step_51148, h_step_1542⟩ := alg_hom_zmod_le_of_weierstrass_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_23143
    h_step_8187 h_step_22712 h_step_21208 hΔ₁ h_step_12010 hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv h_step_35262 h₁ h₂ ν hν κ hκ Λ
  set Λ' := max Λ₁ (max Λ₂ h_step_51148) with h_step_46660
  obtain ⟨q₁, x₁, g₁, hq₁, h_step_17382, hx₁, hm₁⟩ := alg_hom_eq_of_weierstrass_ring_hom_lem_2 h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352
    h_step_40867 h_step_23508 aux_sym_5952 h_step_23143 h_step_8187 h_step_22712 h_step_21208 hΔ₁ hp hζ P₁ hwv h_step_35262 h₁ ν hν κ hκ Λ'
  obtain ⟨q₂, x₂, g₂, hq₂, h_step_36752, hx₂, hm₂⟩ := alg_hom_eq_of_weierstrass_ring_hom_lem_2 h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352
    h_step_40867 h_step_23508 aux_sym_5952 h_step_23143 h_step_8187 h_step_22712 h_step_21208 h_step_12010 hp hζ P₂ hwv h_step_35262 h₂ ν hν κ hκ Λ'
  obtain ⟨ε₁, c₁, hε₁, h_step_35673, h_step_18570⟩ := h_step_23900 q₁ x₁ g₁ hq₁ h_step_17382 (hm₁.mono (le_max_left _ _))
  obtain ⟨ε₂, c₂, hε₂, h_step_10827, h_step_29366⟩ := h_step_42910 q₂ x₂ g₂ hq₂ h_step_36752
    (hm₂.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨D₀, hD⟩ := h_step_1542 x₁ x₂ g₁ g₂ hx₁ hx₂
    (hm₁.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with h_step_12942
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with h_step_32149
  have aux_sym_6395 : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    intro g
    have h := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at h
    exact h.symm
  have hu₁ : IsUnit G₁.det := by rw [aux_sym_6395 g₁]; exact isUnit_one
  have hu₂ : IsUnit G₂.det := by rw [aux_sym_6395 g₂]; exact isUnit_one
  have hinv : ∀ g : SL(2, ℤ), (g.1.map ((↑) : ℤ → ZMod p))⁻¹.det = 1 := by
    intro g
    rw [Matrix.det_nonsing_inv, aux_sym_6395 g, Ring.inverse_one]
  set ω : Ω := algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩)
    with h_step_27717
  have h_step_2733 : IsPrimitiveRoot (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι) (by rw [hκ]; exact zmod_complex_lem_16 p)
      ι.injective
  have hω : IsPrimitiveRoot ω p := h_step_2733.map_of_injective (algebraMap L Ω).injective
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have hl : ∀ k : ℕ, (((auxDef_3039 (F := F) w : ℝ) * ((k : ℤ) : ℝ) / p : ℝ) : WithTop ℝ) =
      (((auxDef_3039 (F := F) w / p : ℝ) * k : ℝ) : WithTop ℝ) := by
    intro k
    congr 1
    push_cast
    ring
  have h_step_38438 := hx₁
  have hx₂' := hx₂
  rw [hn₁, hl] at h_step_38438
  rw [hn₂, hl] at hx₂'
  have hc := eq_of_ring_hom_zmod_lem_3 ν σ' h_step_5365 (eq_zero_of_alg_hom_lem_11 hwv hpP.ne_zero h_step_35262 ν hν) hω
    h_step_38438 hx₂' h_step_35673 h_step_10827
  have hκν : ∀ z, (0 : WithTop ℝ) ≤ ν (((algebraMap L Ω).comp κ) z) := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact le_of_eq (aux_eq_zero_lem_734 ν hp0 hω.pow_eq_one).symm
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : aux_sym_540 p) = 0 := rfl
      rw [h, map_zero, AddValuation.map_zero]
      exact le_top
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : aux_sym_540 p) = 1 := rfl
      rw [h, map_one, AddValuation.map_one]
    | add x y hx hy ihx ihy =>
      have h : (⟨x + y, Subring.add_mem _ hx hy⟩ : aux_sym_540 p) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h, map_add]
      exact le_trans (le_min ihx ihy) (AddValuation.map_add _ _ _)
    | neg x hx ih =>
      have h : (⟨-x, Subring.neg_mem _ hx⟩ : aux_sym_540 p) = -⟨x, hx⟩ := rfl
      rw [h, map_neg, AddValuation.map_neg]
      exact ih
    | mul x y hx hy ihx ihy =>
      have h : (⟨x * y, Subring.mul_mem _ hx hy⟩ : aux_sym_540 p) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [h, map_mul, AddValuation.map_mul]
      exact add_nonneg ihx ihy
  refine ⟨Ω, inferInstance, inferInstance, ν, (algebraMap L Ω).comp κ, x₁, x₂, G₁⁻¹, G₂⁻¹, ε₁, ε₂,
    c₁, c₂, D₀, hν, hκν, hx₁, hx₂, hinv g₁, hinv g₂, hε₁, hε₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv G₁ hu₁]
    exact h_step_18570
  · rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact h_step_29366
  · rw [hn₁, hn₂]
    push_cast
    linear_combination -hc
  · intro D hD'
    rw [Matrix.nonsing_inv_nonsing_inv G₂ hu₂]
    exact hD D hD'

end AuxNs3019
