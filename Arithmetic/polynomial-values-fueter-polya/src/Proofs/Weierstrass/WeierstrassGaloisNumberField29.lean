module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix23
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma zmod_complex_of_prime_lem (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have aux_sym_5406 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [aux_sym_5406, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [aux_sym_5406, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma aux_eq_zero_lem_830 {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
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

private lemma aux_eq_lem_8233 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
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

private lemma zmod_complex_lem_12 (p : ℕ) [NeZero p] (m : ℕ) (τ : ℍ) :
    Function.Periodic.qParam p ((ModularGroup.T ^ (m : ℤ) • τ : ℍ) : ℂ) =
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ m * Function.Periodic.qParam p τ := by
  rw [ModularGroup.coe_T_zpow_smul_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Function.Periodic.qParam,
    Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zmod_complex_lem_10 {p : ℕ} [NeZero p] {f f' : ℍ → ℂ} {β γ : ℕ → ℂ} (m : ℕ)
    (hf : AuxNs6518 p p f β) (hf' : AuxNs6518 p p f' γ)
    (he : ∀ τ, f' τ = f (ModularGroup.T ^ (m : ℤ) • τ)) :
    AuxNs6518 p p f' (fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (m * n)) := by
  refine ⟨hf'.1, fun τ => ?_⟩
  have h := hf.2 (ModularGroup.T ^ (m : ℤ) • τ)
  rw [zmod_complex_lem_12, ← he] at h
  have hp1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  convert h using 1
  · funext n
    beta_reduce
    rw [mul_pow, pow_mul]
    ring
  · rw [mul_pow, ← pow_mul, mul_comm m p, pow_mul, hp1, one_pow, one_mul]

private lemma zmod_eq_lem_205 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma weierstrass_alg_hom_eq_lem_2 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma eq_of_weierstrass_matrix_lem {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : AuxNs2996 e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (weierstrassAlgHomZmodDef_6 e k a) = weierstrassAlgHomZmodDef_6 e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, weierstrass_alg_hom_eq_lem_2]
  fin_cases k <;>
    simp [weierstrassAlgHomZmodDef_6, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

private lemma alg_hom_eq_of_weierstrass_ring_hom_lem_3 (aux_sym_5952 : auxDef_3268) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : aux_decl_720 F L W p ι ζ) :
    aux_sym_10519 P.τ = ι (algebraMap F L (aux_sym_4971 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_step_49070 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [eq_of_weierstrass_complex_lem_7 aux_sym_5952 _ h_step_49070 Λ hΛ P.τ hτ]
  simp [aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma eq_zero_of_alg_hom_lem_42 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) {p : ℕ} (hp : p ≠ 0)
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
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


theorem alg_hom_subring_eq_of_weierstrass_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_23143 : valuationMvpolyPolyDef_2) (h_step_8187 : polyIdealAlgHomDef_3)
    (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v)
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0) (aux_sym_6589 : 0 < -aux_sym_7900 v (aux_sym_4971 W) ∧ -aux_sym_7900 v (aux_sym_4971 W) < p)
    (σ : L ≃ₐ[F] L) (hσ : AuxNs3302 w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : AuxNs2996 P.e σ M) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((aux_sym_7900 w y : ℝ) : WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ' : ∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y))
    (h_step_17498 : ∀ z, ν (σ' z) = ν z) (κ : aux_sym_540 p →+* L) (hκ : ∀ z, ι (κ z) = z) :
    ∃ Λ : ℝ, ∀ (q : F) (x : Ω) (g : SL(2, ℤ)), aux_sym_7900 v q = -aux_sym_7900 v (aux_sym_4971 W) →
      x ^ p = algebraMap L Ω (algebraMap F L q) → AuxNs1099 P.e ν κ x g Λ →
      ∃ ε r : ZMod p, (ε = 1 ∨ ε = -1) ∧
        σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) ^
          (-r).val * x ∧
        M = ε • ((g.1.map ((↑) : ℤ → ZMod p))⁻¹ * !![1, r; 0, 1] * g.1.map ((↑) : ℤ → ZMod p)) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨aux_sym_6713, hg0⟩ : ∃ aux_sym_6713 : aux_sym_540 p,
      aux_sym_6713 = ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ := ⟨_, rfl⟩
  obtain ⟨h_step_1902, h_step_50794⟩ : ∃ z : L, z = κ aux_sym_6713 := ⟨_, rfl⟩
  have h_step_10551 : IsPrimitiveRoot h_step_1902 p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι)
      (by rw [h_step_50794, hκ, hg0]; exact zmod_complex_of_prime_lem p) ι.injective
  have hω : IsPrimitiveRoot (algebraMap L Ω h_step_1902) p :=
    h_step_10551.map_of_injective (algebraMap L Ω).injective
  have h_step_2164 : algebraMap L Ω h_step_1902 ≠ 0 := hω.ne_zero hpP.ne_zero
  have h_step_3017 : ν (p : Ω) = 0 := eq_zero_of_alg_hom_lem_42 hwv hpP.ne_zero h_step_35262 ν hν
  have h_step_25150 : σ h_step_1902 = h_step_1902 := by
    have hle : w.valuation L h_step_1902 ≤ 1 := by
      by_contra h
      push Not at h
      have h2 : w.valuation L h_step_1902 ^ p = 1 := by rw [← map_pow, h_step_10551.pow_eq_one, map_one]
      exact (one_lt_pow₀ h hpP.ne_zero).ne' h2
    by_contra aux_sym_8036
    have aux_sym_6653 : σ h_step_1902 - h_step_1902 ≠ 0 := sub_ne_zero.2 aux_sym_8036
    have hpos : 0 < ν (algebraMap L Ω (σ h_step_1902 - h_step_1902)) := by
      have aux_sym_10642 : w.valuation L (σ h_step_1902 - h_step_1902) ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_6653
      have hl : WithZero.log (w.valuation L (σ h_step_1902 - h_step_1902)) < 0 := by
        rw [WithZero.log_lt_iff_lt_exp aux_sym_10642, WithZero.exp_zero]
        exact hσ h_step_1902 hle
      have ho : (0 : ℝ) < (aux_sym_7900 w (σ h_step_1902 - h_step_1902) : ℝ) := by
        unfold aux_sym_7900
        exact_mod_cast (by omega : (0 : ℤ) < -WithZero.log (w.valuation L (σ h_step_1902 - h_step_1902)))
      rw [hν _ aux_sym_6653]
      exact WithTop.coe_pos.2 ho
    have h_step_11501 : (σ h_step_1902) ^ p = 1 := by rw [← map_pow, h_step_10551.pow_eq_one, map_one]
    have hη : algebraMap L Ω (σ h_step_1902) * (algebraMap L Ω h_step_1902)⁻¹ = 1 := by
      refine aux_eq_lem_8233 ν h_step_3017 ?_ ?_
      · rw [mul_pow, ← map_pow, h_step_11501, map_one, inv_pow, hω.pow_eq_one, inv_one, mul_one]
      · have e : algebraMap L Ω (σ h_step_1902) * (algebraMap L Ω h_step_1902)⁻¹ - 1 =
            algebraMap L Ω (σ h_step_1902 - h_step_1902) * (algebraMap L Ω h_step_1902)⁻¹ := by
          rw [map_sub, sub_mul, mul_inv_cancel₀ h_step_2164]
        rw [e, AddValuation.map_mul, AddValuation.map_inv,
          aux_eq_zero_lem_830 ν hp0 hω.pow_eq_one, neg_zero, add_zero]
        exact hpos
    rw [mul_inv_eq_one₀ h_step_2164] at hη
    exact aux_sym_8036 ((algebraMap L Ω).injective hη)
  have h_step_40712 : ∀ z, σ (κ z) = κ z := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [h_step_50794, hg0] at h_step_25150
      exact h_step_25150
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : aux_sym_540 p) = 0 := rfl
      rw [h, map_zero, map_zero]
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : aux_sym_540 p) = 1 := rfl
      rw [h, map_one, map_one]
    | add y y' hy hy' ih ih' =>
      have h : (⟨y + y', Subring.add_mem _ hy hy'⟩ : aux_sym_540 p) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
      rw [h, map_add, map_add, ih, ih']
    | neg y hy ih =>
      have h : (⟨-y, Subring.neg_mem _ hy⟩ : aux_sym_540 p) = -⟨y, hy⟩ := rfl
      rw [h, map_neg, map_neg, ih]
    | mul y y' hy hy' ih ih' =>
      have h : (⟨y * y', Subring.mul_mem _ hy hy'⟩ : aux_sym_540 p) = ⟨y, hy⟩ * ⟨y', hy'⟩ := rfl
      rw [h, map_mul, map_mul, ih, ih']
  have h_step_35628 : aux_sym_4971 W ≠ 0 := by
    intro h
    have h1 := aux_sym_6589.1
    rw [h] at h1
    simp [aux_sym_7900] at h1
  have h_step_51322 : aux_sym_4971 W ≠ 1728 := by
    intro h
    have h1 := aux_sym_6589.1
    rw [h] at h1
    have hle : v.valuation F (1728 : F) ≤ 1 := by
      exact_mod_cast v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F)
    have aux_sym_8036 : v.valuation F (1728 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (by norm_num)
    have hl : WithZero.log (v.valuation F (1728 : F)) ≤ 0 := by
      rwa [WithZero.log_le_iff_le_exp aux_sym_8036, WithZero.exp_zero]
    unfold aux_sym_7900 at h1
    omega
  have h_step_34390 := alg_hom_eq_of_weierstrass_ring_hom_lem_3 aux_sym_5952 hΔ P
  have hj0 : aux_sym_10519 P.τ ≠ 0 := by
    rw [h_step_34390]
    intro h
    exact h_step_35628 ((map_eq_zero _).1 ((map_eq_zero _).1 h))
  have h_step_30919 : aux_sym_10519 P.τ ≠ 1728 := by
    rw [h_step_34390]
    intro h
    apply h_step_51322
    apply (ι.comp (algebraMap F L)).injective
    simp only [RingHom.comp_apply, map_ofNat]
    exact h
  have hL := aux_sym_5952 P.τ
  have hD0 : complexDef_55 P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, aux_sym_4549, h, div_zero]
  have h_step_45539 : complexDef_157 P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, aux_sym_4549, h]
    simp
  have h_step_54338 : complexDef_214 P.τ ≠ 0 := by
    intro h
    apply h_step_30919
    have e : complexDef_55 P.τ = complexDef_157 P.τ ^ 3 / 1728 := by
      rw [complexDef_55, h]
      ring
    rw [← hL, aux_sym_4549, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_step_45539)]
  have hX : ∀ b b', zmodComplexDef_17 0 p b P.τ = zmodComplexDef_17 0 p b' P.τ →
      weierstrassZmodComplexDef p b P.τ = weierstrassZmodComplexDef p b' P.τ := by
    intro b b' h
    simp only [zmodComplexDef_17] at h
    have hc : complexDef_157 P.τ * complexDef_214 P.τ / complexDef_55 P.τ ≠ 0 :=
      div_ne_zero (mul_ne_zero h_step_45539 h_step_54338) hD0
    refine mul_left_cancel₀ hc ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact h
  have h_step_5457 : (aux_sym_3180 0 p : L) ≠ 0 := Nat.cast_ne_zero.2 (by unfold aux_sym_3180; positivity)
  obtain ⟨V, hV⟩ : ∃ V : (Fin 2 → ZMod p) → L,
      V = fun b => (aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 b := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun b : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => aux_sym_7900 w (V b.1 - V b.2))).bddAbove
  have h_step_50523 : ∀ b b', aux_sym_7900 w (V b - V b') ≤ B := fun b b' => hB ⟨(b, b'), rfl⟩
  refine ⟨(B : ℝ) + ((auxDef_3039 (F := F) w * (-aux_sym_7900 v (aux_sym_4971 W)) : ℤ) : ℝ) + 1, ?_⟩
  intro q x g hq hxp hm
  have aux_sym_2439 : q ≠ 0 := by
    rintro rfl
    have h1 := aux_sym_6589.1
    rw [← hq] at h1
    simp [aux_sym_7900] at h1
  have h_step_960 : algebraMap F L q ≠ 0 := (map_ne_zero _).2 aux_sym_2439
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hxp
    exact h_step_960 ((algebraMap L Ω).injective (by rw [← hxp, map_zero]))
  have h_step_1947 : ν (x ^ p) = ((aux_sym_7900 w (algebraMap F L q) : ℝ) : WithTop ℝ) := by
    rw [hxp, hν _ h_step_960]
  have h_step_28452 : aux_sym_7900 w (algebraMap F L q) = auxDef_3039 (F := F) w * (-aux_sym_7900 v (aux_sym_4971 W)) := by
    rw [alg_hom_eq_lem_345 hwv, hq]
  have h_step_49619 : (σ' x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, hxp, hσ', AlgEquiv.commutes, div_self]
    exact (map_ne_zero _).2 h_step_960
  obtain ⟨i, hip, hi⟩ := hω.eq_pow_of_pow_eq_one h_step_49619
  have h_step_28580 : σ' x = algebraMap L Ω h_step_1902 ^ i * x := by rw [hi, div_mul_cancel₀ _ hx0]
  have h_step_8070 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hip
  have h_step_7300 : g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
    rw [← zmod_eq_lem_205, mul_inv_cancel]
    simp
  have h_step_15938 : (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
    rw [← zmod_eq_lem_205, inv_mul_cancel]
    simp
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set aux_sym_5294 := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with h_step_28050
  obtain ⟨t', ht'⟩ : ∃ t' : Matrix (Fin 2) (Fin 2) (ZMod p), t' = !![1, -(i : ZMod p); 0, 1] :=
    ⟨_, rfl⟩
  set Ti := (ModularGroup.T ^ (i : ℤ)).1.map ((↑) : ℤ → ZMod p) with hTi
  have h_step_23726 : Ti * t' = 1 := by
    rw [hTi, ModularGroup.coe_T_zpow, ht']
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h_step_38793 : ∀ b, b ≠ 0 → G *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    rw [← one_mulVec b, ← h_step_15938, ← mulVec_mulVec, h, mulVec_zero]
  have h_step_29088 : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.aux_sym_8880
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have h_step_56076 : ∀ a, a ≠ 0 →
      M *ᵥ a = aux_sym_5294 *ᵥ (t' *ᵥ (G *ᵥ a)) ∨ M *ᵥ a = -(aux_sym_5294 *ᵥ (t' *ᵥ (G *ᵥ a))) := by
    intro a ha
    obtain ⟨a', ha'⟩ : ∃ a', a' = aux_sym_5294 *ᵥ (t' *ᵥ (G *ᵥ a)) := ⟨_, rfl⟩
    rw [← ha']
    have h_step_5638 : G *ᵥ a' = t' *ᵥ (G *ᵥ a) := by rw [ha', mulVec_mulVec, h_step_7300, one_mulVec]
    have h_step_16401 : G *ᵥ a = Ti *ᵥ (G *ᵥ a') := by rw [h_step_5638, mulVec_mulVec, h_step_23726, one_mulVec]
    have h_step_51665 : a' ≠ 0 := by
      intro h0
      apply h_step_38793 a ha
      rw [h_step_16401, h0, mulVec_zero, mulVec_zero]
    obtain ⟨β, h_step_54648, hβ⟩ := h_step_25124 0 p (G *ᵥ a) (h_step_38793 a ha)
    obtain ⟨γ, -, hγ⟩ := h_step_25124 0 p (G *ᵥ a') (h_step_38793 a' h_step_51665)
    have h_step_25479 : ∀ τ, (aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p (G *ᵥ a') τ =
        (aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p (G *ᵥ a) (ModularGroup.T ^ (i : ℤ) • τ) := by
      intro τ
      have h := h_step_8035 0 p (ModularGroup.T ^ (i : ℤ)) (G *ᵥ a') τ
      rw [← hTi, ← h_step_16401] at h
      rw [h]
    have hβ' := zmod_complex_lem_10 i hβ hγ h_step_25479
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℕ → aux_sym_540 p, β₀ = fun j => ⟨β j, h_step_54648 j⟩ := ⟨_, rfl⟩
    obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℕ → aux_sym_540 p, β₁ = fun j => β₀ j * aux_sym_6713 ^ (i * j) :=
      ⟨_, rfl⟩
    have h_step_10314 : AuxNs6518 p p (fun τ => (aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p (G *ᵥ a) τ)
        (fun j => (β₀ j : ℂ)) := by
      rw [hβ₀]
      exact hβ
    have h_step_44677 : AuxNs6518 p p (fun τ => (aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p (G *ᵥ a') τ)
        (fun j => (β₁ j : ℂ)) := by
      have e : (fun j => (β₁ j : ℂ)) =
          fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (i * n) := by
        funext j
        rw [hβ₁, hβ₀, hg0]
        simp
      rw [e]
      exact hβ'
    obtain ⟨D₀, h_step_19176⟩ := hm 0 a β₀ ha h_step_10314
    obtain ⟨D₁, h_step_41229⟩ := hm 0 a' β₁ h_step_51665 h_step_44677
    have hE := h_step_19176 (max D₀ D₁) (le_max_left _ _)
    have h_step_42058 := h_step_41229 (max D₀ D₁) (le_max_right _ _)
    obtain ⟨S, hS⟩ : ∃ S : Ω,
        S = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₀ j)) * x ^ j := ⟨_, rfl⟩
    obtain ⟨S', hS'⟩ : ∃ S' : Ω,
        S' = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₁ j)) * x ^ j := ⟨_, rfl⟩
    rw [← hS] at hE
    rw [← hS'] at h_step_42058
    have h_step_23319 : σ' S = S' := by
      rw [hS, hS', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hσ', h_step_40712, h_step_28580]
      simp only [hβ₁, map_mul, map_pow, ← h_step_50794]
      ring
    have h_step_25623 : σ' (algebraMap L Ω ((aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 a) * x ^ p -
        S) = algebraMap L Ω (V (M *ᵥ a)) * x ^ p - S' := by
      rw [map_sub, h_step_23319, map_mul, map_pow, hσ', h_step_28580, map_mul, map_natCast,
        eq_of_weierstrass_matrix_lem hM, mul_pow, ← pow_mul, mul_comm i p, pow_mul,
        hω.pow_eq_one, one_pow, one_mul, hV]
    have e : σ' (algebraMap L Ω ((aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 a) * x ^ p -
        S) - (algebraMap L Ω ((aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 a') * x ^ p - S') =
        algebraMap L Ω (V (M *ᵥ a) - V a') * x ^ p := by
      rw [h_step_25623, hV]
      simp only [map_sub]
      ring
    have aux_sym_2099 := AddValuation.map_sub ν
      (σ' (algebraMap L Ω ((aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 a) * x ^ p - S))
      (algebraMap L Ω ((aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 a') * x ^ p - S')
    rw [h_step_17498, e] at aux_sym_2099
    have hdiff := le_trans (le_min hE h_step_42058) aux_sym_2099
    have hd : V (M *ᵥ a) - V a' = 0 := by
      by_contra hd
      rw [AddValuation.map_mul, hν _ hd, h_step_1947, h_step_28452, ← WithTop.coe_add, WithTop.coe_le_coe] at hdiff
      have h2 : ((aux_sym_7900 w (V (M *ᵥ a) - V a') : ℤ) : ℝ) ≤ B := by exact_mod_cast h_step_50523 (M *ᵥ a) a'
      push_cast at hdiff
      linarith
    have hV0 : weierstrassAlgHomZmodDef_6 P.e 0 (M *ᵥ a) = weierstrassAlgHomZmodDef_6 P.e 0 a' := by
      simp only [hV, sub_eq_zero] at hd
      exact mul_left_cancel₀ h_step_5457 hd
    have hw := congrArg ι hV0
    rw [eq_of_weierstrass_ring_hom_lem_19 hΔ P 0 (h_step_29088 a ha), eq_of_weierstrass_ring_hom_lem_19 hΔ P 0 h_step_51665] at hw
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    exact (h_step_18403 p (M *ᵥ a) a' (h_step_29088 a ha) h_step_51665 aux_sym_8036.1 aux_sym_8036.2).1 P.τ (hX _ _ hw)
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    Finset.card_le_two.trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := h_step_8352 p {1, -1} M (aux_sym_5294 * t' * G) (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    · rcases h_step_56076 a ha with h | h
      · exact ⟨1, by simp, by rw [h, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩
      · exact ⟨-1, by simp, by rw [h, neg_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩)
  have h_step_4121 : G⁻¹ = aux_sym_5294 := Matrix.inv_eq_left_inv h_step_15938
  have hx' : σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ),
      Subring.subset_closure rfl⟩) ^ (-(-(i : ZMod p))).val * x := by
    rw [neg_neg, h_step_8070, h_step_28580, h_step_50794, hg0]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl
  · exact ⟨1, -(i : ZMod p), Or.inl rfl, hx', by rw [hMU, one_mul, one_smul, h_step_4121, ht']⟩
  · exact ⟨-1, -(i : ZMod p), Or.inr rfl, hx', by
      rw [hMU, neg_one_mul, neg_one_smul, h_step_4121, ht']⟩

end AuxNs3019
