module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.Weierstrass.WeierstrassGaloisNumberField32
public import Proofs.Galois.GaloisNumberFieldMatrix5
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private theorem aux_eq_lem_5586 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {x u E R : Ω} {t Λ : ℝ} (ht : 0 < t) (hx : ν x = t) (hu : ν u = 0)
    (hR : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R) (hE : ((Λ : ℝ) : WithTop ℝ) ≤ ν E) (hΛ : t < Λ) :
    ν (u * x + (E + R)) = t := by
  have h_step_54074 : ν (u * x) = t := by rw [ν.map_mul, hu, hx, zero_add]
  have h1 : ((t : ℝ) : WithTop ℝ) < Λ := WithTop.coe_lt_coe.2 hΛ
  have h2 : ((t : ℝ) : WithTop ℝ) < ((2 * t : ℝ) : WithTop ℝ) := WithTop.coe_lt_coe.2 (by linarith)
  rw [ν.map_add_eq_of_lt_left, h_step_54074]
  rw [h_step_54074]
  exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le h1 hE) (lt_of_lt_of_le h2 hR)) (ν.map_add E R)

private theorem aux_le_lem_129 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℕ) :
    0 ≤ ν (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by simp)) (ν.map_add _ _)

private theorem aux_le_lem_1431 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℤ) :
    0 ≤ ν (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using aux_le_lem_129 ν m
  · simpa [ν.map_neg] using aux_le_lem_129 ν m

private theorem aux_eq_zero_lem_1491 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) {a b : K}
    (ha : 0 ≤ ν a) (hb : 0 ≤ ν b) (h : ν (a * b) = 0) : ν a = 0 := by
  rw [ν.map_mul] at h
  exact le_antisymm (calc ν a ≤ ν a + ν b := le_add_of_nonneg_right hb
    _ = 0 := h) ha

private theorem ring_hom_le_of_prime_complex_lem {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (ν : AddValuation L (WithTop ℝ)) :
    ∃ κ : aux_sym_540 p →+* L, (∀ z, ι (κ z) = z) ∧ ∀ z, 0 ≤ ν (κ z) := by
  have hpp : p.Prime := Fact.out
  have h_step_42071 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one h_step_42071
  have hle : aux_sym_540 p ≤ ι.range := by
    refine (Subring.closure_le).2 ?_
    rintro _ rfl
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have h_step_35282 : ∀ y : ι.range, ι (e.symm y) = y := fun y => by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    exact h
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => h_step_35282 _, fun z => ?_⟩
  have key : ∀ c (hc : c ∈ aux_sym_540 p), ∀ y : L, ι y = c → 0 ≤ ν y := by
    intro c hc
    induction hc using Subring.closure_induction with
    | mem c hc =>
      intro y hy
      rw [Set.mem_singleton_iff] at hc
      have hyp : y ^ p = 1 := ι.injective (by rw [map_pow, hy, hc, h_step_42071, map_one])
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow hpp.ne_zero] at hyp
        exact zero_ne_one hyp
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((ν.ne_top_iff).2 hy0)
      have h := ν.map_pow y p
      rw [hyp, ν.map_one, ← hr, ← WithTop.coe_nsmul] at h
      have hr0 : p • r = 0 := by exact_mod_cast h.symm
      rw [nsmul_eq_mul, mul_eq_zero] at hr0
      rcases hr0 with h0 | h0
      · exact absurd (by exact_mod_cast h0) hpp.ne_zero
      · rw [← hr, h0]
        rfl
    | zero =>
      intro y hy
      rw [ι.injective (by rw [hy, map_zero] : ι y = ι 0), ν.map_zero]
      exact le_top
    | one =>
      intro y hy
      rw [ι.injective (by rw [hy, map_one] : ι y = ι 1), ν.map_one]
    | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_add, hy₁, hy₂] : ι y = ι (y₁ + y₂))]
      exact le_trans (le_min (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)) (ν.map_add _ _)
    | neg c hc ih =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc
      rw [ι.injective (by rw [hy, map_neg, hy₁] : ι y = ι (-y₁)), ν.map_neg]
      exact ih y₁ hy₁
    | mul c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_mul, hy₁, hy₂] : ι y = ι (y₁ * y₂)), ν.map_mul]
      exact add_nonneg (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)
  exact key z z.2 _ (h_step_35282 _)

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem alg_hom_eq_lem_345 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (x : F) :
    aux_sym_7900 w (algebraMap F L x) = auxDef_3039 (F := F) w * aux_sym_7900 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold aux_sym_7900 auxDef_3039
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

theorem alg_hom_zmod_ne_zero_of_weierstrass_lem_3
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_30556 : zmodComplexDef_7) (h_step_23143 : valuationMvpolyPolyDef_2)
    (h_step_8187 : polyIdealAlgHomDef_3) (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    [FiniteDimensional F L] [IsGalois F L] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v)
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0) (aux_sym_6589 : 0 < -aux_sym_7900 v (aux_sym_4971 W) ∧ -aux_sym_7900 v (aux_sym_4971 W) < p) :
    ∃ a b : Fin 2 → ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
      (p : ℤ) * aux_sym_7900 w (weierstrassAlgHomZmodDef_6 P.e 0 a - weierstrassAlgHomZmodDef_6 P.e 0 b) =
        (p - 1) * aux_sym_7900 w (algebraMap F L (aux_sym_4971 W)) := by
  have hpp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hpp.one_lt⟩
  have hN : 0 < auxDef_3039 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h1 : AuxNs3302 w (1 : L ≃ₐ[F] L) := fun x _ => by
    simp only [AlgEquiv.one_apply, sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨Ω, _, _, _, ν, -, hν, -⟩ := ring_hom_alg_hom_ne_zero_lem_5 h1
  set ν' : AddValuation L (WithTop ℝ) := ν.comap (algebraMap L Ω) with hν'
  have h_step_33893 : ∀ y, ν' y = ν (algebraMap L Ω y) := fun y => rfl
  have h_step_33581 : aux_sym_7900 w (6 * p : L) = 0 := by
    have h := alg_hom_eq_lem_345 hwv (6 * p : F)
    rw [map_mul, map_ofNat, map_natCast, h_step_35262, mul_zero] at h
    exact h
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h_step_14477 : ν' (6 * p : L) = 0 := by
    rw [h_step_33893, hν _ (mul_ne_zero (by norm_num) hpL), h_step_33581]
    simp
  have h2 : ν' (2 : L) = 0 := by
    refine aux_eq_zero_lem_1491 ν' (by exact_mod_cast aux_le_lem_129 ν' 2)
      (by exact_mod_cast aux_le_lem_129 ν' (3 * p)) ?_
    rw [← h_step_14477]
    congr 1
    push_cast
    ring
  have h_step_40064 : ν' (p : L) = 0 := by
    refine aux_eq_zero_lem_1491 ν' (aux_le_lem_129 ν' p) (by exact_mod_cast aux_le_lem_129 ν' 6) ?_
    rw [← h_step_14477]
    congr 1
    ring
  have h_step_6315 : ν' (12 * p : L) = 0 := by
    rw [show (12 * p : L) = 2 * (6 * p) by ring, ν'.map_mul, h2, h_step_14477, zero_add]
  obtain ⟨κ, hκ, hκν⟩ := ring_hom_le_of_prime_complex_lem (ι := ι) hζ ν'
  set h_step_38300 : ℂ := ZMod.stdAddChar (1 : ZMod p) with h_step_42071
  have h_step_3246 : h_step_38300 ∈ aux_sym_540 p := Subring.subset_closure (Set.mem_singleton _)
  set z₁ : aux_sym_540 p := ⟨h_step_38300, h_step_3246⟩ with hz₁
  set η : L := κ z₁ with hη
  have h_step_53647 : ι η = h_step_38300 := hκ z₁
  have h_step_11418 : h_step_38300 ^ p = 1 := by
    rw [h_step_42071, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have h_step_5737 : h_step_38300 ≠ 1 := by
    rw [h_step_42071, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
    exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)
  have h_step_45051 : η ^ p = 1 := ι.injective (by rw [map_pow, h_step_53647, h_step_11418, map_one])
  have h_step_21851 : 1 - η ≠ 0 := fun h => h_step_5737 (by rw [← h_step_53647, ← sub_eq_zero.1 h, map_one])
  have hsum : ∑ k ∈ Finset.range p, η ^ k = 0 := by
    have h := mul_neg_geom_sum η p
    rw [h_step_45051, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left h_step_21851
  have h_step_38928 : (1 - η) * ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range k, η ^ j = p := by
    rw [Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have h_step_4102 : 0 ≤ ν' η := hκν z₁
  have h_step_4999 : ν' (1 - η) = 0 := by
    refine aux_eq_zero_lem_1491 ν' (le_trans (le_min (by simp) h_step_4102) (ν'.map_sub _ _))
      ?_ (by rw [h_step_38928, h_step_40064])
    refine ν'.map_le_sum fun k _ => ν'.map_le_sum fun j _ => ?_
    rw [ν'.map_pow]
    exact nsmul_nonneg h_step_4102 j
  obtain ⟨c, hc0, hcd, hL⟩ := h_step_30556 p (by omega)
  have h_step_48294 : ν' (c : L) = 0 := by
    obtain ⟨d₀, hd₀⟩ := hcd
    refine aux_eq_zero_lem_1491 ν' (aux_le_lem_1431 ν' c) (aux_le_lem_1431 ν' d₀) ?_
    rw [← Int.cast_mul, ← hd₀]
    push_cast
    exact h_step_6315
  set t : ℝ := (auxDef_3039 (F := F) w : ℝ) * ((-aux_sym_7900 v (aux_sym_4971 W) : ℤ) : ℝ) / p with ht
  have h_step_12154 : 0 < t := div_pos (mul_pos (by exact_mod_cast hN) (Int.cast_pos.2 aux_sym_6589.1))
    (by exact_mod_cast hpp.pos)
  obtain ⟨-, x, g, -, -, h_step_1947, hM⟩ := alg_hom_eq_of_weierstrass_ring_hom_lem_2 h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952
    h_step_23143 h_step_8187 h_step_22712 h_step_21208 hΔ hp hζ P hwv h_step_35262 aux_sym_6589 ν hν κ hκ (t + 1)
  have aux_sym_5060 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix M := fun M => rfl
  have h_step_30961 : (g.1.map ((↑) : ℤ → ZMod p)) * ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) = 1 := by
    rw [aux_sym_5060, aux_sym_5060, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, map_one]
  have h_step_14939 : ∀ a₀ : Fin 2 → ZMod p, (g.1.map ((↑) : ℤ → ZMod p)).mulVec
      (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a₀) = a₀ := fun a₀ => by
    rw [Matrix.mulVec_mulVec, h_step_30961, Matrix.one_mulVec]
  have aux_sym_8036 : ∀ s : ZMod p, (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![s, -1]) ≠ 0 := by
    intro s h
    have h' := h_step_14939 ![s, -1]
    rw [h, Matrix.mulVec_zero] at h'
    exact (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0)) (by simpa using (congrFun h' 1).symm)
  have hne' : ∀ s : ZMod p, (![s, -1] : Fin 2 → ZMod p) ≠ 0 := fun s h => by
    simpa using congrFun h 1
  set a := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![0, -1] with ha
  set b := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![1, -1] with hb
  obtain ⟨β, hβ, h_step_8540⟩ := h_step_25124 0 p ![0, -1] (hne' 0)
  obtain ⟨β', hβ', h_step_34101⟩ := h_step_25124 0 p ![1, -1] (hne' 1)
  obtain ⟨h_step_14704, aux_sym_9303⟩ := hL 0 1 β β' h_step_8540 h_step_34101
  set B : ℕ → aux_sym_540 p := fun i => ⟨β i, hβ i⟩ with hB
  set B' : ℕ → aux_sym_540 p := fun i => ⟨β' i, hβ' i⟩ with hB'
  obtain ⟨D₁, h_step_41229⟩ := hM 0 a B (aux_sym_8036 0) (by rw [h_step_14939]; exact h_step_8540)
  obtain ⟨D₂, h_step_1551⟩ := hM 0 b B' (aux_sym_8036 1) (by rw [h_step_14939]; exact h_step_34101)
  set m := max D₁ D₂ with hm
  have h_step_20940 := h_step_41229 (m + 1) (by omega)
  have h_step_26162 := h_step_1551 (m + 1) (by omega)
  have hB0 : B 0 - B' 0 = 0 := by
    rw [sub_eq_zero]
    exact Subtype.ext h_step_14704
  have hB1 : B 1 - B' 1 = (c : aux_sym_540 p) * (1 - z₁) := by
    apply Subtype.ext
    simp only [B, B', z₁, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      SubringClass.coe_intCast]
    rw [aux_sym_9303, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    rfl
  set f : ℕ → Ω := fun i => algebraMap L Ω (κ (B i - B' i)) * x ^ i with hf
  set u : Ω := algebraMap L Ω (κ (B 1 - B' 1)) with hu
  set R : Ω := ∑ i ∈ Finset.range m, f (i + 1 + 1) with hR
  have hsplit : ∑ i ∈ Finset.range (m + 1 + 1), f i = u * x + R := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [f, hB0, map_zero, zero_mul, add_zero, zero_add, pow_one]
    ring
  set d : L := weierstrassAlgHomZmodDef_6 P.e 0 a - weierstrassAlgHomZmodDef_6 P.e 0 b with hd
  have h_step_31256 : (aux_sym_3180 0 p : L) = 12 * p := by simp [aux_sym_3180]
  have aux_sym_8526 : algebraMap L Ω ((aux_sym_3180 0 p : L) * d) * x ^ p =
      u * x + ((algebraMap L Ω ((aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 a) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B i)) * x ^ i) -
        (algebraMap L Ω ((aux_sym_3180 0 p : L) * weierstrassAlgHomZmodDef_6 P.e 0 b) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B' i)) * x ^ i) + R) := by
    rw [← add_assoc, add_comm (u * x), add_assoc, ← hsplit]
    simp only [f, map_sub, sub_mul, Finset.sum_sub_distrib, hd, mul_sub]
    ring
  have h_step_2433 : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R := by
    refine ν.map_le_sum fun i _ => ?_
    simp only [f]
    rw [ν.map_mul, ν.map_pow, h_step_1947, ← WithTop.coe_nsmul, nsmul_eq_mul]
    calc ((2 * t : ℝ) : WithTop ℝ) ≤ (((i + 1 + 1 : ℕ) : ℝ) * t : ℝ) := by
          refine WithTop.coe_le_coe.2 ?_
          push_cast
          nlinarith
      _ ≤ _ := le_add_of_nonneg_left (hκν _)
  have h_step_36092 := ν.map_le_sub h_step_20940 h_step_26162
  have h_step_25525 : ν u = 0 := by
    rw [hu, ← h_step_33893, hB1, map_mul, map_intCast, map_sub, map_one, ν'.map_mul, h_step_48294, zero_add]
    exact h_step_4999
  have aux_sym_1515 := aux_eq_lem_5586 ν h_step_12154 h_step_1947 h_step_25525 h_step_2433 h_step_36092 (by linarith : t < t + 1)
  rw [← aux_sym_8526, ν.map_mul, ν.map_pow, h_step_1947, ← h_step_33893, ν'.map_mul, h_step_31256, h_step_6315, zero_add] at aux_sym_1515
  have aux_sym_6653 : d ≠ 0 := by
    rintro h0
    rw [h0, ν'.map_zero, WithTop.top_add] at aux_sym_1515
    exact WithTop.top_ne_coe aux_sym_1515
  rw [h_step_33893, hν d aux_sym_6653, ← WithTop.coe_nsmul, ← WithTop.coe_add] at aux_sym_1515
  have h_step_38824 : (aux_sym_7900 w d : ℝ) + p * t = t := by
    have := WithTop.coe_inj.1 aux_sym_1515
    rwa [nsmul_eq_mul] at this
  refine ⟨a, b, aux_sym_8036 0, aux_sym_8036 1, ?_⟩
  rw [alg_hom_eq_lem_345 hwv]
  have h_step_40546 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h3 : t * p = (auxDef_3039 (F := F) w : ℝ) * ((-aux_sym_7900 v (aux_sym_4971 W) : ℤ) : ℝ) := by
    rw [ht]
    field_simp
  have key : (p : ℝ) * (aux_sym_7900 w d : ℝ) =
      ((p : ℝ) - 1) * ((auxDef_3039 (F := F) w : ℝ) * (aux_sym_7900 v (aux_sym_4971 W) : ℝ)) := by
    push_cast at h3
    linear_combination (p : ℝ) * h_step_38824 - ((p : ℝ) - 1) * h3
  exact_mod_cast key

end AuxNs3019
