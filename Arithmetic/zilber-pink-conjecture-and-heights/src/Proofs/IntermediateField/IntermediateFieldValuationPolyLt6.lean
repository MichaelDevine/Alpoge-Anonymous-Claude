import Mathlib
import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.Norm.NormLe3
import Proofs.General.AuxLeLemmas209

set_option autoImplicit false

namespace aux_sym_4729.M.AuxStruct4
open Polynomial

section val
variable {V : ValuationSubring ℂ}

theorem aux_lt_lem_918 {a b : V.ValueGroup} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

theorem complex_le_lem_41 (n : ℤ) : V.valuation (n : ℂ) ≤ 1 := by
  have : ((n : V) : ℂ) = (n : ℂ) := by simp
  rw [← this]; exact V.valuation_le_one _

theorem complex_eq_of_prime_lem_7 {p : ℕ} (hp : p.Prime) (aux_sym_6589 : V.valuation (p : ℂ) < 1) {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) : V.valuation (n : ℂ) = 1 := by
  obtain ⟨u, w, e⟩ : IsCoprime (p : ℤ) n :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2 hn
  by_contra aux_sym_8036
  have hlt : V.valuation (n : ℂ) < 1 := lt_of_le_of_ne (complex_le_lem_41 n) aux_sym_8036
  have h1 : V.valuation ((u * p + w * n : ℤ) : ℂ) < 1 := by
    push_cast
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact aux_lt_lem_918 (by exact_mod_cast complex_le_lem_41 u) aux_sym_6589
    · rw [map_mul]; exact aux_lt_lem_918 (complex_le_lem_41 w) hlt
  rw [e] at h1; simp at h1

theorem aeval_mem_of_poly_complex_lem {ζ : ℂ} (hζ : ζ ∈ V) (U : ℤ[X]) : aeval ζ U ∈ V := by
  induction U using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem (by simpa using intCast_mem V a) (pow_mem hζ _)

theorem aeval_le_of_poly_complex_lem {ζ : ℂ} (hζ : ζ ∈ V) (U : ℤ[X]) : V.valuation (aeval ζ U) ≤ 1 :=
  (V.valuation_le_one_iff _).2 (aeval_mem_of_poly_complex_lem hζ U)

theorem complex_aeval_eq_of_poly_lem (z : V) (U : ℤ[X]) : ((aeval z U : V) : ℂ) = aeval (z : ℂ) U := by
  induction U using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

end val

theorem poly_eq_of_zmod_lem_2 {p : ℕ} {f : ℤ[X]} (h : f.map (Int.castRingHom (ZMod p)) = 0) :
    ∃ z : ℤ[X], f = C (p : ℤ) * z := by
  have : C (p : ℤ) ∣ f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => q.coeff i) h
    simp only [coeff_map, coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz⟩

theorem zmod_of_poly_prime_lem_2 {p : ℕ} (hp : p.Prime) {μ A B : ℤ[X]} {N : ℤ}
    (e : μ * A + derivative μ * B = C N) (hN : ¬ (p : ℤ) ∣ N) :
    Squarefree (μ.map (Int.castRingHom (ZMod p))) := by
  haveI := Fact.mk hp
  apply Polynomial.Separable.squarefree
  rw [Polynomial.separable_def]
  have e' := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at e'
  have hn : (Int.castRingHom (ZMod p)) N ≠ 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hN
  have hx : C ((Int.castRingHom (ZMod p)) N)⁻¹ * C ((Int.castRingHom (ZMod p)) N) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hn, C_1]
  exact ⟨C ((Int.castRingHom (ZMod p)) N)⁻¹ * A.map (Int.castRingHom (ZMod p)),
    C ((Int.castRingHom (ZMod p)) N)⁻¹ * B.map (Int.castRingHom (ZMod p)),
    by linear_combination (C ((Int.castRingHom (ZMod p)) N)⁻¹) * e' + hx⟩

theorem poly_aeval_lt_of_zmod_lem {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (aux_sym_6589 : V.valuation (p : ℂ) < 1) {μ : ℤ[X]} (hμ : aeval ζ μ = 0)
    (hsq : Squarefree (μ.map (Int.castRingHom (ZMod p)))) :
    ∃ h : ℤ[X], V.valuation (aeval ζ h) = 1 ∧ ∀ U : ℤ[X], V.valuation (aeval ζ U) < 1 →
      ∃ Y : ℤ[X], aeval ζ U * aeval ζ h = p * aeval ζ Y := by
  have := Fact.mk hp
  let π : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom (ZMod p))
  have h_step_33904 : ∀ f, π f = f.map (Int.castRingHom (ZMod p)) := fun _ => rfl
  have hπ : Function.Surjective π := Polynomial.map_surjective _ (ZMod.ringHom_surjective _)
  let 𝔪 : Ideal ℤ[X] :=
    { carrier := {U | V.valuation (aeval ζ U) < 1}
      add_mem' := fun {a b} ha hb => by
        show V.valuation (aeval ζ (a + b)) < 1
        rw [map_add]; exact Valuation.map_add_lt _ ha hb
      zero_mem' := by show V.valuation (aeval ζ (0 : ℤ[X])) < 1; simp
      smul_mem' := fun c x hx => by
        show V.valuation (aeval ζ (c * x)) < 1
        rw [map_mul, map_mul]; exact aux_lt_lem_918 (aeval_le_of_poly_complex_lem hζ c) hx }
  have hm : ∀ U, U ∈ 𝔪 ↔ V.valuation (aeval ζ U) < 1 := fun U => Iff.rfl
  have hμm : μ ∈ 𝔪 := by rw [hm, hμ]; simp
  obtain ⟨gb, hg⟩ := (IsPrincipalIdealRing.principal (𝔪.map π)).principal
  have aux_sym_2075 : ∀ U ∈ 𝔪, ∃ y, π U = gb * y := fun U hU => by
    have : π U ∈ 𝔪.map π := Ideal.mem_map_of_mem π hU
    rw [hg, Submodule.mem_span_singleton] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  have h_step_13974 : gb ∈ 𝔪.map π := by rw [hg]; exact Submodule.mem_span_singleton_self gb
  obtain ⟨g, hgm, h_step_41663⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 h_step_13974
  obtain ⟨hb, h_step_28942⟩ := aux_sym_2075 μ hμm
  obtain ⟨h, rfl⟩ := hπ hb
  have aux_sym_8036 : ∀ U ∈ 𝔪, π U ≠ 1 := by
    intro U hU e
    obtain ⟨z, hz⟩ := poly_eq_of_zmod_lem_2 (p := p) (f := U - 1) (by rw [Polynomial.map_sub, ← h_step_33904, e]; simp)
    have h1 : aeval ζ U - 1 = p * aeval ζ z := by
      have := congrArg (aeval ζ) hz
      simpa using this
    have : V.valuation (1 : ℂ) < 1 := by
      have e1 : (1 : ℂ) = aeval ζ U - p * aeval ζ z := by linear_combination -h1
      rw [e1]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hU ?_)
      rw [map_mul, mul_comm]; exact aux_lt_lem_918 (aeval_le_of_poly_complex_lem hζ z) aux_sym_6589
    simp at this
  have h_step_24058 : h ∉ 𝔪 := by
    intro hh
    obtain ⟨k, hk⟩ := aux_sym_2075 h hh
    have hu : IsUnit gb := hsq gb ⟨k, by rw [← h_step_33904, h_step_28942, hk, mul_assoc]⟩
    obtain ⟨U, hU, e⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1
      (show (1 : (ZMod p)[X]) ∈ 𝔪.map π by
        rw [hg, Submodule.mem_span_singleton]
        exact ⟨↑(hu.unit⁻¹), by rw [smul_eq_mul]; exact hu.val_inv_mul⟩)
    exact aux_sym_8036 U hU e
  have h_step_23650 : V.valuation (aeval ζ h) = 1 := le_antisymm (aeval_le_of_poly_complex_lem hζ h) (not_lt.1 h_step_24058)
  obtain ⟨r₀, hr₀⟩ := poly_eq_of_zmod_lem_2 (p := p) (f := μ - g * h)
    (by rw [← h_step_33904, map_sub, map_mul, h_step_41663, h_step_28942, sub_self])
  refine ⟨h, h_step_23650, fun U hU => ?_⟩
  obtain ⟨yb, hy⟩ := aux_sym_2075 U hU
  obtain ⟨y, rfl⟩ := hπ yb
  obtain ⟨z₀, hz₀⟩ := poly_eq_of_zmod_lem_2 (p := p) (f := U - g * y)
    (by rw [← h_step_33904, map_sub, map_mul, h_step_41663, hy, sub_self])
  refine ⟨z₀ * h - r₀ * y, ?_⟩
  have e1 := congrArg (aeval ζ) hr₀
  have e2 := congrArg (aeval ζ) hz₀
  simp only [map_sub, map_mul, map_natCast, map_intCast, Int.cast_natCast] at e1 e2 ⊢
  rw [hμ] at e1
  linear_combination (aeval ζ h) * e2 - (aeval ζ y) * e1


theorem poly_complex_lt_lem_3 {ζ a : ℂ} (ha : a ∈ Algebra.adjoin ℚ {ζ}) :
    ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨1, one_pos, X, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, q.pos, C q.num, ?_⟩
    simp only [aeval_C, algebraMap_int_eq, eq_intCast]
    rw [eq_ratCast, Rat.cast_def]
    have : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.pos.ne'
    field_simp
    simp
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, W, hW⟩ := hx
    obtain ⟨n, hn, W', hW'⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, C (n : ℤ) * W + C (m : ℤ) * W', ?_⟩
    simp only [map_add, map_mul, map_natCast, map_intCast, Int.cast_natCast, Nat.cast_mul]
    linear_combination (n : ℂ) * hW + (m : ℂ) * hW'
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, W, hW⟩ := hx
    obtain ⟨n, hn, W', hW'⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, W * W', ?_⟩
    simp only [map_mul, Nat.cast_mul]
    rw [← hW, ← hW']; ring

theorem poly_aeval_eq_of_prime_lem {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (aux_sym_6589 : V.valuation (p : ℂ) < 1) {h : ℤ[X]} (hh : V.valuation (aeval ζ h) = 1)
    (st : ∀ U : ℤ[X], V.valuation (aeval ζ U) < 1 → ∃ Y : ℤ[X], aeval ζ U * aeval ζ h = p * aeval ζ Y)
    {a : ℂ} (ha : ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W) (h_step_34449 : V.valuation a ≤ 1) :
    ∃ U D : ℤ[X], V.valuation (aeval ζ D) = 1 ∧ a * aeval ζ D = aeval ζ U := by
  obtain ⟨m, hm, W, hW⟩ := ha
  obtain ⟨k, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_step_43645 : V.valuation (p : ℂ) ≠ 0 := by simpa using hp0
  have key : ∀ k (W : ℤ[X]), V.valuation (aeval ζ W) ≤ V.valuation (p : ℂ) ^ k →
      ∃ W' : ℤ[X], aeval ζ W * aeval ζ h ^ k = (p : ℂ) ^ k * aeval ζ W' := by
    intro k
    induction k with
    | zero => intro W _; exact ⟨W, by simp⟩
    | succ k ih =>
      intro W h_step_15942
      have hpk : V.valuation (p : ℂ) ^ (k + 1) < 1 := pow_lt_one₀ zero_le aux_sym_6589 (Nat.succ_ne_zero k)
      obtain ⟨Y, hY⟩ := st W (lt_of_le_of_lt h_step_15942 hpk)
      have e : V.valuation (p : ℂ) * V.valuation (aeval ζ Y) = V.valuation (aeval ζ W) := by
        rw [← map_mul, ← hY, map_mul, hh, mul_one]
      have h_step_13760 : V.valuation (aeval ζ Y) ≤ V.valuation (p : ℂ) ^ k := by
        rw [pow_succ', ← e] at h_step_15942
        exact (mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 h_step_43645)).1 h_step_15942
      obtain ⟨W', hW'⟩ := ih Y h_step_13760
      exact ⟨W', by linear_combination (aeval ζ h) ^ k * hY + (p : ℂ) * hW'⟩
  have hs1 : V.valuation (s : ℂ) = 1 := by
    have := complex_eq_of_prime_lem_7 hp aux_sym_6589 (n := (s : ℤ)) (by exact_mod_cast hs)
    simpa using this
  have h_step_32225 : V.valuation (aeval ζ W) ≤ V.valuation (p : ℂ) ^ k := by
    rw [← hW]; push_cast; rw [map_mul, map_mul, map_pow, hs1, mul_one]
    exact mul_le_of_le_one_right' h_step_34449
  obtain ⟨W', hW'⟩ := key k W h_step_32225
  refine ⟨W', C (s : ℤ) * h ^ k, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_natCast, map_intCast, Int.cast_natCast, hh, one_pow, mul_one]
    simpa using hs1
  · have hpk : (p : ℂ) ^ k ≠ 0 := pow_ne_zero _ hp0
    apply mul_left_cancel₀ hpk
    simp only [map_mul, map_pow, map_natCast, map_intCast, Int.cast_natCast]
    rw [← hW']
    push_cast at hW
    linear_combination (aeval ζ h) ^ k * hW

theorem mem_of_poly_prime_lem {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (aux_sym_6589 : V.valuation (p : ℂ) < 1) {h : ℤ[X]} (hh : V.valuation (aeval ζ h) = 1)
    (st : ∀ U : ℤ[X], V.valuation (aeval ζ U) < 1 → ∃ Y : ℤ[X], aeval ζ U * aeval ζ h = p * aeval ζ Y)
    {a : ℂ} (ha : ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W) (hlt : V.valuation a < 1) :
    a / p ∈ V := by
  obtain ⟨U, D, hD, hU⟩ := poly_aeval_eq_of_prime_lem hζ hp aux_sym_6589 hh st ha hlt.le
  have h_step_26936 : V.valuation (aeval ζ U) < 1 := by rw [← hU, map_mul, hD, mul_one]; exact hlt
  obtain ⟨Y, hY⟩ := st U h_step_26936
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : a / p * (aeval ζ D * aeval ζ h) = aeval ζ Y := by
    rw [div_mul_eq_mul_div, div_eq_iff hp0]
    linear_combination (aeval ζ h) * hU + hY
  rw [← V.valuation_le_one_iff]
  have := congrArg V.valuation e
  rw [map_mul, map_mul, hD, hh, mul_one, mul_one] at this
  rw [this]; exact aeval_le_of_poly_complex_lem hζ Y

theorem aeval_eq_of_poly_ring_hom_lem (σ : ℂ ≃+* ℂ) (ζ : ℂ) (W : ℤ[X]) : σ (aeval ζ W) = aeval (σ ζ) W := by
  induction W using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

theorem eq_of_poly_ring_hom_lem_13 {ζ : ℂ} (σ : ℂ ≃+* ℂ) (hσ : σ ζ = ζ) {a : ℂ}
    (ha : ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W) : σ a = a := by
  obtain ⟨m, hm, W, hW⟩ := ha
  have : (m : ℂ) * σ a = (m : ℂ) * a := by
    have := congrArg σ hW
    rw [map_mul, map_natCast, aeval_eq_of_poly_ring_hom_lem, hσ] at this
    rw [this, hW]
  exact mul_left_cancel₀ (by exact_mod_cast hm.ne') this

theorem eq_of_poly_prime_lem_6 {ζ : ℂ} {V : ValuationSubring ℂ} (hζ : ζ ∈ V) {p : ℕ} (hp : p.Prime)
    (aux_sym_6589 : V.valuation (p : ℂ) < 1) {μ A B : ℤ[X]} {N : ℤ} (hμ : aeval ζ μ = 0)
    (e : μ * A + derivative μ * B = C N) (hN : ¬ (p : ℤ) ∣ N)
    {ζ' : ℂ} (hζ' : aeval ζ' μ = 0) (hd : V.valuation (ζ' - ζ) < 1) : ζ' = ζ := by
  by_contra aux_sym_8036
  have h_step_48876 : ζ' ∈ V := by
    have : ζ' = ζ + (ζ' - ζ) := by ring
    rw [this]; exact add_mem hζ (V.mem_of_valuation_le_one _ hd.le)
  obtain ⟨z, rfl⟩ : ∃ z : V, (z : ℂ) = ζ := ⟨⟨ζ, hζ⟩, rfl⟩
  obtain ⟨z', rfl⟩ : ∃ z' : V, (z' : ℂ) = ζ' := ⟨⟨ζ', h_step_48876⟩, rfl⟩
  have hz : aeval z μ = 0 := Subtype.ext (by rw [complex_aeval_eq_of_poly_lem]; simpa using hμ)
  have hz' : aeval z' μ = 0 := Subtype.ext (by rw [complex_aeval_eq_of_poly_lem]; simpa using hζ')
  have hne' : z' - z ≠ 0 := fun h0 => aux_sym_8036 (by rw [sub_eq_zero.1 h0])
  have hr : (μ.map (algebraMap ℤ V)).IsRoot z := by rw [IsRoot, eval_map_algebraMap, hz]
  have e1 := mul_divByMonic_eq_iff_isRoot.2 hr
  have hr' : ((μ.map (algebraMap ℤ V)) /ₘ (X - C z)).IsRoot z' := by
    have : eval z' (μ.map (algebraMap ℤ V)) = 0 := by rw [eval_map_algebraMap, hz']
    rw [← e1, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left hne'
  have e2 := mul_divByMonic_eq_iff_isRoot.2 hr'
  have aux_sym_2511 : aeval z (derivative μ) = (z - z') * eval z (((μ.map (algebraMap ℤ V)) /ₘ (X - C z)) /ₘ (X - C z')) := by
    rw [← eval_map_algebraMap, ← derivative_map]
    conv_lhs => rw [← e1]
    rw [derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, sub_self, zero_mul, add_zero]
    conv_lhs => rw [← e2]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
  have hC : aeval (z : ℂ) (derivative μ) = ((z : ℂ) - z') *
      ((eval z (((μ.map (algebraMap ℤ V)) /ₘ (X - C z)) /ₘ (X - C z')) : V) : ℂ) := by
    rw [← complex_aeval_eq_of_poly_lem, aux_sym_2511]; push_cast; ring
  have aux_sym_7858 := congrArg (aeval (z : ℂ)) e
  simp only [map_add, map_mul, hμ, zero_mul, zero_add] at aux_sym_7858
  rw [aeval_C, algebraMap_int_eq, eq_intCast] at aux_sym_7858
  have hlt : V.valuation (N : ℂ) < 1 := by
    rw [← aux_sym_7858, hC, map_mul, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (aeval_le_of_poly_complex_lem (by exact z.2) B)) ?_
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (V.valuation_le_one _)) hd
  exact absurd (complex_eq_of_prime_lem_7 hp aux_sym_6589 hN) hlt.ne


theorem aeval_lt_of_poly_prime_lem {V : ValuationSubring ℂ} {r : ℕ} (hr : r.Prime) (aux_sym_6589 : V.valuation (r : ℂ) < 1)
    {ζ : ℂ} (hζ : ζ ∈ V) {s : ℤ} (hs : V.valuation (ζ - s) < 1) (U : ℤ[X]) :
    V.valuation (aeval ζ U ^ r - aeval ζ U) < 1 := by
  obtain ⟨T, hT⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s) (p := U)
  have hxu : aeval ζ U - ((U.eval s : ℤ) : ℂ) = (ζ - s) * aeval ζ T := by
    have := congrArg (aeval ζ) hT
    simpa [map_sub, map_mul] using this
  have hxV : aeval ζ U ∈ V := aeval_mem_of_poly_complex_lem hζ U
  have h1 : V.valuation (aeval ζ U - ((U.eval s : ℤ) : ℂ)) < 1 := by
    rw [hxu, map_mul, mul_comm]; exact aux_lt_lem_918 (aeval_le_of_poly_complex_lem hζ T) hs
  have hG := geom_sum₂_mul (aeval ζ U) ((U.eval s : ℤ) : ℂ) r
  have h_step_8321 : (∑ i ∈ Finset.range r, aeval ζ U ^ i * ((U.eval s : ℤ) : ℂ) ^ (r - 1 - i)) ∈ V :=
    sum_mem (fun i _ => mul_mem (pow_mem hxV _) (pow_mem (intCast_mem V _) _))
  have h2 : V.valuation (aeval ζ U ^ r - ((U.eval s : ℤ) : ℂ) ^ r) < 1 := by
    rw [← hG, map_mul]; exact aux_lt_lem_918 ((V.valuation_le_one_iff _).2 h_step_8321) h1
  have h3 : V.valuation (((U.eval s : ℤ) : ℂ) ^ r - ((U.eval s : ℤ) : ℂ)) < 1 := by
    have := Fact.mk hr
    have hd : (r : ℤ) ∣ (U.eval s) ^ r - U.eval s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
    obtain ⟨k, hk⟩ := hd
    have e : ((U.eval s : ℤ) : ℂ) ^ r - ((U.eval s : ℤ) : ℂ) = (r : ℂ) * k := by exact_mod_cast hk
    rw [e, map_mul, mul_comm]; exact aux_lt_lem_918 (complex_le_lem_41 k) aux_sym_6589
  have e : aeval ζ U ^ r - aeval ζ U = (aeval ζ U ^ r - ((U.eval s : ℤ) : ℂ) ^ r) +
      ((((U.eval s : ℤ) : ℂ) ^ r - ((U.eval s : ℤ) : ℂ)) - (aeval ζ U - ((U.eval s : ℤ) : ℂ))) := by ring
  rw [e]
  exact Valuation.map_add_lt _ h2 (lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 h1))

theorem lt_of_poly_prime_lem_3 {V : ValuationSubring ℂ} {r : ℕ} (hr : r.Prime) (aux_sym_6589 : V.valuation (r : ℂ) < 1)
    {ζ : ℂ} (hζ : ζ ∈ V) {s : ℤ} (hs : V.valuation (ζ - s) < 1) {a : ℂ} {U D : ℤ[X]}
    (hD : V.valuation (aeval ζ D) = 1) (hU : a * aeval ζ D = aeval ζ U) :
    V.valuation (a ^ r - a) < 1 := by
  have e : (a ^ r - a) * aeval ζ D ^ (r + 1) =
      (aeval ζ U ^ r - aeval ζ U) * aeval ζ D - aeval ζ U * (aeval ζ D ^ r - aeval ζ D) := by
    rw [← hU]; ring
  have hx := aeval_lt_of_poly_prime_lem hr aux_sym_6589 hζ hs U
  have hyr := aeval_lt_of_poly_prime_lem hr aux_sym_6589 hζ hs D
  have hlt : V.valuation ((aeval ζ U ^ r - aeval ζ U) * aeval ζ D - aeval ζ U * (aeval ζ D ^ r - aeval ζ D)) < 1 := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, mul_comm]; exact aux_lt_lem_918 (aeval_le_of_poly_complex_lem hζ D) hx
    · rw [map_mul]; exact aux_lt_lem_918 (aeval_le_of_poly_complex_lem hζ U) hyr
  rw [← e, map_mul, map_pow, hD, one_pow, mul_one] at hlt
  exact hlt

theorem complex_lt_of_prime_eval_lem {ζ : ℂ} (hζ : IsIntegral ℤ ζ) {r : ℕ} (hr : r.Prime) {s : ℤ}
    (hs : (r : ℤ) ∣ (minpoly ℤ ζ).eval s) :
    ∃ V : ValuationSubring ℂ, ζ ∈ V ∧ V.valuation (r : ℂ) < 1 ∧ V.valuation (ζ - s) < 1 := by
  let A : Subring ℂ := (Algebra.adjoin ℤ {ζ}).toSubring
  have h_step_30234 : ζ ∈ A := Algebra.subset_adjoin (Set.mem_singleton ζ)
  let x : A := ⟨(r : ℂ), natCast_mem A r⟩
  let y : A := ⟨ζ - s, sub_mem h_step_30234 (intCast_mem A s)⟩
  have hI : Ideal.span {x, y} ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ Ideal.span {x, y} := htop ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
    have ha : (a : ℂ) ∈ Algebra.adjoin ℤ {ζ} := a.2
    have hb : (b : ℂ) ∈ Algebra.adjoin ℤ {ζ} := b.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha hb
    obtain ⟨aux_sym_6463, hPa⟩ := ha
    obtain ⟨aux_sym_5800, hPb⟩ := hb
    have hab' : aeval ζ aux_sym_6463 * r + aeval ζ aux_sym_5800 * (ζ - s) = 1 := by
      have := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at this
      rw [← this]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hPa hPb
      rw [hPa, hPb]
    have hT : aeval ζ (aux_sym_6463 * C (r : ℤ) + aux_sym_5800 * (X - C s) - 1) = 0 := by
      simp only [map_sub, map_add, map_mul, map_one, aeval_X, map_natCast, map_intCast]
      rw [aeval_C, algebraMap_int_eq, eq_intCast, hab', sub_self]
    obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd hζ hT
    have aux_sym_398 := congrArg (eval s) hQ
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, sub_self, mul_zero, add_zero, eval_one] at aux_sym_398
    have h3 : (r : ℤ) ∣ 1 := by
      have h2 : (r : ℤ) ∣ eval s aux_sym_6463 * r - 1 := aux_sym_398 ▸ hs.mul_right _
      have h4 : (r : ℤ) ∣ eval s aux_sym_6463 * r := Dvd.intro_left _ rfl
      have := dvd_sub h4 h2
      simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h3
    exact hr.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨V, h_step_1720, h_step_35080⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨V, by simpa using h_step_1720 h_step_30234, ?_, ?_⟩
  · have : (r : ℂ) ∈ V.nonunits := h_step_35080 ⟨x, Ideal.subset_span (by simp), rfl⟩
    exact V.mem_nonunits_iff.1 this
  · have : (ζ - s : ℂ) ∈ V.nonunits := h_step_35080 ⟨y, Ideal.subset_span (by simp), rfl⟩
    exact V.mem_nonunits_iff.1 this

theorem poly_eval_le_of_coeff_lem (f : ℤ[X]) {H : ℕ} (hH : ∀ i, (f.coeff i).natAbs ≤ H) (x : ℤ) :
    (f.eval x).natAbs ≤ (f.natDegree + 1) * H * (x.natAbs + 1) ^ f.natDegree := by
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i * x ^ i).natAbs
      ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), H * (x.natAbs + 1) ^ f.natDegree := by
        apply Finset.sum_le_sum; intro i hi
        rw [Int.natAbs_mul, Int.natAbs_pow]
        apply Nat.mul_le_mul (hH i)
        calc x.natAbs ^ i ≤ (x.natAbs + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ _) _
          _ ≤ (x.natAbs + 1) ^ f.natDegree :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by simp only [Finset.mem_range] at hi; omega)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]


theorem poly_coeff_le_of_alg_hom_lem {μ : ℤ[X]} (hμ : μ.Monic) {B : ℕ}
    (hroots : ∀ z ∈ (μ.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ (B : ℝ)) (i : ℕ) :
    (μ.coeff i).natAbs ≤ (B + 1) ^ μ.natDegree * 2 ^ μ.natDegree := by
  have h := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) i hμ (IsAlgClosed.splits _) hroots
  rw [coeff_map, algebraMap_int_eq, eq_intCast, Complex.norm_intCast] at h
  have h2 : ((μ.coeff i).natAbs : ℝ) ≤ (((B + 1) ^ μ.natDegree * 2 ^ μ.natDegree : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine h.trans ?_
    push_cast
    gcongr
    · calc (B : ℝ) ^ (μ.natDegree - i) ≤ ((B : ℝ) + 1) ^ (μ.natDegree - i) := by gcongr; linarith
        _ ≤ ((B : ℝ) + 1) ^ μ.natDegree := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
    · exact_mod_cast Nat.choose_le_two_pow _ _
  exact_mod_cast h2

theorem poly_prime_le_of_coeff_lem (f : ℤ[X]) (hf : f.Monic) (hn : 1 ≤ f.natDegree) {H L : ℕ}
    (hH : ∀ i, (f.coeff i).natAbs ≤ H) (hL : 3 ≤ L) :
    ∃ (r : ℕ) (s : ℤ), r.Prime ∧ ¬ r ∣ L ∧ (r : ℤ) ∣ f.eval s ∧
      r ≤ (f.natDegree + 1) * H * ((f.natDegree + (f.natDegree + 1) * H * (f.natDegree + 1) ^ f.natDegree
        * L * (f.natDegree + 1)) + 1) ^ f.natDegree := by
  have aux_sym_706 : f ≠ 0 := hf.ne_zero
  obtain ⟨x₀, hx₀, hc⟩ : ∃ x₀ : ℕ, x₀ ≤ f.natDegree ∧ f.eval (x₀ : ℤ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply aux_sym_706
    exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (f := fun i : Fin (f.natDegree + 1) => ((i : ℕ) : ℤ))
      (fun i j h => Fin.ext (by simpa using h)) (fun i => hcon i (Nat.lt_succ_iff.1 i.2)) (by simp)
  have hcb : (f.eval (x₀ : ℤ)).natAbs ≤ (f.natDegree + 1) * H * (f.natDegree + 1) ^ f.natDegree := by
    refine (poly_eval_le_of_coeff_lem f hH _).trans ?_
    gcongr
    simp only [Int.natAbs_natCast]; omega
  have h_step_14704 : (L : ℤ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have aux_sym_10160 : f.eval (x₀ : ℤ) * L ≠ 0 := mul_ne_zero hc h_step_14704
  obtain ⟨t, aux_sym_799, aux_sym_1982, aux_sym_8036⟩ : ∃ t : ℕ, 1 ≤ t ∧ t ≤ f.natDegree + 1 ∧
      f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) ≠ f.eval (x₀ : ℤ) := by
    by_contra hcon
    push Not at hcon
    have aux_sym_1386 : (C (x₀ : ℤ) + C (f.eval (x₀ : ℤ) * L) * X).natDegree = 1 := by
      rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ aux_sym_10160]
    have h_step_8192 : (f.comp (C (x₀ : ℤ) + C (f.eval (x₀ : ℤ) * L) * X) - C (f.eval (x₀ : ℤ))).natDegree = f.natDegree := by
      rw [natDegree_sub_C, natDegree_comp, aux_sym_1386, mul_one]
    have aux_sym_2439 : f.comp (C (x₀ : ℤ) + C (f.eval (x₀ : ℤ) * L) * X) - C (f.eval (x₀ : ℤ)) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : Fin (f.natDegree + 1) => ((i : ℕ) : ℤ) + 1)
        (fun i j h => Fin.ext (by simpa using h)) (fun i => ?_) (by rw [h_step_8192]; simp)
      simp only [eval_sub, eval_comp, eval_add, eval_C, eval_mul, eval_X]
      rw [sub_eq_zero]
      have := hcon ((i : ℕ) + 1) (by omega) (by have := i.2; omega)
      push_cast at this ⊢
      exact this
    rw [aux_sym_2439, natDegree_zero] at h_step_8192
    omega
  obtain ⟨k, hk⟩ : ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) - x₀ ∣
      f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) - f.eval (x₀ : ℤ) := Polynomial.sub_dvd_eval_sub _ _ f
  have hfx : f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t) = f.eval (x₀ : ℤ) * (1 + L * t * k) := by
    linear_combination hk
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl; apply aux_sym_8036; rw [hfx]; ring
  have aux_sym_3668 : 2 ≤ (1 + (L : ℤ) * t * k).natAbs := by
    have h3 : 3 ≤ ((L : ℤ) * t * k).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      have := Int.natAbs_pos.2 aux_sym_6142
      calc 3 ≤ L := hL
        _ ≤ L * t := Nat.le_mul_of_pos_right _ aux_sym_799
        _ ≤ L * t * k.natAbs := Nat.le_mul_of_pos_right _ this
    have h4 := Int.natAbs_add_le (1 + (L : ℤ) * t * k) (-1)
    have h5 : (1 + (L : ℤ) * t * k) + -1 = (L : ℤ) * t * k := by ring
    rw [h5, Int.natAbs_neg, Int.natAbs_one] at h4
    omega
  obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (show (1 + (L : ℤ) * t * k).natAbs ≠ 1 by omega)
  refine ⟨r, (x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t, hr, ?_, ?_, ?_⟩
  · intro h_step_54832
    have h1 : (r : ℤ) ∣ 1 + L * t * k := Int.natCast_dvd.2 hrm
    have h2 : (r : ℤ) ∣ (L : ℤ) * t * k := ((Int.natCast_dvd_natCast.2 h_step_54832).mul_right _).mul_right _
    have h3 : (r : ℤ) ∣ 1 := by have := dvd_sub h1 h2; simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h3
    exact hr.one_lt.ne' (by exact_mod_cast this)
  · rw [hfx]; exact (Int.natCast_dvd.2 hrm).mul_left _
  · have hxb : ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t).natAbs ≤ f.natDegree +
        (f.natDegree + 1) * H * (f.natDegree + 1) ^ f.natDegree * L * (f.natDegree + 1) := by
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      gcongr
    calc r ≤ (1 + (L : ℤ) * t * k).natAbs := Nat.le_of_dvd (by omega) hrm
      _ ≤ (f.eval ((x₀ : ℤ) + f.eval (x₀ : ℤ) * L * t)).natAbs := by
        rw [hfx, Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hc)
      _ ≤ _ := (poly_eval_le_of_coeff_lem f hH _).trans (by gcongr)


section aux_sym_5639
variable {F : ℕ → ℕ}

theorem aux_le_lem_6275 (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b) (b : ℕ) : b ≤ F b := by
  have h1 : b ≤ (b + 3) ^ (b + 3) := le_trans (Nat.le_add_right b 3) (Nat.le_self_pow (by omega) _)
  exact h1.trans (hF b)

theorem aux_le_lem_5422 (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b) {R j k y : ℕ} (h : j ≤ k) (hy : y ≤ F^[j] R) : y ≤ F^[k] R :=
  hy.trans (Function.monotone_iterate_of_id_le (fun b => aux_le_lem_6275 hF b) h R)

theorem aux_le_lem_6873 (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b) {R j y a : ℕ} (ha : a ≤ F^[j] R) (hy : y ≤ (a + 3) ^ (a + 3)) :
    y ≤ F^[j + 1] R := by
  rw [Function.iterate_succ_apply']
  refine hy.trans ((Nat.pow_le_pow_left (show a + 3 ≤ F^[j] R + 3 by omega) (a + 3)).trans
    ((Nat.pow_le_pow_right (show 0 < F^[j] R + 3 by omega) (show a + 3 ≤ F^[j] R + 3 by omega)).trans ?_))
  exact hF _

theorem aux_le_lem_1467 {x a : ℕ} (hx : x ≤ a + 3) : x ≤ (a + 3) ^ (a + 3) :=
  hx.trans (Nat.le_self_pow (by omega) _)
theorem aux_le_lem_7533 {x y a : ℕ} (hx : x ≤ a) (hy : y ≤ a) : x ^ y ≤ (a + 3) ^ (a + 3) :=
  (Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem aux_le_lem_2306 {x y a : ℕ} (hx : x ≤ a) (hy : y ≤ a) : x * y ≤ (a + 3) ^ (a + 3) :=
  calc x * y ≤ (a + 3) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
theorem aux_le_lem_6352 {x y a : ℕ} (hx : x ≤ a) (hy : y ≤ a) : x + y ≤ (a + 3) ^ (a + 3) :=
  calc x + y ≤ (a + 3) ^ 2 := by rw [sq]; nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
theorem aux_le_lem_9079 {x a : ℕ} (hx : x ≤ a) : x.factorial ≤ (a + 3) ^ (a + 3) :=
  (Nat.factorial_le_pow x).trans (aux_le_lem_7533 hx hx)
theorem aux_le_lem_1241 {c : ℤ} {B : ℕ} (h : c.natAbs ≤ B) : |c| ≤ (B : ℤ) := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast h
end aux_sym_5639

theorem aux_lem_30725 (h_step_48598 : K.auxDef_9620) (h_step_28010 : K.ringHomComplexNormDef) {F : ℕ → ℕ} (hF : ∀ b, (b + 3) ^ (b + 3) ≤ F b)
    (h_step_54867 : ∀ b, ack 6 b ≤ F b) : AuxNs3461 (aux_sym_8270 F) := by
  intro R hR
  obtain ⟨-, -, ζ, h_step_7740, hζ, hadj, -, -⟩ := h_step_48598 R {z | aux_sym_1701 R z} hR (fun z hz => hz)
  have h_step_22549 : IsIntegral ℚ ζ := hζ.tower_top
  have hK : ∀ a ∈ aux_sym_10787 R, ∃ m : ℕ, 0 < m ∧ ∃ W : ℤ[X], (m : ℂ) * a = aeval ζ W := by
    intro a ha
    have h1 : a ∈ IntermediateField.adjoin ℚ {ζ} := by rw [hadj]; exact ha
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_22549.isAlgebraic] at h1
    exact poly_complex_lt_lem_3 h1
  have h_step_21185 : ζ ∈ aux_sym_10787 R := by
    show ζ ∈ IntermediateField.adjoin ℚ {z | aux_sym_1701 R z}
    rw [← hadj]; exact IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hμm : (minpoly ℤ ζ).Monic := minpoly.monic hζ
  have hμ0 : aeval ζ (minpoly ℤ ζ) = 0 := minpoly.aeval ℤ ζ
  have aux_sym_8921 : 0 < (minpoly ℤ ζ).natDegree := minpoly.natDegree_pos hζ
  obtain ⟨P, hP0, h_step_28935, hPc, h_step_45686⟩ := h_step_7740
  have h_step_1405 : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hζ h_step_45686
  have hn : (minpoly ℤ ζ).natDegree ≤ A 1 R := (natDegree_le_of_dvd h_step_1405 hP0).trans h_step_28935
  have hroots : ∀ z ∈ ((minpoly ℤ ζ).map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ ((A 1 R + 1 : ℕ) : ℝ) := by
    intro z hz
    rw [mem_roots (hμm.map _).ne_zero, IsRoot, eval_map_algebraMap] at hz
    have h_step_7754 : aeval z P = 0 := by obtain ⟨Q, hQ⟩ := h_step_1405; rw [hQ, map_mul, hz, zero_mul]
    have := (h_step_28010 (A 1 R) z ⟨P, hP0, h_step_28935, hPc, h_step_7754⟩).1
    push_cast; exact this
  have h_step_36023 := poly_coeff_le_of_alg_hom_lem hμm hroots
  obtain ⟨aux_sym_3450, PB, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant (minpoly ℤ ζ)
    (derivative (minpoly ℤ ζ)) le_rfl le_rfl (Or.inl aux_sym_8921.ne')
  have aux_sym_6804 : (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
      (derivative (minpoly ℤ ζ)).natDegree ≠ 0 := by
    have hsep : ((minpoly ℤ ζ).map (algebraMap ℤ ℚ)).Separable := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ]
      exact (minpoly.irreducible h_step_22549).separable
    have aux_sym_8036 := resultant_ne_zero _ _ ((separable_def _).1 hsep)
    rw [derivative_map, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, resultant_map_map] at aux_sym_8036
    intro h0; apply aux_sym_8036; rw [h0, map_zero]
  have h_step_55966 : 0 < A 1 R := by
    have : R ≤ A 1 R := by simpa [A] using (lt_ack_right 6 R).le
    unfold aux_sym_6058 at hR; omega
  have h_step_20175 : ∀ i, ((minpoly ℤ ζ).coeff i).natAbs ≤ (A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree *
      2 ^ (minpoly ℤ ζ).natDegree * A 1 R ∧ ((derivative (minpoly ℤ ζ)).coeff i).natAbs ≤
      (A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree * 2 ^ (minpoly ℤ ζ).natDegree * A 1 R := by
    intro i
    refine ⟨(h_step_36023 i).trans (Nat.le_mul_of_pos_right _ h_step_55966), ?_⟩
    rw [coeff_derivative]
    by_cases h0 : (minpoly ℤ ζ).coeff (i + 1) = 0
    · simp [h0]
    · have hi : i + 1 ≤ (minpoly ℤ ζ).natDegree := le_natDegree_of_ne_zero h0
      have e : ((i : ℤ) + 1).natAbs = i + 1 := by
        rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      rw [Int.natAbs_mul, e]
      exact Nat.mul_le_mul (h_step_36023 _) (hi.trans hn)
  have h_step_16038 : ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
      (derivative (minpoly ℤ ζ)).natDegree).natAbs ≤
      ((minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree).factorial *
      ((A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree * 2 ^ (minpoly ℤ ζ).natDegree * A 1 R) ^
      ((minpoly ℤ ζ).natDegree + (derivative (minpoly ℤ ζ)).natDegree) := by
    have h := Matrix.det_le (A := sylvester (minpoly ℤ ζ) (derivative (minpoly ℤ ζ))
      (minpoly ℤ ζ).natDegree (derivative (minpoly ℤ ζ)).natDegree) (abv := AbsoluteValue.abs)
      (x := (((A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree * 2 ^ (minpoly ℤ ζ).natDegree * A 1 R : ℕ) : ℤ)) (by
        intro i j
        refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
        · simp only [sylvester, Matrix.of_apply, Fin.addCases_left, AbsoluteValue.abs_apply]
          split_ifs
          · exact aux_le_lem_1241 (h_step_20175 _).2
          · rw [abs_zero]; exact Nat.cast_nonneg _
        · simp only [sylvester, Matrix.of_apply, Fin.addCases_right, AbsoluteValue.abs_apply]
          split_ifs
          · exact aux_le_lem_1241 (h_step_20175 _).1
          · rw [abs_zero]; exact Nat.cast_nonneg _)
    simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at h
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hRA : R ≤ A 1 R := by simpa [A] using (lt_ack_right 6 R).le
  have h_step_9181 : A 1 R ≤ F^[1] R := by simpa [A] using h_step_54867 R
  have hR' : 65536 ≤ R := hR
  have h_step_24778 : (minpoly ℤ ζ).natDegree ≤ F^[1] R := hn.trans h_step_9181
  have h_step_31803 : (derivative (minpoly ℤ ζ)).natDegree ≤ F^[1] R :=
    (natDegree_derivative_le _).trans (by omega)
  have h_step_25816 : 3 ≤ F^[1] R := by omega
  have h_step_11337 : R ≤ F^[1] R := by omega
  have h_step_3866 : A 1 R + 1 + 1 ≤ F^[2] R := aux_le_lem_6873 hF h_step_9181 (aux_le_lem_1467 (by omega))
  have h_step_40521 : 2 ≤ F^[2] R := aux_le_lem_6873 hF h_step_9181 (aux_le_lem_1467 (by omega))
  have h_step_13178 := aux_le_lem_5422 hF (show 1 ≤ 2 by norm_num) h_step_24778
  have h_step_45441 := aux_le_lem_6873 hF le_rfl (aux_le_lem_7533 h_step_3866 h_step_13178)
  have h_step_14919 := aux_le_lem_6873 hF le_rfl (aux_le_lem_7533 h_step_40521 h_step_13178)
  have h_step_16415 := aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 h_step_45441 h_step_14919)
  have h_step_21374 := aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 h_step_16415 (aux_le_lem_5422 hF (show 1 ≤ 4 by norm_num) h_step_9181))
  have h_step_1449 := aux_le_lem_6873 hF le_rfl (aux_le_lem_6352 h_step_24778 h_step_31803)
  have h_step_27908 := aux_le_lem_6873 hF le_rfl (aux_le_lem_9079 h_step_1449)
  have h_step_719 := aux_le_lem_6873 hF le_rfl (aux_le_lem_7533 h_step_21374 (aux_le_lem_5422 hF (show 2 ≤ 5 by norm_num) h_step_1449))
  have h_step_28648 := h_step_16038.trans (aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 (aux_le_lem_5422 hF (show 3 ≤ 6 by norm_num) h_step_27908) h_step_719))
  have h_step_46925 : ∀ {y : ℕ} {j : ℕ}, j ≤ 99 → y ≤ F^[j] R → y ≤ aux_sym_8270 F R := fun hj hy => aux_le_lem_5422 hF hj hy
  refine ⟨fun p hp hpb V hV h' => ?_, ?_⟩
  · dsimp only
    have h_step_13302 : ¬ (p : ℤ) ∣ (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
        (derivative (minpoly ℤ ζ)).natDegree := by
      intro hd
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 aux_sym_6804) (Int.natCast_dvd.1 hd)
      have h3 := h_step_46925 (by norm_num) h_step_28648
      omega
    have h_step_35244 : A 1 R < p := by have := h_step_46925 (by norm_num) h_step_9181; omega
    have h_step_46280 : ζ ∈ V :=
      (h_step_28010 (A 1 R) ζ ⟨P, hP0, h_step_28935, hPc, h_step_45686⟩).2.2.2.2.2.1 p hp h_step_35244 V hV
    have hsq := zmod_of_poly_prime_lem_2 hp hAB h_step_13302
    obtain ⟨h, hh, st⟩ := poly_aeval_lt_of_zmod_lem h_step_46280 hp hV hμ0 hsq
    refine ⟨fun a ha hlt => mem_of_poly_prime_lem h_step_46280 hp hV hh st (hK a ha) hlt, ?_⟩
    intro σ hσ a ha
    have hd : V.valuation (σ ζ - ζ) < 1 := by
      rcases hσ with h1 | ⟨h1, h2⟩
      · have := h1 ζ h_step_46280 h_step_22549.isAlgebraic
        simpa using this
      · have e1 := h1 ζ h_step_21185 h_step_46280
        have e2 := h2 ζ h_step_46280 h_step_22549.isAlgebraic
        have e : σ ζ - ζ = (σ ζ - ζ ^ p) + (ζ ^ p - ζ) := by ring
        rw [e]; exact Valuation.map_add_lt _ e2 e1
    have hfix : σ ζ = ζ := eq_of_poly_prime_lem_6 h_step_46280 hp hV hμ0 hAB h_step_13302 (by rw [← aeval_eq_of_poly_ring_hom_lem, hμ0, map_zero]) hd
    exact eq_of_poly_ring_hom_lem_13 σ hfix (hK a ha)
  · have h_step_7190 := Int.natAbs_pos.2 aux_sym_6804
    have aux_sym_7299 : 3 ≤ 3 * ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
        (derivative (minpoly ℤ ζ)).natDegree).natAbs * R.factorial := by
      have := Nat.factorial_pos R
      nlinarith
    obtain ⟨r, s, hr, h_step_54832, hrs, aux_sym_9763⟩ := poly_prime_le_of_coeff_lem (minpoly ℤ ζ) hμm aux_sym_8921 h_step_36023 aux_sym_7299
    have hrN : ¬ (r : ℤ) ∣ (minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
        (derivative (minpoly ℤ ζ)).natDegree :=
      fun hd => h_step_54832 (Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd.1 hd) 3) _)
    have h_step_33797 : R < r := by
      by_contra hle
      exact h_step_54832 (Dvd.dvd.mul_left (Nat.dvd_factorial hr.pos (not_lt.1 hle)) _)
    obtain ⟨V, h_step_46280, h_step_24458, h_step_7101⟩ := complex_lt_of_prime_eval_lem hζ hr hrs
    refine ⟨r, ⟨V, h_step_24458⟩, hr, h_step_33797, ?_, ?_⟩
    · have h_step_53700 : R.factorial ≤ F^[2] R := aux_le_lem_6873 hF h_step_11337 (aux_le_lem_9079 le_rfl)
      have h_step_24990 := aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 (aux_le_lem_5422 hF (show 1 ≤ 7 by norm_num) h_step_25816) h_step_28648)
      have h_step_3103 := aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 h_step_24990 (aux_le_lem_5422 hF (show 2 ≤ 8 by norm_num) h_step_53700))
      have h_step_28805 := aux_le_lem_6873 hF (aux_le_lem_5422 hF (show 1 ≤ 9 by norm_num) h_step_24778)
        (aux_le_lem_1467 (show (minpoly ℤ ζ).natDegree + 1 ≤ (minpoly ℤ ζ).natDegree + 3 by omega))
      have h_step_14920 := aux_le_lem_5422 hF (show 1 ≤ 10 by norm_num) h_step_24778
      have h_step_22121 := aux_le_lem_5422 hF (show 4 ≤ 10 by norm_num) h_step_16415
      have h_step_47161 := aux_le_lem_6873 hF le_rfl (aux_le_lem_7533 h_step_28805 h_step_14920)
      have h_step_30652 := aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 h_step_28805 h_step_22121)
      have h_step_47613 := aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 h_step_30652 h_step_47161)
      have h_step_50066 := aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 h_step_47613 (aux_le_lem_5422 hF (show 9 ≤ 12 by norm_num) h_step_3103))
      have h_step_20968 := aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 h_step_50066 (aux_le_lem_5422 hF (show 10 ≤ 13 by norm_num) h_step_28805))
      have aux_sym_1033 := aux_le_lem_6873 hF le_rfl (aux_le_lem_6352 (aux_le_lem_5422 hF (show 10 ≤ 14 by norm_num) h_step_14920) h_step_20968)
      have h_step_13204 : (minpoly ℤ ζ).natDegree + ((minpoly ℤ ζ).natDegree + 1) * ((A 1 R + 1 + 1) ^ (minpoly ℤ ζ).natDegree *
          2 ^ (minpoly ℤ ζ).natDegree) * ((minpoly ℤ ζ).natDegree + 1) ^ (minpoly ℤ ζ).natDegree *
          (3 * ((minpoly ℤ ζ).resultant (derivative (minpoly ℤ ζ)) (minpoly ℤ ζ).natDegree
          (derivative (minpoly ℤ ζ)).natDegree).natAbs * R.factorial) * ((minpoly ℤ ζ).natDegree + 1) + 1 ≤ F^[16] R :=
        aux_le_lem_6873 hF aux_sym_1033 (aux_le_lem_1467 (by omega))
      have h_step_42818 := aux_le_lem_6873 hF le_rfl (aux_le_lem_7533 h_step_13204 (aux_le_lem_5422 hF (show 10 ≤ 16 by norm_num) h_step_14920))
      have h_step_9172 := aux_le_lem_6873 hF le_rfl (aux_le_lem_2306 (aux_le_lem_5422 hF (show 11 ≤ 17 by norm_num) h_step_30652) h_step_42818)
      exact h_step_46925 (j := 18) (by norm_num) (aux_sym_9763.trans h_step_9172)
    · intro a ha h_step_34449
      have hsq := zmod_of_poly_prime_lem_2 hr hAB hrN
      obtain ⟨h, hh, st⟩ := poly_aeval_lt_of_zmod_lem h_step_46280 hr h_step_24458 hμ0 hsq
      obtain ⟨U, D, hD, hU⟩ := poly_aeval_eq_of_prime_lem h_step_46280 hr h_step_24458 hh st (hK a ha) ((V.valuation_le_one_iff _).2 h_step_34449)
      exact lt_of_poly_prime_lem_3 hr h_step_24458 h_step_46280 h_step_7101 hD hU


theorem aux_lem_1638 {F : ℕ → ℕ} (g : AuxStruct114 F) : AuxNs3461 (aux_sym_8270 F) :=
  aux_lem_30725 aux_sym_4729.K.AuxNs366.aux_sym_4696 aux_sym_4729.K.AuxNs366.aux_sym_1298 (fun b => (aux_sym_4729.N.aux_sym_302 b).trans ((aux_sym_4729.N.aux_sym_43 g).le b))
    (aux_sym_4729.N.aux_le_lem_1865 g)

end aux_sym_4729.M.AuxStruct4
