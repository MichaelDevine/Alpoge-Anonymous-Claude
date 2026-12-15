import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs2192
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K] {j : K →ₐ[F] F⸨X⸩} {g : ℕ}
  {w : AbsoluteValue F ℝ} {ι : regularOff j →ₐ[F] F⸨X⸩} {μ : F}

theorem matrix_iff_lem (c : F) (a : regularOff j) : ι (c • a) = c • ι a := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, MilnorWood.Genus.polynomial_rings_eq_lem_646]

theorem coeff_le_lem_2 (h : IsDisc g w ι μ) {k : ℕ} (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ a : regularOff j, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 ∧
      ∀ n, w ((ι a).coeff n) ≤ 1 := by
  have key : ∀ f ∈ Submodule.span F (Set.range ι), ∃ a, ι a = f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, map_zero ι⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add ι a b⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, matrix_iff_lem c a⟩
  obtain ⟨f, hf, ord, lead, int⟩ := h.2.2 k hk
  obtain ⟨a, rfl⟩ := key f hf
  exact ⟨a, ord, lead, int⟩

theorem artin_galois_exists_of_coeff_lem (hg : 0 < g) (h : IsDisc g w ι μ) {O : ValuationSubring F}
    (B : Subalgebra O.toSubring (regularOff j)) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) :
    ∀ k : ℕ, 2 * g ≤ k → ∃ a ∈ B, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk' : k ≤ 4 * g
    · obtain ⟨a, ord, lead, int⟩ := coeff_le_lem_2 h ⟨hk, hk'⟩
      exact ⟨a, (hB a).2 int, ord, lead⟩
    · obtain ⟨a, ha, ord, lead⟩ := ih (k - 2 * g) (by omega) (by omega)
      obtain ⟨b, h_step_hyp_6906, h_step_hyp_29598, int⟩ := coeff_le_lem_2 h (k := 2 * g) ⟨le_rfl, by omega⟩
      refine ⟨a * b, B.mul_mem ha ((hB b).2 int), ?_, ?_⟩
      · rw [map_mul,
          HahnSeries.order_mul_of_ne_zero (by rw [lead, h_step_hyp_29598, one_mul]; exact one_ne_zero),
          ord, h_step_hyp_6906]
        omega
      · rw [map_mul, HahnSeries.leadingCoeff_mul, lead, h_step_hyp_29598, one_mul]

theorem artin_galois_mem_of_coeff_lem_10 {O : ValuationSubring F} (B : Subalgebra O.toSubring (regularOff j))
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (c : F) (b : regularOff j)
    (hb : ∀ m, w ((ι b).coeff m) ≤ w c) : c⁻¹ • b ∈ B := by
  rw [hB]
  intro m
  rw [matrix_iff_lem, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ (hb m) (w.nonneg c)

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}

def schemesCurvesDef_528 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem inj_prop_lem_250 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (h : Function.Injective ρ) : Function.Injective (schemesCurvesDef_528 ρ) := fun x y e => by
  ext n
  exact h (congrArg (fun z : S⸨X⸩ => z.coeff n) e)

def lift (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (b : B) :
    O⸨X⸩ where
  coeff n := ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩
  isPWO_support' := (ι b.1).isPWO_support.mono fun _ hn h0 => hn (Subtype.ext h0)

variable (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem artin_galois_eq_lem_9036 (b : B) : schemesCurvesDef_528 O.subtype (lift hO hB b) = ι b.1 := by
  ext n
  rfl

def artinGaloisDef_1196 : B →+* O⸨X⸩ where
  toFun := lift hO hB
  map_one' := inj_prop_lem_250 O.subtype Subtype.val_injective (by
    rw [artin_galois_eq_lem_9036, map_one]; exact map_one ι)
  map_mul' a b := inj_prop_lem_250 O.subtype Subtype.val_injective (by
    rw [map_mul, artin_galois_eq_lem_9036, artin_galois_eq_lem_9036, artin_galois_eq_lem_9036]; exact map_mul ι a.1 b.1)
  map_zero' := inj_prop_lem_250 O.subtype Subtype.val_injective (by
    rw [artin_galois_eq_lem_9036, map_zero]; exact map_zero ι)
  map_add' a b := inj_prop_lem_250 O.subtype Subtype.val_injective (by
    rw [map_add, artin_galois_eq_lem_9036, artin_galois_eq_lem_9036, artin_galois_eq_lem_9036]; exact map_add ι a.1 b.1)

def zmodZmodDef : B →+* (IsLocalRing.ResidueField O)⸨X⸩ :=
  (schemesCurvesDef_528 (IsLocalRing.residue O)).comp (artinGaloisDef_1196 hO hB)

include hO hB in
theorem coeff_eq_lem_1000 (b : B) (n : ℤ) :
    (zmodZmodDef hO hB b).coeff n = IsLocalRing.residue O ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩ :=
  rfl

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO in
theorem ideal_iff_lem (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ w x.1 < 1 := by
  have hx : w x.1 ≤ 1 := (hO _).1 x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun e => h ?_
    have h0 : x.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact zero_ne_one e
    have hi : x.1⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, e, inv_one])
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : O) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro h ⟨u, hu⟩
    have e : w (u : O).1 * w (u⁻¹ : Oˣ).1.1 = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact w.map_one
    have h1 : w (u⁻¹ : Oˣ).1.1 ≤ 1 := (hO _).1 (u⁻¹ : Oˣ).1.2
    rw [hu] at e
    have h2 : w x.1 * w (u⁻¹ : Oˣ).1.1 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) h1) h
    exact (ne_of_lt h2) e

include hO hB in
theorem coeff_iff_lem_18 (b : B) : zmodZmodDef hO hB b = 0 ↔ ∀ n, w ((ι b.1).coeff n) < 1 := by
  constructor
  · intro h n
    have := congrArg (fun z : (IsLocalRing.ResidueField O)⸨X⸩ => z.coeff n) h
    simp only [coeff_eq_lem_1000, HahnSeries.coeff_zero] at this
    exact (ideal_iff_lem hO _).1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
  · intro h
    ext n
    rw [coeff_eq_lem_1000, HahnSeries.coeff_zero]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((ideal_iff_lem hO _).2 (h n))

include hB in
theorem artin_galois_mem_lem_26 (c : F) (hc : w c ≤ 1) {b : regularOff j} (hb : b ∈ B) : c • b ∈ B := by
  rw [hB] at hb ⊢
  intro m
  rw [matrix_iff_lem, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (w.nonneg _) hc).trans (hb m)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
include hO in
theorem ideal_irred_eq_zero_lem (hϖ : Irreducible ϖ) : w ϖ.1 < 1 :=
  (ideal_iff_lem hO ϖ).1 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)

include hO hB in
theorem artin_galois_mem_of_irred_lem_2 (hϖ : Irreducible ϖ) {b : regularOff j} (hb : b ∈ B)
    (h0 : zmodZmodDef hO hB ⟨b, hb⟩ = 0) : (ϖ.1)⁻¹ • b ∈ B := by
  refine artin_galois_mem_of_coeff_lem_10 B hB _ b fun m => ?_
  have hm := (ideal_iff_lem hO ⟨(ι b).coeff m, (hO _).2 ((hB b).1 hb m)⟩).2
    ((coeff_iff_lem_18 hO hB ⟨b, hb⟩).1 h0 m)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hm
  obtain ⟨y, hy⟩ := hm
  have e : (ι b).coeff m = y.1 * ϖ.1 := (congrArg Subtype.val hy).symm
  rw [e, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) ((hO _).1 y.2)

include hO hB in
theorem ideal_le_of_mvpoly_poly_lem_4 (hϖ : Irreducible ϖ)
    (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤) (a : regularOff j) :
    ∃ m : ℕ, (ϖ.1 ^ m) • a ∈ B := by
  have tensorPower : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (ideal_irred_eq_zero_lem hO hϖ).le
  have ha : a ∈ Submodule.span F (B : Set (regularOff j)) := h_mem_hyp_2074 ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact B.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    have e : ϖ.1 ^ (m + m') • (x + y) = ϖ.1 ^ m' • (ϖ.1 ^ m • x) + ϖ.1 ^ m • (ϖ.1 ^ m' • y) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm m' m]
    rw [e]
    exact B.add_mem (artin_galois_mem_lem_26 hB _ (tensorPower _) hm) (artin_galois_mem_lem_26 hB _ (tensorPower _) hm')
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := hx
    by_cases hc : w c ≤ 1
    · refine ⟨m, ?_⟩
      rw [smul_comm]
      exact artin_galois_mem_lem_26 hB _ hc hm
    · have c0 : c ≠ 0 := fun e => hc (by rw [e, map_zero]; exact zero_le_one)
      have ci : c⁻¹ ∈ O := (hO _).2 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc)))
      have h_ne_zero_hyp_1016 : (⟨c⁻¹, ci⟩ : O) ≠ 0 := fun e => inv_ne_zero c0 (congrArg Subtype.val e)
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h_ne_zero_hyp_1016 hϖ
      have hu' : c⁻¹ = (u : O).1 * ϖ.1 ^ k := congrArg Subtype.val hu
      have u0 : (u : O).1 ≠ 0 := fun e => by
        rw [e, zero_mul] at hu'; exact inv_ne_zero c0 hu'
      refine ⟨m + k, ?_⟩
      have e : ϖ.1 ^ (m + k) • (c • x) = ((u : O).1)⁻¹ • (ϖ.1 ^ m • x) := by
        rw [smul_smul, smul_smul]
        congr 1
        have : c = ((u : O).1 * ϖ.1 ^ k)⁻¹ := by rw [← hu', inv_inv]
        have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
        rw [this, pow_add]
        field_simp
      rw [e]
      refine artin_galois_mem_lem_26 hB _ ?_ hm
      have hu1 : ((u⁻¹ : Oˣ) : O).1 = ((u : O).1)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl)
      rw [← hu1]
      exact (hO _).1 ((u⁻¹ : Oˣ) : O).2

include hO hB in
theorem artin_galois_mem_lem_132 (hϖ : Irreducible ϖ)
    (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤) {a d : regularOff j} (hd : d ∈ B)
    (core_arithmetic_exists_lem_828 : zmodZmodDef hO hB ⟨d, hd⟩ ≠ 0) (matrix_det_le_of_cont_lem : a * d ∈ B) : a ∈ B := by
  classical
  have ex := ideal_le_of_mvpoly_poly_lem_4 hO hB hϖ h_mem_hyp_2074 a
  obtain ⟨m, hm, artin_galois_exists_of_submodule_matrix_lem⟩ : ∃ m, ϖ.1 ^ m • a ∈ B ∧ ∀ k < m, ϖ.1 ^ k • a ∉ B :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have tensorPower : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (ideal_irred_eq_zero_lem hO hϖ).le
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, pow_zero, one_smul] at hm
    exact hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have polynomial_rings_eq_lem_496 : zmodZmodDef hO hB ⟨_, hm⟩ ≠ 0 := by
    intro h0
    have := artin_galois_mem_of_irred_lem_2 hO hB hϖ hm h0
    rw [smul_smul, pow_succ, mul_comm (ϖ.1 ^ k), ← mul_assoc, inv_mul_cancel₀ p0, one_mul] at this
    exact artin_galois_exists_of_submodule_matrix_lem k (by omega) this
  refine absurd ?_ (mul_ne_zero polynomial_rings_eq_lem_496 core_arithmetic_exists_lem_828)
  rw [← map_mul]
  have e : (⟨_, hm⟩ * ⟨d, hd⟩ : B) = ⟨ϖ.1 ^ (k + 1) • (a * d), artin_galois_mem_lem_26 hB _ (tensorPower _) matrix_det_le_of_cont_lem⟩ :=
    Subtype.ext (smul_mul_assoc _ _ _)
  rw [e, coeff_iff_lem_18]
  intro n
  rw [matrix_iff_lem, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
  calc w ϖ.1 ^ (k + 1) * w ((ι (a * d)).coeff n) ≤ w ϖ.1 ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left ((hB _).1 matrix_det_le_of_cont_lem n) (pow_nonneg (w.nonneg _) _)
    _ < 1 := by
        rw [mul_one]; exact pow_lt_one₀ (w.nonneg _) (ideal_irred_eq_zero_lem hO hϖ) (by omega)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem artin_galois_ne_zero_lem_456 {b d : regularOff j} (hb : b ∈ B) (hd : d ∈ B) (polynomial_rings_eq_lem_496 : zmodZmodDef hO hB ⟨b, hb⟩ ≠ 0)
    (core_arithmetic_exists_lem_828 : zmodZmodDef hO hB ⟨d, hd⟩ ≠ 0) : zmodZmodDef hO hB ⟨b * d, B.mul_mem hb hd⟩ ≠ 0 := by
  change zmodZmodDef hO hB (⟨b, hb⟩ * ⟨d, hd⟩) ≠ 0
  rw [map_mul]
  exact mul_ne_zero polynomial_rings_eq_lem_496 core_arithmetic_exists_lem_828

include hO hB in
theorem ideal_exists_lem (hϖ : Irreducible ϖ) (hι : Function.Injective ι) {b : regularOff j} (hb : b ∈ B)
    (matrix_linear_eq_lem_4104 : b ≠ 0) : ∃ (k : ℕ) (b' : regularOff j) (hb' : b' ∈ B), zmodZmodDef hO hB ⟨b', hb'⟩ ≠ 0 ∧
      b = ϖ.1 ^ k • b' := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (ι b).coeff n ≠ 0 := by
    by_contra! h
    exact matrix_linear_eq_lem_4104 (hι (by rw [map_zero]; ext n; rw [h n, HahnSeries.coeff_zero]))
  have hpos : 0 < w ((ι b).coeff n) := w.pos hn
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (ideal_irred_eq_zero_lem hO hϖ)
  let P : ℕ → Prop := fun k => ∃ b' ∈ B, b = ϖ.1 ^ k • b'
  have bound : ∀ k, P k → k < N := fun k ⟨b', hb', e⟩ => by
    by_contra! hk
    have h1 : w ((ι b).coeff n) ≤ w ϖ.1 ^ k := by
      rw [e, matrix_iff_lem, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg (w.nonneg _) _) ((hB _).1 hb' n)
    have h2 : w ϖ.1 ^ k ≤ w ϖ.1 ^ N :=
      pow_le_pow_of_le_one (w.nonneg _) (ideal_irred_eq_zero_lem hO hϖ).le hk
    exact absurd (h1.trans h2) (not_le.2 hN)
  have P0 : P 0 := ⟨b, hb, by rw [pow_zero, one_smul]⟩
  obtain ⟨b', hb', e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) P0
  refine ⟨_, b', hb', fun h0 => ?_, e⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have PolynomialRingsNs244 : P (Nat.findGreatest P N + 1) := ⟨_, artin_galois_mem_of_irred_lem_2 hO hB hϖ hb' h0, by
    rw [smul_smul, pow_succ, mul_assoc, mul_inv_cancel₀ p0, mul_one]; exact e⟩
  have := Nat.le_findGreatest (bound _ PolynomialRingsNs244).le PolynomialRingsNs244
  omega

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem artin_galois_eq_lem_320 (r : F) (x : regularOff j) :
    ((r • x : regularOff j) : F⸨X⸩) = algebraMap F F⸨X⸩ r * x := by
  rw [Algebra.smul_def]
  rfl

omit [IsDiscreteValuationRing O] in
theorem artin_galois_ne_zero_lem_590 : zmodZmodDef hO hB ⟨1, B.one_mem⟩ ≠ 0 := by
  change zmodZmodDef hO hB 1 ≠ 0
  rw [map_one]
  exact one_ne_zero

def PolynomialRingsNs628 (f : K) : Prop := ∃ (b d : regularOff j) (_ : b ∈ B) (hd : d ∈ B),
  zmodZmodDef hO hB ⟨d, hd⟩ ≠ 0 ∧ j f * d = b

def submoduleIrredDef (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (h_eq_hyp_7502 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j) :
    ValuationSubring K where
  carrier := {f | PolynomialRingsNs628 hO hB f}
  mul_mem' := by
    rintro f f' ⟨b, d, hb, hd, core_arithmetic_exists_lem_828, e⟩ ⟨b', d', hb', hd', h_le_hyp_5720, e'⟩
    refine ⟨b * b', d * d', B.mul_mem hb hb', B.mul_mem hd hd',
      artin_galois_ne_zero_lem_456 hO hB hd hd' core_arithmetic_exists_lem_828 h_le_hyp_5720, ?_⟩
    simp only [map_mul, MulMemClass.coe_mul]
    rw [← e, ← e']
    ring
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, artin_galois_ne_zero_lem_590 hO hB, by simp⟩
  add_mem' := by
    rintro f f' ⟨b, d, hb, hd, core_arithmetic_exists_lem_828, e⟩ ⟨b', d', hb', hd', h_le_hyp_5720, e'⟩
    refine ⟨b * d' + b' * d, d * d', B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd),
      B.mul_mem hd hd', artin_galois_ne_zero_lem_456 hO hB hd hd' core_arithmetic_exists_lem_828 h_le_hyp_5720, ?_⟩
    simp only [map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← e, ← e']
    ring
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, artin_galois_ne_zero_lem_590 hO hB, by simp⟩
  neg_mem' := by
    rintro f ⟨b, d, hb, hd, core_arithmetic_exists_lem_828, e⟩
    refine ⟨-b, d, B.neg_mem hb, hd, core_arithmetic_exists_lem_828, ?_⟩
    simp only [map_neg, NegMemClass.coe_neg]
    rw [← e]
    ring
  mem_or_inv_mem' := by
    intro f
    by_cases linear_recurrence_eq_lem_96 : f = 0
    · exact Or.inl ⟨0, 1, B.zero_mem, B.one_mem, artin_galois_ne_zero_lem_590 hO hB, by simp [linear_recurrence_eq_lem_96]⟩
    obtain ⟨c, c0, hc, hcf⟩ := h_eq_hyp_7502 f
    have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
    have tensorPower : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
      rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (ideal_irred_eq_zero_lem hO hϖ).le
    have P0 : algebraMap F F⸨X⸩ ϖ.1 ≠ 0 := (map_ne_zero _).2 p0
    have core_arithmetic_ne_zero_lem_566 : j f ≠ 0 := (map_ne_zero _).2 linear_recurrence_eq_lem_96
    have h_ne_zero_hyp_1160 : j c ≠ 0 := (map_ne_zero _).2 c0
    obtain ⟨m₁, h₁⟩ := ideal_le_of_mvpoly_poly_lem_4 hO hB hϖ h_mem_hyp_2074 ⟨j c, hc⟩
    obtain ⟨m₂, h₂⟩ := ideal_le_of_mvpoly_poly_lem_4 hO hB hϖ h_mem_hyp_2074 ⟨j (c * f), hcf⟩
    have hd₀ : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regularOff j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact artin_galois_mem_lem_26 hB _ (tensorPower _) h₁
    have hb₀ : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regularOff j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact artin_galois_mem_lem_26 hB _ (tensorPower _) h₂
    have h_step_hyp_55072 : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regularOff j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [artin_galois_eq_lem_320] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0)) h_ne_zero_hyp_1160 this
    have h_step_hyp_47884 : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regularOff j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [artin_galois_eq_lem_320] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0))
        ((map_ne_zero _).2 (mul_ne_zero c0 linear_recurrence_eq_lem_96)) this
    obtain ⟨k, d', hd', h_le_hyp_7148, core_arithmetic_exists_lem_920⟩ := ideal_exists_lem hO hB hϖ hι hd₀ h_step_hyp_55072
    obtain ⟨l, b', hb', h_ne_zero_hyp_1856, artin_galois_le_lem_2990⟩ := ideal_exists_lem hO hB hϖ hι hb₀ h_step_hyp_47884
    have h_eq_hyp_3374 := congrArg Subtype.val core_arithmetic_exists_lem_920
    have eb' := congrArg Subtype.val artin_galois_le_lem_2990
    rw [artin_galois_eq_lem_320, artin_galois_eq_lem_320] at h_eq_hyp_3374 eb'
    simp only [map_pow] at h_eq_hyp_3374 eb'
    have E : j f * ((algebraMap F F⸨X⸩ ϖ.1) ^ k * d') = (algebraMap F F⸨X⸩ ϖ.1) ^ l * b' := by
      rw [← h_eq_hyp_3374, ← eb', add_comm m₂ m₁, map_mul]
      ring
    rcases le_or_gt k l with artin_galois_exists_lem_838 | artin_galois_exists_lem_838
    · obtain ⟨t, rfl⟩ : ∃ t, l = k + t := ⟨l - k, by omega⟩
      refine Or.inl ⟨ϖ.1 ^ t • b', d', artin_galois_mem_lem_26 hB _ (tensorPower _) hb', hd', h_le_hyp_7148, ?_⟩
      rw [artin_galois_eq_lem_320, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero k P0)
      rw [pow_add] at E
      linear_combination E
    · obtain ⟨t, rfl⟩ : ∃ t, k = l + t := ⟨k - l, by omega⟩
      refine Or.inr ⟨ϖ.1 ^ t • d', b', artin_galois_mem_lem_26 hB _ (tensorPower _) hd', hb', h_ne_zero_hyp_1856, ?_⟩
      rw [artin_galois_eq_lem_320, map_pow, map_inv₀, inv_mul_eq_iff_eq_mul₀ core_arithmetic_ne_zero_lem_566]
      apply mul_left_cancel₀ (pow_ne_zero l P0)
      rw [pow_add] at E
      linear_combination -E

include hO hB in
theorem artin_galois_iff_of_submodule_irred_lem_2 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (h_eq_hyp_7502 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j)
    (f : K) (a : regularOff j) (e : j f = a) : a ∈ B ↔ f ∈ submoduleIrredDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 := by
  constructor
  · intro ha
    exact ⟨a, 1, ha, B.one_mem, artin_galois_ne_zero_lem_590 hO hB, by simp [e]⟩
  · rintro ⟨b, d, hb, hd, core_arithmetic_exists_lem_828, e'⟩
    refine artin_galois_mem_lem_132 hO hB hϖ h_mem_hyp_2074 hd core_arithmetic_exists_lem_828 ?_
    have : a * d = b := Subtype.ext (by rw [MulMemClass.coe_mul, ← e, e'])
    rw [this]
    exact hb

omit [IsDiscreteValuationRing O] in
include hB in
theorem val_iff_lem_460 (c : F) : algebraMap F (regularOff j) c ∈ B ↔ w c ≤ 1 := by
  rw [hB, ι.commutes, MilnorWood.Genus.matrix_linear_le_lem_1900]
  constructor
  · intro h
    simpa using h 0
  · intro h m
    by_cases hm : m = 0
    · subst hm; simpa using h
    · rw [HahnSeries.coeff_single_of_ne hm, map_zero]
      exact zero_le_one

include hO hB in
theorem artin_galois_iff_of_submodule_irred_lem (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (h_eq_hyp_7502 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j) (c : F) :
    algebraMap F K c ∈ submoduleIrredDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ↔ w c ≤ 1 := by
  rw [← artin_galois_iff_of_submodule_irred_lem_2 hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 _ (algebraMap F (regularOff j) c)
    (j.commutes c), val_iff_lem_460 hB]

end

section
open IsLocalRing
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem artin_galois_eq_lem_5758 (c : O) (hc : algebraMap F (regularOff j) c.1 ∈ B) :
    zmodZmodDef hO hB ⟨_, hc⟩ = algebraMap (ResidueField O) (ResidueField O)⸨X⸩ (residue O c) := by
  have e : ∀ n, (ι (algebraMap F (regularOff j) c.1)).coeff n = (HahnSeries.single 0 c.1).coeff n :=
    fun n => by rw [ι.commutes, MilnorWood.Genus.matrix_linear_le_lem_1900]
  rw [MilnorWood.Genus.matrix_linear_le_lem_1900]
  ext n
  rw [coeff_eq_lem_1000]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same]
    exact congrArg (residue O) (Subtype.ext (by
      show (ι (algebraMap F _ c.1)).coeff 0 = c.1
      rw [e, HahnSeries.coeff_single_same]))
  · rw [HahnSeries.coeff_single_of_ne hn]
    refine (congrArg (residue O) (Subtype.ext ?_)).trans (map_zero _)
    show (ι (algebraMap F _ c.1)).coeff n = 0
    rw [e, HahnSeries.coeff_single_of_ne hn]

def artinGaloisDef_954 : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  toSubsemiring := (zmodZmodDef hO hB).rangeS
  algebraMap_mem' c := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨⟨_, (val_iff_lem_460 hB c.1).2 ((hO _).1 c.2)⟩, artin_galois_eq_lem_5758 hO hB c _⟩

def artinGaloisDef_992 : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ :=
  IntermediateField.adjoin (ResidueField O) (Set.range (zmodZmodDef hO hB))

instance h_step_hyp_25476 : Algebra (ResidueField O) (artinGaloisDef_992 hO hB) :=
  (artinGaloisDef_992 hO hB).algebra

open Classical in
def artinGaloisDef_654 (f : K) : (ResidueField O)⸨X⸩ :=
  if h : PolynomialRingsNs628 hO hB f then
    zmodZmodDef hO hB ⟨h.choose, h.choose_spec.choose_spec.choose⟩ /
      zmodZmodDef hO hB ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose⟩
  else 0

theorem artin_galois_eq_lem_8342 {f : K} {b d : regularOff j} (hb : b ∈ B) (hd : d ∈ B)
    (core_arithmetic_exists_lem_828 : zmodZmodDef hO hB ⟨d, hd⟩ ≠ 0) (e : j f * d = b) :
    artinGaloisDef_654 hO hB f = zmodZmodDef hO hB ⟨b, hb⟩ / zmodZmodDef hO hB ⟨d, hd⟩ := by
  have h : PolynomialRingsNs628 hO hB f := ⟨b, d, hb, hd, core_arithmetic_exists_lem_828, e⟩
  rw [artinGaloisDef_654, dif_pos h]
  obtain ⟨hb₁, hd₁, h_step_hyp_18724, e₁⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff h_step_hyp_18724 core_arithmetic_exists_lem_828, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change h.choose * d = b * h.choose_spec.choose
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
  linear_combination (-(d : F⸨X⸩)) * e₁ + ((h.choose_spec.choose : regularOff j) : F⸨X⸩) * e

theorem artin_galois_eq_lem_3488 {b d : regularOff j} (hb : b ∈ B) (hd : d ∈ B) :
    zmodZmodDef hO hB ⟨b * d, B.mul_mem hb hd⟩ = zmodZmodDef hO hB ⟨b, hb⟩ * zmodZmodDef hO hB ⟨d, hd⟩ := by
  exact (zmodZmodDef hO hB).map_mul ⟨b, hb⟩ ⟨d, hd⟩

theorem artin_galois_eq_lem_3962 {b d : regularOff j} (hb : b ∈ B) (hd : d ∈ B) :
    zmodZmodDef hO hB ⟨b + d, B.add_mem hb hd⟩ = zmodZmodDef hO hB ⟨b, hb⟩ + zmodZmodDef hO hB ⟨d, hd⟩ := by
  exact (zmodZmodDef hO hB).map_add ⟨b, hb⟩ ⟨d, hd⟩

theorem artin_galois_eq_zero_lem_602 : zmodZmodDef hO hB ⟨0, B.zero_mem⟩ = 0 := map_zero _

theorem submodule_irred_inj_exists_lem : zmodZmodDef hO hB ⟨1, B.one_mem⟩ = 1 := map_one _

variable [IsDiscreteValuationRing O] {ϖ : O}

def zmodMatrixDef (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (h_eq_hyp_7502 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j) :
    submoduleIrredDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 →+* artinGaloisDef_992 hO hB where
  toFun f := ⟨artinGaloisDef_654 hO hB f.1, by
    obtain ⟨b, d, hb, hd, core_arithmetic_exists_lem_828, e⟩ := f.2
    rw [artin_galois_eq_lem_8342 hO hB hb hd core_arithmetic_exists_lem_828 e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)⟩
  map_one' := Subtype.ext (by
    change artinGaloisDef_654 hO hB 1 = 1
    rw [artin_galois_eq_lem_8342 hO hB B.one_mem B.one_mem (artin_galois_ne_zero_lem_590 hO hB) (by simp), submodule_irred_inj_exists_lem, div_one])
  map_mul' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, core_arithmetic_exists_lem_828, e⟩ := f.2
    obtain ⟨b', d', hb', hd', h_le_hyp_5720, e'⟩ := f'.2
    change artinGaloisDef_654 hO hB (f.1 * f'.1) = artinGaloisDef_654 hO hB f.1 * artinGaloisDef_654 hO hB f'.1
    rw [artin_galois_eq_lem_8342 hO hB hb hd core_arithmetic_exists_lem_828 e, artin_galois_eq_lem_8342 hO hB hb' hd' h_le_hyp_5720 e',
      artin_galois_eq_lem_8342 hO hB (B.mul_mem hb hb') (B.mul_mem hd hd') (artin_galois_ne_zero_lem_456 hO hB hd hd' core_arithmetic_exists_lem_828 h_le_hyp_5720)
        (by rw [map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, ← e, ← e']; ring),
      artin_galois_eq_lem_3488 hO hB hb hb', artin_galois_eq_lem_3488 hO hB hd hd', div_mul_div_comm])
  map_zero' := Subtype.ext (by
    change artinGaloisDef_654 hO hB 0 = 0
    rw [artin_galois_eq_lem_8342 hO hB B.zero_mem B.one_mem (artin_galois_ne_zero_lem_590 hO hB) (by simp), artin_galois_eq_zero_lem_602, zero_div])
  map_add' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, core_arithmetic_exists_lem_828, e⟩ := f.2
    obtain ⟨b', d', hb', hd', h_le_hyp_5720, e'⟩ := f'.2
    change artinGaloisDef_654 hO hB (f.1 + f'.1) = artinGaloisDef_654 hO hB f.1 + artinGaloisDef_654 hO hB f'.1
    rw [artin_galois_eq_lem_8342 hO hB hb hd core_arithmetic_exists_lem_828 e, artin_galois_eq_lem_8342 hO hB hb' hd' h_le_hyp_5720 e',
      artin_galois_eq_lem_8342 hO hB (B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd)) (B.mul_mem hd hd')
        (artin_galois_ne_zero_lem_456 hO hB hd hd' core_arithmetic_exists_lem_828 h_le_hyp_5720)
        (by rw [map_add, AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul,
          MulMemClass.coe_mul, ← e, ← e']; ring),
      artin_galois_eq_lem_3962 hO hB (B.mul_mem hb hd') (B.mul_mem hb' hd), artin_galois_eq_lem_3488 hO hB hb hd',
      artin_galois_eq_lem_3488 hO hB hb' hd, artin_galois_eq_lem_3488 hO hB hd hd', div_add_div _ _ core_arithmetic_exists_lem_828 h_le_hyp_5720,
      mul_comm (zmodZmodDef hO hB ⟨d, hd⟩) (zmodZmodDef hO hB ⟨b', hb'⟩)])

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem artin_galois_ne_zero_lem_126 (x : (ResidueField O)⸨X⸩) : x ∈ artinGaloisDef_992 hO hB ↔
    ∃ b d : B, zmodZmodDef hO hB d ≠ 0 ∧ x = zmodZmodDef hO hB b / zmodZmodDef hO hB d ∨ x = 0 := by
  constructor
  · intro hx
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    have le : Algebra.adjoin (ResidueField O) (Set.range (zmodZmodDef hO hB)) ≤ artinGaloisDef_954 hO hB :=
      Algebra.adjoin_le fun _ h => h
    obtain ⟨b, rfl⟩ := le hr
    obtain ⟨d, rfl⟩ := le hs
    by_cases hd : zmodZmodDef hO hB d = 0
    · exact ⟨b, d, Or.inr (by rw [e, hd, div_zero])⟩
    · exact ⟨b, d, Or.inl ⟨hd, e⟩⟩
  · rintro ⟨b, d, (⟨-, rfl⟩ | rfl)⟩
    · exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    · exact zero_mem _

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem coeff_eq_lem_722 {b : B} (h1 : (ι b.1).leadingCoeff = 1) :
    (zmodZmodDef hO hB b).order = (ι b.1).order ∧ (zmodZmodDef hO hB b).coeff (ι b.1).order = 1 := by
  have c1 : (zmodZmodDef hO hB b).coeff (ι b.1).order = 1 := by
    rw [coeff_eq_lem_1000]
    have : (⟨(ι b.1).coeff (ι b.1).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 1 :=
      Subtype.ext (by rw [HahnSeries.leadingCoeff_eq] at h1; exact h1)
    rw [this, map_one]
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [c1]; exact one_ne_zero)) ?_, c1⟩
  have abelianHeightsDef_526 : zmodZmodDef hO hB b ≠ 0 := fun e => by
    rw [e, HahnSeries.coeff_zero] at c1; exact zero_ne_one c1
  apply HahnSeries.order_le_of_coeff_ne_zero
  intro e
  have := mt HahnSeries.coeff_order_eq_zero.1 abelianHeightsDef_526
  rw [coeff_eq_lem_1000] at this
  apply this
  have : (⟨(ι b.1).coeff (zmodZmodDef hO hB b).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 0 :=
    Subtype.ext e
  rw [this, map_zero]

variable (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
  (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤)
  (h_eq_hyp_7502 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j)

include hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 in
theorem zmod_eq_of_matrix_lem_18 {f : K} {a : regularOff j} (ha : a ∈ B) (e : j f = a)
    (hf : f ∈ submoduleIrredDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502) :
    ((zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ⟨f, hf⟩ : artinGaloisDef_992 hO hB) : (ResidueField O)⸨X⸩) =
      zmodZmodDef hO hB ⟨a, ha⟩ := by
  change artinGaloisDef_654 hO hB f = _
  rw [artin_galois_eq_lem_8342 hO hB ha B.one_mem (artin_galois_ne_zero_lem_590 hO hB) (by simp [e]), submodule_irred_inj_exists_lem, div_one]

include hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 in
theorem surj_prop_of_matrix_lem_2 (hreg : ∀ y : regularOff j, ∃ f : K, j f = y) :
    Function.Surjective (zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502) := by
  rintro ⟨x, hx⟩
  obtain ⟨b, d, h | rfl⟩ := (artin_galois_ne_zero_lem_126 hO hB x).1 hx
  · obtain ⟨core_arithmetic_exists_lem_828, rfl⟩ := h
    obtain ⟨fb, artin_galois_le_lem_2990⟩ := hreg b.1
    obtain ⟨fd, core_arithmetic_exists_lem_920⟩ := hreg d.1
    have d0 : (d.1 : F⸨X⸩) ≠ 0 := fun e0 => core_arithmetic_exists_lem_828 (by
      have : d = 0 := Subtype.ext (Subtype.ext e0)
      rw [this, map_zero])
    have e : j (fb / fd) * d.1 = b.1 := by
      rw [map_div₀, artin_galois_le_lem_2990, core_arithmetic_exists_lem_920, div_mul_cancel₀ _ d0]
    have hf : fb / fd ∈ submoduleIrredDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 := ⟨b.1, d.1, b.2, d.2, core_arithmetic_exists_lem_828, e⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    change artinGaloisDef_654 hO hB (fb / fd) = _
    rw [artin_galois_eq_lem_8342 hO hB b.2 d.2 core_arithmetic_exists_lem_828 e]
  · exact ⟨0, Subtype.ext (by rw [map_zero]; rfl)⟩

include hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 in
theorem abs_mem_lem_304 :
    zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 '' {f | f.1 ∈ (algebraMap F K).range} =
      (algebraMap (ResidueField O) (artinGaloisDef_992 hO hB)).range := by
  ext x
  constructor
  · rintro ⟨⟨f, hf⟩, ⟨c, rfl⟩, rfl⟩
    have hc : w c ≤ 1 := (artin_galois_iff_of_submodule_irred_lem hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 c).1 hf
    refine ⟨residue O ⟨c, (hO c).2 hc⟩, Subtype.ext ?_⟩
    rw [zmod_eq_of_matrix_lem_18 hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ((val_iff_lem_460 hB c).2 hc) (j.commutes c) hf,
      artin_galois_eq_lem_5758 hO hB ⟨c, (hO c).2 hc⟩]
    rfl
  · rintro ⟨r, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective r
    have hc : w c.1 ≤ 1 := (hO _).1 c.2
    have hf := (artin_galois_iff_of_submodule_irred_lem hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 c.1).2 hc
    refine ⟨⟨_, hf⟩, ⟨c.1, rfl⟩, Subtype.ext ?_⟩
    rw [zmod_eq_of_matrix_lem_18 hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ((val_iff_lem_460 hB c.1).2 hc) (j.commutes _) hf,
      artin_galois_eq_lem_5758 hO hB c]
    rfl

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem artin_galois_prop_lem_2260 :
    Field.ArtinGaloisNs386.ArtinGaloisNs2500 (artinGaloisDef_992 hO hB).val (artinGaloisDef_954 hO hB) := by
  refine ⟨fun y hy => ⟨⟨y, IntermediateField.subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
  obtain ⟨b, d, h | h⟩ := (artin_galois_ne_zero_lem_126 hO hB f.1).1 f.2
  · obtain ⟨core_arithmetic_exists_lem_828, e⟩ := h
    refine ⟨zmodZmodDef hO hB d, ⟨d, rfl⟩, core_arithmetic_exists_lem_828, ?_⟩
    change zmodZmodDef hO hB d * f.1 ∈ artinGaloisDef_954 hO hB
    rw [e, mul_div_cancel₀ _ core_arithmetic_exists_lem_828]
    exact ⟨b, rfl⟩
  · refine ⟨1, (artinGaloisDef_954 hO hB).one_mem, one_ne_zero, ?_⟩
    change 1 * f.1 ∈ artinGaloisDef_954 hO hB
    rw [h, mul_zero]
    exact (artinGaloisDef_954 hO hB).zero_mem

end

section
open IsLocalRing

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_of_submodule_coeff_lem_2 [NumberField F] (before : CoreArithmeticStruct334) (single : IsFinrankIffPred10)
    {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] (hg : 0 < g) (hgen : IsFinrankEventuallyPred F K g) (ht : ∃ t, (j t).order = 1)
    (h : IsDisc g w ι μ) (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤)
    (card_le_of_prime_lem_16 : WittSubspaceWeightsNs4.CoreArithmeticEchelonNs g (artinGaloisDef_954 hO hB)) (normal : IsIntegrallyClosed (artinGaloisDef_954 hO hB)) :
    ∃ (V : ValuationSubring K) (φ : V), IsSchemesCurvesLtPred g w j φ ∧
      ∀ f (a : regularOff j), j f = a.1 → (a ∈ B ↔ f ∈ V) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have pl := before.prime_abs_eq_lem F K g j hgen ht
  have gp := before.card_le_of_prime_lem_16 F K g j hgen ht
  have hreg : ∀ y : regularOff j, ∃ f : K, j f = y := fun y => by
    obtain ⟨f, -, e⟩ := (pl.1 y).1 y.2
    exact ⟨f, e⟩
  have h_eq_hyp_7502 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff j ∧ j (c * f) ∈ regularOff j :=
    fun f => by
    obtain ⟨c, c0, hc, hcf⟩ := gp.2.2 f
    exact ⟨c, c0, (pl.1 _).2 ⟨c, hc, rfl⟩, (pl.1 _).2 ⟨_, hcf, rfl⟩⟩
  have hι : Function.Injective ι := by
    intro x y e
    by_contra coeff_ne_zero_of_val_lem
    have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
    have lead := (h.2.1 (x - y)).2
    rw [z, HahnSeries.leadingCoeff_zero] at lead
    have hxy : (x - y).1 ≠ 0 := fun e0 => coeff_ne_zero_of_val_lem (sub_eq_zero.1 (Subtype.ext e0))
    exact mul_ne_zero (zpow_ne_zero _ h.1)
      ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm
  obtain ⟨a, ha, ord, lead⟩ := artin_galois_exists_of_coeff_lem hg h B hB (2 * g) le_rfl
  obtain ⟨schemesCurvesDef_408, hoff, h_step_hyp_16052⟩ := (pl.1 a.1).1 a.2
  have hφ : schemesCurvesDef_408 ∈ submoduleIrredDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 :=
    (artin_galois_iff_of_submodule_irred_lem_2 hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 schemesCurvesDef_408 a h_step_hyp_16052).1 ha
  have h_eq_hyp_4584 : (j schemesCurvesDef_408).order = -((2 * g : ℕ) : ℤ) := by
    rw [h_step_hyp_16052, ← (h.2.1 a).1, ord]
  refine ⟨submoduleIrredDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502, ⟨schemesCurvesDef_408, hφ⟩, ⟨?_, hoff, by rw [h_eq_hyp_4584]; omega⟩,
    fun f a' e => artin_galois_iff_of_submodule_irred_lem_2 hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 f a' e⟩
  have R := before.val_fld_4484 (ResidueField O) (artinGaloisDef_992 hO hB) g (artinGaloisDef_992 hO hB).val
    (artinGaloisDef_954 hO hB) card_le_of_prime_lem_16 normal (artin_galois_prop_lem_2260 hO hB)
  have h_eq_hyp_9594 := zmod_eq_of_matrix_lem_18 hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ha h_step_hyp_16052 hφ
  have h_step_hyp_11322 : ((artinGaloisDef_992 hO hB).val (zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ⟨schemesCurvesDef_408, hφ⟩)).order =
      -((2 * g : ℕ) : ℤ) := by
    change ((zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ⟨schemesCurvesDef_408, hφ⟩ : artinGaloisDef_992 hO hB) :
      (ResidueField O)⸨X⸩).order = _
    rw [h_eq_hyp_9594, (coeff_eq_lem_722 hO hB (b := ⟨a, ha⟩) lead).1, ord]
  have IsMvpolyPolyLtPred4 := before.prime_abs_eq_lem (ResidueField O) (artinGaloisDef_992 hO hB) g (artinGaloisDef_992 hO hB).val R.1 R.2.1
  have h_ne_zero_hyp_1162 : Field.IsArtinGaloisExistsPred56 (artinGaloisDef_992 hO hB).val (zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ⟨schemesCurvesDef_408, hφ⟩) := by
    have mem : (artinGaloisDef_992 hO hB).val (zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ⟨schemesCurvesDef_408, hφ⟩) ∈
        regularOff (artinGaloisDef_992 hO hB).val := by
      rw [R.2.2]
      change ((zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ⟨schemesCurvesDef_408, hφ⟩ : artinGaloisDef_992 hO hB) :
        (ResidueField O)⸨X⸩) ∈ artinGaloisDef_954 hO hB
      rw [h_eq_hyp_9594]
      exact ⟨_, rfl⟩
    obtain ⟨f', hf', e'⟩ := (IsMvpolyPolyLtPred4.1 _).1 mem
    rwa [show f' = zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 ⟨schemesCurvesDef_408, hφ⟩ from Subtype.ext e'] at hf'
  have s1 := single F K g j hgen ht schemesCurvesDef_408 (2 * g) hoff h_eq_hyp_4584 (by omega)
  have s2 := single (ResidueField O) (artinGaloisDef_992 hO hB) g (artinGaloisDef_992 hO hB).val R.1 R.2.1 _ (2 * g)
    h_ne_zero_hyp_1162 h_step_hyp_11322 (by omega)
  refine ⟨ResidueField O, artinGaloisDef_992 hO hB, inferInstance, inferInstance, inferInstance,
    zmodMatrixDef hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502, fun c => artin_galois_iff_of_submodule_irred_lem hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 c,
    surj_prop_of_matrix_lem_2 hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502 hreg, abs_mem_lem_304 hO hB hϖ hι h_mem_hyp_2074 h_eq_hyp_7502, R.1,
    ?_, s2.2.1.trans s1.2.1.symm⟩
  rintro ⟨c, hc⟩
  have e1 := congrArg (fun x : artinGaloisDef_992 hO hB => (x : (ResidueField O)⸨X⸩).order) hc
  rw [h_eq_hyp_9594, (coeff_eq_lem_722 hO hB (b := ⟨a, ha⟩) lead).1, ord] at e1
  change (algebraMap (ResidueField O) (ResidueField O)⸨X⸩ c).order = _ at e1
  rw [MilnorWood.Genus.matrix_linear_le_lem_1900] at e1
  by_cases c0 : c = 0
  · rw [c0, HahnSeries.single_eq_zero, HahnSeries.order_zero] at e1
    omega
  · rw [HahnSeries.order_single c0] at e1
    omega

end

section
open IsLocalRing Genus

set_option maxHeartbeats 800000 in
theorem log_eventually_lem_42 [NumberField F] (before : CoreArithmeticStruct334) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : IsFinrankEventuallyPred F K g) (ht : ∃ t, (j t).order = 1) (h : IsDisc g w ι μ)
    (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤) :
    ∃ D : CoreArithmeticNs2430 O.toSubring g, D.CoreArithmeticModelNs ∧ (D.map (algebraMap O.toSubring F)).ring = ι.range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have gp := before.card_le_of_prime_lem_16 F K g j hgen ht
  have hA : WittSubspaceWeightsNs4.CoreArithmeticEchelonNs g ι.range := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change (ι x).order ≤ 0
      rw [(h.2.1 x).1]
      exact gp.1.1 x.1 x.2
    · have : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -(k : ℤ)} =
          {k : ℕ | ∀ f ∈ regularOff j, f.order ≠ -(k : ℤ)} := by
        ext k
        constructor
        · intro H f hf
          have := H (ι ⟨f, hf⟩) ⟨_, rfl⟩
          rwa [(h.2.1 _).1] at this
        · rintro H _ ⟨x, rfl⟩
          change (ι x).order ≠ _
          rw [(h.2.1 x).1]
          exact H x.1 x.2
      rw [this]
      exact gp.1.2
  obtain ⟨C, hC, -, h_mem_hyp_258⟩ := (before.cells.core_arithmetic_eq_lem_24118.val_fld_5536 F g ι.range).1 hA.1 hA.2
  have : IsFractionRing O.toSubring F := (inferInstance : IsFractionRing O F)
  have : IsDiscreteValuationRing O.toSubring := (inferInstance : IsDiscreteValuationRing O)
  obtain ⟨D, hD, h_le_hyp_5952, -⟩ := before.cells.model O.toSubring F g C hg hC (fun k hk => by
      obtain ⟨a, ord, lead, int⟩ := coeff_le_lem_2 h hk
      refine ⟨ι a, h_mem_hyp_258 ▸ ⟨a, rfl⟩, ⟨?_, fun n hn => ?_⟩, fun n => ⟨⟨_, (hO _).2 (int n)⟩, rfl⟩⟩
      · rw [← ord, ← HahnSeries.leadingCoeff_eq, lead]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ord]; exact hn))
    (fun k _ => by
      obtain ⟨x, hx⟩ : C.f k ∈ ι.range := h_mem_hyp_258 ▸ Algebra.subset_adjoin ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := ideal_le_of_mvpoly_poly_lem_4 hO hB hϖ h_mem_hyp_2074 x
      refine ⟨ϖ.1 ^ m, pow_ne_zero _ fun e => hϖ.ne_zero (Subtype.ext e), fun n => ?_⟩
      have := (hB _).1 hm n
      rw [matrix_iff_lem] at this
      refine ⟨⟨_, (hO _).2 ?_⟩, rfl⟩
      rw [← hx]
      exact this)
  exact ⟨D, hD, h_le_hyp_5952.trans h_mem_hyp_258⟩

end

section
open IsLocalRing Genus
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

omit [Algebra F K] in
theorem coeff_eq_lem_928 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) (n : ℤ) :
    (schemesCurvesDef_528 ρ y).coeff n = ρ (y.coeff n) := rfl

omit [Algebra F K] in
theorem artin_galois_eq_lem_3986 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) (y : R⸨X⸩) :
    schemesCurvesDef_528 ρ (c • y) = ρ c • schemesCurvesDef_528 ρ y := by
  ext n
  rw [coeff_eq_lem_928, HahnSeries.coeff_smul, HahnSeries.coeff_smul, coeff_eq_lem_928, smul_eq_mul,
    smul_eq_mul, map_mul]

omit [Algebra F K] in
theorem coeff_abs_ne_zero_lem {R : Type} [CommRing R] (y : R⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have := HahnSeries.order_le_of_coeff_ne_zero hl
  simp only [Set.mem_Iic]
  omega

set_option maxHeartbeats 800000 in
include hO hB in
theorem artin_galois_eq_lem_10090 (before : CoreArithmeticStruct334) {D : CoreArithmeticNs2430 O.toSubring g}
    (hD : D.CoreArithmeticModelNs) (h_le_hyp_5952 : (D.map (algebraMap O.toSubring F)).ring = ι.range) (y : O⸨X⸩) :
    y ∈ D.ring ↔ ∃ b : B, lift hO hB b = y := by
  have matrixLinearDef_486 := before.cells.core_arithmetic_eq_lem_24118.val_fld_5560 O.toSubring g D hD
  have mvpoly_poly_le_lem_86 := matrixLinearDef_486.2.2.2.2.2.1 F (algebraMap O.toSubring F)
  have bl' := before.cells.core_arithmetic_eq_lem_24118.val_fld_5560 F g _ mvpoly_poly_le_lem_86.1
  constructor
  · intro hy
    have hm : schemesCurvesDef_528 (algebraMap O.toSubring F) y ∈ ι.range := h_le_hyp_5952 ▸ mvpoly_poly_le_lem_86.2.2.2.1 y hy
    obtain ⟨x, hx⟩ := hm
    have hxB : x ∈ B := (hB x).2 fun n => by
      have e : (ι x).coeff n = (y.coeff n).1 := congrArg (fun z => HahnSeries.coeff z n) hx
      rw [e]
      exact (hO _).1 (y.coeff n).2
    refine ⟨⟨x, hxB⟩, ?_⟩
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) hx
  · rintro ⟨b, rfl⟩
    rw [matrixLinearDef_486.1]
    apply inj_prop_lem_250 (algebraMap O.toSubring F) (fun x y e => Subtype.ext e)
    have hfin : (Function.support fun l : ℕ => (lift hO hB b).coeff (-(l : ℤ)) • D.f l).Finite :=
      (coeff_abs_ne_zero_lem (lift hO hB b)).subset fun l hl h0 => hl (by
        show (lift hO hB b).coeff (-(l : ℤ)) • D.f l = 0
        rw [h0, zero_smul])
    rw [map_finsum _ hfin]
    have hι' : ι b.1 ∈ (D.map (algebraMap O.toSubring F)).ring := h_le_hyp_5952 ▸ ⟨b.1, rfl⟩
    change schemesCurvesDef_528 O.subtype (lift hO hB b) = _
    rw [artin_galois_eq_lem_9036, (bl'.1 _).1 hι']
    refine finsum_congr fun l => ?_
    rw [artin_galois_eq_lem_3986]
    rfl

end

section
open IsLocalRing Genus

omit [Algebra F K] in
theorem artin_galois_exists_lem_264 {R L : Type} [CommRing R] [Field L] [Algebra R L]
    {S : Subalgebra R L} : IsIntegrallyClosed S ↔
      ∀ y : L, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let i : FractionRing S →ₐ[S] L := IsFractionRing.liftAlgHom (g := Algebra.ofId S L)
    Subtype.val_injective
  have hi : Function.Injective i := i.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : i (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, i.commutes, i.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff i hi).1 (e ▸ hy))
    rw [← e, ← hc, i.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map i) ⟨a, a.2, ha0, ?_⟩⟩, hi (i.commutes _)⟩
    rw [map_div₀, i.commutes, i.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

omit [Algebra F K] in
theorem artin_galois_prop_lem_388 {k L : Type} [Field k] [Field L] (basis : MilnorWood.Genus.MatrixLinearNs1716)
    (ρ : k →+* L)
    {C : CoreArithmeticNs2430 k g} (hC : C.CoreArithmeticModelNs) (h : IsIntegrallyClosed (C.map ρ).ring) :
    IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 L ρ
  refine artin_galois_exists_lem_264.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring :=
    ((schemesCurvesDef_528 ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : schemesCurvesDef_528 ρ y ∈ (C.map ρ).ring := artin_galois_exists_lem_264.1 h _
    (hy.map_of_comp_eq φ (schemesCurvesDef_528 ρ) (RingHom.ext fun _ => rfl))
    ⟨schemesCurvesDef_528 ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (schemesCurvesDef_528 ρ).injective ((((basis L g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((schemesCurvesDef_528 ρ).toAddMonoidHom.map_finsum_of_preimage_zero
    (fun x hx => (map_eq_zero (schemesCurvesDef_528 ρ)).1 hx) _).trans (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

end

section
open IsLocalRing Genus
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

theorem inj_eq_zero_lem_8 (h : IsDisc g w ι μ) : Function.Injective ι := by
  intro x y e
  by_contra coeff_ne_zero_of_val_lem
  have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
  have lead := (h.2.1 (x - y)).2
  rw [z, HahnSeries.leadingCoeff_zero] at lead
  have hxy : (x - y).1 ≠ 0 := fun e0 => coeff_ne_zero_of_val_lem (sub_eq_zero.1 (Subtype.ext e0))
  exact mul_ne_zero (zpow_ne_zero _ h.1)
    ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm

include hO hB in
theorem artin_galois_prop_lem_10 (r : O.toSubring) :
    lift hO hB (algebraMap O.toSubring B r) = algebraMap O.toSubring (O.toSubring)⸨X⸩ r := by
  apply inj_prop_lem_250 O.subtype Subtype.val_injective
  rw [artin_galois_eq_lem_9036]
  change ι (algebraMap F (regularOff j) r.1) = _
  rw [ι.commutes, MilnorWood.Genus.matrix_linear_le_lem_1900, MilnorWood.Genus.matrix_linear_le_lem_1900]
  ext n
  rw [coeff_eq_lem_928]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    rfl
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne hn, map_zero]

set_option maxHeartbeats 800000 in
include hO hB in
theorem polynomial_rings_prop_lem_1754 (before : CoreArithmeticStruct334) (hι : Function.Injective ι) {D : CoreArithmeticNs2430 O.toSubring g}
    (hD : D.CoreArithmeticModelNs) (h_le_hyp_5952 : (D.map (algebraMap O.toSubring F)).ring = ι.range) :
    Nonempty (B ≃ₐ[O.toSubring] D.ring) := by
  have mem : ∀ b : B, lift hO hB b ∈ D.ring := fun b =>
    (artin_galois_eq_lem_10090 hO hB before hD h_le_hyp_5952 _).2 ⟨b, rfl⟩
  let f : B →ₐ[O.toSubring] D.ring :=
    { toFun := fun b => ⟨lift hO hB b, mem b⟩
      map_one' := Subtype.ext ((artinGaloisDef_1196 hO hB).map_one)
      map_mul' := fun a b => Subtype.ext ((artinGaloisDef_1196 hO hB).map_mul a b)
      map_zero' := Subtype.ext ((artinGaloisDef_1196 hO hB).map_zero)
      map_add' := fun a b => Subtype.ext ((artinGaloisDef_1196 hO hB).map_add a b)
      commutes' := fun r => Subtype.ext (artin_galois_prop_lem_10 hO hB r) }
  refine ⟨AlgEquiv.ofBijective f ⟨fun a b e => ?_, fun y => ?_⟩⟩
  · have e' : lift hO hB a = lift hO hB b := congrArg Subtype.val e
    have e'' := congrArg (schemesCurvesDef_528 O.subtype) e'
    rw [artin_galois_eq_lem_9036, artin_galois_eq_lem_9036] at e''
    exact Subtype.ext (hι e'')
  · obtain ⟨b, hb⟩ := (artin_galois_eq_lem_10090 hO hB before hD h_le_hyp_5952 y.1).1 y.2
    exact ⟨b, Subtype.ext hb⟩

end

section
open IsLocalRing Genus

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_of_submodule_coeff_lem [NumberField F] (before : CoreArithmeticStruct334) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : IsFinrankEventuallyPred F K g) (ht : ∃ t, (j t).order = 1) (h : IsDisc g w ι μ)
    (h_mem_hyp_2074 : Submodule.span F (B : Set (regularOff j)) = ⊤) [Algebra.Smooth O.toSubring B] :
    WittSubspaceWeightsNs4.CoreArithmeticEchelonNs g (artinGaloisDef_954 hO hB) ∧ IsIntegrallyClosed (artinGaloisDef_954 hO hB) := by
  obtain ⟨D, hD, h_le_hyp_5952⟩ := log_eventually_lem_42 before hO hB hg hgen ht h h_mem_hyp_2074
  have hι := inj_eq_zero_lem_8 h
  have : IsLocalRing O.toSubring := (inferInstance : IsLocalRing O)
  obtain ⟨e⟩ := polynomial_rings_prop_lem_1754 hO hB before hι hD h_le_hyp_5952
  have matrix_linear_le_lem_2338 : Algebra.Smooth O.toSubring D.ring := Algebra.Smooth.of_equiv e
  have cot := (before.cells.val_fld_1982 g).2 O.toSubring D hD matrix_linear_le_lem_2338
    (AlgebraicClosure (ResidueField O.toSubring))
    ((algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))).comp (residue O.toSubring))
  have matrixLinearDef_486 := before.cells.core_arithmetic_eq_lem_24118.val_fld_5560 O.toSubring g D hD
  have matrix_linear_le_of_matrix_lem_2 := matrixLinearDef_486.2.2.2.2.2.1 (ResidueField O.toSubring) (residue O.toSubring)
  have h_step_hyp_10122 : IsIntegrallyClosed (D.map (residue O.toSubring)).ring :=
    artin_galois_prop_lem_388 before.cells.core_arithmetic_eq_lem_24118.val_fld_5560
      (algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))) matrix_linear_le_of_matrix_lem_2.1 cot
  have h_eq_hyp_946 := (before.cells.core_arithmetic_eq_lem_24118.val_fld_5536 (ResidueField O.toSubring) g
    (D.map (residue O.toSubring)).ring).2 _ matrix_linear_le_of_matrix_lem_2.1 rfl
  have eq : ((artinGaloisDef_954 hO hB : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩) :
      Set (ResidueField O)⸨X⸩) = ((D.map (residue O.toSubring)).ring : Set _) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact matrix_linear_le_of_matrix_lem_2.2.2.2.1 (lift hO hB b) ((artin_galois_eq_lem_10090 hO hB before hD h_le_hyp_5952 _).2 ⟨b, rfl⟩)
    · intro hx
      change x ∈ Algebra.adjoin _ _ at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        obtain ⟨b, hb⟩ := (artin_galois_eq_lem_10090 hO hB before hD h_le_hyp_5952 (D.f l)).1
          (Algebra.subset_adjoin ⟨l, rfl⟩)
        refine ⟨b, ?_⟩
        change schemesCurvesDef_528 (residue O) (lift hO hB b) = _
        rw [hb]
        rfl
      | algebraMap r => exact (artinGaloisDef_954 hO hB).algebraMap_mem r
      | add x y _ _ hx hy => exact (artinGaloisDef_954 hO hB).add_mem hx hy
      | mul x y _ _ hx hy => exact (artinGaloisDef_954 hO hB).mul_mem hx hy
  have abelian_heights_eq_lem_1400 : artinGaloisDef_954 hO hB = (D.map (residue O.toSubring)).ring := SetLike.coe_injective eq
  rw [abelian_heights_eq_lem_1400]
  exact ⟨⟨h_eq_hyp_946.1, h_eq_hyp_946.2.1⟩, h_step_hyp_10122⟩

end

end ArtinGaloisNs2192

theorem ArtinGaloisNs2192 : IsCoreArithmeticEqPred2020 := by
  intro before single F K _ _ _ _ g w O j hO hgen ht hg ι μ B h hB h_mem_hyp_2074 polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨⟨val_exists_of_mvpoly_poly_lem, fin⟩, -⟩ := before.val_fld_908 F K w O ∅ g hO
  obtain ⟨card_le_of_prime_lem_16, normal⟩ :=
    ArtinGaloisNs2192.artin_galois_prop_of_submodule_coeff_lem (w := w.1) before hO hB hg hgen ht h h_mem_hyp_2074
  exact ArtinGaloisNs2192.artin_galois_prop_of_submodule_coeff_lem_2 (w := w.1) before single hO hB hg hgen ht h h_mem_hyp_2074 card_le_of_prime_lem_16 normal

end Arithmetic2.SmoothCurve
