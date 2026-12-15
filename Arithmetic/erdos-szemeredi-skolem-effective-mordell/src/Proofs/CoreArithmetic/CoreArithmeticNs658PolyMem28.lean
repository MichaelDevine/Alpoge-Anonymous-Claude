module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt
import Proofs.PolynomialRings.MatrixLinearNs2526PolynomialRingsExists

@[expose] public section

noncomputable section
namespace Corollaries.Curves.CoreArithmeticNs658
open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem poly_mem_lem_28 {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) (p : F[X]) : aeval t p ∈ O := by
  induction p using Polynomial.induction_on with
  | C a => simpa using hc a
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n a _ =>
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem (hc a) (pow_mem ht _)

private theorem core_arithmetic_mem_lem_594 {t x : K} :
    IsIntegral (Algebra.adjoin F {t}) x ↔ ∀ O : ValuationSubring K,
      (∀ c : F, algebraMap F K c ∈ O) → t ∈ O → x ∈ O := by
  constructor
  · intro hx O hc ht
    refine Arithmetic2.V.MatrixLinearNs2526.PolynomialRingsNs292.artin_galois_mem_lem_1300
      (P := (Algebra.adjoin F {t}).toSubring) ?_ hx
    intro z hz
    have hz' : z ∈ Algebra.adjoin F {t} := hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨p, rfl⟩ := hz'
    exact poly_mem_lem_28 hc ht p
  · intro h
    by_contra hx
    obtain ⟨O, h_eq_hyp_4406, h_eq_hyp_5250⟩ := Arithmetic2.V.MatrixLinearNs2526.PolynomialRingsNs292.polynomial_rings_le_lem_1050
      (P := (Algebra.adjoin F {t}).toSubring) (x := x) (fun h' => hx h')
    exact h_eq_hyp_5250 (h O (fun c => h_eq_hyp_4406 (Subalgebra.algebraMap_mem _ c))
      (h_eq_hyp_4406 (Algebra.subset_adjoin rfl)))

private theorem val_eq_lem_394 {O : ValuationSubring K} {x : K} (hx : x ∈ O)
    (hx' : x⁻¹ ∈ O) (h0 : x ≠ 0) : O.valuation x = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff x).2 hx)
  have h1 : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := h1.symm
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).2 hx') _
    _ = O.valuation x := mul_one _

private theorem val_eq_lem_216 {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {c : F} (h : c ≠ 0) :
    O.valuation (algebraMap F K c) = 1 :=
  val_eq_lem_394 (hc c) (by rw [← map_inv₀]; exact hc _) ((_root_.map_ne_zero _).2 h)

private theorem val_lt_lem_160 {O : ValuationSubring K} {a b : K} (ha : a ∈ O)
    (hb : O.valuation b < 1) : O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 ha) _
    _ = O.valuation b := one_mul _
    _ < 1 := hb

private theorem deriv_val_eq_lem_2 [CharZero F] {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {r : F[X]} (hr : Squarefree r)
    (hlt : O.valuation (aeval t r) < 1) : O.valuation (aeval t (derivative r)) = 1 := by
  obtain ⟨a, b, hab⟩ : IsCoprime r (derivative r) := PerfectField.separable_iff_squarefree.2 hr
  have h1 := congrArg (aeval t) hab
  simp only [map_add, map_mul, map_one] at h1
  apply le_antisymm ((O.valuation_le_one_iff _).2 (poly_mem_lem_28 hc ht _))
  refine not_lt.1 fun hlt' => ?_
  have : O.valuation (aeval t a * aeval t r + aeval t b * aeval t (derivative r)) < 1 :=
    Valuation.map_add_lt _ (val_lt_lem_160 (poly_mem_lem_28 hc ht a) hlt)
      (val_lt_lem_160 (poly_mem_lem_28 hc ht b) hlt')
  rw [h1, map_one] at this
  exact lt_irrefl _ this

private theorem val_eq_lem_202 {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {r Δ : F[X]} {k : ℕ} (hk : Δ ∣ r ^ k)
    (h1 : O.valuation (aeval t r) = 1) : O.valuation (aeval t Δ) = 1 := by
  obtain ⟨s, hs⟩ := hk
  have h2 := congrArg (fun p => O.valuation (aeval t p)) hs
  simp only [map_pow, map_mul, h1, one_pow] at h2
  apply le_antisymm ((O.valuation_le_one_iff _).2 (poly_mem_lem_28 hc ht _))
  calc (1 : O.ValueGroup) = O.valuation (aeval t Δ) * O.valuation (aeval t s) := h2
    _ ≤ O.valuation (aeval t Δ) * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (poly_mem_lem_28 hc ht _)) _
    _ = O.valuation (aeval t Δ) := mul_one _

private theorem core_arithmetic_mem_lem_290 {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hD : ∀ f ∈ O, D f ∈ O) (e i : ℕ) {f : K} (hf : f ∈ O) : derivAbsDef_10 D t r e i f ∈ O :=
  add_mem (mul_mem (natCast_mem _ _) (mul_mem (poly_mem_lem_28 hc ht r) (hD f hf)))
    (mul_mem (natCast_mem _ _) (mul_mem (poly_mem_lem_28 hc ht _) hf))

private theorem core_arithmetic_mem_lem_1308 {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hD : ∀ f ∈ O, D f ∈ O) (n M : ℕ) {f : K} (hf : f ∈ O) : IsAbsPropPred64 D t r n M f ∈ O := by
  have h_eq_hyp_4430 : ∀ i m, ∀ g ∈ O, IsAbsPropPred44 D t r i m g ∈ O := by
    intro i m
    induction m with
    | zero => intro g hg; exact hg
    | succ m ih =>
      intro g hg
      exact core_arithmetic_mem_lem_290 hc ht hD _ _ (ih g hg)
  induction M generalizing f with
  | zero => exact hf
  | succ M ih => exact ih (h_eq_hyp_4430 _ _ _ hf)

private theorem core_arithmetic_prop_of_val_lem_4 [CharZero F] {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hr : Squarefree r) (hlt : O.valuation (aeval t r) < 1) {e₀ : ℕ} {π : K} (he₀ : 0 < e₀)
    (nat_deg_lt_fld_2 : π ≠ 0) (hπ : O.valuation π < 1)
    (h_step_hyp_30152 : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (h_step_hyp_1224 : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e₀ * (aeval t (derivative r) * f)) <
        O.valuation f)
    {e i : ℕ} (hi : 0 < i) {f : K} (hf : f ∈ O) :
    O.valuation (derivAbsDef_10 D t r e i f) = O.valuation f := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  rcases eq_or_ne f 0 with rfl | h0
  · simp [derivAbsDef_10]
  obtain ⟨m, hm⟩ := h_step_hyp_30152 f h0
  have hm0 : 0 ≤ m := by
    have h1 : O.valuation π ^ m ≤ 1 := hm ▸ (O.valuation_le_one_iff f).2 hf
    have h_lt_hyp_294 : 0 < O.valuation π := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 nat_deg_lt_fld_2)
    exact (zpow_le_one_iff_right_of_lt_one₀ h_lt_hyp_294 hπ).1 h1
  have hu := h_step_hyp_1224 f m h0 hm
  obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  have hc0 : ((e : F) * m' / e₀ + i) ≠ 0 := by
    have he0 : (e₀ : F) ≠ 0 := by exact_mod_cast he₀.ne'
    have : ((e : F) * m' / e₀ + i) = ((e * m' + i * e₀ : ℕ) : F) / e₀ := by
      field_simp
      push_cast
      ring
    rw [this]
    refine div_ne_zero ?_ he0
    have : 0 < e * m' + i * e₀ := by positivity
    exact_mod_cast this.ne'
  have h_eq_hyp_322 : derivAbsDef_10 D t r e i f = (e : K) * (aeval t r * D f -
      ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f)) +
      algebraMap F K ((e : F) * m' / e₀ + i) * (aeval t (derivative r) * f) := by
    simp only [derivAbsDef_10, map_add, map_div₀, map_mul, map_natCast]
    push_cast
    ring
  have core_arithmetic_eq_lem_15176 : O.valuation (algebraMap F K ((e : F) * m' / e₀ + i) *
      (aeval t (derivative r) * f)) = O.valuation f := by
    rw [map_mul, map_mul, val_eq_lem_216 hc hc0, deriv_val_eq_lem_2 hc ht hr hlt,
      one_mul, one_mul]
  rw [h_eq_hyp_322, Valuation.map_add_eq_of_lt_right, core_arithmetic_eq_lem_15176]
  rw [core_arithmetic_eq_lem_15176, map_mul]
  calc O.valuation (e : K) * O.valuation (aeval t r * D f -
        ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f))
      ≤ 1 * O.valuation (aeval t r * D f -
        ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f)) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (natCast_mem _ _)) _
    _ < O.valuation f := by rw [one_mul]; exact hu

private theorem core_arithmetic_prop_of_val_lem_10 [CharZero F] {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hr : Squarefree r) (hlt : O.valuation (aeval t r) < 1) {e₀ : ℕ} {π : K} (he₀ : 0 < e₀)
    (nat_deg_lt_fld_2 : π ≠ 0) (hπ : O.valuation π < 1)
    (h_step_hyp_30152 : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (h_step_hyp_1224 : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e₀ * (aeval t (derivative r) * f)) <
        O.valuation f)
    (n M : ℕ) {f : K} (hf : f ∈ O) :
    O.valuation (IsAbsPropPred64 D t r n M f) = O.valuation f := by
  have h_eq_hyp_4430 : ∀ i, 0 < i → ∀ m, ∀ g ∈ O, O.valuation (IsAbsPropPred44 D t r i m g) =
      O.valuation g := by
    intro i hi m
    induction m with
    | zero => intro g _; rfl
    | succ m ih =>
      intro g hg
      have h := ih g hg
      have hmem : IsAbsPropPred44 D t r i m g ∈ O :=
        (O.valuation_le_one_iff _).1 (h ▸ (O.valuation_le_one_iff _).2 hg)
      simp only [IsAbsPropPred44, Function.comp_apply]
      rw [core_arithmetic_prop_of_val_lem_4 hc ht hr hlt he₀ nat_deg_lt_fld_2 hπ h_step_hyp_30152 h_step_hyp_1224 hi hmem, h]
  induction M generalizing f with
  | zero => rfl
  | succ M ih =>
    have h := h_eq_hyp_4430 (M + 1) (Nat.succ_pos M) n f hf
    have hmem : IsAbsPropPred44 D t r (M + 1) n f ∈ O :=
      (O.valuation_le_one_iff _).1 (h ▸ (O.valuation_le_one_iff _).2 hf)
    simp only [IsAbsPropPred64, Function.comp_apply]
    rw [ih hmem, h]

private theorem discr_iff_lem [CharZero F] (hL : DiscrNatDegValStruct) {P : F[X][X]}
    {t y : K} {r : F[X]} {D : Derivation F K K} {k : ℕ} (hC : MatrixLinearNs232 F K) (hP : IsModel P t y)
    (hm : P.Monic) (hD : D t = 1) (hr : Squarefree r) (hk : P.discr ∣ r ^ k) (n M : ℕ)
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {f : K}
    (hf : f ∈ O) : IsAbsPropPred64 D t r n M f ∈ O ∧
      (IsAbsPropPred64 D t r n M f / aeval t P.discr ∈ O ↔ f / aeval t P.discr ∈ O) := by
  obtain ⟨h_step_hyp_58940, h_step_hyp_23802⟩ := hL F K P t y r D k O hC hP hm hD hr hk hc ht
  rcases eq_or_lt_of_le ((O.valuation_le_one_iff _).2 (poly_mem_lem_28 hc ht r)) with h1 | hlt
  · have h_supp_finite_hyp_2 := core_arithmetic_mem_lem_1308 (r := r) hc ht (h_step_hyp_58940 h1) n M hf
    have hΔ := val_eq_lem_202 hc ht hk h1
    have log_height_le_lem_26 : ∀ g ∈ O, g / aeval t P.discr ∈ O := fun g hg => by
      rw [← O.valuation_le_one_iff, map_div₀, hΔ, div_one, O.valuation_le_one_iff]
      exact hg
    exact ⟨h_supp_finite_hyp_2, ⟨fun _ => log_height_le_lem_26 f hf, fun _ => log_height_le_lem_26 _ h_supp_finite_hyp_2⟩⟩
  · obtain ⟨e₀, π, he₀, -, nat_deg_lt_fld_2, hπ, h_step_hyp_30152, -, h_step_hyp_1224⟩ := h_step_hyp_23802 hlt
    have core_arithmetic_eq_lem_15176 := core_arithmetic_prop_of_val_lem_10 hc ht hr hlt he₀ nat_deg_lt_fld_2 hπ h_step_hyp_30152 h_step_hyp_1224 n M hf
    refine ⟨(O.valuation_le_one_iff _).1 (core_arithmetic_eq_lem_15176 ▸ (O.valuation_le_one_iff _).2 hf), ?_⟩
    rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_div₀, map_div₀, core_arithmetic_eq_lem_15176]

theorem discr_iff_lem_2 [CharZero F] (hL : DiscrNatDegValStruct) {P : F[X][X]}
    {t y : K} {r : F[X]} {D : Derivation F K K} {k : ℕ} (hC : MatrixLinearNs232 F K) (hP : IsModel P t y)
    (hm : P.Monic) (hD : D t = 1) (hr : Squarefree r) (hk : P.discr ∣ r ^ k) (n M : ℕ) {f : K}
    (hf : IsIntegral (Algebra.adjoin F {t}) f) :
    IsIntegral (Algebra.adjoin F {t}) (IsAbsPropPred64 D t r n M f) ∧
      (IsIntegral (Algebra.adjoin F {t}) (IsAbsPropPred64 D t r n M f / aeval t P.discr) ↔
        IsIntegral (Algebra.adjoin F {t}) (f / aeval t P.discr)) := by
  have hf' := core_arithmetic_mem_lem_594.1 hf
  refine ⟨core_arithmetic_mem_lem_594.2 fun O hc ht =>
    (discr_iff_lem hL hC hP hm hD hr hk n M hc ht (hf' O hc ht)).1, ?_⟩
  rw [core_arithmetic_mem_lem_594, core_arithmetic_mem_lem_594]
  exact forall_congr' fun O => imp_congr_right fun hc => imp_congr_right fun ht =>
    (discr_iff_lem hL hC hP hm hD hr hk n M hc ht (hf' O hc ht)).2

end Corollaries.Curves.CoreArithmeticNs658
