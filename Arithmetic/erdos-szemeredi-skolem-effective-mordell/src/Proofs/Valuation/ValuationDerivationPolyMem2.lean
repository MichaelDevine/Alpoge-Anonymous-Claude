module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly77

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.ValuationDerivationNs3
open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem aux_sym_5402 {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) (p : F[X]) : aeval t p ∈ O := by
  induction p using Polynomial.induction_on with
  | C a => simpa using hc a
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n a _ =>
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem (hc a) (pow_mem ht _)

private theorem alg_hom_iff_lem_23 {t x : K} :
    IsIntegral (Algebra.adjoin F {t}) x ↔ ∀ O : ValuationSubring K,
      (∀ c : F, algebraMap F K c ∈ O) → t ∈ O → x ∈ O := by
  constructor
  · intro hx O hc ht
    refine aux_sym_5167.V.AuxNs5957.AuxNs990.aux_sym_10156
      (P := (Algebra.adjoin F {t}).toSubring) ?_ hx
    intro z hz
    have hz' : z ∈ Algebra.adjoin F {t} := hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨p, rfl⟩ := hz'
    exact aux_sym_5402 hc ht p
  · intro h
    by_contra hx
    obtain ⟨O, h_step_25143, h_step_30374⟩ := aux_sym_5167.V.AuxNs5957.AuxNs990.aux_lem_18117
      (P := (Algebra.adjoin F {t}).toSubring) (x := x) (fun h' => hx h')
    exact h_step_30374 (h O (fun c => h_step_25143 (Subalgebra.algebraMap_mem _ c))
      (h_step_25143 (Algebra.subset_adjoin rfl)))

private theorem aux_eq_lem_14337 {O : ValuationSubring K} {x : K} (hx : x ∈ O)
    (hx' : x⁻¹ ∈ O) (h0 : x ≠ 0) : O.valuation x = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff x).2 hx)
  have h1 : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := h1.symm
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).2 hx') _
    _ = O.valuation x := mul_one _

private theorem alg_hom_lem_98 {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {c : F} (h : c ≠ 0) :
    O.valuation (algebraMap F K c) = 1 :=
  aux_eq_lem_14337 (hc c) (by rw [← map_inv₀]; exact hc _) ((_root_.map_ne_zero _).2 h)

private theorem aux_lt_lem_680 {O : ValuationSubring K} {a b : K} (ha : a ∈ O)
    (hb : O.valuation b < 1) : O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 ha) _
    _ = O.valuation b := one_mul _
    _ < 1 := hb

private theorem aux_eq_lem_12406 [CharZero F] {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {r : F[X]} (hr : Squarefree r)
    (hlt : O.valuation (aeval t r) < 1) : O.valuation (aeval t (derivative r)) = 1 := by
  obtain ⟨a, b, hab⟩ : IsCoprime r (derivative r) := PerfectField.separable_iff_squarefree.2 hr
  have h1 := congrArg (aeval t) hab
  simp only [map_add, map_mul, map_one] at h1
  apply le_antisymm ((O.valuation_le_one_iff _).2 (aux_sym_5402 hc ht _))
  refine not_lt.1 fun hlt' => ?_
  have : O.valuation (aeval t a * aeval t r + aeval t b * aeval t (derivative r)) < 1 :=
    Valuation.map_add_lt _ (aux_lt_lem_680 (aux_sym_5402 hc ht a) hlt)
      (aux_lt_lem_680 (aux_sym_5402 hc ht b) hlt')
  rw [h1, map_one] at this
  exact lt_irrefl _ this

private theorem aeval_eq_of_poly_alg_hom_lem_9 {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {r Δ : F[X]} {k : ℕ} (hk : Δ ∣ r ^ k)
    (h1 : O.valuation (aeval t r) = 1) : O.valuation (aeval t Δ) = 1 := by
  obtain ⟨s, hs⟩ := hk
  have h2 := congrArg (fun p => O.valuation (aeval t p)) hs
  simp only [map_pow, map_mul, h1, one_pow] at h2
  apply le_antisymm ((O.valuation_le_one_iff _).2 (aux_sym_5402 hc ht _))
  calc (1 : O.ValueGroup) = O.valuation (aeval t Δ) * O.valuation (aeval t s) := h2
    _ ≤ O.valuation (aeval t Δ) * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (aux_sym_5402 hc ht _)) _
    _ = O.valuation (aeval t Δ) := mul_one _

private theorem mem_of_derivation_poly_lem {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hD : ∀ f ∈ O, D f ∈ O) (e i : ℕ) {f : K} (hf : f ∈ O) : derivationPolyAevalDef D t r e i f ∈ O :=
  add_mem (mul_mem (natCast_mem _ _) (mul_mem (aux_sym_5402 hc ht r) (hD f hf)))
    (mul_mem (natCast_mem _ _) (mul_mem (aux_sym_5402 hc ht _) hf))

private theorem aux_mem_lem_2781 {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hD : ∀ f ∈ O, D f ∈ O) (n M : ℕ) {f : K} (hf : f ∈ O) : derivationPolyDef_4 D t r n M f ∈ O := by
  have h_step_25329 : ∀ i m, ∀ g ∈ O, derivationPolyDef_3 D t r i m g ∈ O := by
    intro i m
    induction m with
    | zero => intro g hg; exact hg
    | succ m ih =>
      intro g hg
      exact mem_of_derivation_poly_lem hc ht hD _ _ (ih g hg)
  induction M generalizing f with
  | zero => exact hf
  | succ M ih => exact ih (h_step_25329 _ _ _ hf)

private theorem eq_of_derivation_poly_lem_11 [CharZero F] {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hr : Squarefree r) (hlt : O.valuation (aeval t r) < 1) {e₀ : ℕ} {π : K} (he₀ : 0 < e₀)
    (aux_sym_5293 : π ≠ 0) (hπ : O.valuation π < 1)
    (h_step_26621 : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (h_step_1048 : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e₀ * (aeval t (derivative r) * f)) <
        O.valuation f)
    {e i : ℕ} (hi : 0 < i) {f : K} (hf : f ∈ O) :
    O.valuation (derivationPolyAevalDef D t r e i f) = O.valuation f := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  rcases eq_or_ne f 0 with rfl | h0
  · simp [derivationPolyAevalDef]
  obtain ⟨m, hm⟩ := h_step_26621 f h0
  have hm0 : 0 ≤ m := by
    have h1 : O.valuation π ^ m ≤ 1 := hm ▸ (O.valuation_le_one_iff f).2 hf
    have h_step_7470 : 0 < O.valuation π := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 aux_sym_5293)
    exact (zpow_le_one_iff_right_of_lt_one₀ h_step_7470 hπ).1 h1
  have hu := h_step_1048 f m h0 hm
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
  have h_step_2030 : derivationPolyAevalDef D t r e i f = (e : K) * (aeval t r * D f -
      ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f)) +
      algebraMap F K ((e : F) * m' / e₀ + i) * (aeval t (derivative r) * f) := by
    simp only [derivationPolyAevalDef, map_add, map_div₀, map_mul, map_natCast]
    push_cast
    ring
  have aux_sym_6589 : O.valuation (algebraMap F K ((e : F) * m' / e₀ + i) *
      (aeval t (derivative r) * f)) = O.valuation f := by
    rw [map_mul, map_mul, alg_hom_lem_98 hc hc0, aux_eq_lem_12406 hc ht hr hlt,
      one_mul, one_mul]
  rw [h_step_2030, Valuation.map_add_eq_of_lt_right, aux_sym_6589]
  rw [aux_sym_6589, map_mul]
  calc O.valuation (e : K) * O.valuation (aeval t r * D f -
        ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f))
      ≤ 1 * O.valuation (aeval t r * D f -
        ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f)) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (natCast_mem _ _)) _
    _ < O.valuation f := by rw [one_mul]; exact hu

private theorem eq_of_derivation_poly_lem_13 [CharZero F] {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hr : Squarefree r) (hlt : O.valuation (aeval t r) < 1) {e₀ : ℕ} {π : K} (he₀ : 0 < e₀)
    (aux_sym_5293 : π ≠ 0) (hπ : O.valuation π < 1)
    (h_step_26621 : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (h_step_1048 : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e₀ * (aeval t (derivative r) * f)) <
        O.valuation f)
    (n M : ℕ) {f : K} (hf : f ∈ O) :
    O.valuation (derivationPolyDef_4 D t r n M f) = O.valuation f := by
  have h_step_25329 : ∀ i, 0 < i → ∀ m, ∀ g ∈ O, O.valuation (derivationPolyDef_3 D t r i m g) =
      O.valuation g := by
    intro i hi m
    induction m with
    | zero => intro g _; rfl
    | succ m ih =>
      intro g hg
      have h := ih g hg
      have hmem : derivationPolyDef_3 D t r i m g ∈ O :=
        (O.valuation_le_one_iff _).1 (h ▸ (O.valuation_le_one_iff _).2 hg)
      simp only [derivationPolyDef_3, Function.comp_apply]
      rw [eq_of_derivation_poly_lem_11 hc ht hr hlt he₀ aux_sym_5293 hπ h_step_26621 h_step_1048 hi hmem, h]
  induction M generalizing f with
  | zero => rfl
  | succ M ih =>
    have h := h_step_25329 (M + 1) (Nat.succ_pos M) n f hf
    have hmem : derivationPolyDef_3 D t r (M + 1) n f ∈ O :=
      (O.valuation_le_one_iff _).1 (h ▸ (O.valuation_le_one_iff _).2 hf)
    simp only [derivationPolyDef_4, Function.comp_apply]
    rw [ih hmem, h]

private theorem aeval_iff_of_derivation_poly_lem [CharZero F] (hL : derivationPolyAlgHomDef_4) {P : F[X][X]}
    {t y : K} {r : F[X]} {D : Derivation F K K} {k : ℕ} (hC : AuxNs699 F K) (hP : AuxNs6188 P t y)
    (hm : P.Monic) (hD : D t = 1) (hr : Squarefree r) (hk : P.discr ∣ r ^ k) (n M : ℕ)
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {f : K}
    (hf : f ∈ O) : derivationPolyDef_4 D t r n M f ∈ O ∧
      (derivationPolyDef_4 D t r n M f / aeval t P.discr ∈ O ↔ f / aeval t P.discr ∈ O) := by
  obtain ⟨h_step_52168, h_step_21078⟩ := hL F K P t y r D k O hC hP hm hD hr hk hc ht
  rcases eq_or_lt_of_le ((O.valuation_le_one_iff _).2 (aux_sym_5402 hc ht r)) with h1 | hlt
  · have h_step_16102 := aux_mem_lem_2781 (r := r) hc ht (h_step_52168 h1) n M hf
    have hΔ := aeval_eq_of_poly_alg_hom_lem_9 hc ht hk h1
    have aux_sym_2075 : ∀ g ∈ O, g / aeval t P.discr ∈ O := fun g hg => by
      rw [← O.valuation_le_one_iff, map_div₀, hΔ, div_one, O.valuation_le_one_iff]
      exact hg
    exact ⟨h_step_16102, ⟨fun _ => aux_sym_2075 f hf, fun _ => aux_sym_2075 _ h_step_16102⟩⟩
  · obtain ⟨e₀, π, he₀, -, aux_sym_5293, hπ, h_step_26621, -, h_step_1048⟩ := h_step_21078 hlt
    have aux_sym_6589 := eq_of_derivation_poly_lem_13 hc ht hr hlt he₀ aux_sym_5293 hπ h_step_26621 h_step_1048 n M hf
    refine ⟨(O.valuation_le_one_iff _).1 (aux_sym_6589 ▸ (O.valuation_le_one_iff _).2 hf), ?_⟩
    rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_div₀, map_div₀, aux_sym_6589]

theorem aeval_iff_of_derivation_poly_lem_2 [CharZero F] (hL : derivationPolyAlgHomDef_4) {P : F[X][X]}
    {t y : K} {r : F[X]} {D : Derivation F K K} {k : ℕ} (hC : AuxNs699 F K) (hP : AuxNs6188 P t y)
    (hm : P.Monic) (hD : D t = 1) (hr : Squarefree r) (hk : P.discr ∣ r ^ k) (n M : ℕ) {f : K}
    (hf : IsIntegral (Algebra.adjoin F {t}) f) :
    IsIntegral (Algebra.adjoin F {t}) (derivationPolyDef_4 D t r n M f) ∧
      (IsIntegral (Algebra.adjoin F {t}) (derivationPolyDef_4 D t r n M f / aeval t P.discr) ↔
        IsIntegral (Algebra.adjoin F {t}) (f / aeval t P.discr)) := by
  have hf' := alg_hom_iff_lem_23.1 hf
  refine ⟨alg_hom_iff_lem_23.2 fun O hc ht =>
    (aeval_iff_of_derivation_poly_lem hL hC hP hm hD hr hk n M hc ht (hf' O hc ht)).1, ?_⟩
  rw [alg_hom_iff_lem_23, alg_hom_iff_lem_23]
  exact forall_congr' fun O => imp_congr_right fun hc => imp_congr_right fun ht =>
    (aeval_iff_of_derivation_poly_lem hL hC hP hm hD hr hk n M hc ht (hf' O hc ht)).2

end AuxNs3019.AuxNs6255.ValuationDerivationNs3
