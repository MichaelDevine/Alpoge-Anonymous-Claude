module
public import Proofs.NumberField.NumberFieldValuationMvpoly14
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq11
public import Proofs.Matrix.MatrixZmodPrimeEq17
public import Proofs.Complex.ComplexFinsetCard
import Proofs.Matrix.MatrixZmodPrime18
import Proofs.PowerSeries.PowerSeriesMatrixRingHom
import Proofs.PowerSeries.PowerSeriesSubringZmod
import Proofs.MvPolynomial.MvpolyPolySubmodule36
import Proofs.Matrix.MatrixZmodCard
import Proofs.General.AuxLemmas1021
import Proofs.Topology.ComplexFilter4
import Proofs.Topology.ComplexFilter2
import Proofs.Matrix.MatrixComplexFilterEqZero
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section AuxStruct299

private theorem aux_lem_13336 : mvpolyPolyRingHomDef :=
  aux_lem_20579 aux_lem_1193

private theorem aux_lem_13505 : auxDef_3268 := aux_lem_19774.2.2.2

private lemma aux_eq_lem_2662 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma zmod_eq_lem_264 {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← aux_eq_lem_2662, mul_inv_cancel]
  simp

private lemma zmod_eq_lem_120 {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← aux_eq_lem_2662, inv_mul_cancel]
  simp

private lemma zmod_ne_zero_lem_19 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ b ≠ 0 := by
  intro h
  apply hb
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, zmod_eq_lem_120, one_mulVec, mulVec_zero] using this

private lemma zmod_eq_of_prime_lem_4 (k : Fin 3) {p : ℕ} [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 2 → ZMod p) (τ : ℍ) :
    zmodComplexDef_17 k p b (g • τ) = zmodComplexDef_17 k p ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ := by
  have h := aux_lem_15322 k p g ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ b) τ
  rwa [mulVec_mulVec, zmod_eq_lem_264, one_mulVec] at h

end AuxStruct299

section h_step_38747

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma aux_iff_lem_1759 (x : L) : 0 ≤ aux_sym_7900 w x ↔ w.valuation L x ≤ 1 := by
  unfold aux_sym_7900
  by_cases hx : w.valuation L x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma aux_iff_lem_1546 {x : L} (hx : x ≠ 0) : 0 < aux_sym_7900 w x ↔ w.valuation L x < 1 := by
  have aux_sym_8036 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold aux_sym_7900
  rw [neg_pos, WithZero.log_lt_iff_lt_exp aux_sym_8036, WithZero.exp_zero]

private lemma aux_eq_lem_12369 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma aux_sym_5099 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (n : 𝓞 L)

theorem aux_eq_lem_1713 {p : ℕ} (hp : p ≠ 0) (h_step_33581 : aux_sym_7900 w (6 * p : L) = 0) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have aux_sym_8036 : w.valuation L (6 * p : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp))
  have aux_sym_10106 : w.valuation L (6 * p : L) = 1 := by
    unfold aux_sym_7900 at h_step_33581
    rw [← WithZero.exp_log aux_sym_8036, neg_eq_zero.1 h_step_33581, WithZero.exp_zero]
  have h2 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast aux_sym_5099 w 2
  have h3 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast aux_sym_5099 w 3
  have h_step_25092 : w.valuation L (3 * p : L) ≤ 1 := by exact_mod_cast aux_sym_5099 w (3 * p)
  have h2' : w.valuation L (2 : L) = 1 :=
    aux_eq_lem_12369 h2 h_step_25092 (by rw [← map_mul, show (2 : L) * (3 * p) = 6 * p by ring, aux_sym_10106])
  have h_step_40532 : w.valuation L (3 * p : L) = 1 :=
    aux_eq_lem_12369 h_step_25092 h2 (by rw [← map_mul, show (3 * p : L) * 2 = 6 * p by ring, aux_sym_10106])
  rw [map_mul] at h_step_40532
  exact ⟨h2', aux_eq_lem_12369 h3 (aux_sym_5099 w p) h_step_40532,
    aux_eq_lem_12369 (aux_sym_5099 w p) h3 (by rw [mul_comm]; exact h_step_40532)⟩

end h_step_38747

theorem le_of_prime_complex_lem_2 {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ}
    {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} [Fact p.Prime] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    aux_sym_540 p ≤ (w.valuation L).integer.map ι := by
  unfold aux_sym_540
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hι := hζ.map_of_injective ι.injective
  have aux_sym_5406 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one aux_sym_5406
  refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
  change w.valuation L (ζ ^ i) ≤ 1
  rw [map_pow]
  refine pow_le_one' (not_lt.1 fun h => ?_) _
  have h1 := one_lt_pow' h (Fact.out : p.Prime).ne_zero
  rw [← map_pow, hζ.pow_eq_one, map_one] at h1
  exact lt_irrefl _ h1

section AuxNs652

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v' : Valuation K ℝ≥0}

private lemma aux_iff_lem_810 (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [aux_sym_9549 x hx, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos, aux_iff_lem_1759]

private lemma aux_iff_lem_980 (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v') (x : L) :
    v' ⟨ι x, hK x⟩ < 1 ↔ w.valuation L x < 1 := by
  by_cases hx : x = 0
  · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx])
    rw [e]
    simp [hx]
  · rw [aux_sym_9549 x hx, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos, aux_iff_lem_1546 w hx]

private lemma aux_eq_lem_10202 (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v') {x : L} (hx : w.valuation L x = 1) :
    v' ⟨ι x, hK x⟩ = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [aux_sym_9549 x hx0]
  simp [aux_sym_7900, hx]

private lemma of_prime_lem_24 (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v') {p : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) : ∀ z ∈ aux_sym_540 p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (le_of_prime_complex_lem_2 (ι := ι) (w := w) hζ hz)
  exact ⟨hK y, (aux_iff_lem_810 aux_sym_9549 y).2 hy⟩

private lemma eq_of_prime_lem_53 (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v') {p : ℕ} [Fact p.Prime]
    (h_step_33581 : aux_sym_7900 w (6 * p : L) = 0) (k : Fin 3) : v' (aux_sym_3180 k p : K) = 1 := by
  obtain ⟨h2, h3, hp⟩ := aux_eq_lem_1713 w (Fact.out : p.Prime).ne_zero h_step_33581
  have h12 : w.valuation L (12 : L) = 1 := by
    rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, h2, h3]
    simp
  have hm : w.valuation L (aux_sym_3180 k p : L) = 1 := by
    simp [aux_sym_3180, h12, hp]
  have e : (aux_sym_3180 k p : K) = ⟨ι (aux_sym_3180 k p : L), hK _⟩ :=
    Subtype.ext (by simp)
  rw [e]
  exact aux_eq_lem_10202 aux_sym_9549 hm

end AuxNs652

variable {L : Type} [Field L] [NumberField L]

theorem valuation_subfield_eq_zero_of_ring_hom_lem_2 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), numberFieldValuationRingHomDef ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → subfieldZmodComplexDef K p c := by
  have h_step_18403 := aux_lem_30211 aux_lem_13336 aux_lem_7194
  obtain ⟨S₀, h_step_11691, h_step_30206, h_step_511⟩ := zmod_complex_mem_of_prime_lem aux_lem_15322
    aux_lem_29546 h_step_18403 aux_lem_13336 aux_lem_33229 aux_lem_13505 p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, h_step_32444, h_step_47173⟩ := zmod_complex_mem_of_prime_lem aux_lem_15322
    aux_lem_29546 h_step_18403 aux_lem_13336 aux_lem_33229 aux_lem_13505 p (c := 1728)
    (Or.inr rfl)
  have h_step_49188 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [h_step_30206 s hs, h_step_32444 s hs]
  obtain ⟨K, hK, v', hSK, aux_sym_9549⟩ := valuation_subfield_mem_of_number_field_lem ι w (S₀ ∪ S₁) (h_step_11691.union hS₁) h_step_49188
  refine ⟨K, hK, v', aux_sym_9549, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (h_step_511 γ k a b).1), hSK (Set.mem_union_left _ (h_step_511 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (h_step_47173 γ k a b).1),
      hSK (Set.mem_union_right _ (h_step_47173 γ k a b).2)⟩

variable {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} {w : HeightOneSpectrum (𝓞 L)} {τ : ℍ} {aux_sym_3518 : L}
  {ξ : Fin 3 → (Fin 2 → ZMod p) → L}

theorem le_of_zmod_lem_50 (hζ : IsPrimitiveRoot ζ p) (h_step_33581 : aux_sym_7900 w (6 * p : L) = 0)
    (h_step_34390 : ι aux_sym_3518 = aux_sym_10519 τ) (h_step_26083 : w.valuation L aux_sym_3518 ≤ 1) (hξ : ∀ k b, ι (ξ k b) = zmodComplexDef_17 k p b τ)
    (k : Fin 3) {b : Fin 2 → ZMod p} (hb : b ≠ 0) : w.valuation L (ξ k b) ≤ 1 := by
  obtain ⟨K, hK, v', aux_sym_9549, -⟩ := valuation_subfield_eq_zero_of_ring_hom_lem_2 ι w p
  have h₁ : ∀ b, zmodComplexDef_17 k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, zmodComplexDef_17 k p b (g • τ) ∈ K := fun g b => by
    rw [zmod_eq_of_prime_lem_4]
    exact h₁ _
  have hj : aux_sym_10519 τ ∈ K := by
    rw [← h_step_34390]
    exact hK _
  have aux_sym_6589 : v' ⟨_, hj⟩ ≤ 1 := by
    have e : (⟨_, hj⟩ : K) = ⟨ι aux_sym_3518, hK aux_sym_3518⟩ := Subtype.ext h_step_34390.symm
    rw [e]
    exact (aux_iff_lem_810 aux_sym_9549 aux_sym_3518).2 h_step_26083
  obtain ⟨g, hg⟩ := zmod_ne_zero_of_valuation_subfield_lem aux_lem_15322 aux_lem_29546 aux_lem_13336 k K v'
    (of_prime_lem_24 aux_sym_9549 hζ) (eq_of_prime_lem_53 aux_sym_9549 h_step_33581 k) h₁ h₀ hj hj aux_sym_6589 aux_sym_6589 (by simp)
  have h := (hg _ (zmod_ne_zero_lem_19 g hb)).1
  have e : (⟨_, h₀ g _⟩ : K) = ⟨ι (ξ k b), hK _⟩ :=
    Subtype.ext (by
      change zmodComplexDef_17 k p _ (g • τ) = ι (ξ k b)
      rw [hξ]
      exact aux_lem_15322 k p g b τ)
  rw [e] at h
  exact (aux_iff_lem_810 aux_sym_9549 _).1 h

private lemma aux_eq_lem_16248 {c : ℕ} (hc : c = 0 ∨ c = 1728) : aux_sym_10519 (complexDef_102 c) = c := by
  rcases hc with rfl | rfl
  · rw [aux_eq_lem_6244, aux_eq_zero_lem_29, Nat.cast_zero]
  · have e : complexDef_102 1728 = UpperHalfPlane.I := by simp [complexDef_102]
    rw [e, aux_eq_lem_5386, Nat.cast_ofNat]

private lemma aux_le_lem_4310 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, h_step_30683, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, h_step_30683.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

theorem zmod_eq_of_matrix_ring_hom_lem (hp : 7 ≤ p) (hζ : IsPrimitiveRoot ζ p)
    (h_step_33581 : aux_sym_7900 w (6 * p : L) = 0) (h_step_34390 : ι aux_sym_3518 = aux_sym_10519 τ) (hξ : ∀ k b, ι (ξ k b) = zmodComplexDef_17 k p b τ)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (aux_sym_3518 - c) < 1) {σ : L →+* L}
    (hσ : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_step_44372 : ∀ k b, σ (ξ k b) = ξ k (M *ᵥ b))
    (hM : ∀ b, b ≠ 0 → M *ᵥ b ≠ 0) :
    ∃ g U : SL(2, ℤ), U ∈ finsetDef_139 c ∧ M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨K, hK, v', aux_sym_9549, h_step_10676⟩ := valuation_subfield_eq_zero_of_ring_hom_lem_2 ι w p
  have h_step_828 := h_step_10676 c hc
  set k := auxDef_13531 c with hk
  set τ₀ := complexDef_102 c with h_step_13602
  have h_step_49293 : aux_sym_10519 τ₀ = c := aux_eq_lem_16248 hc
  have h₁ : ∀ b, zmodComplexDef_17 k p b τ ∈ K := fun b => by
    rw [← hξ]
    exact hK _
  have h₀ : ∀ (g : SL(2, ℤ)) b, zmodComplexDef_17 k p b (g • τ₀) ∈ K := fun g b => (h_step_828 g k b b).1
  have hj₁ : aux_sym_10519 τ ∈ K := by
    rw [← h_step_34390]
    exact hK _
  have aux_sym_1391 : aux_sym_10519 τ₀ ∈ K := by
    rw [h_step_49293, ← map_natCast ι c]
    exact hK _
  have h_step_19795 : w.valuation L (c : L) ≤ 1 := aux_sym_5099 w c
  have h_step_26083 : w.valuation L aux_sym_3518 ≤ 1 := by
    have e : aux_sym_3518 = (aux_sym_3518 - c) + c := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hjc.le h_step_19795)
  have hv₁ : v' ⟨_, hj₁⟩ ≤ 1 := by
    have e : (⟨_, hj₁⟩ : K) = ⟨ι aux_sym_3518, hK aux_sym_3518⟩ := Subtype.ext h_step_34390.symm
    rw [e]
    exact (aux_iff_lem_810 aux_sym_9549 _).2 h_step_26083
  have hv₀ : v' ⟨_, aux_sym_1391⟩ ≤ 1 := by
    have e : (⟨_, aux_sym_1391⟩ : K) = ⟨ι (c : L), hK _⟩ := Subtype.ext (by simp [h_step_49293])
    rw [e]
    exact (aux_iff_lem_810 aux_sym_9549 _).2 h_step_19795
  have hd : v' (⟨_, hj₁⟩ - ⟨_, aux_sym_1391⟩) < 1 := by
    have e : (⟨_, hj₁⟩ - ⟨_, aux_sym_1391⟩ : K) = ⟨ι (aux_sym_3518 - c), hK _⟩ :=
      Subtype.ext (by simp [h_step_34390, h_step_49293])
    rw [e]
    exact (aux_iff_lem_980 aux_sym_9549 _).2 hjc
  obtain ⟨g, hg⟩ := zmod_ne_zero_of_valuation_subfield_lem aux_lem_15322 aux_lem_29546 aux_lem_13336 k K v'
    (of_prime_lem_24 aux_sym_9549 hζ) (eq_of_prime_lem_53 aux_sym_9549 h_step_33581 k) h₁ h₀ hj₁ aux_sym_1391 hv₁ hv₀ hd
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set aux_sym_5294 : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with h_step_28050
  have h_step_7300 : G * aux_sym_5294 = 1 := zmod_eq_lem_264 g
  have h_step_26510 : ∀ b, b ≠ 0 → aux_sym_5294 *ᵥ b ≠ 0 := fun b hb => zmod_ne_zero_lem_19 g⁻¹ hb
  have h_step_25479 : ∀ b, zmodComplexDef_17 k p b (g • τ₀) = zmodComplexDef_17 k p (aux_sym_5294 *ᵥ b) τ₀ :=
    fun b => zmod_eq_of_prime_lem_4 k g b τ₀
  have hint : ∀ b, b ≠ 0 → w.valuation L (ξ k b) ≤ 1 := by
    intro b hb
    obtain ⟨hle, hlt⟩ := hg b hb
    have e : (⟨ι (ξ k b), hK _⟩ : K) = (⟨_, h₁ b⟩ - ⟨_, h₀ g b⟩) + ⟨_, h₀ g b⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hξ k b)
    have h1 : v' ⟨ι (ξ k b), hK _⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    exact (aux_iff_lem_810 aux_sym_9549 _).1 h1
  have h_step_18966 : ∀ a, a ≠ 0 → v' (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) < 1 := by
    intro a ha
    have e : (⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩ : K) = ⟨ι (ξ k (M *ᵥ a) - ξ k a), hK _⟩ :=
      Subtype.ext (by simp [hξ])
    rw [e, aux_iff_lem_980 aux_sym_9549]
    have := hσ _ (hint a ha)
    rwa [h_step_44372] at this
  have h_step_14477 : v' ((6 * p : ℕ) : K) = 1 := by
    obtain ⟨h2, h3, h_step_38512⟩ := aux_eq_lem_1713 w hp0 h_step_33581
    have hw : w.valuation L ((6 * p : ℕ) : L) = 1 := by
      push_cast
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, map_mul, h2, h3, h_step_38512]
      simp
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    rw [e]
    exact aux_eq_lem_10202 aux_sym_9549 hw
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ finsetDef_139 c,
      aux_sym_5294 *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (aux_sym_5294 *ᵥ a) := by
    intro a ha
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨hne', m, hy⟩ := complex_ne_of_matrix_zmod_lem_3 aux_lem_1193
      (h_step_26510 a ha) (h_step_26510 _ (hM a ha)) aux_sym_8036
    obtain ⟨-, h_step_7099⟩ := hg a ha
    obtain ⟨-, h_step_26711⟩ := hg (M *ᵥ a) (hM a ha)
    rw [← h_step_25479, ← h_step_25479] at hne' hy
    set D : K := ⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₀ g a⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have h_step_48656 : v' D < 1 := by
      have e : D = (⟨_, h₀ g (M *ᵥ a)⟩ - ⟨_, h₁ (M *ᵥ a)⟩) +
          ((⟨_, h₁ (M *ᵥ a)⟩ - ⟨_, h₁ a⟩) + (⟨_, h₁ a⟩ - ⟨_, h₀ g a⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (h_step_18966 a ha) h_step_7099)
      rw [Valuation.map_sub_swap]
      exact h_step_26711
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have h_step_43800 : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (zmodComplexDef_17 k p (M *ᵥ a) (g • τ₀) - zmodComplexDef_17 k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have h_step_36684 : v' Y ≤ 1 :=
      aux_le_lem_4310 v' (of_prime_lem_24 aux_sym_9549 hζ) Y.2 (by rw [h_step_43800]; exact hy)
    have h_step_12743 : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have aux_sym_1515 := congrArg v' h_step_12743
    rw [map_mul, map_pow, h_step_14477, one_pow] at aux_sym_1515
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left h_step_36684 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne aux_sym_1515
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * aux_sym_5294 := by
    intro U
    rw [aux_eq_lem_2662, aux_eq_lem_2662]
  set μ := (finsetDef_139 c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (card_le_lem_240 c)
  obtain ⟨U', h_step_4645, hMU⟩ := aux_lem_8941 p μ M 1 hp hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (aux_mem_lem_1014 c), by simp [ha]⟩
    · obtain ⟨U, hU, h_step_36029⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← h_step_36029, mulVec_mulVec, h_step_7300,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h_step_4645
  exact ⟨g, U, hU, by rw [hMU, Matrix.mul_one]⟩

end AuxNs3019.AuxNs273
