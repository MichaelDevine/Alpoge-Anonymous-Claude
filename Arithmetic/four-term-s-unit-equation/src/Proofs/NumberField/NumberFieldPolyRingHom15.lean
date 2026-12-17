import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

section h_step_46237

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem aux_lem_27567 {x : L} (aux_sym_10046 aux_sym_10146 c2 c1 c0 : L) (aux_sym_6438 : IsAlgebraic k aux_sym_10046)
    (a3 : IsAlgebraic k aux_sym_10146) (a2 : IsAlgebraic k c2) (a1 : IsAlgebraic k c1)
    (a0 : IsAlgebraic k c0) (aux_sym_8036 : aux_sym_10046 ≠ 0 ∨ aux_sym_10146 ≠ 0)
    (h : aux_sym_10046 * x ^ 4 + aux_sym_10146 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) : IsAlgebraic k x := by
  by_contra hx
  have ht : Transcendental (algebraicClosure k L) x := Transcendental.algebraicClosure hx
  let e : ∀ c : L, IsAlgebraic k c → algebraicClosure k L :=
    fun c hc => ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  let p : Polynomial (algebraicClosure k L) :=
    Polynomial.C (e aux_sym_10046 aux_sym_6438) * Polynomial.X ^ 4 + Polynomial.C (e aux_sym_10146 a3) * Polynomial.X ^ 3 +
      Polynomial.C (e c2 a2) * Polynomial.X ^ 2 + Polynomial.C (e c1 a1) * Polynomial.X +
        Polynomial.C (e c0 a0)
  have hp : Polynomial.aeval x p = 0 := by simpa [p, e] using h
  have h0 := (transcendental_iff.mp ht) p hp
  have h4 : p.coeff 4 = e aux_sym_10046 aux_sym_6438 := by simp [p]
  have h3 : p.coeff 3 = e aux_sym_10146 a3 := by simp [p]
  rw [h0, Polynomial.coeff_zero] at h4 h3
  rcases aux_sym_8036 with aux_sym_8036 | aux_sym_8036
  · exact aux_sym_8036 (congrArg Subtype.val h4).symm
  · exact aux_sym_8036 (congrArg Subtype.val h3).symm

theorem aux_lem_11487 {a : Fin 4 → L} (h : ∀ i, a i = 0) : ¬ AuxNs2755 k a := by
  rintro ⟨i, j, hij⟩
  exact hij (by rw [h i, zero_div]; exact isAlgebraic_zero)

theorem aux_lem_18528 {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i, a (σ i) ^ N = 0) : ¬ AuxNs2755 k a :=
  aux_lem_11487 fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply] at this
    exact (pow_eq_zero_iff hN.ne').mp this

theorem aux_lem_1743 {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (m : Fin 4) (hm : a (σ m) ≠ 0)
    (h : ∀ i, IsAlgebraic k (a (σ i) ^ N / a (σ m) ^ N)) : ¬ AuxNs2755 k a := by
  have h' : ∀ i, IsAlgebraic k (a i / a (σ m)) := fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply, ← div_pow] at this
    exact this.of_pow hN
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  have e : a i / a j = (a i / a (σ m)) * (a j / a (σ m))⁻¹ := by field_simp
  rw [e]
  exact (h' i).mul (h' j).inv

theorem eq_of_ring_hom_lem_117 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : Fin 4 → R) : auxDef_523 (fun i => f (u i)) = f (auxDef_523 u) := by
  simp [auxDef_523, aux_sym_3862, map_ofNat f]

theorem eq_of_ring_hom_lem_294 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : R × R) (i : Fin 4) : aux_sym_187 (f P.1, f P.2) i = f (aux_sym_187 P i) := by
  fin_cases i <;> simp [aux_sym_187, map_ofNat f]

theorem aux_lem_19990 {E : Type} [Field E] [Algebra k E] (n : ℕ) :
    IsAlgebraic k (n : E) := by
  simpa using isAlgebraic_algebraMap (R := k) (A := E) (n : k)

theorem aux_lem_10413 {E : Type} [Field E] [Algebra k E] {P : E × E}
    (h1 : IsAlgebraic k P.1) (h2 : IsAlgebraic k P.2) (i : Fin 4) :
    IsAlgebraic k (aux_sym_187 P i) := by
  have c2 : IsAlgebraic k (2 : E) := by simpa using aux_lem_19990 (k := k) (E := E) 2
  have aux_sym_10146 : IsAlgebraic k (3 : E) := by simpa using aux_lem_19990 (k := k) (E := E) 3
  have h_step_13375 : IsAlgebraic k (32 : E) := by
    simpa using aux_lem_19990 (k := k) (E := E) 32
  fin_cases i
  · exact (((h1.pow 2).add aux_sym_10146).sub (c2.mul h2)).pow 2
  · exact (((h1.pow 2).add aux_sym_10146).add (c2.mul h2)).pow 2
  · exact c2.neg.mul ((h1.add isAlgebraic_one).pow 4)
  · exact h_step_13375.neg


theorem aux_lem_17580 (n : ℕ) [n.AtLeastTwo] :
    IsAlgebraic k (OfNat.ofNat n : L) := by
  convert aux_lem_19990 (k := k) (E := L) n using 1

variable [CharZero L]

theorem aux_lem_29484 {x y w : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hw : IsAlgebraic k w) (hrel : (x ^ 2 + 3 - w) ^ 2 = 4 * y ^ 2) : IsAlgebraic k x := by
  refine aux_lem_27567 1 (-4) (6 - 2 * w) (-4) ((3 - w) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ (Or.inl one_ne_zero) (by linear_combination hrel + 4 * hxy)
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply aux_lem_17580
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem aux_lem_26307 {x y r : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hr : IsAlgebraic k r) (hrel : (1 - r) * (x ^ 2 + 3) = 2 * (1 + r) * y) :
    IsAlgebraic k x := by
  refine aux_lem_27567 ((1 - r) ^ 2) (-4 * (1 + r) ^ 2) (6 * (1 - r) ^ 2)
    (-4 * (1 + r) ^ 2) (9 * (1 - r) ^ 2 - 8 * (1 + r) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    (by linear_combination ((1 - r) * (x ^ 2 + 3) + 2 * (1 + r) * y) * hrel +
      4 * (1 + r) ^ 2 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : r = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply aux_lem_17580
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem aux_lem_12823 {x y s : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hs : IsAlgebraic k s) (hrel : ((1 - s) * x ^ 2 - 2 * s * x + (3 - s)) ^ 2 = 4 * y ^ 2) :
    IsAlgebraic k x := by
  refine aux_lem_27567 ((1 - s) ^ 2) (-4 * s * (1 - s) - 4)
    (4 * s ^ 2 + 2 * (1 - s) * (3 - s)) (-4 * s * (3 - s) - 4) ((3 - s) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ ?_ (by linear_combination hrel + 4 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : s = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply aux_lem_17580
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem aux_lem_22628 {x y : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hxt : Transcendental k x) (i j : Fin 4) (hij : i ≠ j) :
    Transcendental k (aux_sym_187 (x, y) i / aux_sym_187 (x, y) j) := by
  have hX : x + 1 ≠ 0 := fun h => hxt (by
    have : x = -1 := by linear_combination h
    rw [this]; exact isAlgebraic_one.neg)
  have aux_sym_2220 : ∀ p q : L, IsAlgebraic k (p / q) → IsAlgebraic k (q / p) := fun p q h => by
    rw [← inv_div]; exact h.inv
  have c2 : IsAlgebraic k (2 : L) := by simpa using aux_lem_19990 (k := k) (E := L) 2
  have h_step_19698 : IsAlgebraic k (16 : L) := by
    simpa using aux_lem_19990 (k := k) (E := L) 16
  have h_step_13375 : IsAlgebraic k (32 : L) := by
    simpa using aux_lem_19990 (k := k) (E := L) 32
  have p0 : aux_sym_187 (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have p1 : aux_sym_187 (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have p2 : aux_sym_187 (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have aux_sym_838 : aux_sym_187 (x, y) 3 = -32 := rfl
  have h_step_31089 : IsAlgebraic k (aux_sym_187 (x, y) 2 / aux_sym_187 (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p2, aux_sym_838] at h
    have h1 : IsAlgebraic k ((x + 1) ^ 4) := by
      have e : (x + 1) ^ 4 = 16 * (-2 * (x + 1) ^ 4 / -32) := by ring
      rw [e]; exact h_step_19698.mul h
    have e : x = (x + 1) - 1 := by ring
    rw [e]; exact (h1.of_pow (by norm_num)).sub isAlgebraic_one
  have h_step_2715 : IsAlgebraic k (aux_sym_187 (x, y) 0 / aux_sym_187 (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p0, aux_sym_838] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 - 2 * y) := by
      have e : (x ^ 2 + 3 - 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 - 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact h_step_13375.neg.mul h)
    exact aux_lem_29484 hxy hw (by ring)
  have h_step_38335 : IsAlgebraic k (aux_sym_187 (x, y) 1 / aux_sym_187 (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p1, aux_sym_838] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 + 2 * y) := by
      have e : (x ^ 2 + 3 + 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 + 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact h_step_13375.neg.mul h)
    exact aux_lem_29484 hxy hw (by ring)
  have h_step_6830 : IsAlgebraic k (aux_sym_187 (x, y) 0 / aux_sym_187 (x, y) 1) → IsAlgebraic k x := fun h => by
    rw [p0, p1, ← div_pow] at h
    by_cases hw1 : x ^ 2 + 3 + 2 * y = 0
    · exact aux_lem_29484 (w := 0) hxy isAlgebraic_zero
        (by linear_combination (x ^ 2 + 3 - 2 * y) * hw1)
    · have hr := div_mul_cancel₀ (x ^ 2 + 3 - 2 * y) hw1
      exact aux_lem_26307 hxy (h.of_pow two_pos) (by linear_combination -hr)
  have h_step_43414 : IsAlgebraic k (aux_sym_187 (x, y) 0 / aux_sym_187 (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p0, p2] at h
    set s := (x ^ 2 + 3 - 2 * y) / (x + 1) ^ 2 with h_step_18713
    have aux_sym_4074 : s ^ 2 = -2 * ((x ^ 2 + 3 - 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [h_step_18713]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 - 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine aux_lem_12823 hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [aux_sym_4074]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) + 2 * y) * hs
  have h_step_9500 : IsAlgebraic k (aux_sym_187 (x, y) 1 / aux_sym_187 (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p1, p2] at h
    set s := (x ^ 2 + 3 + 2 * y) / (x + 1) ^ 2 with h_step_18713
    have aux_sym_4074 : s ^ 2 = -2 * ((x ^ 2 + 3 + 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [h_step_18713]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 + 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine aux_lem_12823 hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [aux_sym_4074]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) - 2 * y) * hs
  intro h
  apply hxt
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h_step_6830 h | exact h_step_43414 h | exact h_step_2715 h | exact h_step_9500 h | exact h_step_38335 h | exact h_step_31089 h
    | exact h_step_6830 (aux_sym_2220 _ _ h) | exact h_step_43414 (aux_sym_2220 _ _ h) | exact h_step_2715 (aux_sym_2220 _ _ h)
    | exact h_step_9500 (aux_sym_2220 _ _ h) | exact h_step_38335 (aux_sym_2220 _ _ h) | exact h_step_31089 (aux_sym_2220 _ _ h)

end h_step_46237

theorem aux_lem_21533 : auxDef_7355 := by
  intro h_step_6471 h_step_36324 h_step_36433 k L _ _ _ _ N a hN hC hg h_step_39246 hsum h_step_19103
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨j, hj⟩ := h_step_19103
  set σ := aux_sym_71 j with hσ
  have aux_sym_6804 : 0 < N := by omega
  let b : Fin 4 → L := fun i => a (σ i) ^ N
  have h_step_16019 : ∑ i, b i = 0 := (Equiv.sum_comp σ (fun i => a i ^ N)).trans hsum
  have hbo : auxDef_523 b = 0 := hj
  let f := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap f.injective
  obtain ⟨c, hc⟩ := (h_step_6471 (AlgebraicClosure L) (fun i => f (b i))).mp
    ⟨by rw [← map_sum, h_step_16019, map_zero], by rw [eq_of_ring_hom_lem_117, hbo, map_zero]⟩
  have aux_sym_6647 : (∀ i, b i = 0) → False := fun h =>
    aux_lem_18528 aux_sym_6804 σ h h_step_39246
  have c2 : IsAlgebraic k (2 : L) := by simpa using aux_lem_19990 (k := k) (E := L) 2
  have h_step_13375 : IsAlgebraic k (32 : L) := by
    simpa using aux_lem_19990 (k := k) (E := L) 32
  rcases hc with hc | ⟨P, hP, hc⟩
  · exfalso
    have e0 : f (b 0) = c * 1 := congrFun hc 0
    have e1 : f (b 1) = c * 1 := congrFun hc 1
    have e2 : f (b 2) = c * -2 := congrFun hc 2
    have aux_sym_7858 : f (b 3) = c * 0 := congrFun hc 3
    have aux_sym_5404 : b 3 = 0 := f.injective (by rw [aux_sym_7858, mul_zero, map_zero])
    have aux_sym_8407 : b 1 = b 0 := f.injective (by rw [e1, e0])
    have aux_sym_6691 : b 2 = -2 * b 0 := f.injective (by rw [e2, map_mul, e0, map_neg, map_ofNat]; ring)
    by_cases h0 : b 0 = 0
    · apply aux_sym_6647
      intro i
      fin_cases i
      · exact h0
      · exact aux_sym_8407.trans h0
      · exact aux_sym_6691.trans (by rw [h0, mul_zero])
      · exact aux_sym_5404
    · have hm : a (σ 0) ≠ 0 := fun h => h0 (by show a (σ 0) ^ N = 0; rw [h, zero_pow aux_sym_6804.ne'])
      refine aux_lem_1743 aux_sym_6804 σ 0 hm (fun i => ?_) h_step_39246
      fin_cases i
      · show IsAlgebraic k (b 0 / b 0); rw [div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 1 / b 0); rw [aux_sym_8407, div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 2 / b 0); rw [aux_sym_6691, mul_div_assoc, div_self h0, mul_one]
        exact c2.neg
      · show IsAlgebraic k (b 3 / b 0); rw [aux_sym_5404, zero_div]; exact isAlgebraic_zero
  · have e : ∀ i, f (b i) = c * aux_sym_187 P i := fun i => congrFun hc i
    have h32 : aux_sym_187 P 3 = -32 := rfl
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact aux_sym_6647 fun i => f.injective (by rw [e i, zero_mul, map_zero])
    have h_step_52102 : b 3 ≠ 0 := by
      intro h
      have := e 3
      rw [h, map_zero, h32] at this
      exact hc0 (by linear_combination this / 32)
    have aux_sym_1236 : a (σ 3) ≠ 0 := fun h => h_step_52102 (by show a (σ 3) ^ N = 0; rw [h, zero_pow aux_sym_6804.ne'])
    let v : Fin 4 → L := fun i => -32 * b i / b 3
    have aux_sym_6589 : ∀ i, aux_sym_187 P i = f (v i) := by
      intro i
      show aux_sym_187 P i = f (-32 * b i / b 3)
      simp only [map_div₀, map_mul, map_neg, map_ofNat]
      rw [e i, e 3, h32, eq_div_iff (mul_ne_zero hc0 (by norm_num))]
      ring
    have aux_sym_8683 : ∀ i, IsAlgebraic k (v i) → IsAlgebraic k (a (σ i) ^ N / a (σ 3) ^ N) := by
      intro i h
      have e' : a (σ i) ^ N / a (σ 3) ^ N = (-32 : L)⁻¹ * v i := by
        show b i / b 3 = (-32 : L)⁻¹ * (-32 * b i / b 3)
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
      rw [e']
      exact h_step_13375.neg.inv.mul h
    obtain ⟨d, aux_sym_6653, hd⟩ := h_step_36324
    by_cases hdP : Polynomial.aeval P.1 d = 0
    · exfalso
      have h_step_45880 : IsAlgebraic ℚ P.1 := ⟨d, aux_sym_6653, hdP⟩
      have h1 : IsAlgebraic k P.1 := h_step_45880.tower_top k
      have h_step_51179 : IsAlgebraic k (2 : AlgebraicClosure L) := by
        simpa using aux_lem_19990 (k := k) (E := AlgebraicClosure L) 2
      have h2 : IsAlgebraic k P.2 := IsAlgebraic.of_pow two_pos (by
        rw [show P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 from hP]
        exact ((h1.pow 3).add h1).add h_step_51179)
      have h_step_41242 : ∀ i, IsAlgebraic k (v i) := fun i => (isAlgebraic_algebraMap_iff f.injective).mp
        (by rw [← aux_sym_6589 i]; exact aux_lem_10413 h1 h2 i)
      exact aux_lem_1743 aux_sym_6804 σ 3 aux_sym_1236 (fun i => aux_sym_8683 i (h_step_41242 i)) h_step_39246
    obtain ⟨hx, hy⟩ := hd (AlgebraicClosure L) f.fieldRange P hP hdP
      (fun i => RingHom.mem_fieldRange.mpr ⟨v i, (aux_sym_6589 i).symm⟩)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hx
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hy
    have hxy : y ^ 2 = x ^ 3 + x + 2 := f.injective (by
      simp only [map_pow, map_add, map_ofNat]
      rw [hx, hy]
      exact hP)
    have h_step_40064 : ∀ i, aux_sym_187 (x, y) i = v i := fun i => f.injective (by
      rw [← eq_of_ring_hom_lem_294, ← aux_sym_6589]
      congr 1
      exact Prod.ext hx hy)
    have hxt : Transcendental k x := fun hxa => by
      have hya : IsAlgebraic k y := IsAlgebraic.of_pow two_pos (by
        rw [hxy]; exact ((hxa.pow 3).add hxa).add c2)
      exact aux_lem_1743 aux_sym_6804 σ 3 aux_sym_1236
        (fun i => aux_sym_8683 i (h_step_40064 i ▸ aux_lem_10413 (P := (x, y)) hxa hya i)) h_step_39246
    have hX : x + 1 ≠ 0 := fun h => hxt (by
      have : x = -1 := by linear_combination h
      rw [this]; exact isAlgebraic_one.neg)
    have hz : (a (σ 2) / a (σ 3)) ^ N = (x + 1) ^ 4 / 16 := by
      rw [div_pow]
      have h2 : -2 * (x + 1) ^ 4 = -32 * b 2 / b 3 := h_step_40064 2
      change b 2 / b 3 = _
      rw [eq_div_iff h_step_52102] at h2
      rw [div_eq_div_iff h_step_52102 (by norm_num)]
      linear_combination h2 / 2
    rcases (show N = 7 ∨ N = 8 ∨ 9 ≤ N by omega) with h7 | h_step_21241 | h_step_256
    · exfalso
      have := h_step_36433 k L (x, y) ((a (σ 2) / a (σ 3)) ^ 2 / (x + 1)) (1 / 256) 1 7 hC hxy hxt
        (by norm_num) (by norm_num) (by norm_num) (by
          rw [h7] at hz
          rw [Algebra.smul_def, div_pow, ← pow_mul, show 2 * 7 = 7 * 2 by norm_num, pow_mul, hz]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat, pow_one]
          field_simp
          ring)
      omega
    · refine ⟨h_step_21241, ?_⟩
      subst h_step_21241
      intro i j hij
      have key : ∀ i' j', i' ≠ j' → Transcendental k (a (σ i') / a (σ j')) := by
        intro i' j' hij' halg
        have h_step_46257 : IsAlgebraic k (b i' / b j') := by
          have := halg.pow 8
          rwa [div_pow] at this
        have e' : b i' / b j' = aux_sym_187 (x, y) i' / aux_sym_187 (x, y) j' := by
          rw [h_step_40064, h_step_40064]
          show b i' / b j' = (-32 * b i' / b 3) / (-32 * b j' / b 3)
          rw [div_div_div_cancel_right₀ h_step_52102, mul_div_mul_left _ _ (by norm_num : (-32 : L) ≠ 0)]
        exact aux_lem_22628 hxy hxt i' j' hij' (e' ▸ h_step_46257)
      have := key (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))
      simpa using this
    · exfalso
      have := h_step_36433 k L (x, y) (a (σ 2) / a (σ 3)) (1 / 16) 4 N hC hxy hxt
        (by norm_num) (by norm_num) (by omega) (by
          rw [hz, Algebra.smul_def]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat]
          ring)
      omega

end aux_sym_5167.AuxNs2095
