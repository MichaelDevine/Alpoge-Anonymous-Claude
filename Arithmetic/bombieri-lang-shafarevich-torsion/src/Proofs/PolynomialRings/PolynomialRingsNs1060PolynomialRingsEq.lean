import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.WittSubspace.PolynomialRingsNs410TensorLiouville6Part2
import Proofs.CoreArithmetic.TMatrixLinearNs1474
import Proofs.WittSubspace.TWittSubspace234

namespace SchemesCurvesNs286.T.PolynomialRingsNs1060

open Matrix MvPolynomial CoreArithmeticNs1168.K PolynomialRingsNs410
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : PolynomialRingsStruct384 (Fin g) → k}

open PolynomialRingsNs458 in
theorem polynomial_rings_eq_lem_4366 (h : PolynomialRingsNs1700 r e θ) {m : ℕ} (m0 : m ≠ 0) (a : PolynomialRingsStruct384 (Fin g)) {l} (hl : l ∈ MatrixLinearNs2444 (Fin g)) :
    polynomialRingsDef_1212 m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + IsMatrixSumEqPred2 a l)) • polynomialRingsDef_1212 m e θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * polynomialRingsDef_94 _ (polynomialRingsDef_1072 b) l = z := by
    obtain ⟨w, rfl⟩ := polynomial_rings_iff_lem_140.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, polynomial_rings_eq_lem_6162 m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← polynomial_rings_eq_lem_4414, IsMatrixSumEqPred2, IsPolynomialRingsIffPred36, dotProduct]⟩
  rw [Pi.smul_apply, polynomialRingsDef_1212, polynomialRingsDef_1212, smul_add, add_right_comm, h.convex_measure_exists_lem_240 _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)), ← polynomial_rings_eq_lem_2226 h z, ← h.add,
    ← hz]
  congr 2
  simp only [polynomial_rings_eq_lem_4414, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem polynomial_rings_eq_lem_6066 {T I : Type} [AddCommGroup T] {x : T → I → k} (h : MvpolyPolyWeightedHomogStruct8 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, WittSubspaceNs1148.tensorLiouvilleDef_6 h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev ArtinGaloisNs1780 : AddSubgroup ℚ := AddSubgroup.zmultiples 1

theorem polynomial_rings_iff_lem_412 {t : ℚ} : t ∈ ArtinGaloisNs1780 ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

theorem polynomial_rings_iff_lem_140 {a : PolynomialRingsStruct384 (Fin g)} : a ∈ MatrixLinearNs2444 (Fin g) ↔ (∀ i, a.1 i ∈ ArtinGaloisNs1780) ∧ ∀ i, a.2 i ∈ ArtinGaloisNs1780 := by
  simp only [MatrixLinearNs2444, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

theorem polynomial_rings_eq_lem_2782 {u v : Fin g → ℚ} (hu : ∀ i, u i ∈ ArtinGaloisNs1780) (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ ArtinGaloisNs1780) : u ⬝ᵥ v ∈ ArtinGaloisNs1780 :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := polynomial_rings_iff_lem_412.1 (hu i)
    obtain ⟨y, hy⟩ := polynomial_rings_iff_lem_412.1 (core_arithmetic_eq_lem_15176 i)
    exact polynomial_rings_iff_lem_412.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

theorem polynomial_rings_eq_lem_4696 {a b : PolynomialRingsStruct384 (Fin g)} (ha : a ∈ MatrixLinearNs2444 (Fin g)) (hb : b ∈ MatrixLinearNs2444 (Fin g)) : IsMatrixSumEqPred2 a b ∈ ArtinGaloisNs1780 :=
  sub_mem (polynomial_rings_eq_lem_2782 (polynomial_rings_iff_lem_140.1 ha).1 (polynomial_rings_iff_lem_140.1 hb).2) (polynomial_rings_eq_lem_2782 (polynomial_rings_iff_lem_140.1 ha).2 (polynomial_rings_iff_lem_140.1 hb).1)

theorem polynomial_rings_mem_lem_464 {a : PolynomialRingsStruct384 (Fin g)} (h : ∀ w ∈ MatrixLinearNs2444 (Fin g), IsMatrixSumEqPred2 w a ∈ ArtinGaloisNs1780) : a ∈ MatrixLinearNs2444 (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ ArtinGaloisNs1780 := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine polynomial_rings_iff_lem_140.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [IsMatrixSumEqPred2] using h (0, Pi.single i 1) (polynomial_rings_iff_lem_140.2 ⟨fun _ => zero_mem _, s i⟩)
  · simpa [IsMatrixSumEqPred2] using h (Pi.single i 1, 0) (polynomial_rings_iff_lem_140.2 ⟨s i, fun _ => zero_mem _⟩)

theorem polynomial_rings_eq_lem_1396 (t : ℚ) (a b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 (t • a) b = t * IsMatrixSumEqPred2 a b := by
  simp [IsMatrixSumEqPred2, mul_sub]

theorem polynomial_rings_eq_lem_1180 (t : ℚ) (a b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 a (t • b) = t * IsMatrixSumEqPred2 a b := by
  simp [IsMatrixSumEqPred2, mul_sub]

theorem polynomial_rings_eq_lem_3264 (a a' b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 (a + a') b = IsMatrixSumEqPred2 a b + IsMatrixSumEqPred2 a' b := by
  simp only [IsMatrixSumEqPred2, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem matrix_mem_lem_162 (a b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 a b = -IsMatrixSumEqPred2 b a := by
  simp only [IsMatrixSumEqPred2, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem polynomial_rings_exists_lem_282 (b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 0 b = 0 := by simp [IsMatrixSumEqPred2]

theorem polynomial_rings_mem_lem_600 {M : ℕ} (hM : M ≠ 0) {u : PolynomialRingsStruct384 (Fin g)} (hu : M • u ∈ MatrixLinearNs2444 (Fin g)) :
    ∃ b : MatrixLinearNs1568 (Fin g) M, u - polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ ArtinGaloisNs1780 → ∃ j : Fin M, t - (j : ℚ) / M ∈ ArtinGaloisNs1780 := fun t ht => by
    obtain ⟨z, hz⟩ := polynomial_rings_iff_lem_412.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, polynomial_rings_iff_lem_412.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((polynomial_rings_iff_lem_140.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((polynomial_rings_iff_lem_140.1 hu).2 i)
  exact ⟨(b₁, b₂), polynomial_rings_iff_lem_140.2 ⟨h₁, h₂⟩⟩

section
variable (h : PolynomialRingsNs1700 r e θ)
include h

theorem supp_coeff_eq_zero_of_mvpoly_poly_lem : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem polynomial_rings_ne_zero_lem_416 (t : ℚ) : e t * e (-t) = 1 := by rw [← h.add, add_neg_cancel, supp_coeff_eq_zero_of_mvpoly_poly_lem h]

theorem convex_measure_ne_zero_lem_100 (t : ℚ) : e t ≠ 0 := left_ne_zero_of_mul_eq_one (polynomial_rings_ne_zero_lem_416 h t)

theorem abs_iff_lem_8 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [supp_coeff_eq_zero_of_mvpoly_poly_lem h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

theorem abs_iff_lem_52 (z : ℤ) (t : ℚ) : e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← abs_iff_lem_8 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := polynomial_rings_ne_zero_lem_416 h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

theorem polynomial_rings_eq_lem_2226 {t : ℚ} (ht : t ∈ ArtinGaloisNs1780) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := polynomial_rings_iff_lem_412.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, abs_iff_lem_52 h, this, one_pow]

theorem matrix_linear_prop_lem_304 (he : MatrixLinearGenNs e) {m : ℕ} (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ ArtinGaloisNs1780)
    (h₁ : e (2 * t) = 1) : t ∈ ArtinGaloisNs1780 := by
  obtain ⟨z, hz⟩ := polynomial_rings_iff_lem_412.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by rw [hz]; field_simp, abs_iff_lem_52 h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact polynomial_rings_iff_lem_412.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

theorem matrix_linear_eq_lem_192 (h₀ : (r : k) ≠ 0) (hs : CombinatoricsGraphNs422 r θ) (he : MatrixLinearGenNs e) {a : PolynomialRingsStruct384 (Fin g)}
    (ha : r • a ∈ MatrixLinearNs2444 (Fin g)) {c : k} (hc : polynomialRingsDef_1212 (r ^ 2) e θ a = c • polynomialRingsDef_1212 (r ^ 2) e θ 0) :
    a ∈ MatrixLinearNs2444 (Fin g) := by
  have abelianHeightsDef_526 : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 abelianHeightsDef_526
  have hl : r ^ 2 • a ∈ MatrixLinearNs2444 (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ MatrixLinearNs2444 (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * IsMatrixSumEqPred2 u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hs u
    obtain ⟨b, hb⟩ := polynomial_rings_mem_lem_600 (pow_ne_zero 2 abelianHeightsDef_526) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem mvpoly_poly_eq_lem_1986 r))
    have p1 := h.convex_measure_exists_lem_240 (polynomialRingsDef_1072 b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (polynomialRingsDef_1072 b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ polynomial_rings_eq_lem_4406)
    have core_arithmetic_ne_zero_lem_70 := congrFun hc b
    simp only [polynomialRingsDef_1212, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at core_arithmetic_ne_zero_lem_70
    rw [add_comm, h.convex_measure_exists_lem_240 _ _ hl, matrix_mem_lem_162 _ 0, polynomial_rings_exists_lem_282, neg_zero, supp_coeff_eq_zero_of_mvpoly_poly_lem h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at core_arithmetic_ne_zero_lem_70
    have matrix_linear_le_lem_512 : IsMatrixSumEqPred2 β (r ^ 2 • a) ∈ ArtinGaloisNs1780 := by
      have := polynomial_rings_eq_lem_4696 mvpoly_poly_eq_lem_1986 ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, polynomial_rings_eq_lem_1396, ← polynomial_rings_eq_lem_1180, Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have core_arithmetic_iff_lem_736 := polynomial_rings_eq_lem_2226 h (sub_mem (polynomial_rings_eq_lem_4696 hb hl) matrix_linear_le_lem_512)
    have matrix_linear_eq_lem_10522 : IsMatrixSumEqPred2 u (r ^ 2 • a) = IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (r ^ 2 • a) +
        (IsMatrixSumEqPred2 (u + β - polynomialRingsDef_1072 b) (r ^ 2 • a) - IsMatrixSumEqPred2 β (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← polynomial_rings_eq_lem_3264, add_sub_cancel, polynomial_rings_eq_lem_3264, add_sub_cancel_right]
    rw [matrix_linear_eq_lem_10522, mul_add, h.add, core_arithmetic_iff_lem_736, mul_one, ← core_arithmetic_ne_zero_lem_70, h.add, two_mul, h.add]
    ring
  have linear_recurrence_eq_lem_476 := key 0 (by simp)
  rw [polynomial_rings_exists_lem_282, mul_zero, supp_coeff_eq_zero_of_mvpoly_poly_lem h, mul_one] at linear_recurrence_eq_lem_476
  refine polynomial_rings_mem_lem_464 fun w hw => matrix_linear_prop_lem_304 h he h₀ ?_ ?_
  · rw [← polynomial_rings_eq_lem_1180, Nat.cast_smul_eq_nsmul]
    exact polynomial_rings_eq_lem_4696 hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← linear_recurrence_eq_lem_476, mul_eq_left₀ (convex_measure_ne_zero_lem_100 h _), polynomial_rings_eq_lem_1396, ← Nat.cast_smul_eq_nsmul ℚ, polynomial_rings_eq_lem_1180, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem polynomial_rings_eq_lem_6078 {T I : Type} [AddCommGroup T] {x : T → I → k} (h : MvpolyPolyWeightedHomogStruct8 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, polynomial_rings_eq_lem_6066 h e]
  ring

theorem inj (h : PolynomialRingsNs1700 r e θ) (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : CombinatoricsGraphNs422 r θ) (he : MatrixLinearGenNs e)
    {a : PolynomialRingsStruct384 (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ MatrixLinearNs2444 (Fin g)) {c : k}
    (hc : polynomialRingsDef_1212 (r ^ 2) e θ a = c • polynomialRingsDef_1212 (r ^ 2) e θ 0) : a ∈ MatrixLinearNs2444 (Fin g) := by
  have L := schemes_curves_prop_lem_650 h hr.two_le h₀ hs
  have convex_measure_exists_lem_240 := fun a l hl => polynomial_rings_eq_lem_4366 h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => matrix_linear_eq_lem_192 h h₀ hs he (a := a) ha (c := c) hc
  generalize polynomialRingsDef_1212 (r ^ 2) e θ = x at L convex_measure_exists_lem_240 st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => polynomial_rings_eq_lem_6078 L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := polynomial_rings_eq_lem_6066 L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have linear_recurrence_eq_lem_486 := q w w
    have linear_recurrence_eq_lem_500 := q w (y - w)
    rw [e1, sub_self] at linear_recurrence_eq_lem_486
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at linear_recurrence_eq_lem_500
    rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
  have z0 := C0 0
  have it : ∀ n : ℕ, ∃ K : k, ∀ y, x (y + n • a) = (K * (C y / C 0) ^ n) • x y := fun n => by
    induction n with
    | zero => exact ⟨1, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * C (n • a), fun y => ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm _ a, hC, hK, smul_smul, eq_div_of_mul_eq z0 (ad y _)]
      congr 1
      ring
  have tensorPower : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (convex_measure_exists_lem_240 0 _ ha))
  rw [div_self z0, one_pow, mul_one, polynomial_rings_exists_lem_282, add_zero] at K1
  have four : r ^ 4 • a ∈ MatrixLinearNs2444 (Fin g) := polynomial_rings_mem_lem_464 fun l hl => matrix_linear_prop_lem_304 h he hm (by
    rw [← polynomial_rings_eq_lem_1180, Nat.cast_smul_eq_nsmul, smul_comm]
    exact polynomial_rings_eq_lem_4696 hl (nsmul_mem ha _)) (by
    have linear_recurrence_eq_lem_486 := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (convex_measure_exists_lem_240 _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (convex_measure_ne_zero_lem_100 h _), ← tensorPower, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, polynomial_rings_eq_lem_1396, ← Nat.cast_smul_eq_nsmul ℚ, polynomial_rings_eq_lem_1180, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_500 := convex_measure_exists_lem_240 a l hl
    have linear_recurrence_eq_lem_320 := convex_measure_exists_lem_240 0 l hl
    have linear_recurrence_eq_lem_844 := hC 0
    rw [add_zero] at linear_recurrence_eq_lem_844
    rw [zero_add, polynomial_rings_exists_lem_282, add_zero] at linear_recurrence_eq_lem_320
    rw [hC, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, smul_smul, smul_smul, linear_recurrence_eq_lem_486, mul_add, h.add, matrix_mem_lem_162 a] at linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_372 : e ((r ^ 2 : ℕ) ^ 2 * IsMatrixSumEqPred2 l a) = e ((r ^ 2 : ℕ) ^ 2 * -IsMatrixSumEqPred2 l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (convex_measure_ne_zero_lem_100 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ linear_recurrence_eq_lem_500)
    have core_arithmetic_le_of_matrix_zmod_lem := polynomial_rings_ne_zero_lem_416 h ((r ^ 2 : ℕ) ^ 2 * IsMatrixSumEqPred2 l a)
    rw [← mul_neg, ← linear_recurrence_eq_lem_372, ← h.add] at core_arithmetic_le_of_matrix_zmod_lem
    rw [← core_arithmetic_le_of_matrix_zmod_lem, ← Nat.cast_smul_eq_nsmul ℚ, polynomial_rings_eq_lem_1180]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ MatrixLinearNs2444 (Fin g) → a ∈ MatrixLinearNs2444 (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end SchemesCurvesNs286.T.PolynomialRingsNs1060
