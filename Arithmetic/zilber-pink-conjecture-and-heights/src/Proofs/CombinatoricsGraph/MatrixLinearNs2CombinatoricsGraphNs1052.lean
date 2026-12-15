import Proofs.CoreArithmetic.MatrixLinearNs2PolynomialRingsNs1660
import Proofs.CoreArithmetic.MatrixLinearNs1452InjTypeclass
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

variable {w w' : coreArithmeticDef_664 l}
variable (H Λ) in
def CombinatoricsGraphNs1052 (w : coreArithmeticDef_664 l) : Prop := ∃ ω ∈ coreArithmeticDef_392 H Λ, ∀ v, w v = ω v
theorem CombinatoricsGraphNs1052.mvpoly_poly_eq_lem : CombinatoricsGraphNs1052 H Λ (.refl _) := ⟨1, one_mem _, fun _ => rfl⟩
theorem CombinatoricsGraphNs1052.mul (h : CombinatoricsGraphNs1052 H Λ w) (h' : CombinatoricsGraphNs1052 H Λ w') : CombinatoricsGraphNs1052 H Λ (w'.trans w) :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem a c, fun v => by rw [AddEquiv.trans_apply, b, d]; rfl⟩
theorem CombinatoricsGraphNs1052.core_arithmetic_eq_lem_90 (h : CombinatoricsGraphNs1052 H Λ w) : CombinatoricsGraphNs1052 H Λ w.symm :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := core_arithmetic_le_lem_4800 a
  ⟨ω, c, fun v => w.symm_apply_eq.2 (by rw [b]; exact (LinearMap.congr_fun d v).symm)⟩
variable (H Λ A) in
def CombinatoricsGraphNs300 : Set (CoreArithmeticNs1920 n R) := {g | g ∈ G H Λ A ∧ ∃ w, CombinatoricsGraphNs4 H w g ∧ CombinatoricsGraphNs1052 H Λ w}
theorem CombinatoricsGraphNs300.mul (h : g ∈ CombinatoricsGraphNs300 H Λ A) (h' : g' ∈ CombinatoricsGraphNs300 H Λ A) : g * g' ∈ CombinatoricsGraphNs300 H Λ A :=
  let ⟨a, _, b, b'⟩ := h; let ⟨c, _, d, d'⟩ := h'; ⟨mul_mem a c, _, b.mul d, b'.mul d'⟩
theorem CombinatoricsGraphNs300.tor (h : g ∈ T H A) : g ∈ CombinatoricsGraphNs300 H Λ A := ⟨matrix_linear_ne_zero_lem_222 h, _, core_arithmetic_eq_lem_3398 h, .mvpoly_poly_eq_lem⟩
theorem CombinatoricsGraphNs300.core_arithmetic_eq_lem_90 (γ : ArtinGaloisNs636 H R) (h : g ∈ CombinatoricsGraphNs300 H Λ A) : ∃ g' ∈ CombinatoricsGraphNs300 H Λ A, g * g' = 1 :=
  let ⟨a, _, b, b'⟩ := h; let ⟨g', c, d⟩ := matrix_linear_exists_lem_162 γ a; ⟨g', ⟨c, _, b.core_arithmetic_eq_lem_90 d, b'.core_arithmetic_eq_lem_90⟩, d⟩
theorem CombinatoricsGraphNs300.N [Nontrivial R] (γ : ArtinGaloisNs636 H R) (h : g ∈ CombinatoricsGraphNs300 H Λ A) : g ∈ N H Λ A :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.suppSumDef hj e⟩⟩
theorem det_eq_lem_278 (γ : ArtinGaloisNs636 H R) (hm : IsUnit (m : R)) : ∃ p : R, 2 * p = m ∧ IsUnit p :=
  ⟨Ring.inverse 2 * m, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul hm⟩
theorem CoreArithmeticNs654.combinatorics_graph_exists_lem_224 (γ : CoreArithmeticNs654 H R) (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ p : R, IsUnit p ∧ ∀ a ∈ A, ∀ b ∈ A,
    p * b * a = -1 → ∃ s ∈ CombinatoricsGraphNs300 H Λ A, x H i a = x H j (-b) * s * x H j (-b) := by
  have hj := matrix_linear_ne_zero_lem_768 e hi
  obtain ⟨m, ν, c, hm⟩ := γ.artin_galois_exists_lem_268 j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := det_eq_lem_278 γ.toArtinGaloisNs636 hm
  refine ⟨p, up, fun a ha b hb f => ⟨_, ⟨mul_mem (mul_mem (matrix_linear_le_lem_2054 hj (artin_galois_mem_lem_760 e h) hb) (matrix_linear_le_lem_2054 hi h ha)) (matrix_linear_le_lem_2054 hj (artin_galois_mem_lem_760 e h) hb), _,
    core_arithmetic_prop_lem_1438 γ.toArtinGaloisNs636 c hp f, _, core_arithmetic_le_lem_3198 c (artin_galois_mem_lem_760 e h), fun _ => rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, matrix_linear_eq_lem_7682 γ.toArtinGaloisNs636 hj, mul_one, ← mul_assoc, mul_eq_one_comm.1 (matrix_linear_eq_lem_7682 γ.toArtinGaloisNs636 hj b), one_mul]
theorem CombinatoricsGraphNs4.pass [Nontrivial R] (γ : ArtinGaloisNs636 H R) (hg : g ∈ G H Λ A) (h : CombinatoricsGraphNs4 H w g) (hi : H.wt i ≠ 0) (k : H.wt i ∈ Λ) :
    ∃ i' c, H.wt i' = w.symm (H.wt i) ∧ H.wt i' ≠ 0 ∧ H.wt i' ∈ Λ ∧ ∀ a, x H i a * g = g * x H i' (c * a) := by
  obtain ⟨g', g1, e⟩ := matrix_linear_exists_lem_162 γ hg
  obtain ⟨i', e1, e2⟩ := (h.core_arithmetic_eq_lem_90 e).ex γ g1 i
  refine ⟨i', g' i' i, e1, e1 ▸ (map_ne_zero_iff _ w.symm.injective).2 hi, by simpa using add_mem e2 k, fun a => ?_⟩
  rw [← one_mul (x H i a), ← e, mul_assoc g, (h.core_arithmetic_eq_lem_90 e).conj (matrix_linear_mem_lem_466 γ g1) hi e1, mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]
theorem matrix_eq_zero_lem_214 (γ : ArtinGaloisNs636 H R) (h : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (v) : MatrixLinearNs342 H R v * g * MatrixLinearNs342 H R v = MatrixLinearNs342 H R v := Matrix.ext fun a b => by
  rw [MatrixLinearNs342, mul_diagonal, diagonal_mul, diagonal_apply]
  by_cases f : H.wt a = H.wt b
  · rw [sub_eq_zero.1 (show g a b - (1 : CoreArithmeticNs1920 n R) a b = 0 from ((core_arithmetic_iff_lem_422 γ).1 h).2 a b fun z => matrix_linear_ne_zero_lem_148 z (sub_eq_zero.2 f)), one_apply, ← f]
    split_ifs <;> simp
  · rw [if_neg fun z : a = b => f (by rw [z])]
    split_ifs with p q
    exacts [(f (p.trans q.symm)).elim, mul_zero _, by simp, by simp]
theorem combinatorics_graph_lt_lem_458 (v) : MatrixLinearNs342 H R v * MatrixLinearNs342 H R v = MatrixLinearNs342 H R v := by
  rw [MatrixLinearNs342, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem cont_eq_zero_lem {P Q u u' : CoreArithmeticNs1920 n R} (h1 : g * Q = P * g * Q) (h2 : P * g' = g' * Q) (h3 : P * u * P = P) (h4 : Q * u' * Q = Q)
    (e : u * g = g' * u') : g * Q = g' * Q :=
  calc g * Q = P * u * P * g * Q := by rw [h3, ← h1]
    _ = P * u * (P * g * Q) := by simp only [mul_assoc]
    _ = P * (u * g) * Q := by rw [← h1]; simp only [mul_assoc]
    _ = g' * (Q * u' * Q) := by rw [e, ← mul_assoc, h2]; simp only [mul_assoc]
    _ = g' * Q := by rw [h4]
theorem CoreArithmeticNs654.polynomial_rings_exists_lem (γ : CoreArithmeticNs654 H R) (h : MatrixLinearNs2814 H.L g) (e : g * MatrixLinearNs342 H R 0 = MatrixLinearNs342 H R 0) : g ∈ PolynomialRingsNs1658 H R {0} := fun a b f => by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (show H.wt a - H.wt b ≠ 0 from f)
  obtain ⟨z, hz⟩ := γ.toArtinGaloisNs636.tot_deg_ne_zero_lem_2 (core_arithmetic_eq_zero_lem_442 (Pi.single k 1))
  have z0 : MatrixLinearNs342 H R 0 *ᵥ z = z := funext fun s => by
    rw [MatrixLinearNs342, mulVec_diagonal]
    split_ifs with p
    exacts [one_mul _, by rw [γ.toArtinGaloisNs636.coreArithmeticDef_100 (S := {0}) (y := z) (hz ▸ core_arithmetic_mem_lem_682 _) p, mul_zero]]
  have matrix_linear_mem_lem_1776 : g *ᵥ z = z := by rw [← z0, mulVec_mulVec, e]
  have := h z
  rw [matrix_linear_mem_lem_1776, ← hz] at this
  have := artinGaloisDef_934 this a b
  rw [matrix_linear_le_lem_12, mul_diagonal, diagonal_mul, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  exact (γ.sep a b k hk).mul_right_eq_zero.1 (by push_cast; linear_combination -this)
theorem CombinatoricsGraphNs4.matrix_linear_le_lem_378 (h : CombinatoricsGraphNs4 H w g) (v) : g * MatrixLinearNs342 H R v = MatrixLinearNs342 H R (w v) * g * MatrixLinearNs342 H R v := by rw [h.idealSumDef, mul_assoc, combinatorics_graph_lt_lem_458]
theorem CoreArithmeticNs654.statement_type_bridge (γ : CoreArithmeticNs654 H R) (hm : MatrixLinearNs2814 H.L g) (h0 : g * MatrixLinearNs342 H R 0 = MatrixLinearNs342 H R 0 * g * MatrixLinearNs342 H R 0) (hg : g' ∈ G H Λ A) (h : CombinatoricsGraphNs4 H w g')
    {u u'} (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ μ) (hu' : u' ∈ CoreArithmeticNs3786 H Λ ⊤ ν) (e : u * g = g' * u') : g = g' := by
  obtain ⟨s, s1, s2⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 hg
  have h1 := cont_eq_zero_lem h0 (by simpa only [map_zero] using h.idealSumDef 0) (matrix_eq_zero_lem_214 γ.toArtinGaloisNs636 hu 0) (matrix_eq_zero_lem_214 γ.toArtinGaloisNs636 hu' 0) e
  have h2 := h.mul (core_arithmetic_mem_lem_242 (γ.polynomial_rings_exists_lem ((matrix_linear_mem_lem_466 γ.toArtinGaloisNs636 s1).mul hm) (by rw [mul_assoc, h1, ← mul_assoc, mul_eq_one_comm.1 s2, one_mul])))
  rw [← mul_assoc, s2, one_mul] at h2
  ext a b
  simpa [MatrixLinearNs342] using artinGaloisDef_934 (cont_eq_zero_lem (h2.matrix_linear_le_lem_378 (H.wt b)) (h.idealSumDef _) (matrix_eq_zero_lem_214 γ.toArtinGaloisNs636 hu _) (matrix_eq_zero_lem_214 γ.toArtinGaloisNs636 hu' _) e) a b
theorem matrix_eq_zero_lem_40 : PureShimura.matrix_linear_mem_lem_2370 H.L R * MatrixLinearNs342 H R 0 = MatrixLinearNs342 H R 0 * PureShimura.matrix_linear_mem_lem_2370 H.L R := Matrix.ext fun a b => by
  rw [MatrixLinearNs342, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a + H.wt b = 0
  · simp [eq_neg_of_add_eq_zero_right f]
  · have : (H.L.c a * H.L.c b).trace = 0 := Finset.sum_eq_zero fun s _ => (Matrix.mul_apply (M := H.L.c a) (N := H.L.c b)).trans <|
      Finset.sum_eq_zero fun t _ => by_contra fun z => f (by
      have h1 := H.matrixLinearDef_1292 _ _ _ (left_ne_zero_of_mul z)
      rw [H.matrixLinearDef_1292 _ _ _ (right_ne_zero_of_mul z), ← add_assoc] at h1
      simpa using h1)
    simp [PureShimura.matrix_linear_mem_lem_2370, this]
theorem combinatorics_graph_eq_zero_lem_200 (hi : H.wt i = 0) : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
  rw [deriv_coeff_nat_deg_eq_lem_10]; ext a b
  by_cases f : a = b
  · simp [f]
  · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (matrix_linear_ne_zero_lem_756 hi z).1]
theorem combinatorics_graph_eq_lem_3458 [IsDomain R] (γ : ArtinGaloisNs636 H R) (h : g ∈ N H Λ A) (e : g * g' = 1) : g' * MatrixLinearNs342 H R 0 = MatrixLinearNs342 H R 0 * g' * MatrixLinearNs342 H R 0 := by
  have hm := matrix_linear_mem_lem_466 γ h.1
  have h0 : ∀ a j, H.wt a = 0 → H.wt j ≠ 0 → g a j = 0 := fun a j f hj => by_contra fun z => by
    obtain ⟨i, hi⟩ := h.2 j hj
    obtain rfl : a = i := by_contra fun y => z (hi a y)
    have c1 := hm.matrix_linear_eq_lem_11628 e (Pi.single j 1)
    have c2 : ∀ M, g' * (g * M) = M := fun M => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
    have matrix_linear_eq_lem_12938 : (g * ad H.L R (Pi.single j 1) * g') ^ 3 = g * ad H.L R (Pi.single j 1) ^ 3 * g' := by simp only [pow_succ, pow_zero, one_mul, mul_assoc, c2]
    rw [← c1, γ.convexMeasureDef_696 j hj, mul_zero, zero_mul, suppSumDef hi, matrix_linear_eq_zero_lem_1314, combinatorics_graph_eq_zero_lem_200 f, smul_pow, diagonal_pow] at matrix_linear_eq_lem_12938
    have combinatoricsGraphDef_634 := γ.inj (y := Pi.single a 1) (by
      rw [combinatorics_graph_eq_zero_lem_200 f, ← diagonal_zero]; congr 1; funext s
      simpa [z] using artinGaloisDef_934 matrix_linear_eq_lem_12938 s s)
    simpa using congrFun combinatoricsGraphDef_634 a
  have h1 : gᵀ * MatrixLinearNs342 H R 0 = MatrixLinearNs342 H R 0 * gᵀ * MatrixLinearNs342 H R 0 := Matrix.ext fun a b => by
    rw [MatrixLinearNs342, mul_diagonal, mul_diagonal, diagonal_mul, transpose_apply]
    by_cases p : H.wt a = 0 <;> by_cases q : H.wt b = 0 <;> simp [p, q, h0]
  have h2 : PureShimura.matrix_linear_mem_lem_2370 H.L R * g' = gᵀ * PureShimura.matrix_linear_mem_lem_2370 H.L R := by
    conv_lhs => rw [← hm.matrix_linear_mem_lem_2370 e]
    rw [mul_assoc, e, mul_one]
  refine ((isUnit_iff_isUnit_det _).2 γ.matrix_linear_mem_lem_2370).mul_left_cancel ?_
  rw [← mul_assoc, h2, mul_assoc, matrix_eq_zero_lem_40, ← mul_assoc, h1, ← mul_assoc, ← mul_assoc, matrix_eq_zero_lem_40, mul_assoc _ _ g', h2]
  simp only [mul_assoc, matrix_eq_zero_lem_40]

theorem CoreArithmeticNs654.combinatorics_graph_exists_lem_246 [Nontrivial R] (γ : CoreArithmeticNs654 H R) (hμ : PolynomialRingsNs1660 H Λ μ) (hν : PolynomialRingsNs1660 H Λ ν) {J : Set (CoreArithmeticNs1920 n R)} (h1 : 1 ∈ J)
    (matrix_eq_zero_lem_168 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν ∨ ¬IsUnit a → ∀ y ∈ J, x H i a * y ∈ J) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ s ∈ CombinatoricsGraphNs300 H Λ ⊤, ∃ y ∈ J, g = u * s * y := by
  have := SchemesCurvesNs32 γ.toArtinGaloisNs636 γ.submodule_eq_lem_354 (Z := {z | ∃ s ∈ CombinatoricsGraphNs300 H Λ ⊤, ∃ y ∈ J, z = s * y}) ?_ hμ ⟨1, CombinatoricsGraphNs300.tor (one_mem _), 1, h1, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, CombinatoricsGraphNs300.mul (CombinatoricsGraphNs300.tor (matrix_linear_mem_lem_2716 t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi linear_recurrence_eq_lem_486 e a _ ⟨s, ⟨s1, w, s2⟩, u, hu, rfl⟩
  obtain ⟨i', c, e1, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := s2.1.pass γ.toArtinGaloisNs636 s1 hi linear_recurrence_eq_lem_486
  obtain ⟨j', d, e2, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := s2.1.pass γ.toArtinGaloisNs636 s1 (matrix_linear_ne_zero_lem_768 e hi) (artin_galois_mem_lem_760 e linear_recurrence_eq_lem_486)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν ∨ ¬IsUnit (c * a)
  · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, matrix_eq_zero_lem_168 _ _ p1 p2 f u hu, rfl⟩, by rw [matrix_linear_ne_zero_lem_14, one_mul, ← mul_assoc, core_arithmetic_ne_zero_lem_70, mul_assoc]⟩
  obtain ⟨f1, f2⟩ := not_or.1 f
  obtain ⟨p, up, r⟩ := γ.combinatorics_graph_exists_lem_224 (A := ⊤) hi linear_recurrence_eq_lem_486 e
  obtain ⟨b, hb⟩ := (up.mul (isUnit_of_mul_isUnit_right (not_not.1 f2))).exists_right_inv
  obtain ⟨s', r1, r2⟩ := r a trivial (-b) trivial (by linear_combination -hb)
  refine ⟨- -b, _, ⟨_, CombinatoricsGraphNs300.mul r1 ⟨s1, w, s2⟩, _, matrix_eq_zero_lem_168 j' (d * - -b) witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 (Or.inl (by have := hν i' p1 p2; rw [matrix_linear_eq_zero_lem_1654 e']; omega))
    u hu, rfl⟩, ?_⟩
  rw [r2, mul_assoc, ← mul_assoc (x H j _) s, matrix_linear_ne_zero_lem_334]
  simp only [mul_assoc]
section
variable {k : Type} [Field k] (γ : CoreArithmeticNs654 H k) {g : CoreArithmeticNs1920 n k}
include γ
theorem CoreArithmeticNs654.combinatorics_graph_exists_lem_480 (hμ : PolynomialRingsNs1660 H Λ μ) (hν : PolynomialRingsNs1660 H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ s ∈ CombinatoricsGraphNs300 H Λ ⊤, ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ν, g = u * s * u' :=
  γ.combinatorics_graph_exists_lem_246 hμ hν (J := {y | y ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring k) ν}) (one_mem (CoreArithmeticNs3786 H Λ ⊤ ν)) (fun i a _ b c y hy => c.elim
    (fun c => mul_mem (matrix_linear_mem_lem_2126 (A := ⊤) b c trivial) hy) fun c => by
    rwa [not_not.1 (mt isUnit_iff_ne_zero.2 c), matrix_linear_ne_zero_lem_14, one_mul]) hg
theorem CoreArithmeticNs654.combinatorics_graph_mem_lem_20 (h : g ∈ N H Λ ⊤) : g ∈ CombinatoricsGraphNs300 H Λ ⊤ := by
  obtain ⟨g', a, e⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 h.1
  obtain ⟨u, b, s, ⟨c, w, d, d'⟩, u', f, rfl⟩ := γ.combinatorics_graph_exists_lem_480 (core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) (core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) a
  obtain ⟨v, v1, v2⟩ := combinatorics_graph_eq_lem_2150 γ.toArtinGaloisNs636 b
  rw [γ.statement_type_bridge (matrix_linear_mem_lem_466 γ.toArtinGaloisNs636 a) (combinatorics_graph_eq_lem_3458 γ.toArtinGaloisNs636 h e) c d v1 f (by rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul])] at e
  exact ⟨h.1, _, d.core_arithmetic_eq_lem_90 (mul_eq_one_comm.1 e), d'.core_arithmetic_eq_lem_90⟩
end
theorem CoreArithmeticNs654.coreArithmeticDef_68 (γ : CoreArithmeticNs654 H R) (h2 : IsUnit (2 : A)) (a : g ∈ G H Λ A) (b : g' ∈ G H Λ A) (h : CombinatoricsGraphNs4 H w g) (h' : CombinatoricsGraphNs4 H w g') :
    ∃ t ∈ T H A, g = g' * t := by
  obtain ⟨r, r1, r2⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 b
  obtain ⟨s, -, s2⟩ := matrix_linear_exists_lem_162 γ.toArtinGaloisNs636 (mul_mem r1 a)
  exact ⟨r * g, γ.tor (matrix_linear_mem_lem_466 γ.toArtinGaloisNs636 (mul_mem r1 a)) s2 (h.mvpolyPolyDef_12 (h'.core_arithmetic_eq_lem_90 r2)) fun i => matrix_linear_mem_lem_2114 h2 (mul_mem r1 a) i i,
    by rw [← mul_assoc, r2, one_mul]⟩
theorem CoreArithmeticNs654.abelian_heights_eq_lem_8 [Nontrivial R] (γ : CoreArithmeticNs654 H R) (h2 : IsUnit (2 : A)) : ∃ r : (Fin n → Fin n) → CoreArithmeticNs1920 n R, (∀ f, r f ∈ CombinatoricsGraphNs300 H Λ A) ∧
    ∀ g ∈ CombinatoricsGraphNs300 H Λ A, ∃ f, ∃ t ∈ T H A, g = r f * t := by
  let Q : (Fin n → Fin n) → CoreArithmeticNs1920 n R → Prop := fun f g => g ∈ G H Λ A ∧ ∃ w, (CombinatoricsGraphNs4 H w g ∧ CombinatoricsGraphNs1052 H Λ w) ∧ ∀ j, H.wt (f j) = w (H.wt j)
  have : ∀ f, ∃ r ∈ CombinatoricsGraphNs300 H Λ A, (∃ g, Q f g) → Q f r := fun f => by
    by_cases h : ∃ g, Q f g
    · obtain ⟨g, a, w, b, c⟩ := h
      exact ⟨g, ⟨a, w, b⟩, fun _ => ⟨a, w, b, c⟩⟩
    · exact ⟨1, CombinatoricsGraphNs300.tor (one_mem _), fun z => (h z).elim⟩
  choose r r1 r2 using this
  refine ⟨r, r1, fun g ⟨a, w, b⟩ => ?_⟩
  choose f hf using b.1.ex γ.toArtinGaloisNs636 a
  obtain ⟨witt_subspace_eq_lem_336, polynomial_rings_lt_lem_158, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := r2 f ⟨g, a, w, b, fun j => (hf j).1⟩
  exact ⟨f, γ.coreArithmeticDef_68 h2 a witt_subspace_eq_lem_336 (fun s t z => b.1 s t (by rwa [← (hf t).1, matrix_linear_ne_zero_lem_334])) core_arithmetic_exists_lem_182.1⟩

theorem combinatorics_graph_eq_lem_1340 : IsCardExistsPred128 := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := MatrixLinearStruct130 σ
  refine ⟨c + n ^ n + 1, by omega, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.combinatorics_graph_exists_lem_480 (core_arithmetic_eq_lem_14434 σ) (core_arithmetic_eq_lem_14434 σ) hg
    exact ⟨u, a, s, CombinatoricsGraphNs300.N γ.toArtinGaloisNs636 b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.combinatorics_graph_mem_lem_20 a
    obtain ⟨mvpoly_poly_eq_lem_1986, _, polynomial_rings_eq_lem_4406, -⟩ := γ.combinatorics_graph_mem_lem_20 b
    exact γ.statement_type_bridge (matrix_linear_mem_lem_466 γ.toArtinGaloisNs636 a1) (by simpa only [map_zero] using a2.matrix_linear_le_lem_378 0) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 p q e
  · obtain ⟨r, r1, r2⟩ := γ.abelian_heights_eq_lem_8 (Λ := Λ) (hc _ (by omega) _ ok.tensor_liouville_prop_lem_2).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact CombinatoricsGraphNs300.N γ.toArtinGaloisNs636 (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.combinatorics_graph_mem_lem_20 hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
