import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixEq306
import Proofs.CoreArithmetic.MatrixLinearNs2ArtinGaloisJoin
import Proofs.MatrixLinear.MatrixLinearNs1452CombinatoricsGraphNs618

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1452
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs1452
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs2 (CoreArithmeticNs654 CombinatoricsGraphNs4 coreArithmeticDef_664)
variable {n N l l₀ R t d e k : ℕ} {H : ArtinGaloisNs1828 N l} {H₀ : ArtinGaloisNs1828 n l₀} {x y : ℤ}

section
variable (σ : Std H)
include σ
theorem matrix_linear_eq_lem_192 {i} (a : 0 ≤ H.wt i) (z : H.wt i ≠ 0) : ∃ k b s j, H.wt b = Pi.single k 1 ∧ H.L.c i b s ≠ 0 ∧ H.wt j + H.wt s = 0 ∧
    H.wt i = H.wt j + H.wt b ∧ 0 ≤ H.wt j := by
  obtain ⟨_, _, ν, cr⟩ := σ.matrix_linear_exists_lem_1036 z
  obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
    by_contra! f
    have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
    rw [cr.two] at this; omega
  have linear_recurrence_eq_lem_486 : 0 < ν k := pos_of_mul_pos_right hk (a k)
  have linear_recurrence_eq_lem_500 : 0 < H.wt i k := pos_of_mul_pos_left hk linear_recurrence_eq_lem_486.le
  obtain ⟨b, hb⟩ := σ.base.1 k
  obtain ⟨s, hs⟩ := MatrixLinearNs2.ideal_prime_eq_zero_lem cr (a := b) (by rw [hb]; simpa using linear_recurrence_eq_lem_486)
  obtain ⟨j, e⟩ := MatrixLinearNs2.matrix_linear_eq_lem_3368 σ s
  have e2 : H.wt i = H.wt j + H.wt b := by rw [H.matrixLinearDef_1292 _ _ _ hs, eq_neg_of_add_eq_zero_right e]; abel
  refine ⟨k, b, s, j, hb, hs, (add_comm _ _).trans e, e2, fun u => ?_⟩
  have := congrFun e2 u
  have := a u
  by_cases f : u = k <;> simp_all
theorem combinatorics_graph_le_lem_1744 {p : ℕ → Fin N → Prop} (h0 : ∀ i, H.wt i = 0 → p 0 i) (h : ∀ (M : ℕ) i k b s j, H.wt b = Pi.single k 1 → H.L.c i b s ≠ 0 →
    H.wt j + H.wt s = 0 → H.wt i = H.wt j + H.wt b → H.wt i ⬝ᵥ 1 = M + 1 → p M j → p (M + 1) i) (M : ℕ) :
    ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 = M → p M i := by
  induction M with
  | zero => exact fun i a c => h0 i (by_contra fun z => (MatrixLinearNs2.val_le_lem_114 a z).ne' c)
  | succ M ih =>
    intro i a c
    obtain ⟨k, b, s, j, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := matrix_linear_eq_lem_192 σ a fun z => by simp [z] at c; omega
    exact h M i k b s j p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 c (ih j core_arithmetic_iff_lem_736 (by rw [matrix_linear_le_lem_512, add_dotProduct, p1] at c; simpa using c))
theorem val_iff_lem_104 (i) : (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := by
  have p : ∀ i, 0 ≤ H.wt i → (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := fun i a => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    have := combinatorics_graph_le_lem_1744 σ (p := fun M _ => Finset.range (M + 1) ⊆ Finset.univ.image fun j => (H.wt j ⬝ᵥ 1).natAbs)
      (fun i z => by simpa using ⟨i, by simp [z]⟩) (fun M i _ _ _ _ _ _ _ _ c ih => by
        rw [Finset.range_add_one]; exact Finset.insert_subset (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by omega⟩) ih) M i a c
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
    refine ⟨by omega, fun k => ?_⟩
    have q : H.wt i k * 1 ≤ H.wt i ⬝ᵥ 1 := Finset.single_le_sum (f := fun k => H.wt i k * 1) (fun k _ => by simpa using a k) (Finset.mem_univ k)
    have : 0 ≤ H.wt i k := a k
    omega
  refine (σ.base.2 i).elim (p i) fun a => ?_
  obtain ⟨j, e⟩ := MatrixLinearNs2.matrix_linear_eq_lem_3368 σ i
  simpa [eq_neg_of_add_eq_zero_right e] using p j (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 a)
theorem log_height_log_eq_zero_lem_2 {i} (c : H.wt i ⬝ᵥ 1 = 1) : ∃ k, H.wt i = Pi.single k 1 := by
  have a := (σ.base.2 i).resolve_right fun a => (c ▸ one_pos : 0 < H.wt i ⬝ᵥ 1).not_ge (Finset.sum_nonpos fun k _ => by simpa using a k)
  obtain ⟨k, b, s, j, p1, -, -, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := matrix_linear_eq_lem_192 σ a fun z => by simp [z] at c
  rw [matrix_linear_le_lem_512, add_dotProduct, p1] at c
  exact ⟨k, by rw [matrix_linear_le_lem_512, p1, show H.wt j = 0 from by_contra fun z => (MatrixLinearNs2.val_le_lem_114 core_arithmetic_iff_lem_736 z).ne' (by simpa using c), zero_add]⟩
theorem card_le_lem_6 : l ≤ N := σ.rank ▸ (Finset.card_filter_le _ _).trans (by simp)
theorem Sc.wt (s : Sc R H.L) (i k) : MatrixLinearNs1892 R 1 (H.wt i k) := by have := (val_iff_lem_104 σ i).2 k; have := s.1; rw [MatrixLinearNs1892, pow_one]; omega
end
section
variable (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem det_card_le_of_matrix_lem : (matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs + 3 ≤ CombinatoricsGraphNs618 R 3 := by
  have := (matrix_det_prop_of_mvpoly_poly_lem h s.1 s.matrix_linear_mem_lem_2370).absDef_436 (k := 2) h (by nlinarith)
  have : 99 * CombinatoricsGraphNs618 R 2 ≤ CombinatoricsGraphNs618 R 3 := witt_poly_eq_lem h
  have := core_arithmetic_le_lem_5336 (k := 2) h
  omega
omit σ in
theorem combinatorics_graph_le_lem_680 {i j m ν} (c : MatrixLinearNs510 H i j m ν) : m.natAbs ≤ CombinatoricsGraphNs618 R 3 := c.matrix_linear_eq_lem_6890 ▸ (s.matrix_linear_le_of_matrix_lem_2 h _ _ _ _).absDef_436 h ((by omega : 4 ≤ R).trans (Nat.le_self_pow (by omega) R))
theorem combinatorics_graph_eq_lem_4614 {c : ℕ} (e : CombinatoricsGraphNs618 R 3 ≤ c) (A : Type) [CommRing A] (u : IsUnit (c.factorial : A)) : MatrixLinearNs2206 H A ∧ CoreArithmeticNs654 H A ∧ MatrixLinearNs556 H A := by
  have γ := σ.tac_step_4 ((det_card_le_of_matrix_lem σ s h).trans e) u
  have ln := (card_le_lem_6 σ).trans s.1
  have k : ∀ {d z}, MatrixLinearNs1892 R d z → d ≤ R ^ 2 → z ≠ 0 → IsUnit (z : A) := fun a b z => val_mem_lem_76 u z ((a.absDef_436 h b).trans ((abs_le_lem_734 h (by omega)).trans e))
  obtain ⟨μ, hμ⟩ := matrix_linear_eq_zero_lem_1600 h ln 2
  refine ⟨⟨γ, σ, fun d => val_mem_lem_76 u d.ne ((combinatorics_graph_le_lem_680 s h d).trans e), μ, fun a b f => ?_⟩, ⟨γ, σ, fun i j a b => ?_,
    fun a b j => k ((s.wt σ a j).core_arithmetic_prop_lem_12 h (s.wt σ b j)) (by nlinarith), fun i a b => k (s.c i a b) (by nlinarith)⟩, fun f a b j =>
      k (((s.wt σ a j).le h).core_arithmetic_prop_lem_12 h (mvpoly_poly_card_le_lem_12 (by simpa using ln) fun i => (s.wt σ b i).mul (s.wt σ (f i) j))) (by nlinarith)⟩
  · obtain ⟨p, q⟩ := hμ (H.wt a - H.wt b) fun j => (s.wt σ a j).core_arithmetic_prop_lem_12 h (s.wt σ b j)
    rw [← sub_dotProduct]
    exact k q (by nlinarith) (mt p (sub_ne_zero.2 f))
  · obtain ⟨m, ν, d⟩ := σ.artin_galois_exists_lem_268 a b
    exact ⟨m, ν, d, val_mem_lem_76 u d.ne ((combinatorics_graph_le_lem_680 s h d).trans e)⟩
end

variable (H H₀) in
structure MatrixLinearNs1586 (r : Fin N → Fin n) {K : Type} [Field K] (Q : Matrix (Fin N) (Fin n) K) : Prop where
  tac_step_4 : CoreArithmeticNs654 H K
  hm : ∀ x, Q * ad H₀.L K x = ad H.L K (Q *ᵥ x) * Q
  IsMvpolyPolyCoeffNeZeroPred : ∀ i, H.wt i ≠ 0 → H₀.wt (r i) ≠ 0 ∧ Q i (r i) ≠ 0 ∧ (∀ a, a ≠ i → Q a (r i) = 0) ∧ ∀ j, j ≠ r i → Q i j = 0
  polynomial_rings_eq_lem_776 : ∀ a j, H.wt a = 0 → H₀.wt j ≠ 0 → Q a j = 0
  norm_integral_eq_of_measurable_lem : ∀ i k, H.wt i = Pi.single k 1 → Q i (r i) = 1
section
variable {r : Fin N → Fin n} {K : Type} [Field K] {Q : Matrix (Fin N) (Fin n) K} (q : MatrixLinearNs1586 H H₀ r Q) {i j : Fin N}
include q
theorem MatrixLinearNs1586.artinGaloisDef_934 {A : CoreArithmeticNs1920 n K} {B : CoreArithmeticNs1920 N K} (e : Q * A = B * Q) (a : H.wt i ≠ 0) (b : H.wt j ≠ 0) : Q i (r i) * A (r i) (r j) = B i j * Q j (r j) := by
  have := congrFun₂ e i (r j)
  rwa [mul_apply, mul_apply, Finset.sum_eq_single_of_mem (r i) (Finset.mem_univ _) fun c _ f => by rw [(q.IsMvpolyPolyCoeffNeZeroPred i a).2.2.2 c f, zero_mul],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun c _ f => by rw [(q.IsMvpolyPolyCoeffNeZeroPred j b).2.2.1 c f, mul_zero]] at this
theorem MatrixLinearNs1586.E (a : H.wt i ≠ 0) : Q * (H₀.L.c (r i)).map (Int.cast : ℤ → K) = Q i (r i) • (H.L.c i).map (Int.cast : ℤ → K) * Q := by
  rw [← deriv_coeff_nat_deg_eq_lem_10, ← deriv_coeff_nat_deg_eq_lem_10, q.hm, ← matrix_linear_eq_zero_lem_1314]
  exact congrArg (ad H.L K · * Q) (funext fun c => by by_cases f : c = i <;> simp [f, (q.IsMvpolyPolyCoeffNeZeroPred i a).2.2.1 c])
theorem MatrixLinearNs1586.polynomial_rings_le_of_nat_deg_lem (a : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) : K) ≠ 0 ∧
    ((H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)) (r i) (r i) : ℤ) =
      Q i (r i) * Q j (r j) * ((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) := by
  obtain ⟨m, ν, c, u⟩ := q.tac_step_4.artin_galois_exists_lem_268 i j a e
  have := q.artinGaloisDef_934 (A := (Int.castRingHom K).mapMatrix (H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)))
    (B := (Q i (r i) * Q j (r j)) • (Int.castRingHom K).mapMatrix (H.L.c i * H.L.c j - H.L.c j * H.L.c i)) (by
      simp only [map_sub, map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.mul_sub, ← Matrix.mul_assoc, q.E a, q.E c.matrix_linear_ne_zero_lem_6]
      simp only [Matrix.mul_assoc, q.E a, q.E c.matrix_linear_ne_zero_lem_6, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul]
      module) a a
  exact ⟨c.matrix_linear_eq_lem_6890 ▸ u.ne_zero, mul_left_cancel₀ (q.IsMvpolyPolyCoeffNeZeroPred i a).2.1 (this.trans (mul_comm _ _))⟩
end
variable (H H₀) in
def MatrixLinearNs718 (r : Fin N → Fin n) (t d : ℕ) (a : Fin N) (j : Fin n) : Prop := ∃ u v : ℤ, MatrixLinearNs1892 t d u ∧ MatrixLinearNs1892 t d v ∧
  ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), MatrixLinearNs1586 H H₀ r Q → (v : K) ≠ 0 ∧ v * Q a j = u
theorem mvpoly_poly_exists_lem_126 (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) (a j) : MatrixLinearNs718 H H₀ r R (R ^ 2) a j := by
  have z : ∀ {d a j}, (∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), MatrixLinearNs1586 H H₀ r Q → Q a j = 0) → MatrixLinearNs718 H H₀ r R d a j := fun f =>
    ⟨0, 1, matrix_linear_le_lem_1622, card_sum_le_lem_108 h, fun K _ Q q => by simp [f K Q q]⟩
  have p : ∀ i, 0 ≤ H.wt i → H.wt i ≠ 0 → MatrixLinearNs718 H H₀ r R (5 * R) i (r i) := fun i a b => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    obtain ⟨u, v, f1, f2, linear_recurrence_eq_lem_228⟩ := combinatorics_graph_le_lem_1744 σ (p := fun M i => H.wt i ≠ 0 → MatrixLinearNs718 H H₀ r R (5 * M) i (r i)) (fun i z f => (f z).elim)
      (fun M i k b s' j p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 _ ih i0 => by
        by_cases ideal_zmod_eventually_lem : H.wt j = 0
        · exact ⟨1, 1, card_sum_le_lem_108 h, card_sum_le_lem_108 h, fun K _ Q q => by simp [q.norm_integral_eq_of_measurable_lem i k (by rw [matrix_linear_le_lem_512, ideal_zmod_eventually_lem, zero_add, p1])]⟩
        obtain ⟨u, v, f1, f2, linear_recurrence_eq_lem_228⟩ := ih ideal_zmod_eventually_lem
        refine ⟨_, _, (f1.mul (s.matrix_linear_le_of_matrix_lem_2 h j s' j j)).mul (s₀.c (r i) (r b) (r s')), (f2.mul (s₀.matrix_linear_le_of_matrix_lem_2 h (r j) (r s') (r j) (r j))).mul (s.c i b s'),
          fun K _ Q q => ?_⟩
        obtain ⟨g1, g2⟩ := linear_recurrence_eq_lem_228 K Q q
        obtain ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := q.polynomial_rings_le_of_nat_deg_lem ideal_zmod_eventually_lem core_arithmetic_ne_zero_lem_70
        have artin_galois_eq_lem_1364 := q.artinGaloisDef_934 (q.E i0) (i := b) (by simp [p1]) (MatrixLinearNs2.matrix_linear_ne_zero_lem_768 core_arithmetic_ne_zero_lem_70 ideal_zmod_eventually_lem)
        rw [q.norm_integral_eq_of_measurable_lem b k p1, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul, one_mul] at artin_galois_eq_lem_1364
        simp only [Int.cast_mul, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, ← g2]
        exact ⟨mul_ne_zero (mul_ne_zero g1 (mul_ne_zero (mul_ne_zero (q.IsMvpolyPolyCoeffNeZeroPred j ideal_zmod_eventually_lem).2.1 (q.IsMvpolyPolyCoeffNeZeroPred _ (MatrixLinearNs2.matrix_linear_ne_zero_lem_768 core_arithmetic_ne_zero_lem_70 ideal_zmod_eventually_lem)).2.1) coreArithmeticDef_2204))
          (q.tac_step_4.str _ _ _ p2).ne_zero, by ring⟩) M i a c b
    have := (val_iff_lem_104 σ i).1
    have := s.1
    exact ⟨u, v, f1.le h, f2.le h, linear_recurrence_eq_lem_228⟩
  have ArtinGaloisNs2232 : 5 * R + 4 ≤ R ^ 2 := by nlinarith
  by_cases a0 : H.wt a = 0
  · by_cases ideal_zmod_eventually_lem : H₀.wt j = 0
    swap
    · exact z fun K _ Q q => q.polynomial_rings_eq_lem_776 a j a0 ideal_zmod_eventually_lem
    refine ⟨cramer (matrix_linear_mem_lem_2370 H.L ℤ) (fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) a, (matrix_linear_mem_lem_2370 H.L ℤ).det,
      (matrix_det_prop_of_mvpoly_poly_lem (d := 4) h s.1 fun b c => ?_).le h, (matrix_det_prop_of_mvpoly_poly_lem h s.1 s.matrix_linear_mem_lem_2370).le h, fun K _ Q q => ⟨det_le_lem_38 (H := H) (R := K) ▸ q.tac_step_4.matrix_linear_mem_lem_2370.ne_zero, ?_⟩⟩
    · rw [updateCol_apply]
      split_ifs
      exacts [(mvpoly_poly_card_le_lem_12 (by simpa using s.1) fun i => (s.c b i i).mul (e := 1) (by split_ifs; exacts [matrix_linear_le_lem_1622, s₀.c _ _ _])).le h, s.matrix_linear_mem_lem_2370 b c]
    have c : Q *ᵥ Pi.single j 1 ∈ submoduleDef_222 H K {0} := fun i f => by simpa using (q.IsMvpolyPolyCoeffNeZeroPred i f).2.2.2 j fun g => (q.IsMvpolyPolyCoeffNeZeroPred i f).1 (g ▸ ideal_zmod_eventually_lem)
    obtain ⟨t, e⟩ := σ.sum_exists_lem_214 c
    have e2 : ∀ i, (((if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i) : ℤ)) : K) = matrix_linear_le_lem_12 H t i i := fun i => by
      split_ifs with f
      · simp [matrix_linear_le_lem_12, f]
      · have := q.artinGaloisDef_934 (q.hm (Pi.single j 1)) f f
        rw [deriv_coeff_nat_deg_eq_lem_10, e, mul_comm] at this
        exact mul_right_cancel₀ (q.IsMvpolyPolyCoeffNeZeroPred i f).2.1 this
    have matrix_linear_eq_lem_9940 := congrArg ((Int.castRingHom K) ∘ ·) (mulVec_cramer (matrix_linear_mem_lem_2370 H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i))
    have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 q.tac_step_4.matrix_linear_mem_lem_2370) (a₁ := ((matrix_linear_mem_lem_2370 H.L ℤ).det : K) • Q *ᵥ Pi.single j 1)
      (a₂ := (Int.castRingHom K) ∘ cramer (matrix_linear_mem_lem_2370 H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) (funext fun b => by
        rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct b (matrix_linear_mem_lem_2370 H.L K *ᵥ Q *ᵥ _), matrix_linear_eq_lem_12614, e, deriv_coeff_nat_deg_eq_lem_10]
        refine Eq.trans ?_ ((congrFun matrix_linear_eq_lem_9940 b).symm.trans ((Int.castRingHom K).map_mulVec _ _ b))
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, eq_intCast, e2]
        simp [matrix_linear_le_lem_12, trace])
    simpa using congrFun this a
  by_cases f : j = r a
  swap
  · exact z fun K _ Q q => (q.IsMvpolyPolyCoeffNeZeroPred a a0).2.2.2 j f
  subst f
  rcases σ.base.2 a with b | b
  · exact let ⟨u, v, f1, f2, linear_recurrence_eq_lem_228⟩ := p a b a0; ⟨u, v, f1.le h, f2.le h, linear_recurrence_eq_lem_228⟩
  obtain ⟨i, e⟩ := MatrixLinearNs2.matrix_linear_eq_lem_3368 σ a
  have i0 := MatrixLinearNs2.matrix_linear_ne_zero_lem_768 e a0
  obtain ⟨u, v, f1, f2, linear_recurrence_eq_lem_228⟩ := p i (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 b) i0
  refine ⟨_, _, (f2.mul (s₀.matrix_linear_le_of_matrix_lem_2 h (r a) (r i) (r a) (r a))).le h, (f1.mul (s.matrix_linear_le_of_matrix_lem_2 h a i a a)).le h, fun K _ Q q => ?_⟩
  obtain ⟨g1, g2⟩ := linear_recurrence_eq_lem_228 K Q q
  obtain ⟨coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := q.polynomial_rings_le_of_nat_deg_lem a0 e
  simp only [Int.cast_mul, artin_galois_eq_lem_10278, ← g2]
  exact ⟨mul_ne_zero (mul_ne_zero g1 (q.IsMvpolyPolyCoeffNeZeroPred i i0).2.1) coreArithmeticDef_2204, by ring⟩
theorem den (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) : ∃ (D : ℤ) (δ : Matrix (Fin N) (Fin n) ℤ),
    MatrixLinearNs1892 R (R ^ 5) D ∧ (∀ a j, MatrixLinearNs1892 R (R ^ 5) (δ a j)) ∧ ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), MatrixLinearNs1586 H H₀ r Q →
      (D : K) ≠ 0 ∧ δ.map (Int.cast : ℤ → K) = (D : K) • Q := by
  choose u v f1 f2 linear_recurrence_eq_lem_228 using fun p : Fin N × Fin n => mvpoly_poly_exists_lem_126 σ s s₀ h r p.1 p.2
  have c : ∀ T : Finset (Fin N × Fin n), R ^ 2 + R ^ 2 * T.card ≤ R ^ 5 := fun T => by
    have a : T.card ≤ R * R := T.card_le_univ.trans (by simpa using Nat.mul_le_mul s.1 s₀.1)
    rw [← mul_one_add, pow_add R 2 3]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul h h])
  refine ⟨∏ p, v p, of fun a j => u (a, j) * ∏ p ∈ Finset.univ.erase (a, j), v p, (mvpoly_poly_matrix_le_lem_10 f2).le h (le_of_add_le_right (c _)),
    fun a j => ((f1 _).mul (mvpoly_poly_matrix_le_lem_10 f2)).le h (c _), fun K _ Q q =>
      ⟨by rw [Int.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun p _ => (linear_recurrence_eq_lem_228 p K Q q).1, Matrix.ext fun a j => ?_⟩⟩
  rw [map_apply, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (a, j)), Int.cast_mul, Int.cast_mul, ← (linear_recurrence_eq_lem_228 (a, j) K Q q).2]
  exact mul_right_comm _ _ _
section
variable {K : Type} [Field K] {w : coreArithmeticDef_664 l} {g g' : CoreArithmeticNs1920 N K} (σ : Std H) (ht : ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1) (s : CoreArithmeticOneNs H w g g')
include σ ht s
theorem combinatorics_graph_eq_lem_3132 : CoreArithmeticOneNs H w.symm g' g := ⟨mul_eq_one_comm.1 s.inv, s.hm.core_arithmetic_eq_lem_90 s.inv, s.mon.core_arithmetic_eq_lem_90 s.inv, fun a b k p q => by
  have e : H.wt b = w (H.wt a) := by rw [q, w.apply_symm_apply]
  obtain ⟨k', f⟩ := log_height_log_eq_zero_lem_2 σ (i := a) (by rw [← ht, ← e, p]; simp)
  have := congrFun₂ (show g' * g = 1 from mul_eq_one_comm.1 s.inv) a a
  rwa [mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ u => by rw [s.mon.suppSumDef (by simp [f]) e c u, mul_zero],
    s.norm_integral_eq_of_measurable_lem b a k' f e, mul_one, one_apply_eq] at this⟩
theorem combinatorics_graph_ne_zero_lem_430 (δ : CoreArithmeticNs654 H K) {r} (e : ∀ a, H.wt a = w (H.wt (r a))) : MatrixLinearNs1586 H H r g := ⟨δ, s.hm, fun i a =>
    have z : H.wt (r i) ≠ 0 := fun z => a (by rw [e, z, map_zero])
    ⟨z, let ⟨b, f⟩ := MatrixLinearNs2.matrix_exists_lem_158 s.inv (r i); not_not.1 (mt (s.mon.suppSumDef z (e i) b) f) ▸ f, s.mon.suppSumDef z (e i), fun j f => s.mon i j fun u =>
      f (H.one _ _ (w.injective ((e i).symm.trans u)) z).symm⟩,
  fun a j p q => s.mon a j fun u => q (w.map_eq_zero_iff.1 (u.symm.trans p)), fun i k p =>
    let ⟨k', f⟩ := log_height_log_eq_zero_lem_2 σ (i := r i) (by rw [← ht, ← e, p]; simp); s.norm_integral_eq_of_measurable_lem i _ k' f (e i)⟩
end
theorem combinatorics_graph_exists_lem_414 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : coreArithmeticDef_664 l} (d : IsSubmoduleEqPred26 H w) (c : ℕ) (e : CombinatoricsGraphNs618 R 6 ≤ c) : ∃ δ δ' : CoreArithmeticNs1920 N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : CoreArithmeticNs1920 N k, CoreArithmeticOneNs H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → CoreArithmeticOneNs H w (matrix_linear_eq_of_mvpoly_poly_lem_4 r δ) (matrix_linear_eq_of_mvpoly_poly_lem_4 r δ') := by
  choose r hr using d.2.1
  choose r' hr' using d.1
  obtain ⟨D, δ, a1, a2, a3⟩ := den σ s s h r
  obtain ⟨D', δ', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := den σ s s h r'
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (combinatorics_graph_eq_lem_4614 σ s h ((abs_le_lem_734 h (by omega)).trans e) k u).2.1
  obtain ⟨c1, c2⟩ := a3 k g (combinatorics_graph_ne_zero_lem_430 σ d.2.2 q γ fun a => by rw [hr, w.apply_symm_apply])
  obtain ⟨matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := polynomial_rings_eq_lem_3516 k g' (combinatorics_graph_ne_zero_lem_430 σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (combinatorics_graph_eq_lem_3132 σ d.2.2 q) γ fun a => by
    rw [hr', w.symm_apply_apply])
  have MatrixLinearNs1518 : 2 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, MatrixLinearNs1892 R (2 * R ^ 5 + 8) x → MatrixLinearNs1892 R (2 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (val_mem_lem_76 u o (((a.core_arithmetic_prop_lem_12 h b).absDef_436 h MatrixLinearNs1518).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, MatrixLinearNs1892 R (R ^ 5) D → (D : k) ≠ 0 → ∀ δ : CoreArithmeticNs1920 N ℤ, ∃ y : A, y * D = 1 ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 x (((c.factorial : ℤ) / D) • δ) = matrix_linear_eq_of_mvpoly_poly_lem_4 y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.absDef_436 h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := i D a1 c1 δ
  obtain ⟨y', h_val_hyp_172, IsWittSubspaceLtPred50⟩ := i D' mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_12938 δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ combinatoricsGraphDef_634
  rw [y2, IsWittSubspaceLtPred50]
  refine ⟨Matrix.ext fun a b => ?_, polynomial_rings_prop_lem_102 fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((det_le_lem_22 s.1 a2 polynomial_rings_eq_lem_4406 a b).le h) (((a1.mul mvpoly_poly_eq_lem_1986).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [card_sum_le_lem_108 h, matrix_linear_le_lem_1622])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, matrix_linear_eq_of_mvpoly_poly_lem_4, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, core_arithmetic_le_lem_1694, h_val_hyp_172, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (det_le_lem_22 s.1 a2 (s.c j) a b)).le h) ((det_le_lem_22 (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => mvpoly_poly_card_le_lem_12 (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [deriv_coeff_nat_deg_eq_lem_10] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [deriv_coeff_nat_deg_eq_lem_10]
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, core_arithmetic_le_lem_1694, one_mul]
  · simp [matrix_linear_eq_of_mvpoly_poly_lem_4, z ((a2 a b).le h) matrix_linear_le_lem_1622 (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [matrix_linear_eq_of_mvpoly_poly_lem_4, z ((a2 a b).le h) (a1.le h) (by rw [en, q.norm_integral_eq_of_measurable_lem a b j p f, mul_one])] using core_arithmetic_le_lem_1694
theorem matrix_linear_exists_lem_10 {M ι : Type} [Monoid M] [Fintype ι] {S : Set M} (f : M → ι) (i : Set.InjOn f (Submonoid.closure S)) {x}
    (m : x ∈ Submonoid.closure S) : ∃ L : List M, L.length ≤ Fintype.card ι ∧ (∀ y ∈ L, y ∈ S) ∧ L.prod = x := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure m
  induction e : L.length using Nat.strong_induction_on generalizing L with | _ n ih =>
  subst e
  by_cases! c : L.length ≤ Fintype.card ι
  · exact ⟨L, c, a, rfl⟩
  have t : ∀ j, (L.take j).prod ∈ Submonoid.closure S := fun j => list_prod_mem fun y u => Submonoid.subset_closure (a y (List.mem_of_mem_take u))
  obtain ⟨p, q, lt, e⟩ : ∃ p q : Fin L.length, p < q ∧ f (L.take p).prod = f (L.take q).prod := by
    obtain ⟨p, q, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin L.length => f (L.take j).prod) (by simpa using c)
    exact ne.lt_or_gt.elim (fun u => ⟨p, q, u, e⟩) fun u => ⟨q, p, u, e.symm⟩
  have e' : (L.take p ++ L.drop q).prod = L.prod := by rw [List.prod_append, i (t p) (t q) e, List.prod_take_mul_prod_drop]
  exact e' ▸ ih _ (by have := q.2; have : p.1 < q.1 := lt; simp; omega) _
    (fun y u => a y ((List.mem_append.1 u).elim List.mem_of_mem_take List.mem_of_mem_drop)) (e'.symm ▸ m) rfl
open MatrixLinearNs2 in
theorem abs_mem_lem_124 (σ : Std H) (Λ : ArtinGaloisFramesNs l) (A : Type) [CommRing A] (B : Subring A) (γ : CoreArithmeticNs654 H B) : ∀ g ∈ CombinatoricsGraphNs300 H Λ B,
    ArtinGaloisJoinNs H B (CoreArithmeticNs3418 H B {i | H.wt i ∈ Λ}) (3 * (N + 1) ^ N) g := fun g ⟨a, w, b, ω, c, d⟩ => by
  classical
  obtain ⟨L, l1, sqrtNormIntegralDef, rfl⟩ := matrix_linear_exists_lem_10 (ι := Fin N → Option (Fin N)) (fun ω j => if u : ω (H.wt j) ∈ Set.range H.wt then some u.choose else none)
    (fun ω p ω' q e => LinearMap.pi_ext fun k z => by
      obtain ⟨j, f⟩ := σ.base.1 k
      have p' := (σ.abs_mem_lem_18 p).1 _ ⟨j, rfl⟩
      have q' := (σ.abs_mem_lem_18 q).1 _ ⟨j, rfl⟩
      have := congrFun e j
      simp only [dif_pos p', dif_pos q', Option.some.injEq] at this
      rw [← mul_one z, ← smul_eq_mul, Pi.single_smul, map_smul, map_smul, ← f, ← p'.choose_spec, ← q'.choose_spec, this]) c
  have k : ∀ L : List (InjTypeclass l), (∀ y ∈ L, y ∈ IsAbsExistsPred146 H (· ∈ Λ)) → ∃ (g : CoreArithmeticNs1920 N A) (w : coreArithmeticDef_664 l), CombinatoricsGraphNs4 H w g ∧ (∀ v, w v = L.prod v) ∧
      ArtinGaloisJoinNs H B (CoreArithmeticNs3418 H B {i | H.wt i ∈ Λ}) (3 * L.length) g := fun L u => by
    induction L with
    | nil => exact ⟨1, _, core_arithmetic_eq_lem_3398 (one_mem (T H B)), fun _ => rfl, .tor (one_mem _)⟩
    | cons y L ih =>
      obtain ⟨g', w', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ih fun y v => u y (List.mem_cons_of_mem _ v)
      obtain ⟨i, j, m, ν, c, h, rfl⟩ := u y List.mem_cons_self
      obtain ⟨m', _, c', u⟩ := γ.artin_galois_exists_lem_268 i j c.polynomial_rings_prop_lem_12 c.matrix_linear_eq_lem_3368
      obtain ⟨b, p, q⟩ := γ.core_arithmetic_exists_lem_608 c (by rwa [c.matrix_linear_eq_lem_6890, ← c'.matrix_linear_eq_lem_6890])
      have r : CoreArithmeticNs3418 H B {i | H.wt i ∈ Λ} i 1 := ⟨c.polynomial_rings_prop_lem_12, h, one_mem _⟩
      have r' : CoreArithmeticNs3418 H B {i | H.wt i ∈ Λ} j b := ⟨c.matrix_linear_ne_zero_lem_6, artin_galois_mem_lem_760 c.matrix_linear_eq_lem_3368 h, p⟩
      exact ⟨_, _, q.mul mvpoly_poly_eq_lem_1986, fun v => by rw [AddEquiv.trans_apply, polynomial_rings_eq_lem_4406]; rfl, (ArtinGaloisJoinNs.mul matrix_eq_zero_lem_4 (N := 3)
        ⟨[(i, 1), (j, b), (i, 1)], le_rfl, by simp [r, r'], 1, one_mem _, by simp [mul_assoc]⟩ polynomial_rings_eq_lem_3516).mono (by simp; omega) fun _ _ => id⟩
  obtain ⟨matrixLinearDef_936, polynomial_rings_lt_lem_158, p, q, r⟩ := k L sqrtNormIntegralDef
  obtain ⟨t, t1, rfl⟩ := (γ.map B.subtype).coreArithmeticDef_68 γ.two a r.G (fun s t z => b s t (by rwa [d, ← q])) p
  exact (r.mul matrix_eq_zero_lem_4 (.tor t1)).mono (by simpa using l1) fun _ _ => id

end PureShimuraBounds.MatrixLinearNs1452
