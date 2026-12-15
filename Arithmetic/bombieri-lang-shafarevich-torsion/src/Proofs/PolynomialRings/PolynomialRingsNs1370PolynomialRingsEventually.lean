import Proofs.ArtinGalois.PolynomialRingsNs1370ComplexAnalyticNs108
import Proofs.AbelianHeights.ArtinGaloisNs2890LogHeightFinrank
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs3042 (affineHeight)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262)
noncomputable section
variable {τ : Type}

theorem polynomial_rings_eventually_lem_10 {X : ℕ → Type} [∀ n, Nonempty (X n)] {p : ∀ n, X n → Prop} (h : ∀ᶠ n in convexMeasureDef_686, ∃ x, p n x) :
    ∃ x : ∀ n, X n, ∀ᶠ n in convexMeasureDef_686, p n (x n) := ⟨fun n => Classical.epsilon (p n), h.mono fun _ => Classical.epsilon_spec⟩
theorem polynomial_rings_dvd_of_mvpoly_poly_lem_16 {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {a b : MvPolynomial τ K}
    (h : map s a ∣ map s b) : a ∣ b := by
  obtain ⟨r, e⟩ := h
  obtain ⟨φ, Φ, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := mvpoly_poly_coeff_exists_lem_48 (σ := τ) s one_ne_zero
  refine ⟨C (φ 1)⁻¹ * Φ r, MvPolynomial.funext fun x => ?_⟩
  have : φ (1 * eval (s ∘ x) (map s b)) = φ (eval (s ∘ x) r * eval (s ∘ x) (map s a)) := by
    rw [e, one_mul, map_mul (eval _), mul_comm]
  rw [matrix_linear_iff_of_mvpoly_poly_lem_4, matrix_linear_iff_of_mvpoly_poly_lem_4, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_486, ← (linear_recurrence_eq_lem_500 r).2.2] at this
  rw [map_mul, map_mul, eval_C, mul_left_comm, mul_comm (eval x a), ← this, inv_mul_cancel_left₀ linear_recurrence_eq_lem_476]
theorem prime_prop_of_mvpoly_poly_lem_8 {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {q : MvPolynomial τ K}
    (h : Prime (map s q)) : Prime q :=
  ⟨fun z => h.ne_zero (by rw [z, map_zero]), fun u => h.not_unit (u.map _), fun a b d =>
    (h.dvd_or_dvd (by rw [← map_mul]; exact _root_.map_dvd _ d)).imp (polynomial_rings_dvd_of_mvpoly_poly_lem_16 s) (polynomial_rings_dvd_of_mvpoly_poly_lem_16 s)⟩
theorem polynomial_rings_exists_lem_176 {K V : Type} [SMul K V] {Φ : V → V} {Z : V → Prop} {l : ℕ} (convexMeasureDef_642 : 0 < l) (inv : ∀ y, Z y ↔ Z (Φ^[l] y))
    (matrix_linear_le_lem_2338 : ∀ (c : K) y, Z y → Z (c • y)) (hΦ : ∀ (c : K) y, ∃ c' : K, Φ (c • y) = c' • Φ y) {x y : V} {a b : ℕ} {c : K}
    (hx : Z x) (e : Φ^[a] y = c • Φ^[b] x) : ∃ r < l, Z (Φ^[r] y) := by
  have it : ∀ u y, Z y ↔ Z (Φ^[l * u] y) := fun u y => by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ← inv, ih]
  have st : ∀ k, ∃ c' : K, Φ^[a + k] y = c' • Φ^[b + k] x := fun k => by
    induction k with
    | zero => exact ⟨c, e⟩
    | succ k ih =>
      obtain ⟨c', ih⟩ := ih
      rw [← add_assoc, ← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hΦ _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left b convexMeasureDef_642)
  obtain ⟨c', e'⟩ := st k
  refine ⟨(a + k) % l, Nat.mod_lt _ convexMeasureDef_642, (it ((a + k) / l) _).2 ?_⟩
  rw [← Function.iterate_add_apply, Nat.div_add_mod, e', ← hk]
  exact matrix_linear_le_lem_2338 _ _ ((it b x).1 hx)

namespace ArtinGaloisNs56
variable {δ : ℕ} (S : ArtinGaloisNs56 δ)
abbrev polynomialRingsDef_562 (n : ℕ) (y : τ → S.PolynomialRingsStruct14) : τ → ArtinGaloisStruct462 := suppCoeffDef n fun i => (y i : Q)
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_22 (y : τ → S.PolynomialRingsStruct14) (A : MvPolynomial τ S.PolynomialRingsStruct14) :
    ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred ((eval y A : S.PolynomialRingsStruct14) : Q) n = eval (S.polynomialRingsDef_562 n y) (S.sum_iff_lem n A) := by
  rw [S.mvpoly_poly_eventually_lem]; exact S.artin_galois_iff_of_mvpoly_poly_lem_68 _ A
theorem polynomial_rings_iff_of_mvpoly_poly_lem_60 {y : τ → S.PolynomialRingsStruct14} {A : MvPolynomial τ S.PolynomialRingsStruct14} : eval y A = 0 ↔ ∀ᶠ n in convexMeasureDef_686, eval (S.polynomialRingsDef_562 n y) (S.sum_iff_lem n A) = 0 := by
  rw [← S.mvpoly_poly_iff_lem_6, ← S.mvpoly_poly_eventually_lem]; exact ZeroMemClass.coe_eq_zero.symm
theorem polynomial_rings_eventually_lem_22 {y y' : τ → S.PolynomialRingsStruct14} (h : ∀ᶠ n in convexMeasureDef_686, S.polynomialRingsDef_562 n y = S.polynomialRingsDef_562 n y') : y = y' :=
  _root_.funext fun i => Subtype.ext (polynomial_rings_iff_lem_360.2 (h.mono fun _ a => congrFun a i))
theorem mvpoly_poly_ideal_exists_lem_26 {y : τ → S.PolynomialRingsStruct14} (h : y ≠ 0) : ∀ᶠ n in convexMeasureDef_686, S.polynomialRingsDef_562 n y ≠ 0 :=
  abelian_heights_ne_zero_lem_360 fun z => h (_root_.funext fun i => Subtype.ext (congrFun z i))
theorem polynomial_rings_eventually_lem_66 [Finite τ] (x : ∀ n, τ → (S.d n).K) : ∃ y : τ → S.PolynomialRingsStruct14, ∀ᶠ n in convexMeasureDef_686, S.polynomialRingsDef_562 n y = (S.d n).σ ∘ x n := by
  obtain ⟨y, h⟩ := polynomial_rings_eventually_lem_4 fun n => (S.d n).σ ∘ x n
  exact ⟨fun i => ⟨y i, S.artin_galois_mem_lem_786 (h.mono fun n a => ⟨x n i, (congrFun a i).symm⟩)⟩, h⟩
theorem core_arithmetic_eq_lem_8806 {τ' : Type} [Finite τ'] {F : τ' → MvPolynomial τ S.PolynomialRingsStruct14} {G : ℕ → τ' → MvPolynomial τ ArtinGaloisStruct462}
    (h : ∀ᶠ n in convexMeasureDef_686, ∀ i, S.sum_iff_lem n (F i) = G n i) (t : τ → S.PolynomialRingsStruct14) :
    ∀ᶠ n in convexMeasureDef_686, S.polynomialRingsDef_562 n (fun i => eval t (F i)) = fun i => eval (S.polynomialRingsDef_562 n t) (G n i) := by
  filter_upwards [h, eventually_all.2 fun i => S.polynomial_rings_eventually_of_mvpoly_poly_lem_22 t (F i)] with n a b
  exact _root_.funext fun i => (b i).trans (congrArg _ (a i))
theorem polynomial_rings_eq_lem_138 {t t' : τ → S.PolynomialRingsStruct14} (t0 : t ≠ 0) (h : ∀ᶠ n in convexMeasureDef_686, ∃ c : ArtinGaloisStruct462, S.polynomialRingsDef_562 n t' = c • S.polynomialRingsDef_562 n t) :
    ∃ c : S.PolynomialRingsStruct14, t' = c • t := by
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun l => ?_⟩
  have : t' l * t i = t' i * t l := Subtype.ext (polynomial_rings_iff_lem_360.2 (by
    filter_upwards [h, polynomial_rings_eventually_lem_20 (t' l : Q) (t i), polynomial_rings_eventually_lem_20 (t' i : Q) (t l)] with n ⟨c, a⟩ x y
    have u : IsMvpolyPolyCoeffEventuallyPred (t' l : Q) n = c * IsMvpolyPolyCoeffEventuallyPred (t l : Q) n := congrFun a l
    have v : IsMvpolyPolyCoeffEventuallyPred (t' i : Q) n = c * IsMvpolyPolyCoeffEventuallyPred (t i : Q) n := congrFun a i
    exact x.trans ((by rw [u, v]; ring : _ = _).trans y.symm)))
  exact ((eq_div_iff i0).2 this).trans (div_mul_eq_mul_div _ _ _).symm
theorem polynomial_rings_eq_lem_1870 : ∀ᶠ n in convexMeasureDef_686, ∀ x : ArtinGaloisStruct14 (S.d n).K 1, affineHeight ((S.d n).σ ∘ x) = ht x := by
  obtain ⟨_, E, h, -⟩ := S.fin ∅
  exact h.mono fun n a x => (ArtinGaloisNs3042.matrix_linear_exists_lem_724 (E n) ((S.d n).σ.codRestrict (E n).F a.1 ∘ x)).trans (log_height_eq_zero_lem_26 _ x)
theorem polynomial_rings_exists_lem_300 [Fintype τ] {t : τ → S.PolynomialRingsStruct14} (h : ∀ᶠ n in convexMeasureDef_686, affineHeight (S.polynomialRingsDef_562 n t) ≤ (S.d n).τ) :
    ∃ (c : S.PolynomialRingsStruct14) (y : τ → S.mvpolyPolyDef_32), t = c • S.mvpolyPolyDef_32.subtype ∘ y := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  have k : ComplexAnalyticNs108 (fun n => (S.d n).D) (fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) fun i => (t i : Q) :=
    ⟨1, (h.and S.artin_galois_iff_lem_874).mono fun n a => by
      rw [Nat.cast_one, one_mul, pow_one]
      exact a.1.trans ((le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity))).trans
        (le_mul_of_one_le_left (zero_le_one.trans a.2.2) (Nat.one_le_cast.2 a.2.1)))⟩
  exact ⟨t i, fun l => ⟨t l / t i, Subfield.mem_comap.2 (by rw [map_div₀]; exact (artin_galois_iff_lem_428 S.artin_galois_iff_lem_874).2 (k.core_arithmetic_eq_lem_300 S.artin_galois_iff_lem_874 l i))⟩,
    _root_.funext fun l => (mul_div_cancel₀ _ i0).symm⟩
theorem polynomial_rings_eventually_lem_14 (j : ℤ) : ∀ᶠ n in convexMeasureDef_686, S.core_arithmetic_eq_of_matrix_lem_476 n j < 3 * (S.d n).J := (S.artin_galois_eventually_lem_76 j 1).mono fun n h => by omega
theorem polynomial_rings_eventually_lem_72 (n j : ℕ) : S.core_arithmetic_eq_of_matrix_lem_476 n j = S.j₀ n + j := by simp only [core_arithmetic_eq_of_matrix_lem_476]; omega
theorem polynomial_rings_eventually_lem_68 {j : ℤ} {z : MatrixLinearNs848 → S.PolynomialRingsStruct14} (h : z ∈ S.Y j) : ∀ᶠ n in convexMeasureDef_686, ∃ x ∈ (S.d n).C.X (S.core_arithmetic_eq_of_matrix_lem_476 n j),
    S.polynomialRingsDef_562 n (z ∘ .inr) = (S.d n).σ ∘ x ∧ S.polynomialRingsDef_562 n (z ∘ .inl) = fun i => eval (S.polynomialRingsDef_562 n (z ∘ .inr)) (S.ι n j i) :=
  h.mono fun n ⟨x, a, b⟩ => by
    have k : S.polynomialRingsDef_562 n (z ∘ .inr) = (S.d n).σ ∘ x := _root_.funext fun i => congrFun b (.inr i)
    exact ⟨x, a, k, k ▸ _root_.funext fun i => congrFun b (.inl i)⟩
theorem IsCoreArithmeticExistsPred22 (j : ℤ) (H : ℕ → MatrixLinearNs2040 ArtinGaloisStruct462 1) (h : ∀ᶠ n in convexMeasureDef_686, H n ≠ 0 ∧ ∃ e ≤ n * (S.d n).D, (H n).IsHomogeneous e) :
    ∃ z ∈ S.Y j, ∀ᶠ n in convexMeasureDef_686, eval (S.polynomialRingsDef_562 n (z ∘ .inr)) (H n) ≠ 0 := by
  obtain ⟨x, hx⟩ := polynomial_rings_eventually_lem_10 (p := fun n (x : ArtinGaloisStruct14 (S.d n).K 1) => x ∈ (S.d n).C.X (S.core_arithmetic_eq_of_matrix_lem_476 n j) ∧
      eval ((S.d n).σ ∘ x) (H n) ≠ 0) (by
    filter_upwards [h, S.polynomial_rings_eventually_lem_14 j, polynomial_rings_eventually_lem_32 1] with n ⟨a, e, b, c⟩ l n1
    by_contra z
    refine a (prime_iff_lem_2.1 ((matrix_lt_lem_104 (S.d n).σ).2 ((S.d n).C.gen _ l.le).1) _ e c (b.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ finrank_pos).trans (Nat.le_self_pow (by omega) _)))) ?_)
    rintro _ ⟨x, u, rfl⟩
    exact by_contra fun v => z ⟨x, u, v⟩)
  obtain ⟨z, hz⟩ := S.polynomial_rings_eventually_lem_66 fun n => Sum.elim (fun i => eval (x n) (((S.d n).C.C (S.core_arithmetic_eq_of_matrix_lem_476 n j)).ι i)) (x n)
  refine ⟨z, (hx.and hz).mono fun n a => ⟨x n, a.1.1, a.2.trans (_root_.funext fun i => ?_)⟩, (hx.and hz).mono fun n a => ?_⟩
  · cases i
    exacts [(matrix_linear_iff_of_mvpoly_poly_lem_4 _ _ _).symm, rfl]
  · rw [show S.polynomialRingsDef_562 n (z ∘ .inr) = (S.d n).σ ∘ x n from _root_.funext fun i => congrFun a.2 (.inr i)]
    exact a.1.2
theorem schemes_curves_eq_lem_1218 (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12) (u : S.ArtinGaloisNs1860) : LinearRecurrenceNs12 (S.Y 0) := fun G g => by
  obtain ⟨z, a, b⟩ := S.IsCoreArithmeticExistsPred22 0 (fun n => bind₁ (S.ι n 0) (S.sum_iff_lem n G)) (by
    filter_upwards [S.mvpoly_poly_eventually_lem_8 g.1, u.eventually_gt_atTop G.totalDegree, S.polynomial_rings_eventually_lem_14 0, polynomial_rings_eventually_lem_32 G.totalDegree] with n a b c d
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := PolynomialRingsNs232.tot_deg_eq_lem_24 (S.artin_galois_iff_lem_698 g.2 n) a
    have p := S.card_abs_prod_le_lem n 0
    refine ⟨fun z => b.not_ge ?_, _, (mul_comm _ _).le.trans (Nat.mul_le_mul d ((S.d n).C.le _ c.le)),
      (S.artin_galois_iff_lem_698 g.2 n).aeval _ p.hom.1⟩
    rw [← linear_recurrence_eq_lem_500, ← p.hom.2.totalDegree p.prime.ne_zero]
    exact totalDegree_le_of_dvd_of_isDomain (((artin_galois_prop_of_mvpoly_poly_lem_186 _ _ _ _ p).1 _ linear_recurrence_eq_lem_486).1 z) a)
  refine ⟨z, a, fun e => ((S.polynomial_rings_iff_of_mvpoly_poly_lem_60.1 e).and ((S.polynomial_rings_eventually_lem_68 a).and b)).exists.elim fun n ⟨x, ⟨_, _, _, y⟩, w⟩ => w ?_⟩
  rw [matrix_linear_eq_lem_13820, ← y, x]
theorem polynomial_rings_exists_lem_206 (j : ℤ) (G : MatrixLinearNs2040 S.PolynomialRingsStruct14 1) (g : PolynomialRingsNs232 G) : ∃ z ∈ S.Y j, eval (z ∘ .inr) G ≠ 0 := by
  obtain ⟨z, a, b⟩ := S.IsCoreArithmeticExistsPred22 j (fun n => S.sum_iff_lem n G) (((S.mvpoly_poly_eventually_lem_8 g.1).and (polynomial_rings_eventually_lem_32 G.totalDegree)).mono fun n a =>
    ⟨a.1, _, a.2.trans (Nat.le_mul_of_pos_right _ (S.d n).matrix_linear_le_lem_14), S.artin_galois_iff_lem_698 g.2 n⟩)
  exact ⟨z, a, fun e => ((S.polynomial_rings_iff_of_mvpoly_poly_lem_60.1 e).and b).exists.elim fun n x => x.2 x.1⟩

theorem matrix_linear_eq_of_matrix_lem_4 (j : ℤ) {b : ℕ} (h : ∀ᶠ n in convexMeasureDef_686, S.m n j ≤ b) : ∃ (m : ℕ) (ι : Fin 3 → MatrixLinearNs2040 S.PolynomialRingsStruct14 1) (q : MatrixLinearNs2040 S.PolynomialRingsStruct14 2),
    (m ≤ b ∧ CoreArithmeticInjNs2 m ι q) ∧ (∀ᶠ n in convexMeasureDef_686, ∀ i, S.sum_iff_lem n (ι i) = S.ι n j i) ∧
      ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n q = map (S.d n).σ ((S.d n).C.C (S.core_arithmetic_eq_of_matrix_lem_476 n j)).q := by
  obtain ⟨m, coreArithmeticDef_2492, hm⟩ := artin_galois_eventually_lem_20 h
  choose ι hι using fun i => S.artin_galois_eventually_of_mvpoly_poly_lem_12 (fun n => ((S.d n).C.C (S.core_arithmetic_eq_of_matrix_lem_476 n j)).ι i)
    (h.mono fun n a => (((S.d n).C.C _).hom.1 i).totalDegree_le.trans a)
  obtain ⟨q, hq⟩ := S.artin_galois_eventually_of_mvpoly_poly_lem_12 (fun n => ((S.d n).C.C (S.core_arithmetic_eq_of_matrix_lem_476 n j)).q)
    (h.mono fun n a => ((S.d n).C.C _).hom.2.totalDegree_le.trans a)
  replace hι : ∀ᶠ n in convexMeasureDef_686, ∀ i, S.sum_iff_lem n (ι i) = S.ι n j i := eventually_all.2 hι
  refine ⟨m, ι, q, ⟨coreArithmeticDef_2492, ⟨fun i => S.artin_galois_eventually_lem_142 ((hι.and hm).mono fun n a => ?_), S.artin_galois_eventually_lem_142 ((hq.and hm).mono fun n a => ?_)⟩,
    fun t z => by_contra fun t0 => ?_, prime_prop_of_mvpoly_poly_lem_8 (algebraMap S.PolynomialRingsStruct14 Q) (prime_iff_lem_34.2 (hq.mono fun n a => ?_)), S.artin_galois_iff_lem_728.2 ?_⟩,
    hι, hq⟩
  · rw [a.1, ← a.2]; exact (S.card_abs_prod_le_lem n j).hom.1 i
  · rw [a.1, ← a.2]; exact (S.card_abs_prod_le_lem n j).hom.2
  · obtain ⟨n, a, c, d⟩ := ((S.mvpoly_poly_ideal_exists_lem_26 t0).and (hι.and (eventually_all.2 fun i => S.polynomial_rings_iff_of_mvpoly_poly_lem_60.1 (z i)))).exists
    exact a ((S.card_abs_prod_le_lem n j).nz _ fun i => by rw [← c]; exact d i)
  · change Prime (S.sum_iff_lem n q)
    rw [a]; exact (S.card_abs_prod_le_lem n j).prime
  · filter_upwards [hι, hq, S.artin_galois_eventually_of_mvpoly_poly_lem_14 ι q] with n a c d
    rw [d, _root_.funext a, c, (S.card_abs_prod_le_lem n j).on, sum_iff_lem, map_zero, mvpoly_poly_eventually_lem_26]

theorem val_exists_lem (j : ℤ) : ∃ (φ φ' : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 1) (r : S.PolynomialRingsStruct14), (∀ i, ArtinGaloisNs846 S.mvpolyPolyDef_32 (φ'.F i)) ∧ (φ'.F = fun i => C r * φ.F i) ∧
    ∀ᶠ n in convexMeasureDef_686, ∀ i, S.sum_iff_lem n (φ.F i) = map (S.d n).σ (((S.d n).C.φ (S.core_arithmetic_eq_of_matrix_lem_476 n j)).F i) := by
  have st := (S.polynomial_rings_eventually_lem_14 j).mono fun n => (S.d n).C.step _
  obtain ⟨e, -, he⟩ := artin_galois_eventually_lem_20 (st.mono fun n a => a.2.1)
  have e0 : 0 < e := (st.and he).exists.elim fun n a => a.2 ▸ Nat.pos_of_mul_pos_right
    (a.1.1 ▸ Nat.mul_pos (zero_lt_two.trans_le S.two) (S.card_abs_prod_le_lem n j).nat_deg_exists_lem_2)
  obtain ⟨φ, -, hφ⟩ := S.artin_galois_eventually_lem_50 e0 he fun n => (S.d n).C.φ (S.core_arithmetic_eq_of_matrix_lem_476 n j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ArtinGaloisNs82 S.PolynomialRingsStruct14 1 φ.d, ψ.F = φ.F :=
    ⟨⟨φ.F, φ.hom, fun x h => by_contra fun x0 => φ.matrix_linear_ne_zero_lem_514 x0 (_root_.funext h)⟩, rfl⟩
  have g : GeneralPosition (2 * φ.d) ((· ∘ Sum.inr) '' S.Y j : Set (ArtinGaloisStruct14 S.PolynomialRingsStruct14 1)) := prime_iff_lem_2.2 fun G m a _ c => by_contra fun z =>
    (S.polynomial_rings_exists_lem_206 j G (PolynomialRingsNs232.tot_deg_eq_lem_24 a z).1).elim fun y w => w.2 (c _ ⟨y, w.1, rfl⟩)
  obtain ⟨f₁, r, abelianHeightsDef_526, hr⟩ := ψ.core_arithmetic_prop_lem_28 S.mvpolyPolyDef_32.subtype (X := {x | ∃ (c : S.PolynomialRingsStruct14) (y : ArtinGaloisStruct14 S.mvpolyPolyDef_32 1),
      ψ.arithmeticAction (S.mvpolyPolyDef_32.subtype ∘ x) = c • S.mvpolyPolyDef_32.subtype ∘ y}) ((matrix_lt_lem_104 S.mvpolyPolyDef_32.subtype).1 (g.smul (by
    rintro _ ⟨z, hz, rfl⟩
    have k : ∀ᶠ n in convexMeasureDef_686, S.polynomialRingsDef_562 n (z ∘ .inr) ≠ 0 ∧ affineHeight (S.polynomialRingsDef_562 n (z ∘ .inr)) ≤ (S.d n).τ ∧
        affineHeight (S.polynomialRingsDef_562 n fun i => eval (z ∘ .inr) (φ.F i)) ≤ (S.d n).τ := by
      filter_upwards [S.polynomial_rings_eventually_lem_68 hz, S.polynomial_rings_eventually_lem_14 j, st, S.polynomial_rings_eq_lem_1870, S.core_arithmetic_eq_lem_8806 hφ (z ∘ .inr)] with n ⟨x, a1, a2, _⟩ a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148
      obtain ⟨c, c0, hc⟩ := polynomial_rings_le_lem_1128.2.2.1 x a1
      have lo := (S.d n).low _ a3.le x a1
      rw [polynomial_rings_exists_lem_148, a2]
      refine ⟨fun w => lo.1 (_root_.funext fun i => (map_eq_zero _).1 (congrFun w i)), (polynomial_rings_le_lem_1056 x).trans_le lo.2, ?_⟩
      exact ((congrArg affineHeight (ArtinGaloisNs82.matrix_linear_eq_lem_50 _ (S.d n).σ x)).trans ((polynomial_rings_le_lem_1056 _).trans (log_height_eq_lem_22 _ c0).symm)).trans_le
        ((S.d n).low _ a3 _ hc).2
    obtain ⟨c, y, e1⟩ := S.polynomial_rings_exists_lem_300 (k.mono fun _ a => a.2.1)
    obtain ⟨c', y', e2⟩ := S.polynomial_rings_exists_lem_300 (k.mono fun _ a => a.2.2)
    have c0 : c ≠ 0 := fun w => (k.and (core_arithmetic_eq_zero_lem_248 (K := ArtinGaloisStruct462))).exists.elim fun n a => a.1.1 (by
      rw [e1, w, zero_smul]; exact _root_.funext fun _ => a.2)
    have matrix_linear_eq_lem_9940 : S.mvpolyPolyDef_32.subtype ∘ y = c⁻¹ • (z ∘ .inr) := by rw [e1, inv_smul_smul₀ c0]
    rw [← hψ] at e2
    exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨c⁻¹ ^ φ.d * c', y', by rw [matrix_linear_eq_lem_9940, ArtinGaloisNs82.convex_measure_eq_lem_5700, mul_smul, ← e2]; rfl⟩, matrix_linear_eq_lem_9940⟩))) fun _ h => h
  rw [hψ] at hr
  exact ⟨φ, ⟨fun i => C r * φ.F i, φ.d, φ.d_pos, fun i => (φ.hom i).C_mul r, fun y h => φ.prop_fld_1726 y fun i =>
    (mul_eq_zero.1 (by simpa only [map_mul, eval_C] using h i)).resolve_left abelianHeightsDef_526⟩, r,
    fun i α => by change (C r * φ.F i).coeff α ∈ _; rw [← hr, coeff_map]; exact Subtype.mem _, rfl, hφ⟩

variable {S} {f : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 2} (hf : S.PolynomialRingsNs202 f)
include hf
theorem PolynomialRingsNs202.matrix_linear_eq_lem_192 (j : ℕ) {ι ι' : Fin 3 → MatrixLinearNs2040 S.PolynomialRingsStruct14 1} {m : ℕ} (hm : ∀ i, (ι' i).IsHomogeneous m)
    (h : ∀ᶠ n in convexMeasureDef_686, ∀ i, S.sum_iff_lem n (ι i) = S.ι n j i) (h' : ∀ᶠ n in convexMeasureDef_686, ∀ i, S.sum_iff_lem n (ι' i) = S.ι n (j + 1 : ℕ) i) :
    ∃ φ : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 1, (∀ i, ArtinGaloisNs846 S.mvpolyPolyDef_32 (φ.F i)) ∧ ∃ c : S.PolynomialRingsStruct14, ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i) := by
  obtain ⟨φ, φ', r, a1, a2, a3⟩ := S.val_exists_lem j
  obtain ⟨c, hc⟩ := polynomial_rings_eventually_lem_10 ((S.polynomial_rings_eventually_lem_14 j).mono fun n a => ((S.d n).C.step _ a).2.2.2)
  obtain ⟨γ, hγ⟩ := S.polynomial_rings_eventually_lem_66 fun n (_ : Unit) => c n
  refine ⟨φ', a1, r ^ m * γ (), fun i => ?_⟩
  have k : bind₁ φ.F (ι' i) = C (γ ()) * bind₁ ι (f.F i) := S.artin_galois_iff_lem_728.2 (by
    filter_upwards [h, h', a3, hc, hγ, hf.2, S.artin_galois_eventually_of_mvpoly_poly_lem_14 φ.F (ι' i), S.matrix_linear_eq_of_matrix_lem_680 (C (γ ())) (bind₁ ι (f.F i)),
      S.mvpoly_poly_eventually_lem_38 (τ := Fin (1 + 1)) (γ ()), S.artin_galois_eventually_of_mvpoly_poly_lem_14 ι (f.F i)] with n mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 val_fld_2352 h_eq_hyp_6982 coreArithmeticDef_306 h_eq_hyp_9614
    have := congrArg (map (S.d n).σ) (polynomial_rings_exists_lem_690 i)
    rw [map_mul, map_bind₁, map_bind₁, map_C] at this
    rw [val_fld_2352, h_eq_hyp_6982, coreArithmeticDef_306, h_eq_hyp_9614, _root_.funext mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, _root_.funext polynomial_rings_eq_lem_3516, val_fld_2500, show IsMvpolyPolyCoeffEventuallyPred (γ () : Q) n = (S.d n).σ (c n) from congrFun core_arithmetic_le_lem_4402 (),
      ArtinGaloisNs56.ι, show S.core_arithmetic_eq_of_matrix_lem_476 n (j + 1 : ℕ) = S.core_arithmetic_eq_of_matrix_lem_476 n j + 1 by rw [polynomial_rings_eventually_lem_72, polynomial_rings_eventually_lem_72, add_assoc]]
    exact this)
  rw [PolynomialRingsNs.ArtinGaloisNs82.pull, a2, map_mul, map_pow, mul_assoc, ← k]
  exact PolynomialRingsNs.matrix_linear_eq_lem_5798 (hm i) (C r) φ.F
theorem PolynomialRingsNs202.IsSumPrimeExistsPred2 {l : ℕ} {Z : Finset (MatrixLinearNs2040 S.PolynomialRingsStruct14 2)} (convexMeasureDef_642 : 0 < l) (ne : Z.Nonempty) (polynomial_rings_iff_lem_218 : ∀ G ∈ Z, PolynomialRingsNs232 G)
    (inv : ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).matrix_linear_exists_lem_20 y) G = 0) : ∀ᶠ n in convexMeasureDef_686, ∀ x,
      (∀ G ∈ Z, eval x (S.sum_iff_lem n G) = 0) → MatrixLinearNs2246 (S.d n).f (S.d n).σ n x := by
  classical
  obtain ⟨G₀, matrixLinearDef_936⟩ := ne
  obtain ⟨H, h1, h2⟩ : ∃ H, PolynomialRingsNs232 H ∧ ∀ r ∈ Finset.range l, (f.pow r).pull G₀ ∣ H :=
    ⟨_, Finset.prod_induction (fun r => (f.pow r).pull G₀) PolynomialRingsNs232 (fun _ _ => PolynomialRingsNs232.mul)
      (PolynomialRingsNs232.tot_deg_eq_lem_24 (isHomogeneous_one _ _) one_ne_zero).1 fun r _ => ((f.pow r).tot_deg_ne_zero_lem_4 (polynomial_rings_iff_lem_218 _ matrixLinearDef_936)).1,
      fun r => Finset.dvd_prod_of_mem _⟩
  have ap : ∀ (y : Fin 3 → S.PolynomialRingsStruct14) G, eval y ((f.pow l).pull G) = eval ((f.pow l).matrix_linear_exists_lem_20 y) G := fun y G => (f.pow l).matrix_linear_eq_lem_7390 y G
  filter_upwards [S.mvpoly_poly_eventually_lem_8 h1.1, polynomial_rings_eventually_lem_32 H.totalDegree, (eventually_all_finset Z).2 fun G _ => hf.pull l G,
    (eventually_all_finset _).2 fun r (_ : r ∈ Finset.range l) => hf.pull r G₀,
    (eventually_all_finset _).2 fun r s => abs_iff_lem_190.1 (_root_.map_dvd (map (algebraMap S.PolynomialRingsStruct14 Q)) (h2 r s)),
    (eventually_all_finset Z).2 fun G s => S.ideal_prime_eq_zero_lem (Z := Z) (A := (f.pow l).pull G) fun y h => (ap y G).trans ((inv y).1 h G s),
    (eventually_all_finset Z).2 fun G s => S.ideal_prime_eq_zero_lem (Z := Z.image (f.pow l).pull) (A := G) fun y h =>
      (inv y).2 (fun G' s' => (ap y G').symm.trans (h _ (Finset.mem_image_of_mem _ s'))) G s] with n mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 val_fld_2352 x hx g
  refine g ⟨_, _, mvpoly_poly_eq_lem_1986, S.artin_galois_iff_lem_698 h1.2 n, polynomial_rings_eq_lem_4406, fun y ⟨_, a, b, c, e⟩ nz => nz ?_⟩
  obtain ⟨r, r1, r2⟩ := polynomial_rings_exists_lem_176 (Z := fun y => ∀ G ∈ Z, eval y (S.sum_iff_lem n G) = 0) convexMeasureDef_642
    (fun y => ⟨fun h G s => (polynomial_rings_eq_lem_3516 G s y).symm.trans (val_fld_2500 G s y h), fun h G s => val_fld_2352 G s y
      (Finset.forall_mem_image.2 fun G' s' => (polynomial_rings_eq_lem_3516 G' s' y).trans (h G' s'))⟩)
    (fun c y h G s => by rw [matrix_linear_eq_lem_136 (S.artin_galois_iff_lem_698 (polynomial_rings_iff_lem_218 G s).2 n), h G s, mul_zero])
    (fun c y => ⟨c ^ δ, _root_.funext fun i => by
      have := matrix_linear_eq_lem_136 (((S.d n).f.hom i).map (S.d n).σ) c y
      rw [eval_map, eval_map] at this
      exact this⟩) hx e
  exact zero_dvd_iff.1 (((polynomial_rings_exists_lem_690 r (Finset.mem_range.2 r1) y).trans (r2 _ matrixLinearDef_936)).symm.dvd.trans
    (_root_.map_dvd (eval y) (core_arithmetic_le_lem_4402 r (Finset.mem_range.2 r1))))
theorem PolynomialRingsNs202.mvpoly_poly_eq_lem (j : ℤ) {ι : Fin 3 → MatrixLinearNs2040 S.PolynomialRingsStruct14 1} (h : ∀ᶠ n in convexMeasureDef_686, ∀ i, S.sum_iff_lem n (ι i) = S.ι n j i) : One f ι := by
  intro l Z convexMeasureDef_642 ne polynomial_rings_iff_lem_218 inv t t' t0 z
  rcases eq_or_ne t' 0 with rfl | t1
  · exact ⟨0, (zero_smul _ _).symm⟩
  have k : ∀ t : Fin 2 → S.PolynomialRingsStruct14, (∀ G ∈ Z, eval (fun i => eval t (ι i)) G = 0) → ∀ᶠ n in convexMeasureDef_686,
      MatrixLinearNs2246 (S.d n).f (S.d n).σ n (((S.d n).C.C (S.core_arithmetic_eq_of_matrix_lem_476 n j)).IsConvexMeasureExistsPred2 (S.polynomialRingsDef_562 n t)) := fun t z => by
    filter_upwards [hf.IsSumPrimeExistsPred2 convexMeasureDef_642 ne polynomial_rings_iff_lem_218 inv, S.core_arithmetic_eq_lem_8806 h t, (eventually_all_finset Z).2 fun G s => S.polynomial_rings_iff_of_mvpoly_poly_lem_60.1 (z G s)] with n a b c
    rw [b] at c
    rw [← S.witt_eq_of_prime_lem_20]
    exact a _ c
  refine S.polynomial_rings_eq_lem_138 t0 ?_
  filter_upwards [S.polynomial_rings_eventually_lem_14 j, S.mvpoly_poly_ideal_exists_lem_26 t0, S.mvpoly_poly_ideal_exists_lem_26 t1, k t fun G s => (z G s).1, k t' fun G s => (z G s).2] with n a b c d e
  exact (S.d n).C.one _ a.le _ _ b c d e
end ArtinGaloisNs56

theorem polynomial_rings_eq_lem_2190 : IsPolynomialRingsEqPred36 := fun artin_galois_prop_of_mvpoly_poly_lem_186 fx δ S f hf => by
  refine ⟨S.schemes_curves_eq_lem_1218 artin_galois_prop_of_mvpoly_poly_lem_186, fun u => ?_⟩
  obtain ⟨b, hb⟩ := not_forall.1 (mt tendsto_atTop.2 u)
  choose m ι q a1 a2 a3 using fun j : ℕ => S.matrix_linear_eq_of_matrix_lem_4 j (b := δ * b) (((S.coreArithmeticDef_804 j).and (polynomial_rings_eventually_lem_54 hb)).mono fun n a => by
    have := (not_le.1 a.2).le
    rw [ArtinGaloisNs56.m, show S.core_arithmetic_eq_of_matrix_lem_476 n 0 = S.j₀ n from S.polynomial_rings_eventually_lem_72 n 0] at this
    rw [ArtinGaloisNs56.m, S.polynomial_rings_eventually_lem_72]
    exact a.1.2.2.trans (Nat.mul_le_mul_left _ this))
  choose φ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun j => hf.matrix_linear_eq_lem_192 j (a1 (j + 1)).2.hom.1 (a2 j) (a2 (j + 1))
  refine ⟨δ * b, m, ι, q, φ, ⟨a1, fun j => (polynomial_rings_eq_lem_4406 j).imp fun c e i => (e i).trans
    (congrArg (fun A => C c * bind₁ (ι j) A) (map_id _).symm)⟩, mvpoly_poly_eq_lem_1986, fun i j d => ?_, fun j => hf.mvpoly_poly_eq_lem j (a2 j),
    fun j => ⟨fun z hz => S.polynomial_rings_eventually_lem_22 ?_, S.polynomial_rings_exists_lem_206 j⟩, fun j => fx δ S f hf j⟩
  · obtain ⟨n, c1, ⟨c2, matrix_linear_eq_lem_12938⟩, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := ((abs_iff_lem_190.1 (_root_.map_dvd (map (algebraMap S.PolynomialRingsStruct14 Q)) d)).and
      (((a3 i).and (a3 j)).and ((S.polynomial_rings_eventually_lem_14 i).and (S.polynomial_rings_eventually_lem_14 j)))).exists
    have := (S.d n).C.ne _ combinatoricsGraphDef_634.le _ combinatoricsGraphDef_290.le (polynomial_rings_dvd_of_mvpoly_poly_lem_16 (S.d n).σ (by rw [← c2, ← matrix_linear_eq_lem_12938]; exact c1))
    rw [S.polynomial_rings_eventually_lem_72, S.polynomial_rings_eventually_lem_72] at this
    omega
  · filter_upwards [S.polynomial_rings_eventually_lem_68 hz, S.core_arithmetic_eq_lem_8806 (a2 j) (z ∘ .inr)] with n ⟨_, _, _, x⟩ y using x.trans y.symm

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
