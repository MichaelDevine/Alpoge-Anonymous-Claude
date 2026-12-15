import Proofs.MatrixLinear.PDerivEq210

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P
open PureShimura.ArtinGaloisNs1350 Matrix Polynomial
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

variable {T : CombinatoricsGraphNs618} {m m' : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p j l : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {y y' : κ}
theorem core_arithmetic_eq_lem_11858 {a : m.A V ⊤} (h : T.PolynomialRingsNs64 j a.1) : idealDerivDef_2 r j (r a) := ⟨0, a, 1, (zero_add j).symm ▸ h, fun s x => by simp, by simp, by simp⟩
theorem core_arithmetic_eq_lem_22508 (h : idealDerivDef_2 r j y) (h' : idealDerivDef_2 r l y') : idealDerivDef_2 r (j + l) (y * y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, polynomial_rings_le_lem_1128⟩, d', a', b', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h, h'
  exact ⟨d + d', a * a', b * b', add_add_add_comm d j d' l ▸ zmod_eq_lem_358 a1 mvpoly_poly_eq_lem_1986, zmod_eq_lem_358 a2 polynomial_rings_eq_lem_4406, by simp [a3, polynomial_rings_eq_lem_3516], by
    rw [map_mul, map_mul, ← polynomial_rings_le_lem_1128, ← polynomial_rings_exists_lem_690]; ring⟩
theorem core_arithmetic_eq_lem_23798 (h : idealDerivDef_2 r j y) (h' : idealDerivDef_2 r j y') : idealDerivDef_2 r j (y + y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, polynomial_rings_le_lem_1128⟩, d', a', b', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h, h'
  exact ⟨d + d', a * b' + b * a', b * b', fun s x => by
    simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, a1 s x, a2 s x, mvpoly_poly_eq_lem_1986 s x, polynomial_rings_eq_lem_4406 s x]; ring, zmod_eq_lem_358 a2 polynomial_rings_eq_lem_4406,
    by simp [a3, polynomial_rings_eq_lem_3516], by simp only [map_add, map_mul, ← polynomial_rings_le_lem_1128, ← polynomial_rings_exists_lem_690]; ring⟩
theorem core_arithmetic_eq_lem_12342 (n : ℤ) : idealDerivDef_2 r 0 n := map_intCast r n ▸ core_arithmetic_eq_lem_11858 fun s x => by simp
theorem abs_eq_lem_1480 (h : idealDerivDef_2 r (l + j) y) (h' : idealDerivDef_2 r l y') : idealDerivDef_2 r j (y / y') := by
  obtain rfl | z := eq_or_ne y' 0
  · rw [div_zero, ← map_zero r]
    exact core_arithmetic_eq_lem_11858 fun s x => by simp
  obtain ⟨⟨d, a, b, a1, a2, a3, polynomial_rings_le_lem_1128⟩, d', a', b', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h, h'
  exact ⟨d + (d' + l), a * b', b * a', (show d + (l + j) + d' = d + (d' + l) + j by ring) ▸ zmod_eq_lem_358 a1 polynomial_rings_eq_lem_4406, zmod_eq_lem_358 a2 mvpoly_poly_eq_lem_1986,
    by simp [a3, ← polynomial_rings_exists_lem_690, polynomial_rings_eq_lem_3516, z], by rw [map_mul, map_mul, ← polynomial_rings_le_lem_1128, ← polynomial_rings_exists_lem_690]; field_simp⟩
theorem matrix_det_eq_lem_50 (h : idealDerivDef_2 r j y) (n : ℕ) : idealDerivDef_2 r (j * n) (y ^ n) :=
  n.rec (by simpa using core_arithmetic_eq_lem_12342 1) fun n ih => by rw [pow_succ]; exact core_arithmetic_eq_lem_22508 ih h
theorem det_ne_zero_of_matrix_lem_56 {n : ℕ} {A : Matrix (Fin n) (Fin n) κ} (h : ∀ i j, idealDerivDef_2 r 0 (A i j)) : idealDerivDef_2 r 0 A.det := by
  rw [det_apply']
  exact Finset.sum_induction _ _ (fun _ _ => core_arithmetic_eq_lem_23798) (by simpa using core_arithmetic_eq_lem_12342 0) fun σ _ => core_arithmetic_eq_lem_22508 (core_arithmetic_eq_lem_12342 _)
    (Finset.prod_induction _ (idealDerivDef_2 r 0) (fun _ _ => core_arithmetic_eq_lem_22508) (by simpa using core_arithmetic_eq_lem_12342 1) fun i _ => h _ _)

theorem core_arithmetic_eq_lem_10994 {f g : T.R} (h : T.PolynomialRingsNs64 (l + j) (f * g)) (h' : T.PolynomialRingsNs64 l g) (z : g ≠ 0) : T.PolynomialRingsNs64 j f := fun s x => by
  have : T.artinGaloisDef_1432 f = monomial j f := mul_right_cancel₀ (b := monomial l g) (by simpa) (by
    rw [monomial_mul_monomial, add_comm, ← artin_galois_eq_lem_9866 h, ← artin_galois_eq_lem_9866 h', map_mul])
  exact (artin_galois_eq_lem_920 f x s).symm.trans (by rw [this, eval₂_monomial, mul_comm]; rfl)
theorem core_arithmetic_eq_lem_18068 (I : MatrixLinearNs1568 m) : T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) (m.J I) := by
  choose t ht using fun b : Fin T.n => (T.matrix_linear_iff_lem_150 _).2 ⟨1, _, _, m.matrix_linear_mem_lem_1776 (I b.succ), m.matrix_linear_mem_lem_1776 (I 0), rfl⟩
  have e := m.jac I t ht
  rw [convex_measure_eq_lem_7024] at e
  obtain ⟨d, f, g, f1, g1, q⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [q] at e
  obtain rfl | z := eq_or_ne g 0
  · rw [show m.J I = 0 by simpa using e]
    exact fun s x => by simp
  refine core_arithmetic_eq_lem_10994 ?_ g1 z
  rw [inj_eq_lem_352 (a₁ := m.J I * g) (a₂ := f * (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν)) (by
    have : T.ι g ≠ 0 := by simpa using z
    simp only [map_mul, map_pow, e]
    field_simp)]
  simpa using zmod_eq_lem_358 f1 (zmod_eq_lem_358 (tot_deg_le_of_mvpoly_poly_lem_204 (m.matrix_linear_mem_lem_1776 (I 0)) _) T.val_fld_3136.2)
theorem deg_eq_lem_74 (c : m.κ →₀ ℕ) (I : MatrixLinearNs1568 m) : T.PolynomialRingsNs64 (c.degree + (1 + (T.k * (T.n + 1) + 1))) (complexAnalyticDef_2 m c I) :=
  zmod_eq_lem_358 (m.deg_eq_lem c) (zmod_eq_lem_358 (m.matrix_linear_mem_lem_1776 _) (core_arithmetic_eq_lem_18068 I))
theorem core_arithmetic_iff_lem_754 (i : m.κ) : SumStruct2 r (zmodZmodDef_140 m V i) = monomial 1 (r (zmodZmodDef_140 m V i)) := poly_coeff_mem_lem_2 (m.matrix_linear_mem_lem_1776 i)

theorem lam (R : ConvexMeasureNs1340 r) : ∃ Λ : κ →+* RatFunc κ, (∀ a, Λ (r a) = algebraMap _ _ (SumStruct2 r a)) ∧
    ∀ j y, idealDerivDef_2 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j := by
  have i := IsFractionRing.injective κ[X] (RatFunc κ)
  obtain ⟨Λ, h⟩ := polynomialRingsDef_528 R ((algebraMap κ[X] (RatFunc κ)).comp (SumStruct2 r)) fun a => ((map_eq_zero_iff _ i).trans
    ⟨fun z => by rw [← combinatorics_graph_eq_lem_6178, z, eval_zero], fun z => (combinatorics_graph_le_lem_148 R (z.trans (map_zero r).symm)).trans (map_zero _)⟩).trans (R.1 a)
  refine ⟨Λ, h, fun j y => ?_⟩
  obtain ⟨a, a', z, q⟩ := mvpoly_poly_exists_lem_126 R y
  rw [← mul_left_inj' ((_root_.map_ne_zero Λ).2 z), ← map_mul, q, h, h, ← RatFunc.algebraMap_monomial, RingHom.comp_apply,
    RingHom.comp_apply, ← map_mul, i.eq_iff]
  exact ⟨fun d => (combinatorics_graph_iff_lem_396 R).1 d a a' q, combinatorics_graph_exists_lem_498 R z q⟩
theorem core_arithmetic_eq_lem_13248 (R : ConvexMeasureNs1340 r) {χ : κ' →+* κ} {N : ℕ} (g : MatrixLinearNs556 r r' χ N) {y : κ'} (h : idealDerivDef_2 r' j y) : idealDerivDef_2 r j (χ y) := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e : ∀ j (a : m'.A V ⊤), T.PolynomialRingsNs64 j a.1 → idealDerivDef_2 r j (χ (r' a)) := fun j a h => (k _ _).2 ((combinatorics_graph_eq_lem_770 (f := (Λ.comp χ).comp r')
    (g := (eval₂RingHom (RatFunc.C.comp χ) RatFunc.X).comp (SumStruct2 r')) (fun a c => by
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [poly_coeff_mem_lem_2 (convex_measure_eq_zero_lem_658 c), polynomial_rings_eq_lem_4406] using (k _ _).1 (core_arithmetic_eq_lem_11858 (convex_measure_eq_zero_lem_658 mvpoly_poly_eq_lem_1986)))
    (fun i => by simpa [core_arithmetic_iff_lem_754] using (k _ _).1 (g.1 i)) a).trans (by simp [poly_coeff_mem_lem_2 h]))
  obtain ⟨d, a, b, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h
  rw [eq_div_of_mul_eq a3 polynomial_rings_le_lem_1128, map_div₀]
  exact abs_eq_lem_1480 (e _ a a1) (e _ b a2)
theorem submodule_eq_lem_242 {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : Subring L} (c : ∀ a, a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤ → χ (r a) ∈ O)
    (z : ∀ i, χ (r (zmodZmodDef_140 m V i)) * t ∈ O) (a : m.A V ⊤) : (SumStruct2 r a).eval₂ χ t ∈ O := by
  obtain ⟨b, h, e⟩ := m.core_arithmetic_le_lem_2526 (S := (O.comap ((eval₂RingHom χ t).comp (SumStruct2 r))).map (m.A V ⊤).subtype)
    (fun b k => ⟨⟨_, m.matrix_linear_mem_lem_932 k⟩, by simpa [poly_coeff_mem_lem_2 (a := ⟨_, m.matrix_linear_mem_lem_932 k⟩) (matrix_linear_mem_lem_526 b)] using c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨zmodZmodDef_140 m V i, by simpa [core_arithmetic_iff_lem_754] using z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem val_exists_lem_60 (G : ArtinGaloisNs636 m V p) (cp : m.IsDiffMatrixExistsPred6 V) {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : ValuationSubring L}
    (c : ∀ a, a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤ → χ (r a) ∈ O) (z : ∀ i, χ (r (zmodZmodDef_140 m V i)) * t ∈ O) (i : m.κ) (u : O.valuation (χ (r (zmodZmodDef_140 m V i)) * t) = 1) :
    ∃ c ∈ m.χ, ∃ I, O.valuation ((SumStruct2 r ⟨_, combinatorics_graph_mem_lem_292 G c I⟩).eval₂ χ t) = 1 ∧
      O.valuation (χ (r ⟨_, schemes_curves_mem_lem_16 G I⟩) * t ^ (T.k * (T.n + 1) + 1)) = 1 := by
  have s := submodule_eq_lem_242 (O := O.toSubring) χ t c z
  have h := artin_galois_eq_lem_7100 G ((eval₂RingHom χ t).comp (SumStruct2 r)) s
  obtain ⟨c₀, hc, k⟩ := h.2 i cp (by simpa [core_arithmetic_iff_lem_754] using u)
  obtain ⟨I, k⟩ := h.1 c₀ hc k
  have := (polynomial_rings_eq_of_matrix_lem_20 (s (⟨_, m.matrix_linear_mem_lem_1684 V c₀⟩ * zmodZmodDef_140 m V (I 0))) (s ⟨_, schemes_curves_mem_lem_16 G I⟩) (by
    rw [← eval₂_mul, ← map_mul, mul_assoc]; exact k)).2
  rw [poly_coeff_mem_lem_2 (a := ⟨_, schemes_curves_mem_lem_16 G I⟩) (core_arithmetic_eq_lem_18068 I), eval₂_monomial] at this
  exact ⟨c₀, hc, I, k, this⟩
theorem schemes_curves_eventually_of_mvpoly_poly_lem (G : ArtinGaloisNs636 m V p) (R : ConvexMeasureNs1340 r) : ∃ c ∈ m.χ, ∃ I, r ⟨_, combinatorics_graph_mem_lem_292 G c I⟩ ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨w, u⟩ := g.matrix_linear_dvd_of_ideal_prime_lem
  obtain ⟨c, hc, I, k⟩ := val_exists_lem_40 G u
  exact ⟨c, hc, I, fun z => ((u _).2.2 ((R.1 _).1 z)).ne k⟩
theorem det_eq_lem_86 (G : ArtinGaloisNs636 m V p) (c) (I : MatrixLinearNs1568 m) : r ⟨_, combinatorics_graph_mem_lem_292 G c I⟩ = r ⟨_, m.matrix_linear_mem_lem_1684 V c⟩ * (r (zmodZmodDef_140 m V (I 0)) * r ⟨_, schemes_curves_mem_lem_16 G I⟩) := by
  rw [← map_mul, ← map_mul]; rfl

variable {c : m.κ →₀ ℕ} {I : MatrixLinearNs1568 m} {D : Fin (T.n + 1) → Derivation ℤ κ κ} (d : MatrixLinearRingNs4 p r c I D)
include d
theorem mvpoly_poly_deriv_eq_lem_24 {L : Type} [Field L] (χ : κ →+* L) (δ : Fin (T.n + 1) → Derivation ℤ L L) (u : Fin (T.n + 1) → κ) :
    (of fun i b => δ i (χ (u b))).det = (of fun i b => δ i (χ (r (zmodZmodDef_140 m V (I b))))).det * χ (of fun i b => D i (u b)).det := by
  rw [χ.map_det, ← det_mul]
  exact congrArg det (Matrix.ext fun i b => d.span L χ ((δ i).toLinearMap.toAddMonoidHom.comp χ.toAddMonoidHom)
    (fun a b => (congrArg (δ i) (map_mul χ a b)).trans ((δ i).leibniz _ _)) (u b))
theorem det_eq_lem_282 {t : κ} (h : idealDerivDef_2 r 0 t) {u : Fin (T.n + 1) → κ} (h' : ∀ b, idealDerivDef_2 r 1 (u b)) :
    (of fun i b => D i (u b * t)).det = t ^ (T.n + 1) * (of fun i b => D i (u b)).det := by
  obtain rfl | z := eq_or_ne t 0
  · rw [zero_pow T.n.succ_ne_zero, zero_mul]
    exact det_eq_zero_of_row_eq_zero 0 fun j => by simp
  have e := det_one_add_replicateCol_mul_replicateRow (ι := Unit) (fun i => D i t / t) fun i => r (zmodZmodDef_140 m V (I i))
  rw [dotProduct, Finset.sum_congr rfl fun i _ => mul_div_assoc' _ _ _, ← Finset.sum_div, d.coeff_eq_lem_692 0 t h, Nat.cast_zero, zero_mul,
    zero_div, add_zero] at e
  rw [← one_mul (det (of fun i b => D i (u b))), ← congrArg (· * _) e, ← det_mul, ← congrArg (t ^ ·) (Fintype.card_fin (T.n + 1)),
    ← det_smul, add_mul, one_mul, Matrix.mul_assoc]
  refine congrArg det (Matrix.ext fun i b => ?_)
  simp [mul_apply, d.coeff_eq_lem_692 1 _ (h' b)]
  field_simp
  ring
theorem core_arithmetic_prop_lem_202 (G : ArtinGaloisNs636 m V p) (R : ConvexMeasureNs1340 r) (hc : c ∈ m.χ) (h0 : r ⟨_, combinatorics_graph_mem_lem_292 G c I⟩ ≠ 0) (h : idealDerivDef_2 r (j + 1) y) (i : Fin (T.n + 1)) :
    idealDerivDef_2 r j (D i y) := by
  obtain ⟨Λ, k, e⟩ := lam R
  let : Differential κ := ⟨D i⟩
  have s : ∀ j (a : m.A V ⊤), T.PolynomialRingsNs64 j a.1 → RatFunc.C (D i (r a)) * RatFunc.X ^ j = RatFunc.X * Λ (D i (r a)) := fun j a h => by
    have := matrix_linear_eq_zero_lem_706 G R hc h0 Λ (.mk' (fun a => algebraMap _ _ (Differential.mapCoeffs (SumStruct2 r a)) - RatFunc.X * Λ (D i (r a)))
      fun a b => by simp only [map_add]; ring) (fun a b => by
        simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, k]; ring) (fun b => by
        have : D i (r (zmodZmodDef_140 m V (I b))) = if i = b then 1 else 0 := congrFun₂ d.dual i b
        rw [AddMonoidHom.mk'_apply, core_arithmetic_iff_lem_754, Differential.mapCoeffs_monomial, show Differential.deriv _ = _ from this, this]
        split_ifs <;> simp) a
    rwa [AddMonoidHom.mk'_apply, poly_coeff_mem_lem_2 h, Differential.mapCoeffs_monomial, RatFunc.algebraMap_monomial, sub_eq_zero] at this
  have core_arithmetic_le_lem_1694 := (e _ _).1 h
  obtain ⟨n, a, b, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h
  have s1 := s _ a a1
  simp only [← polynomial_rings_le_lem_1128, Derivation.leibniz, smul_eq_mul, map_add, map_mul, core_arithmetic_le_lem_1694, (e _ _).1 (core_arithmetic_eq_lem_11858 a2)] at s1
  exact (e _ _).2 (mul_left_cancel₀ (mul_ne_zero ((_root_.map_ne_zero RatFunc.C).2 a3) (pow_ne_zero (n + 1) RatFunc.X_ne_zero)) (by
    linear_combination (RatFunc.C y * RatFunc.X ^ (j + 1)) * s _ b a2 - s1))

end PureShimura.SchemesCurvesNs.P
