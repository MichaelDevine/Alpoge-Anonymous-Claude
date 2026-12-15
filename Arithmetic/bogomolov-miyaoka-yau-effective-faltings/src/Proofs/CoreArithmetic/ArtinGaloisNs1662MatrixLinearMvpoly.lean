import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1662
open ArtinGaloisNs1868.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def matrix_linear_prop_of_mvpoly_poly_lem_16 (x : L) (t e : K) : L := (x - algebraMap K L t) / algebraMap K L e

def Flat (x : L) (T : Finset K) (O : Subring L) : Prop := ∀ t ∈ T, ∃ e, IsMatrixLinearNeZeroPred60 O (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e)

variable {x f y : L} {T : Finset K} {a t e e' : K}

theorem mvpoly_poly_tot_deg_iff_lem_10 {U : ValuationSubring L} : IsMatrixLinearNeZeroPred60 U.toSubring y ↔ U.valuation y = 1 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have a1 := (U.valuation_le_one_iff y).2 h1
    have a2 := (U.valuation_le_one_iff y⁻¹).2 h2
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))] at a2
    exact le_antisymm a1 a2
  · intro h
    exact ⟨fun z => by simp [z] at h, (U.valuation_le_one_iff y).1 h.le,
      (U.valuation_le_one_iff y⁻¹).1 (by simp [h])⟩

theorem schemes_curves_mem_lem_240 {O O' : Subring L} (h : O ≤ O') (u : IsMatrixLinearNeZeroPred60 O y) : IsMatrixLinearNeZeroPred60 O' y := ⟨u.1, h u.2.1, h u.2.2⟩

theorem Flat.mono {O O' : Subring L} (h : O ≤ O') (u : Flat x T O) : Flat x T O' :=
  fun t ht => (u t ht).imp fun _ => schemes_curves_mem_lem_240 h

theorem mvpoly_poly_tot_deg_exists_lem_10 (h : matrix_linear_prop_of_mvpoly_poly_lem_16 x t e ≠ 0) : x - algebraMap K L t ≠ 0 ∧ algebraMap K L e ≠ 0 := by
  simpa only [matrix_linear_prop_of_mvpoly_poly_lem_16, div_ne_zero_iff] using h

theorem card_norm_abs_eq_zero_lem (x : L) (a t : K) (he : e ≠ 0) (e' : K) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 x t e' = matrix_linear_prop_of_mvpoly_poly_lem_16 x a e * algebraMap K L (e / e') + algebraMap K L ((a - t) / e') := by
  have : algebraMap K L e ≠ 0 := (map_ne_zero _).2 he
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_div₀, map_sub]
  rw [div_mul_div_cancel₀ this, ← add_div, sub_add_sub_cancel]

theorem core_arithmetic_prop_lem_462 {U V : ValuationSubring L} (hU : WittSubspaceWeightNs2 W U) (hV : WittSubspaceWeightNs2 W V) (h : U.toSubring ≤ V.toSubring)
    (h1 : IsMatrixLinearNeZeroPred60 V.toSubring (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e)) (h2 : IsMatrixLinearNeZeroPred60 U.toSubring (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e')) :
    IsMatrixLinearNeZeroPred60 U.toSubring (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e) := by
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := mvpoly_poly_tot_deg_exists_lem_10 h1.1
  have convexMeasureDef_106 := (mvpoly_poly_tot_deg_exists_lem_10 h2.1).2
  have c1 : algebraMap K L (e' / e) = matrix_linear_prop_of_mvpoly_poly_lem_16 x t e * (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e')⁻¹ := by
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_div₀]; field_simp
  have c2 : algebraMap K L (e / e') = (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e)⁻¹ * matrix_linear_prop_of_mvpoly_poly_lem_16 x t e' := by
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_div₀]; field_simp
  have d1 : algebraMap K L (e' / e) ∈ U.toSubring := (hU _).2 ((hV _).1 (c1 ▸ mul_mem h1.2.1 (h h2.2.2)))
  have d2 : algebraMap K L (e / e') ∈ U.toSubring := (hU _).2 ((hV _).1 (c2 ▸ mul_mem h1.2.2 (h h2.2.1)))
  refine ⟨h1.1, ?_, ?_⟩
  · simpa only [c1, inv_mul_cancel_right₀ h2.1] using mul_mem d1 h2.2.1
  · simpa only [c2, mul_inv_cancel_right₀ h2.1] using mul_mem d2 h2.2.2

theorem convex_measure_eq_lem_1628 {V : ValuationSubring L} (h : ConvexMeasureNs1152 K V y) : V.valuation y = 1 :=
  le_antisymm ((V.valuation_le_one_iff y).2 h.1) (by simpa using h.2 0)

theorem core_arithmetic_ne_zero_lem_730 {V : ValuationSubring L} (h : ConvexMeasureNs1152 K V (matrix_linear_prop_of_mvpoly_poly_lem_16 x a e)) : e ≠ 0 :=
  (map_ne_zero _).1 (mvpoly_poly_tot_deg_exists_lem_10 (mvpoly_poly_tot_deg_iff_lem_10.2 (convex_measure_eq_lem_1628 h)).1).2

theorem matrix_linear_dvd_of_ideal_prime_lem {V : ValuationSubring L} (hV : WittSubspaceWeightNs2 W V) (h : ConvexMeasureNs1152 K V (matrix_linear_prop_of_mvpoly_poly_lem_16 x a e)) (m : matrix_linear_prop_of_mvpoly_poly_lem_16 x t e' ∈ V) :
    e / e' ∈ W ∧ (a - t) / e' ∈ W := by
  have e0 := core_arithmetic_ne_zero_lem_730 h
  have n : algebraMap K L e ≠ 0 := (map_ne_zero _).2 e0
  have k : matrix_linear_prop_of_mvpoly_poly_lem_16 x t e' = (matrix_linear_prop_of_mvpoly_poly_lem_16 x a e - algebraMap K L ((t - a) / e)) * algebraMap K L (e / e') := by
    simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, map_div₀, map_sub]
    rw [← sub_div, div_mul_div_cancel₀ n, sub_sub_sub_cancel_right]
  have m1 : algebraMap K L (e / e') ∈ V := by
    rw [← V.valuation_le_one_iff] at m ⊢
    rw [k, map_mul] at m
    exact (le_mul_of_one_le_left' (h.2 _)).trans m
  refine ⟨(hV _).1 m1, (hV _).1 ?_⟩
  have := sub_mem m (mul_mem h.1 m1)
  rwa [card_norm_abs_eq_zero_lem x a t e0 e', add_sub_cancel_left] at this

theorem matrix_linear_mem_lem_1210 (U : ValuationSubring L) (ha : a ∈ W) : algebraMap K L a ∈ core_arithmetic_eq_lem_236 W f U := by
  have k : ∀ φ : L, ∀ z ∈ gen W.toSubring {φ}, z ∈ tendsto_eq_lem_112 W.toSubring φ := fun φ z hz =>
    core_arithmetic_iff_lem_894.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  obtain ⟨φ, p1, p2⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U :=
    (U.mem_or_inv_mem f).elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  exact Subring.subset_closure ⟨φ, p1, p2, 1, one_mem _, map_one _, by
    rw [one_mul]; exact k _ _ (core_arithmetic_iff_lem_466 ha)⟩

variable [IsAlgClosed K] [CoreArithmeticNs2252 K L]

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem core_arithmetic_iff_lem_882 (Q : CoreArithmeticNs226 K L) (h : ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) (ht : t ∈ T) (he : e ≠ 0) : Q.1 (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e) = 1 := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, map_div₀, Q.2.2 e he, div_one]
  rw [not_or, not_lt] at h
  refine le_antisymm ((Q.1.map_sub _ _).trans (max_le h.1 (abs_le_lem_1042 Q t))) (not_lt.1 fun c => h.2 ?_)
  rwa [Q.mvpoly_poly_eq_lem_994 c]

theorem log_eventually_lem_32 (hx : Transcendental K x) (T : Finset K) :
    ∃ A : Finset (CoreArithmeticNs226 K L), ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T := by
  have : {P : CoreArithmeticNs226 K L | 1 < P.1 x ∨ P.ev x ∈ T}.Finite :=
    (abs_eq_lem_320 hx (T.finite_toSet.insert 0)).subset fun P hP => hP.imp P.artin_galois_iff_lem_592 id
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

variable [CharZero K] (h : CoreArithmeticStruct142) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem artin_galois_mem_lem_880 (b : MatrixLinearNs118 L W) : b.ring.toSubring ≤ b.1.V.toSubring := fun y hy =>
  ((((h.basic K L W hq).2.2.2.1 b).2 y).2.1.1 hy).1

theorem core_arithmetic_iff_of_val_lem (b : MatrixLinearNs118 L W) (hy : b.1.V.valuation y = 1) :
    IsMatrixLinearNeZeroPred60 b.ring.toSubring y ↔ b.2.1 (b.1.zmodZmodDef y) = 1 := by
  obtain ⟨-, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ((h.basic K L W hq).2.2.2.1 b).2 y
  have m := (b.1.V.valuation_le_one_iff y).1 hy.le
  rw [mvpoly_poly_tot_deg_iff_lem_10, eq_iff_le_not_lt, eq_iff_le_not_lt, linear_recurrence_eq_lem_500, ValuationSubring.valuation_le_one_iff, linear_recurrence_eq_lem_486]
  simp only [m, true_and]

theorem core_arithmetic_lt_of_matrix_lem (hx : Transcendental K x) (V : Comp2 L W) (t : K) : ∃ e, V.V.valuation (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e) = 1 := by
  obtain ⟨e, he⟩ := ((h.basic K L W hq).2.2.1 V).2.1 (x - algebraMap K L t)
  refine ⟨e, ?_⟩
  rw [matrix_linear_prop_of_mvpoly_poly_lem_16, map_div₀, ← he, div_self ((map_ne_zero _).2 (sub_ne_zero.2 fun c => artin_galois_iff_lem_116.1 hx ⟨t, c.symm⟩))]

theorem core_arithmetic_iff_lem_550 (hx : Transcendental K x) (T : Finset K) (V : Comp2 L W) :
    ∃ S : Finset (CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14), ∀ P, P ∈ S ↔ ¬ Flat x T (MatrixLinearNs118.ring ⟨V, P⟩).toSubring := by
  obtain ⟨core_arithmetic_le_lem_4728, -, core_arithmetic_le_lem_2850, -⟩ := h.basic K L W hq
  have core_arithmetic_le_lem_3670 := (core_arithmetic_le_lem_2850 V).1
  choose e he using core_arithmetic_lt_of_matrix_lem h hq hx V
  have : {P : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14 | ¬ Flat x T (MatrixLinearNs118.ring ⟨V, P⟩).toSubring}.Finite := by
    refine (T.finite_toSet.biUnion fun t _ => convex_measure_lt_lem_4 (k := ResidueField W) (V.val_iff_lem_198.2 (he t))).subset
      fun P hP => by_contra fun c => hP fun t ht => ⟨e t, (core_arithmetic_iff_of_val_lem h hq ⟨V, P⟩ (he t)).2 (by_contra fun n => c ?_)⟩
    exact Set.mem_biUnion ht n
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

theorem core_arithmetic_not_of_val_lem (b : MatrixLinearNs118 L W) (ht : t ∈ T) (h1 : b.1.V.valuation (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e) = 1)
    (h2 : b.2.1 (b.1.zmodZmodDef (matrix_linear_prop_of_mvpoly_poly_lem_16 x t e)) ≠ 1) : ¬ Flat x T b.ring.toSubring := fun c => by
  obtain ⟨e', u⟩ := c t ht
  exact h2 ((core_arithmetic_iff_of_val_lem h hq b h1).1
    (core_arithmetic_prop_lem_462 ((h.basic K L W hq).2.2.2.1 b).1 b.1.above (artin_galois_mem_lem_880 h hq b) (mvpoly_poly_tot_deg_iff_lem_10.2 h1) u))

theorem core_arithmetic_not_lem_8 (hT : T.Nonempty) (Q : CoreArithmeticNs226 K L) (hQ : 1 < Q.1 x ∨ Q.ev x ∈ T) :
    ¬ Flat x T (SchemesCurvesStruct118 W Q).toSubring := fun c => by
  have k := ((h.basic K L W hq).2.2.2.2 Q).2
  have one : ∀ t ∈ T, Q.1 (x - algebraMap K L t) = 1 := fun t ht => by
    obtain ⟨e, u0, u1, core_arithmetic_eq_lem_20322⟩ := c t ht
    have a1 := ((k _).2.1.1 u1).1
    have a2 := ((k _).2.1.1 core_arithmetic_eq_lem_20322).1
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at a2
    have := le_antisymm a1 a2
    rwa [matrix_linear_prop_of_mvpoly_poly_lem_16, map_div₀, Q.2.2 e ((map_ne_zero _).1 (mvpoly_poly_tot_deg_exists_lem_10 u0).2), div_one] at this
  obtain ⟨t, ht⟩ := hT
  have le : Q.1 x ≤ 1 := by
    simpa using (Q.1.map_add (x - algebraMap K L t) (algebraMap K L t)).trans (max_le (one t ht).le (abs_le_lem_1042 Q t))
  exact (Q.schemes_curves_le_lem_178 le).ne (one _ (hQ.resolve_left le.not_gt))

theorem core_arithmetic_prop_lem_1614 (hf : Transcendental K f) (b : MatrixLinearNs118 L W) (ha : a ∈ T) (hm : ConvexMeasureNs1152 K b.1.V (matrix_linear_prop_of_mvpoly_poly_lem_16 x a e))
    (ho : matrix_linear_prop_of_mvpoly_poly_lem_16 x a e ∈ b.core_arithmetic_eq_lem_236 f ∨ (matrix_linear_prop_of_mvpoly_poly_lem_16 x a e)⁻¹ ∈ b.core_arithmetic_eq_lem_236 f) (c : Flat x T b.ring.toSubring) : Flat x T (b.core_arithmetic_eq_lem_236 f) := by
  have hb := ((h.basic K L W hq).2.2.2.1 b).1
  have k := (h.val_fld_5898 K L W hq f hf b.ring hb).2.2.2.1
  obtain ⟨e₀, u₀⟩ := c a ha
  have u := mvpoly_poly_tot_deg_iff_lem_10.1 (core_arithmetic_prop_lem_462 hb b.1.above (artin_galois_mem_lem_880 h hq b) (mvpoly_poly_tot_deg_iff_lem_10.2 (convex_measure_eq_lem_1628 hm)) u₀)
  have z : matrix_linear_prop_of_mvpoly_poly_lem_16 x a e ∈ b.core_arithmetic_eq_lem_236 f := ho.elim id fun i => by
    simpa only [inv_inv, MatrixLinearNs118.core_arithmetic_eq_lem_236] using k _ i (by simp [u])
  intro t ht
  obtain ⟨e', u'⟩ := c t ht
  obtain ⟨g1, g2⟩ := matrix_linear_dvd_of_ideal_prime_lem b.1.above hm (artin_galois_mem_lem_880 h hq b u'.2.1)
  have m : matrix_linear_prop_of_mvpoly_poly_lem_16 x t e' ∈ b.core_arithmetic_eq_lem_236 f := by
    rw [card_norm_abs_eq_zero_lem x a t (core_arithmetic_ne_zero_lem_730 hm) e']
    exact add_mem (mul_mem z (matrix_linear_mem_lem_1210 _ g1)) (matrix_linear_mem_lem_1210 _ g2)
  exact ⟨e', u'.1, m, k _ m (mvpoly_poly_tot_deg_iff_lem_10.1 u')⟩

theorem core_arithmetic_prop_lem_3922 (hx : Transcendental K x) (hf : Transcendental K f) (b : MatrixLinearNs118 L W)
    (h1 : ∀ b' : MatrixLinearNs118 L W, b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f → b' = b)
    (h2 : ∀ Q : CoreArithmeticNs226 K L, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q) = b.core_arithmetic_eq_lem_236 f → ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) : Flat x T b.ring.toSubring := by
  obtain ⟨hb, hb'⟩ := (h.basic K L W hq).2.2.2.1 b
  refine Flat.mono (h.val_fld_5898 K L W hq f hf b.ring hb).2.2.1 fun t ht => ?_
  obtain ⟨e, he⟩ := core_arithmetic_lt_of_matrix_lem h hq hx b.1 t
  have u := mvpoly_poly_tot_deg_iff_lem_10.2 he
  have e0 : e ≠ 0 := (map_ne_zero _).1 (mvpoly_poly_tot_deg_exists_lem_10 u.1).2
  have k := h.locality K L W hq f hf b.ring hb (hb' f).1
  refine ⟨e, u.1, k _ (fun b' a1 a2 => ?_) fun Q a => ?_, k _ (fun b' a1 a2 => ?_) fun Q a => ?_⟩
  · rw [h1 b' a1 a2]; exact u.2.1
  · exact (core_arithmetic_iff_lem_882 Q (h2 Q a) ht e0).le
  · rw [h1 b' a1 a2]; exact u.2.2
  · rw [map_inv₀, core_arithmetic_iff_lem_882 Q (h2 Q a) ht e0, inv_one]

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1662
