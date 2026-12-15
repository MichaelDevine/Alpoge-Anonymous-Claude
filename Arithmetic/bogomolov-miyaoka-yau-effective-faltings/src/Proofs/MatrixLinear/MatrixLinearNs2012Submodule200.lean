import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing WithZero
open scoped Classical
namespace MatrixLinearNs2254

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem submoduleDef_200 (h : ConvexMeasureNs280) (D : CoreArithmeticNs1746 k F) (A : Finset (CoreArithmeticNs226 k F)) (τ : CoreArithmeticNs226 k F → F) (w : CoreArithmeticNs226 k F → k)
    (hτ : ∀ P, P.1 (τ P) = exp (D P)) (d : 2 * (genus k F : ℤ) - 1 + A.card ≤ D.degree) :
    ∃ y ∈ matrixDef_200 D, ∀ P ∈ A, P.1 (y / τ P - algebraMap k F (w P)) < 1 := by
  obtain ⟨y, hy, e⟩ := (h k F).2 D (D - ∑ Q ∈ A, IsConvexMeasureExistsPred2 Q) (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
    (by simp; omega) (fun P => algebraMap k F (w P) * τ P) fun P => by
      rw [map_mul, hτ]; exact mul_le_of_le_one_left' (abs_le_lem_1042 P _)
  refine ⟨y, hy, fun P a => ?_⟩
  have t0 : τ P ≠ 0 := fun z => by simpa [z] using (hτ P).symm
  have e : P.1 (algebraMap k F (w P) * τ P - y) ≤ exp ((D - ∑ Q ∈ A, IsConvexMeasureExistsPred2 Q) P) := e P
  have q : (D - ∑ Q ∈ A, IsConvexMeasureExistsPred2 Q : CoreArithmeticNs1746 k F) P = D P - 1 := by simp [Finsupp.single_apply, a]
  rw [div_sub' t0, map_div₀, Valuation.map_sub_swap, mul_comm, hτ, div_lt_one₀ (by simp [pos_iff_ne_zero])]
  exact e.trans_lt (by rw [q, exp_lt_exp]; omega)

theorem schemes_curves_exists_lem_2 (h : ConvexMeasureNs280) {D : CoreArithmeticNs1746 k F} (g : (genus k F : ℤ) = 0) (d : D.degree = 0) :
    ∃ y : F, y ≠ 0 ∧ D + val_iff_lem_160 k y = 0 := by
  have e := (h k F).1 D (by omega)
  obtain ⟨y, hy, sumDef_200⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := matrixDef_200 D) fun z => by
    rw [tensorLiouvilleDef_12, z, finrank_bot] at e
    omega
  refine ⟨y, sumDef_200, ?_⟩
  have p := (artin_galois_iff_lem_658 sumDef_200).1 hy
  have q : (val_iff_lem_160 k y + D).degree = 0 := by rw [map_add, deriv_deg_le_of_mvpoly_poly_lem, d, add_zero]
  rw [add_comm]
  ext P
  by_contra c
  exact c ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => p R).1 q P (Finsupp.mem_support_iff.2 c))

omit [CharZero k] in
theorem artin_galois_mem_lem_690 {D : CoreArithmeticNs1746 k F} {x s : F} (s0 : s ≠ 0) (hx : x ∈ matrixDef_200 (D + val_iff_lem_160 k s)) : x * s ∈ matrixDef_200 D := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [artin_galois_iff_lem_658 (mul_ne_zero x0 s0), witt_subspace_ne_zero_lem_262 x0 s0, add_assoc, add_comm _ D]
    exact (artin_galois_iff_lem_658 x0).1 hx

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L}

theorem convex_measure_eq_lem_2384 (c : MatrixLinearNs1722 W f) (b : MatrixLinearNs118 L W) (a : b.1 ∈ tot_deg_sum_prod_exists_lem W f) :
    b.2.1 (b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) = exp (c.E b.1 b.2) := by
  rw [c.closed b a]; exact b.2.sum_eq_zero_lem_206 (b.1.val_iff_lem_198.2 (c.unit b a))

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L]

theorem sum_mem_lem_1314 (h : WittSubspaceStruct292) (hW : ∀ q : ℚ, (q : K) ∈ W) (c : MatrixLinearNs1722 W f) (N : Finset (MatrixLinearNs118 L W))
    (w : Subring L → ResidueField W) {V : Comp2 L W} (hV : V ∈ tot_deg_sum_prod_exists_lem W f)
    (d : 2 * V.g - 1 + (N.filter fun b => b.1 = V).card ≤ (c.E V).degree) : ∃ y ∈ matrixDef_200 (c.E V), ∀ p, ⟨V, p⟩ ∈ N →
      p.1 (y / V.zmodZmodDef (c.t (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, p⟩ f)) - algebraMap _ _ (w (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, p⟩ f))) < 1 := by
  obtain ⟨_, _, core_arithmetic_eq_lem_15176, -⟩ := h.basic K L W hW
  have := (core_arithmetic_eq_lem_15176 V).1
  have inj : Function.Injective fun p : CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14 => (⟨V, p⟩ : MatrixLinearNs118 L W) :=
    fun p q e => by cases e; rfl
  have le : (N.preimage _ inj.injOn).card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn _ (fun p a => Finset.mem_filter.2 ⟨Finset.mem_preimage.1 a, rfl⟩) inj.injOn
  obtain ⟨y, hy, e⟩ := submoduleDef_200 h.IsAbsExistsPred204 (c.E V) (N.preimage _ inj.injOn) (fun p => V.zmodZmodDef (c.t (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, p⟩ f)))
    (fun p => w (MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, p⟩ f)) (fun p => convex_measure_eq_lem_2384 c ⟨V, p⟩ hV) (by unfold Comp2.g at d; omega)
  exact ⟨y, hy, fun p a => e p (Finset.mem_preimage.2 a)⟩

theorem matrix_linear_prop_lem_1252 (h : WittSubspaceStruct292) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q) (c : MatrixLinearNs1722 W f)
    (w : Subring L → ResidueField W) {y : ∀ V : Comp2 L W, V.PolynomialRingsStruct14} (hy : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, y V ∈ matrixDef_200 (c.E V))
    (e : ∀ b ∈ ν.N, b.2.ev (y b.1 / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) = w (b.core_arithmetic_eq_lem_236 f)) : c.IsPolynomialRingsExistsPred340 y :=
  ⟨hy, fun b b' a a' l => by
    by_cases q : b = b'
    · subst q; rfl
    · have two := (h.exact K L W hW f m Q ν).2.1
      rw [e b (two b b' a a' l q).1, e b' (two b' b a' a l.symm (Ne.symm q)).1, l]⟩

theorem abs_le_lem_2164 (h : WittSubspaceStruct292) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q) (c : MatrixLinearNs1722 W f) {b : MatrixLinearNs118 L W}
    (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (d : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V ≠ b.1 → 2 * V.g - 1 + ν.convexMeasureDef_14 V ≤ (c.E V).degree)
    (d' : 2 * b.1.g + ν.convexMeasureDef_14 b.1 ≤ (c.E b.1).degree) :
    ∃ z ∈ matrixDef_200 c.D, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, z ∈ V.V) ∧ b.2.1 (b.1.zmodZmodDef z) = exp (c.E b.1 b.2) := by
  choose! y hy e using fun V (hV : V ∈ tot_deg_sum_prod_exists_lem W f) => sum_mem_lem_1314 h hW c (insert b ν.N) 1 hV (by
    rw [Finset.filter_insert]
    split_ifs with q
    · subst q
      have := Finset.card_insert_le b (ν.N.filter fun a => a.1 = b.1)
      unfold ArtinGaloisNs3152.convexMeasureDef_14 at d'
      omega
    · exact d V hV (Ne.symm q))
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V a _ => by
    by_cases q : V = b.1
    · subst q; omega
    · exact d V a q) y (matrix_linear_prop_lem_1252 h hW ν c 1 hy fun a n => a.2.mvpoly_poly_eq_lem_994 (e a.1 (ν.on a n) a.2 (Finset.mem_insert_of_mem n)))
  refine ⟨x, hx, fun V a => (r V a).1, ?_⟩
  have := b.2.1.map_one_add_of_lt (e b.1 hb b.2 (Finset.mem_insert_self _ _))
  rw [Pi.one_apply, map_one, add_sub_cancel, map_div₀, convex_measure_eq_lem_2384 c b hb, div_eq_one_iff_eq (by simp)] at this
  rw [(r _ hb).2, this]

theorem trivial (h : WittSubspaceStruct292) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q) (c : MatrixLinearNs1722 W f) {V₀ : Comp2 L W}
    (h₀ : V₀ ∈ tot_deg_sum_prod_exists_lem W f) (d : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V ≠ V₀ → 2 * V.g - 1 + ν.convexMeasureDef_14 V ≤ (c.E V).degree) (g : V₀.g = 0)
    (e₀ : c.E V₀ = 0) (self : ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.core_arithmetic_eq_lem_236 f = a'.core_arithmetic_eq_lem_236 f → a = a') :
    ∃ z ∈ matrixDef_200 c.D, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, z ∈ V.V) ∧ V₀.zmodZmodDef z = 1 := by
  have : ∀ O : Subring L, ∃ w : ResidueField W, ∀ a ∈ ν.N, a.1 = V₀ → a.core_arithmetic_eq_lem_236 f = O →
      a.2.ev (1 / a.1.zmodZmodDef (c.t (a.core_arithmetic_eq_lem_236 f))) = w := fun O => by
    by_cases q : ∃ a ∈ ν.N, a.1 = V₀ ∧ a.core_arithmetic_eq_lem_236 f = O
    · obtain ⟨a, n, p, rfl⟩ := q
      exact ⟨_, fun a' n' p' l => by rw [self a' n' a n p' p l]⟩
    · exact ⟨0, fun a n p l => (q ⟨a, n, p, l⟩).elim⟩
  choose w hw using this
  choose! y hy e using fun V (hV : V ∈ tot_deg_sum_prod_exists_lem W f) (q : V ≠ V₀) => sum_mem_lem_1314 h hW c ν.N w hV (d V hV q)
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g, e₀]) self d (fun V => if V = V₀ then 1 else y V)
    (matrix_linear_prop_lem_1252 h hW ν c w (fun V a => by
      split_ifs with q
      · subst q
        exact e₀ ▸ artin_galois_iff_lem_392.2 fun _ => by simp
      · exact hy V a q) fun a n => by
      split_ifs with q
      · exact hw _ a n q rfl
      · exact a.2.mvpoly_poly_eq_lem_994 (e a.1 (ν.on a n) q a.2 n))
  exact ⟨x, hx, fun V a => (r V a).1, by rw [(r _ h₀).2, ite_eq_left rfl]⟩

theorem mvpolyPolyDef_18 (h : WittSubspaceStruct292) (hW : ∀ q : ℚ, (q : K) ∈ W) (tr : Transcendental K f) (c : MatrixLinearNs1722 W f) {s : L}
    (u : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation s = 1) :
    ∃ c' : MatrixLinearNs1722 W f, c'.D = c.D + val_iff_lem_160 K s ∧ ∀ V, c'.E V = c.E V + val_iff_lem_160 _ (V.zmodZmodDef s) := by
  obtain ⟨_, _, core_arithmetic_eq_lem_15176, -⟩ := h.basic K L W hW
  obtain ⟨c', -, coreArithmeticDef_430, coreArithmeticDef_222⟩ := (h.sections K L W hW f tr).2.2 c ⟨fun _ => s, -val_iff_lem_160 K s, fun V => -val_iff_lem_160 _ (V.zmodZmodDef s),
    fun a n => u _ n, fun R => by rw [Finsupp.neg_apply, supp_eq_lem_4], fun a n => by
      have := (core_arithmetic_eq_lem_15176 a.1).1
      rw [Finsupp.neg_apply, supp_eq_lem_4]⟩ (-1)
  exact ⟨c', by rw [coreArithmeticDef_430, neg_one_zsmul, neg_neg], fun V => by rw [coreArithmeticDef_222, neg_one_zsmul, neg_neg]⟩

end MatrixLinearNs2254
open MatrixLinearNs2254

theorem artin_galois_eq_lem_7012 (h : WittSubspaceStruct292) : MatrixLinearNs2012.WittSubspaceNs64 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c b hb _ d d'
  obtain d' | ⟨g, d', self⟩ := d'
  · exact abs_le_lem_2164 h hW ν c hb d d'
  obtain ⟨_, _, core_arithmetic_eq_lem_15176, -⟩ := h.basic K L W hW
  have : ∀ V : Comp2 L W, ∃ y : V.PolynomialRingsStruct14, y ≠ 0 ∧ (V = b.1 → c.E V + val_iff_lem_160 _ y = 0) := fun V => by
    by_cases q : V = b.1
    · subst q
      have := (core_arithmetic_eq_lem_15176 b.1).1
      exact (schemes_curves_exists_lem_2 h.IsAbsExistsPred204 g d').imp fun y a => ⟨a.1, fun _ => a.2⟩
    · exact ⟨1, one_ne_zero, fun e => (q e).elim⟩
  choose y sumDef_200 hy using this
  obtain ⟨s, hs⟩ := (h.closure K L W hW f ν.tr).2.2.2.2.2.2.2.2 y
  have u : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation s = 1 := fun V a => V.val_iff_lem_198.1 ((hs V a).2.trans_ne (sumDef_200 V))
  have s0 : s ≠ 0 := fun z => by simpa [z] using u _ hb
  obtain ⟨c', coreArithmeticDef_430, coreArithmeticDef_222⟩ := mvpolyPolyDef_18 h hW ν.tr c u
  obtain ⟨x, hx, r, r'⟩ := MatrixLinearNs2254.trivial h hW ν c' hb (fun V a q => by
    have := (core_arithmetic_eq_lem_15176 V).1
    rw [coreArithmeticDef_222, map_add, deriv_deg_le_of_mvpoly_poly_lem, add_zero]; exact d V a q) g (by rw [coreArithmeticDef_222, (hs _ hb).2, hy _ rfl]) self
  have hz : x * s ∈ matrixDef_200 c.D := MatrixLinearNs2254.artin_galois_mem_lem_690 s0 (artin_galois_le_lem_3462 coreArithmeticDef_430.le hx)
  have r₁ : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x * s ∈ V.V := fun V a => V.V.mul_mem x s (r V a) (hs V a).1
  refine ⟨x * s, hz, r₁, ?_⟩
  have := (core_arithmetic_eq_lem_15176 b.1).1
  rw [b.1.zmod_le_lem_74 (r _ hb) (hs _ hb).1, r', one_mul, (hs _ hb).2, b.2.sum_eq_zero_lem_206 (sumDef_200 _),
    eq_neg_of_add_eq_zero_left (hy _ rfl), Finsupp.neg_apply, supp_eq_lem_4]

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
