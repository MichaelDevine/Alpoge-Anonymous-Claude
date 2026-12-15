import Proofs.ArtinGalois.ArtinGaloisNs460PolynomialRingsNs448

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module ArtinGaloisNs858
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} [H : CoreArithmeticNs104 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : MatrixLinearNs118 L W} {V : Comp2 L W}
  {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

theorem sum_prod_ne_zero_lem_10 {k F : Type} [Field k] [Field F] [Algebra k F] (P : CoreArithmeticNs226 k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.nat_deg_exists_lem (x / y) = P.nat_deg_exists_lem x - P.nat_deg_exists_lem y := by
  rw [eq_sub_iff_add_eq, ← P.artin_galois_ne_zero_lem_4 (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem artin_galois_eq_lem_10138 {k F : Type} [Field k] [Field F] [Algebra k F] {P : CoreArithmeticNs226 k F} {x y : F} (h : P.1 x = P.1 y) :
    P.nat_deg_exists_lem x = P.nat_deg_exists_lem y := by rw [CoreArithmeticNs226.nat_deg_exists_lem, h, CoreArithmeticNs226.nat_deg_exists_lem]

def artin_galois_eq_lem_7100 (z : L) (b : MatrixLinearNs118 L W) (G h : K[X][Y]) : ComplexAnalyticNs64 K L m :=
  ⟨f, z, G, h, if e : ∃ j, ν.core_arithmetic_eq_lem_14220 j = b then some e.choose else none⟩

theorem artin_galois_iff_lem_358 {G h : K[X][Y]} {j} : (artin_galois_eq_lem_7100 ν z b G h).core_arithmetic_eq_lem_14220 = some j ↔ ν.core_arithmetic_eq_lem_14220 j = b := by
  simp only [artin_galois_eq_lem_7100]
  split_ifs with e
  · rw [Option.some_inj]
    exact ⟨fun i => i ▸ e.choose_spec, fun i => ν.inj (e.choose_spec.trans i.symm)⟩
  · exact iff_of_false (by simp) fun i => e ⟨j, i⟩

theorem val_lt_lem_78 (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) {j} (e : b.core_arithmetic_eq_lem_236 f = (ν.core_arithmetic_eq_lem_14220 j).core_arithmetic_eq_lem_236 f) : ν.core_arithmetic_eq_lem_14220 j = b :=
  (only ν (ν.prop_fld_576 j) (ν.off j) hb e).symm

theorem artin_galois_eq_of_val_lem_14 (T : ν.ConvexMeasureAlgebraNs) (s : b ∈ ν.N ∨ b ∈ Set.range ν.core_arithmetic_eq_lem_14220) (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) {a : W}
    (h : b.ring.valuation (f - algebraMap K L a) < 1) : b.2.nat_deg_exists_lem (b.1.zmodZmodDef (f - algebraMap K L a)) = 1 := by
  obtain ⟨a', h1, h2⟩ := T.1 b s
  rwa [artin_galois_eq_lem_1988 hb.1 (a' := ⟨a', (W.valuation_le_one_iff _).1 h1.le⟩) (val_iff_lem_170.1 h).2 (artin_galois_ne_zero_lem_770 h2).2.2]

theorem artin_galois_lt_lem_842 (T : ν.ConvexMeasureAlgebraNs) (hr : f ∈ b.ring) {j} (e : ν.core_arithmetic_eq_lem_14220 j = b) :
    core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q j)) = b.core_arithmetic_eq_lem_236 f ∧ f - algebraMap K L ((Q j).ev f) ∈ b.core_arithmetic_eq_lem_236 f ∧
      (Q j).1 (f - algebraMap K L ((Q j).ev f)) < 1 ∧ b.2.nat_deg_exists_lem (b.1.zmodZmodDef (f - algebraMap K L ((Q j).ev f))) = 1 := by
  subst e
  have m := artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 _) hr core_arithmetic_mem_lem_604
  obtain ⟨h1, h2, h3⟩ := val_lt_lem_194 ν.tr hr (ν.centre j).symm m
  exact ⟨(ν.centre j).symm, h1, h2,
    artin_galois_eq_of_val_lem_14 ν T (.inr ⟨j, rfl⟩) (ν.prop_fld_576 j) (a := ⟨_, (artin_galois_le_lem_1226 ν.tr (ν.centre j).symm m).2⟩) h3⟩

theorem sum_ne_zero_lem_30 (T : ν.ConvexMeasureAlgebraNs) (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (hr : f ∈ b.ring) (G h : K[X][Y]) :
    (∀ P, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = b.core_arithmetic_eq_lem_236 f → P.nat_deg_exists_lem ((artin_galois_eq_lem_7100 ν z b G h).coeff_tot_deg_le_of_abs_lem Q) = (∑ j, IsConvexMeasureExistsPred2 (Q j)) P) ∧
    ∀ b' : MatrixLinearNs118 L W, b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f → b'.1.zmodZmodDef ((artin_galois_eq_lem_7100 ν z b G h).coeff_tot_deg_le_of_abs_lem Q) ≠ 0 ∧
      b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef ((artin_galois_eq_lem_7100 ν z b G h).coeff_tot_deg_le_of_abs_lem Q)) = ∑ j, if ν.core_arithmetic_eq_lem_14220 j = b' then 1 else 0 := by
  have linear_recurrence_eq_lem_486 {P j} (e : core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = b.core_arithmetic_eq_lem_236 f) (i : Q j = P) : ν.core_arithmetic_eq_lem_14220 j = b :=
    val_lt_lem_78 ν hb (by rw [ν.centre, i, e])
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  cases hm : (artin_galois_eq_lem_7100 ν z b G h).core_arithmetic_eq_lem_14220 with
  | none =>
    have n (j) : ν.core_arithmetic_eq_lem_14220 j ≠ b := fun i => by simp [(artin_galois_iff_lem_358 ν).2 i] at hm
    simp only [ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, hm, Option.elim, Comp2.ideal_iff_lem_106]
    refine ⟨fun P e => ?_, fun b' _ e => ⟨one_ne_zero, ?_⟩⟩
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (linear_recurrence_eq_lem_486 e i)]; simp [CoreArithmeticNs226.nat_deg_exists_lem]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (val_lt_lem_78 ν hb (by rw [i, e]))]; simp [CoreArithmeticNs226.nat_deg_exists_lem]
  | some j =>
    have i := (artin_galois_iff_lem_358 ν).1 hm
    obtain ⟨h1, h2, h3, h4⟩ := artin_galois_lt_lem_842 ν T hr i
    obtain ⟨h5, core_arithmetic_eq_lem_23628⟩ := ((H.h.combinatorics_graph_eq_lem_462 K L W H.rat f m Q ν).2 b hb (i ▸ ν.off j) _ h1).2 _ h2 h4 h3
    rw [show (artin_galois_eq_lem_7100 ν z b G h).coeff_tot_deg_le_of_abs_lem Q = f - algebraMap K L ((Q j).ev f) by rw [ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, hm]; rfl]
    refine ⟨fun P e => ?_, fun b' hb' e => ?_⟩
    · rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj ((linear_recurrence_eq_lem_486 e i').trans i.symm))) (by simp)]
      split_ifs with s
      · exact s ▸ h5
      · rw [CoreArithmeticNs226.nat_deg_exists_lem, (artin_galois_le_lem_1226 ν.tr e h2).1.antisymm (not_lt.1 fun l => s (core_arithmetic_eq_lem_23628 P e l).symm)]; simp
    · obtain rfl := only ν hb (i ▸ ν.off j) hb' e
      rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj (i'.trans i.symm))) (by simp), if_pos i]
      exact ⟨(artin_galois_ne_zero_lem_770 h4).1, h4⟩

structure GeneralPosition (d : Derivation K L L) (C : CoreArithmeticNs1746 K L) (O : Subring L) (l : L) : Prop where
  ne : l ≠ 0
  generic : ∀ P, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = O → P.nat_deg_exists_lem l = -(C + ∑ j, IsConvexMeasureExistsPred2 (Q j) : CoreArithmeticNs1746 K L) P
  closed : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = O → ∀ x δ, PolynomialRingsNs448 d x b.1 δ → b.1.zmodZmodDef (l / d x) ≠ 0 ∧
    b.2.nat_deg_exists_lem (b.1.zmodZmodDef (l / d x)) = b.2.nat_deg_exists_lem (δ b.2.u) - (if b ∈ ν.N then 1 else 0) - ∑ j, if ν.core_arithmetic_eq_lem_14220 j = b then 1 else 0

variable {a : W} {G h p : K[X][Y]} (c : ArtinGaloisNs3044 f z b a G h) {d : Derivation K L L}
include c ν

theorem deriv_eq_lem_498 {P : CoreArithmeticNs226 K L} (e : core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = b.core_arithmetic_eq_lem_236 f) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  have l := artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem
  have f1 := (artin_galois_le_lem_1226 ν.tr e (l core_arithmetic_mem_lem_604)).1
  have u : P.1 (aevalAeval f z h) = 1 := (artin_galois_le_lem_1226 ν.tr e (c.artin_galois_mem_lem_1200 ν.tr c.hmem)).1.antisymm (not_lt.1 fun i =>
    (artin_galois_lt_lem_514 ν.tr (artin_galois_eq_lem_7096 W P) (artin_galois_eq_lem_3492 b) e (e ▸ c.artin_galois_mem_lem_1200 ν.tr c.hmem) (val_lt_lem_74 i)).ne c.hunit)
  have key (y) (hy : ∀ P : CoreArithmeticNs226 K L, P.1 f ≤ 1 → P.1 y ≤ 1) : aevalAeval f z h * y ∈ gen (⊤ : Subring K) {f, z} := by
    rcases eq_or_ne y 0 with rfl | sumDef_200
    · simp
    obtain ⟨μ, core_arithmetic_ne_zero_lem_264, -, m⟩ := tensorLiouvilleDef_6 (W := W) ν.tr sumDef_200 hy
    have := mul_mem (matrix_linear_eq_lem_1564 le_top le_rfl (c.denom _ m)) (core_arithmetic_iff_lem_466 (Subring.mem_top μ))
    rwa [mul_assoc, div_mul_cancel₀ _ (by simpa)] at this
  refine generic c.eqn ν.tr d P f1 (artin_galois_le_lem_1226 ν.tr e (l c.mem)).1 fun x hx => ?_
  have := separable_exists_lem_6 ν.tr
  obtain ⟨s, hs⟩ := sum_mem_of_separable_lem_2 ν.tr inferInstance
  have reg (q : L → K[X]) (P : CoreArithmeticNs226 K L) (i : P.1 f ≤ 1) : P.1 (∑ g ∈ s, aeval f (q g) * g) ≤ 1 :=
    P.1.map_sum_le fun g hg => (map_mul _ _ _).trans_le (mul_le_one' (artin_galois_exists_lem_860 P i _) ((hs P i).1 g hg))
  obtain ⟨q, q', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (hs P f1).2 x hx
  exact ⟨_, key _ (reg q'), by rw [map_mul, u, linear_recurrence_eq_lem_486, one_mul], by rw [mul_assoc, mul_comm _ x, linear_recurrence_eq_lem_500]; exact key _ (reg q)⟩

theorem deriv_ne_zero_lem_54 (hd : d ≠ 0) (hb : b'.1 ∈ tot_deg_sum_prod_exists_lem W f) (e : b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f) {δ} (D : PolynomialRingsNs448 d x b'.1 δ) :
    b'.1.zmodZmodDef (aevalAeval f z (derivative G)) ≠ 0 ∧
      b'.2.nat_deg_exists_lem (δ (b'.1.zmodZmodDef f) / b'.1.zmodZmodDef (aevalAeval f z (derivative G))) =
      b'.2.nat_deg_exists_lem (δ b'.2.u) - if b' ∈ ν.N then 1 else 0 := by
  have linear_recurrence_eq_lem_96 := schemes_curves_ne_zero_lem_158 D.1 (artin_galois_eq_lem_6438 hb)
  by_cases n : b ∈ ν.N
  · obtain ⟨h1, h2, h3⟩ := (coreArithmeticDef_22 ν c hd n).2 b' hb e.symm
    have := artin_galois_eq_lem_10138 (schemes_curves_ne_zero_lem_194 D.1 _ h2).2
    rw [artin_galois_eq_lem_8572 hb.1, map_sub, δ.map_algebraMap, sub_zero] at this
    exact ⟨(artin_galois_ne_zero_lem_770 h1).1, by rw [sum_prod_ne_zero_lem_10 _ linear_recurrence_eq_lem_96 (artin_galois_ne_zero_lem_770 h1).1, this, h1, if_pos h3]⟩
  · obtain rfl := only ν c.on n hb e
    have u := (val_iff_lem_78.1 (val_eq_lem_124 ν c n)).2
    have k := congrArg b'.2.1 (eq_neg_of_add_eq_zero_left (deriv_eq_zero_lem_32 ν c hb D))
    rw [Valuation.map_neg, map_mul, map_mul, u, one_mul, (schemes_curves_ne_zero_lem_194 D.1 _ c.one).2] at k
    have sumDef_200 : b'.1.zmodZmodDef (aevalAeval f z (derivative G)) ≠ 0 := fun i => linear_recurrence_eq_lem_96 (by rw [i] at k; simpa using k)
    refine ⟨sumDef_200, ?_⟩
    rw [if_neg n, sub_zero]
    exact artin_galois_eq_lem_10138 (by rw [map_div₀, k, mul_div_cancel_left₀ _ (by simpa)])

theorem artin_galois_prop_lem_48 (T : ν.ConvexMeasureAlgebraNs) (hd : d ≠ 0) {C : CoreArithmeticNs1746 K L} (hC : SchemesCurvesNs732 d C) :
    GeneralPosition ν d C (b.core_arithmetic_eq_lem_236 f) ((artin_galois_eq_lem_7100 ν z b G h).log_eq_lem_2 Q d) := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := sum_ne_zero_lem_30 (z := z) ν T c.on c.matrix_linear_exists_lem G h
  have el : (artin_galois_eq_lem_7100 ν z b G h).log_eq_lem_2 Q d = d f / aevalAeval f z (derivative G) / (artin_galois_eq_lem_7100 ν z b G h).coeff_tot_deg_le_of_abs_lem Q :=
    (div_div _ _ _).symm
  rw [el]
  generalize (artin_galois_eq_lem_7100 ν z b G h).coeff_tot_deg_le_of_abs_lem Q = ε at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have ε0 : ε ≠ 0 := fun i => (linear_recurrence_eq_lem_500 b c.on rfl).1 (i ▸ b.1.core_arithmetic_eq_zero_lem_196)
  have core_arithmetic_exists_lem_50 := div_ne_zero (schemes_curves_ne_zero_lem_158 hd ν.tr) (deriv_ne_zero_lem_8 c.eqn ν.tr)
  refine ⟨div_ne_zero core_arithmetic_exists_lem_50 ε0, fun P e => ?_, fun b' hb e x δ D => ?_⟩
  · rw [sum_prod_ne_zero_lem_10 _ core_arithmetic_exists_lem_50 ε0, linear_recurrence_eq_lem_486 P e, artin_galois_eq_lem_10138 (deriv_eq_lem_498 ν c e), Finsupp.add_apply, hC P]; ring
  · obtain ⟨sumDef_200, h1⟩ := deriv_ne_zero_lem_54 ν c hd hb e D
    obtain ⟨e0, h2⟩ := linear_recurrence_eq_lem_500 b' hb e
    obtain ⟨f1, f2⟩ := D.2 f hb.1
    have core_arithmetic_le_lem_1694 := b'.1.val_iff_lem_198.1 sumDef_200
    have n := div_ne_zero (schemes_curves_ne_zero_lem_158 D.1 (artin_galois_eq_lem_6438 hb)) sumDef_200
    rw [div_right_comm _ ε, div_right_comm _ _ (d x), b'.1.core_arithmetic_eq_lem_23342 (by rwa [← val_iff_lem, map_div₀, core_arithmetic_le_lem_1694, div_one, val_iff_lem])
      (b'.1.val_iff_lem_198.1 e0), b'.1.core_arithmetic_eq_lem_23342 f1 core_arithmetic_le_lem_1694, f2, sum_prod_ne_zero_lem_10 _ n e0, h1, h2]
    exact ⟨div_ne_zero n e0, rfl⟩

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460
