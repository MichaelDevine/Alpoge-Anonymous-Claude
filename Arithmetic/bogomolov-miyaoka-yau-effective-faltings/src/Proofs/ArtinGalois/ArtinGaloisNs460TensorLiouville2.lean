import Proofs.ArtinGalois.ArtinGaloisNs460SumProdNe

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module ArtinGaloisNs858
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} [H : CoreArithmeticNs104 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : MatrixLinearNs118 L W} {V : Comp2 L W}
  {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

theorem GeneralPosition.tensor_liouville_prop_lem_2 {d : Derivation K L L} {C : CoreArithmeticNs1746 K L} {O : Subring L} {l : L} (g : GeneralPosition ν d C O l) (hd : d ≠ 0)
    (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (e : b.core_arithmetic_eq_lem_236 f = O) : b.1.V.valuation (l / d f) = 1 := by
  obtain ⟨δ, -, D⟩ := artin_galois_exists_lem_254 hd hb
  exact b.1.val_iff_lem_198.1 (g.closed b hb e f δ D).1

theorem GeneralPosition.artin_galois_eq_lem_56 {d : Derivation K L L} {C : CoreArithmeticNs1746 K L} {l η : L} {k : ℕ} (g : GeneralPosition ν d C (b.core_arithmetic_eq_lem_236 f) l) (hd : d ≠ 0)
    (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (hr : f ∈ b.ring) (hη : IsDerivMvpolyPolyNeZeroPred W d k (C + ∑ j, IsConvexMeasureExistsPred2 (Q j)) f η) :
    IsMatrixLinearNeZeroPred60 (b.core_arithmetic_eq_lem_236 f) (η / l ^ k) := by
  have val_fld_3528 : η ≠ 0 := fun i => by simpa [i] using hη.1 _ hb
  have n := div_ne_zero val_fld_3528 (pow_ne_zero k g.ne)
  have linear_recurrence_eq_lem_486 (b' : MatrixLinearNs118 L W) (h1 : b'.1 ∈ tot_deg_sum_prod_exists_lem W f) (h2 : b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f) : b'.1.V.valuation (η / l ^ k) = 1 := by
    rw [← div_div_div_cancel_right₀ (pow_ne_zero k (schemes_curves_ne_zero_lem_158 hd ν.tr)), ← div_pow, map_div₀, map_pow, hη.1 _ h1,
      g.tensor_liouville_prop_lem_2 ν hd h1 h2, one_pow, div_one]
  have linear_recurrence_eq_lem_500 (P : CoreArithmeticNs226 K L) (e : core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = b.core_arithmetic_eq_lem_236 f) : P.1 (η / l ^ k) = 1 := by
    rw [P.sum_eq_zero_lem_206 n, sum_prod_ne_zero_lem_10 _ val_fld_3528 (pow_ne_zero k g.ne), ← zpow_natCast, P.artin_galois_eq_zero_lem_668, g.generic P e,
      hη.2 P (artin_galois_le_lem_1226 ν.tr e (artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) hr core_arithmetic_mem_lem_604)).1, Finsupp.smul_apply, nsmul_eq_mul,
      mul_neg, sub_self, neg_zero, WithZero.exp_zero]
  have loc := H.h.locality K L W H.rat f ν.tr b.ring (artin_galois_eq_lem_3492 b) (artin_galois_iff_lem_572 b f)
  exact ⟨n, loc _ (fun b' h1 h2 => val_iff_lem.1 (linear_recurrence_eq_lem_486 b' h1 h2).le) fun P e => (linear_recurrence_eq_lem_500 P e).le,
    loc _ (fun b' h1 h2 => val_iff_lem.1 (by rw [map_inv₀, linear_recurrence_eq_lem_486 b' h1 h2, inv_one])) fun P e => by
      rw [map_inv₀, linear_recurrence_eq_lem_500 P e, inv_one]⟩

variable {a : W} {G h p : K[X][Y]} (c : ArtinGaloisNs3044 f z b a G h) {d : Derivation K L L}
include c ν

theorem submoduleSubmoduleDef {S : Set L} (hS : S.Finite) : ∃ h', ArtinGaloisNs3044 f z b a G h' ∧
    ∀ x ∈ S, x ∈ b.core_arithmetic_eq_lem_236 f → x ∈ gen W.toSubring {f, z, (aevalAeval f z h')⁻¹} := by
  have : ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧
      ∀ x ∈ S, x ∈ b.core_arithmetic_eq_lem_236 f → s * x ∈ gen W.toSubring {f, z} := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_mem _, map_one _, by simp⟩
    | @insert y S _ _ ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      by_cases i : y ∈ b.core_arithmetic_eq_lem_236 f
      · obtain ⟨t, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := clear ν c i
        refine ⟨s * t, mul_mem h1 linear_recurrence_eq_lem_486, by rw [map_mul, h2, linear_recurrence_eq_lem_500, one_mul], ?_⟩
        rintro x (rfl | hx) j
        · exact mul_assoc s t x ▸ mul_mem h1 linear_recurrence_eq_lem_320
        · exact mul_right_comm s x t ▸ mul_mem (h3 x hx j) linear_recurrence_eq_lem_486
      · refine ⟨s, h1, h2, ?_⟩
        rintro x (rfl | hx) j
        exacts [(i j).elim, h3 x hx j]
  obtain ⟨s, h1, h2, h3⟩ := this
  obtain ⟨p, hp, rfl⟩ := core_arithmetic_exists_lem_704 h1
  have c' : ArtinGaloisNs3044 f z b a G (p * h) := ⟨c.toSchemesCurvesNs6, c.eqn, mul_mem hp c.hmem,
    by rw [map_mul, map_mul, h2, c.hunit, one_mul], fun x hx => by
      rw [map_mul, mul_assoc]; exact mul_mem h1 (c.denom x hx)⟩
  refine ⟨_, c', fun x i j => ?_⟩
  have := mul_mem (witt_subspace_mem_lem_370 (s := {f, z, (aevalAeval f z (p * h))⁻¹}) (x := (aevalAeval f z (p * h))⁻¹) (by simp))
    (matrix_linear_eq_lem_1564 le_rfl (by simp [Set.insert_subset_iff]) (mul_mem (h3 x i j) (artin_galois_mem_lem_720 c.hmem)))
  rwa [mul_right_comm _ x, ← map_mul, inv_mul_cancel_left₀ c'.matrix_linear_ne_zero_of_matrix_lem_2] at this

theorem core_arithmetic_eventually_of_abs_lem (T : ν.ConvexMeasureAlgebraNs) (hd : d ≠ 0) {w : L} (hw : IsMatrixLinearNeZeroPred60 (b.core_arithmetic_eq_lem_236 f) w) : ∃ h', ArtinGaloisNs3044 f z b a G h' ∧
    (artin_galois_eq_lem_7100 ν z b G h').CoreArithmeticNs3170 W.toSubring Q ∧ IsMatrixLinearNeZeroPred60 ((artin_galois_eq_lem_7100 ν z b G h').ring W.toSubring) w := by
  have (j : Fin m) : ∃ x, ν.core_arithmetic_eq_lem_14220 j ≠ b → x ∈ b.core_arithmetic_eq_lem_236 f ∧ 1 < (Q j).1 x := by
    by_contra! i
    exact (i 0).1 (val_lt_lem_78 ν c.on (((H.h.val_fld_2490 K L W H.rat f ν.tr b.ring (artin_galois_eq_lem_3492 b) (artin_galois_iff_lem_572 b f)).2.2.2 (Q j)
      fun x hx => (i x).2 hx).symm.trans (ν.centre j).symm))
  choose pole hp using this
  obtain ⟨h', c', k⟩ := submoduleSubmoduleDef ν c (S := ({w, w⁻¹} ∪ (fun p => (aevalAeval f z p)⁻¹) '' {mvpoly_poly_tot_deg_le_lem G, derivative G, deriv_sum_eq_of_diff_lem_2 G}) ∪
    (Set.range pole ∪ Set.range fun j => (z - algebraMap K L ((Q j).ev z)) / (f - algebraMap K L ((Q j).ev f))))
    (Set.toFinite _)
  have unit {p} (hp : p ∈ MatrixLinearNs816 W.toSubring) (i : p ∈ ({mvpoly_poly_tot_deg_le_lem G, derivative G, deriv_sum_eq_of_diff_lem_2 G} : Set K[X][Y]))
      (u : b.ring.valuation (aevalAeval f z p) = 1) :
      IsMatrixLinearNeZeroPred60 (gen W.toSubring {f, z, (aevalAeval f z h')⁻¹}) (aevalAeval f z p) :=
    ⟨fun e => by simp [e] at u, c'.artin_galois_le_lem_868 (val_abs_exists_lem c.mem (artin_galois_mem_lem_720 hp)),
      k _ (.inl (.inr ⟨p, i, rfl⟩)) (core_arithmetic_mem_of_val_lem_8 ν.tr (artin_galois_eq_lem_3492 b) (c.artin_galois_mem_lem_1200 ν.tr hp) u)⟩
  refine ⟨h', c', ⟨ν.tr, c.eqn.monic, c.eqn.degree, matrix_linear_exists_of_poly_lem c.eqn, c.eqn.top,
    fun i j => ⟨coeff_iff_lem_42.1 c.eqn.mem i j, coeff_iff_lem_42.1 c'.hmem i j⟩, c'.matrix_linear_ne_zero_of_matrix_lem_2, ?_, fun j n => ?_, fun j e => ?_⟩,
    hw.1, k _ (by simp) hw.2.1, k _ (by simp) hw.2.2⟩
  · by_cases n : b ∈ ν.N
    · exact ⟨_, .inr (.inr rfl), unit (artin_galois_mem_lem_1074 c.eqn.mem) (.inr (.inr rfl)) (coreArithmeticDef_22 ν c hd n).1⟩
    · exact ⟨_, .inl rfl, unit (deriv_coeff_mem_lem c.eqn.mem) (.inl rfl) (val_eq_lem_124 ν c n)⟩
  · obtain ⟨h1, h2⟩ := hp j fun e => n ((artin_galois_iff_lem_358 ν).2 e)
    by_contra! i
    refine h2.not_ge ((ideal_eventually_lem (C := (Q j).1.valuationSubring.toSubring)).2 ⟨fun a _ => abs_le_lem_1042 _ a, ?_⟩
      (k _ (.inr (.inl ⟨j, rfl⟩)) h1))
    rintro _ (rfl | rfl | rfl)
    exacts [i.1, ((val_exists_lem_148 ν.tr).1 c.mem).1 _ i.1, (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ i.2)]
  · have i := (artin_galois_iff_lem_358 ν).1 e
    have n : b ∉ ν.N := i ▸ ν.off j
    obtain ⟨h1, h2, h3, h4⟩ := artin_galois_lt_lem_842 ν T c.matrix_linear_exists_lem i
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := val_lt_lem_194 ν.tr c.matrix_linear_exists_lem h1 (artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem c.mem)
    refine ⟨unit (deriv_mem_lem_50 c.eqn.mem) (.inr (.inl rfl)) (deriv_val_eq_lem_4 ν c hd n (artin_galois_eq_of_val_lem_14 ν T (.inr ⟨j, i⟩) c.on c.lt)),
      fun y hy => artin_galois_le_lem_1226 ν.tr h1 (c'.artin_galois_mem_lem_880 ν.tr (witt_subspace_mem_lem_370 hy)), ?_⟩
    rw [ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, e]
    exact k _ (.inr (.inr ⟨j, rfl⟩)) (artin_galois_mem_lem_846 ν c.on n h1 h2 h4 h3 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38)

omit c

theorem core_arithmetic_mem_lem_204 (T : ν.ConvexMeasureAlgebraNs) (hU : WittSubspaceWeightNs2 W U) (s : ¬ ConvexMeasureNs1152 K U f) (hr : f ∈ U) :
    ∃ (b : MatrixLinearNs118 L W) (z : L) (a : W) (G h : K[X][Y]), ArtinGaloisNs3044 f z b a G h ∧ b.core_arithmetic_eq_lem_236 f = core_arithmetic_eq_lem_236 W f U := by
  obtain ⟨b, hb, e⟩ := (H.h.val_fld_2490 K L W H.rat f ν.tr U hU s).1
  obtain ⟨z, a, G, h, c⟩ := artin_galois_exists_lem_514 ν hb (artin_galois_le_lem_2730 ν.tr hU (artin_galois_eq_lem_3492 b) e.symm hr) fun b' n _ =>
    (T.1 b' (.inl n)).imp fun a i => ⟨(W.valuation_le_one_iff _).1 i.1.le, i.2⟩
  exact ⟨b, z, a, G, h, c, e⟩

theorem artin_galois_eq_of_sum_lem_6 (T : ν.ConvexMeasureAlgebraNs) (hd : d ≠ 0) {C : CoreArithmeticNs1746 K L} (hC : SchemesCurvesNs732 d C) {k : ℕ} {η : L}
    (hη : IsDerivMvpolyPolyNeZeroPred W d k (C + ∑ j, IsConvexMeasureExistsPred2 (Q j)) f η) (hU : WittSubspaceWeightNs2 W U) (s : ¬ ConvexMeasureNs1152 K U f) (hr : f ∈ U) :
    ∃ c : ComplexAnalyticNs64 K L m, c.φ = f ∧ c.IsCoeffNeZeroPred4 W U ∧ c.CoreArithmeticNs3170 W.toSubring Q ∧
      IsMatrixLinearNeZeroPred60 (c.ring W.toSubring) (η / c.log_eq_lem_2 Q d ^ k) := by
  obtain ⟨b, z, a, G, h, c, e⟩ := core_arithmetic_mem_lem_204 ν T hU s hr
  obtain ⟨h', c', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core_arithmetic_eventually_of_abs_lem ν c T hd ((artin_galois_prop_lem_48 ν c T hd hC).artin_galois_eq_lem_56 ν hd c.on c.matrix_linear_exists_lem hη)
  exact ⟨artin_galois_eq_lem_7100 ν z b G h', rfl, ⟨c.mem, c'.artin_galois_le_lem_868, fun _ i => log_height_finrank_log_le_lem ν.tr hU (e ▸ c'.artin_galois_mem_lem_880 ν.tr i)⟩, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460
