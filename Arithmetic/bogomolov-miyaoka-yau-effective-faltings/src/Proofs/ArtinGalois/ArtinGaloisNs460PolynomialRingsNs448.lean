import Proofs.ArtinGalois.ArtinGaloisNs460MatrixLinearExists

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module ArtinGaloisNs858
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} [H : CoreArithmeticNs104 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : MatrixLinearNs118 L W} {V : Comp2 L W}
  {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

def PolynomialRingsNs448 (d : Derivation K L L) (x : L) (V : Comp2 L W) (δ : Derivation (ResidueField W) V.PolynomialRingsStruct14 V.PolynomialRingsStruct14) : Prop :=
  δ ≠ 0 ∧ ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.zmodZmodDef (d y / d x) = δ (V.zmodZmodDef y)

theorem artin_galois_exists_lem_254 {d : Derivation K L L} (hd : d ≠ 0) (h : ConvexMeasureNs1152 K V.V x) :
    ∃ δ, δ (V.zmodZmodDef x) = 1 ∧ PolynomialRingsNs448 d x V δ := by
  obtain ⟨δ, h1, h2⟩ := (H.h.derive K L W H.rat d hd V x h).2.2
  exact ⟨δ, h1, fun e => by simp [e] at h1, h2⟩

theorem only (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (n : b ∉ ν.N) (hb' : b'.1 ∈ tot_deg_sum_prod_exists_lem W f) (e : b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f) : b' = b :=
  by_contra fun c => n (artin_galois_mem_lem_120 ν hb hb' e.symm (Ne.symm c)).1

theorem artin_galois_le_lem_1226 (hf : Transcendental K f) {P : CoreArithmeticNs226 K L} (e : core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = core_arithmetic_eq_lem_236 W f U) (h : x ∈ core_arithmetic_eq_lem_236 W f U) :
    P.1 x ≤ 1 ∧ P.ev x ∈ W := val_iff_lem_454.1 (log_height_finrank_log_le_lem hf (artin_galois_eq_lem_7096 W P) (e ▸ h))

theorem val_lt_lem_194 (hf : Transcendental K f) (hr : f ∈ b.ring) {P : CoreArithmeticNs226 K L} (e : core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = b.core_arithmetic_eq_lem_236 f)
    (h : x ∈ b.core_arithmetic_eq_lem_236 f) : x - algebraMap K L (P.ev x) ∈ b.core_arithmetic_eq_lem_236 f ∧ P.1 (x - algebraMap K L (P.ev x)) < 1 ∧
      b.ring.valuation (x - algebraMap K L (P.ev x)) < 1 := by
  obtain ⟨h1, h2⟩ := artin_galois_le_lem_1226 hf e h
  have m := sub_mem h (artin_galois_le_lem_180 hf (artin_galois_eq_lem_3492 b) hr (core_arithmetic_mem_lem_386 h2))
  exact ⟨m, P.schemes_curves_le_lem_178 h1, artin_galois_lt_lem_514 hf (artin_galois_eq_lem_7096 W P) (artin_galois_eq_lem_3492 b) e (e ▸ m) (val_lt_lem_74 (P.schemes_curves_le_lem_178 h1))⟩

theorem artin_galois_mem_lem_846 (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (n : b ∉ ν.N) {P : CoreArithmeticNs226 K L} (e : core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = b.core_arithmetic_eq_lem_236 f) {u : L}
    (hu : u ∈ b.core_arithmetic_eq_lem_236 f) (o : b.2.nat_deg_exists_lem (b.1.zmodZmodDef u) = 1) (l : P.1 u < 1) (hx : x ∈ b.core_arithmetic_eq_lem_236 f) (l' : P.1 x < 1) :
    x / u ∈ b.core_arithmetic_eq_lem_236 f := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ((H.h.combinatorics_graph_eq_lem_462 K L W H.rat f m Q ν).2 b hb n P e).2 u hu o l
  refine H.h.locality K L W H.rat f ν.tr b.ring (artin_galois_eq_lem_3492 b) (artin_galois_iff_lem_572 b f) _ (fun b' h1 h2 => ?_) fun P' h => ?_
  · obtain rfl := only ν hb n h1 h2
    rw [← val_iff_lem, map_div₀, b'.1.val_iff_lem_198.1 (artin_galois_ne_zero_lem_770 o).1, div_one, val_iff_lem]
    exact (schemes_curves_iff_lem_180.1 (log_height_finrank_log_le_lem ν.tr (artin_galois_eq_lem_3492 b') hx)).1
  · rcases (artin_galois_le_lem_1226 ν.tr h hu).1.eq_or_lt with i | i
    · rw [map_div₀, i, div_one]; exact (artin_galois_le_lem_1226 ν.tr h hx).1
    · obtain rfl := linear_recurrence_eq_lem_500 P' h i
      exact artin_galois_le_lem_2574 linear_recurrence_eq_lem_486 l'

variable {a : W} {G h p : K[X][Y]} (c : ArtinGaloisNs3044 f z b a G h) {d : Derivation K L L}
include c ν

theorem val_exists_lem_20 (y : L) (hy : y ∈ gen W.toSubring {f, z}) : b.ring.valuation y ≤ 1 :=
  val_iff_lem.2 (log_height_finrank_log_le_lem ν.tr (artin_galois_eq_lem_3492 b) (artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem (val_abs_exists_lem c.mem hy)))

theorem clear (hx : x ∈ b.core_arithmetic_eq_lem_236 f) :
    ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧ s * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2, h3⟩ := (val_iff_lem_444 ν.tr (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem).1 hx
  exact ⟨_, c.denom s h1, by rw [map_mul, c.hunit, h2, one_mul], mul_assoc _ s x ▸ c.denom _ h3⟩

theorem val_eq_lem_124 (n : b ∉ ν.N) : b.ring.valuation (aevalAeval f z (mvpoly_poly_tot_deg_le_lem G)) = 1 := by
  obtain ⟨P, e⟩ := (H.h.val_fld_2490 K L W H.rat f ν.tr b.ring (artin_galois_eq_lem_3492 b) (artin_galois_iff_lem_572 b f)).2.1
  have l := artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := val_lt_lem_194 ν.tr c.matrix_linear_exists_lem e (l core_arithmetic_mem_lem_604)
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := val_lt_lem_194 ν.tr c.matrix_linear_exists_lem e (l c.mem)
  have m := (artin_galois_le_lem_1226 ν.tr e (l c.mem)).2
  have o : b.2.nat_deg_exists_lem (b.1.zmodZmodDef (z - algebraMap K L (P.ev z))) = 1 := by
    rw [artin_galois_eq_lem_1988 (a := ⟨_, m⟩) (a' := 0) (val_iff_lem_46 ν.tr c.on c.mem) (val_iff_lem_170.1 matrix_linear_mem_lem_616).2
      (by simpa using (artin_galois_ne_zero_lem_770 c.one).2.2)]
    simpa using c.one
  have z0 : z - algebraMap K L (P.ev z) ≠ 0 := fun i => (artin_galois_ne_zero_lem_770 o).1 (i ▸ b.1.core_arithmetic_eq_zero_lem_196)
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := clear ν c (artin_galois_mem_lem_846 ν c.on n e matrix_linear_mem_lem_1776 o matrix_linear_ne_zero_lem_38 f1 f2)
  exact artin_galois_eq_lem_4792 c.eqn _ (val_exists_lem_20 ν c) s1 witt_subspace_eq_lem_2272 (artin_galois_le_lem_1226 ν.tr e (l core_arithmetic_mem_lem_604)).2 m s2 linear_recurrence_eq_lem_228 matrix_linear_mem_lem_616 (by field_simp)

theorem deriv_mem_lem_38 (hV : V ∈ tot_deg_sum_prod_exists_lem W f) (hp : p ∈ MatrixLinearNs816 W.toSubring) : aevalAeval f z p ∈ V.V :=
  val_iff_lem_46 ν.tr hV (val_abs_exists_lem c.mem (artin_galois_mem_lem_720 hp))

theorem deriv_eq_lem_608 (hV : V ∈ tot_deg_sum_prod_exists_lem W f) {δ} (D : PolynomialRingsNs448 d x V δ) (hp : p ∈ MatrixLinearNs816 W.toSubring) :
    δ (V.zmodZmodDef (aevalAeval f z p)) = V.zmodZmodDef (aevalAeval f z (mvpoly_poly_tot_deg_le_lem p)) * δ (V.zmodZmodDef f) +
      V.zmodZmodDef (aevalAeval f z (derivative p)) * δ (V.zmodZmodDef z) := by
  obtain ⟨f1, f2⟩ := D.2 f hV.1
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := D.2 z (val_iff_lem_46 ν.tr hV c.mem)
  have m1 := deriv_mem_lem_38 ν c hV (deriv_coeff_mem_lem hp)
  have log_sum_prod_exists_lem := deriv_mem_lem_38 ν c hV (deriv_mem_lem_50 hp)
  rw [← (D.2 _ (deriv_mem_lem_38 ν c hV hp)).2, ← f2, ← matrix_linear_ne_zero_lem_38, ← V.zmod_le_lem_74 m1 f1, ← V.zmod_le_lem_74 log_sum_prod_exists_lem matrix_linear_mem_lem_1776,
    ← V.zmod_le_lem_42 (mul_mem m1 f1) (mul_mem log_sum_prod_exists_lem matrix_linear_mem_lem_1776), log_card_sum_le_lem, add_div, mul_div_assoc, mul_div_assoc]

theorem deriv_eq_zero_lem_32 (hV : V ∈ tot_deg_sum_prod_exists_lem W f) {δ} (D : PolynomialRingsNs448 d x V δ) : V.zmodZmodDef (aevalAeval f z (mvpoly_poly_tot_deg_le_lem G)) * δ (V.zmodZmodDef f) +
    V.zmodZmodDef (aevalAeval f z (derivative G)) * δ (V.zmodZmodDef z) = 0 := by
  rw [← deriv_eq_lem_608 ν c hV D c.eqn.mem, matrix_linear_exists_of_poly_lem c.eqn, V.core_arithmetic_eq_zero_lem_196, map_zero]

variable (f z b) in
omit c ν in
def coreArithmeticDef_584 (p : K[X][Y]) : ResidueField W := b.2.ev (b.1.zmodZmodDef (aevalAeval f z p))

theorem val_iff_lem_176 (hp : p ∈ MatrixLinearNs816 W.toSubring) : coreArithmeticDef_584 f z b p = 0 ↔ b.ring.valuation (aevalAeval f z p) < 1 := by
  rw [coreArithmeticDef_584, b.2.artin_galois_iff_lem_356 (artin_galois_le_lem_3622 ν.tr c.matrix_linear_exists_lem (val_abs_exists_lem c.mem (artin_galois_mem_lem_720 hp))), val_iff_lem_170, and_iff_right (deriv_mem_lem_38 ν c c.on hp)]

theorem artin_galois_ne_zero_lem_208 (hp : p ∈ MatrixLinearNs816 W.toSubring) : coreArithmeticDef_584 f z b p ≠ 0 ↔ b.ring.valuation (aevalAeval f z p) = 1 := by
  rw [Ne, val_iff_lem_176 ν c hp, not_lt, (val_exists_lem_20 ν c _ (artin_galois_mem_lem_720 hp)).ge_iff_eq]

theorem MatrixLinearNs108 (hd : d ≠ 0) (hb : b'.1 ∈ tot_deg_sum_prod_exists_lem W f) (e : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f)
    (o : b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef (f - algebraMap K L a)) = 1) : ∃ σ, (b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef z) = 1 ↔ σ ≠ 0) ∧
    coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem G) + coreArithmeticDef_584 f z b (derivative G) * σ = 0 ∧ (coreArithmeticDef_584 f z b (derivative G) = 0 →
      coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem (mvpoly_poly_tot_deg_le_lem G)) + coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem (derivative G)) * σ +
        σ * (coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem (derivative G)) + coreArithmeticDef_584 f z b (derivative (derivative G)) * σ) = 0 ∧
      (coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem (derivative G)) + coreArithmeticDef_584 f z b (derivative (derivative G)) * σ ≠ 0 →
        b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef (aevalAeval f z (derivative G))) = 1)) := by
  obtain ⟨δ, d1, D⟩ := artin_galois_exists_lem_254 hd hb
  have r := artin_galois_le_lem_2730 ν.tr (artin_galois_eq_lem_3492 b) (artin_galois_eq_lem_3492 b') e c.matrix_linear_exists_lem
  have u : b'.2.1 (δ b'.2.u) = 1 := by
    rw [← (schemes_curves_ne_zero_lem_194 D.1 _ o).2, artin_galois_eq_lem_8572 hb.1, map_sub, d1]; simp
  have le {y} (hy : b'.2.1 y ≤ 1) : b'.2.1 (δ y) ≤ 1 := (schemes_curves_le_lem_428 δ _ hy).trans u.le
  have one {y} (hy : b'.2.1 y < 1) : b'.2.nat_deg_exists_lem y = 1 ↔ b'.2.ev (δ y) ≠ 0 := by
    rw [artin_galois_eq_zero_lem_10 D.1 _ hy, u, Ne, b'.2.artin_galois_iff_lem_356 (le hy.le), not_lt, (le hy.le).ge_iff_eq]
  have reg {p} (hp : p ∈ MatrixLinearNs816 W.toSubring) := artin_galois_le_lem_3622 ν.tr r (val_abs_exists_lem c.mem (artin_galois_mem_lem_720 hp))
  have h_mem_hyp_598 {p} (hp : p ∈ MatrixLinearNs816 W.toSubring) : b'.2.ev (b'.1.zmodZmodDef (aevalAeval f z p)) = coreArithmeticDef_584 f z b p :=
    (schemes_curves_ne_zero_lem_78 ν.tr c.matrix_linear_exists_lem e (c.artin_galois_mem_lem_1200 ν.tr hp)).symm
  have matrix_linear_mem_lem_1776 := le (artin_galois_le_lem_3622 ν.tr r c.mem)
  have mul {x y} (hx : b'.2.1 x ≤ 1) (hy : b'.2.1 y ≤ 1) : b'.2.1 (x * y) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hx hy
  have ch {p} (hp : p ∈ MatrixLinearNs816 W.toSubring) : b'.2.ev (δ (b'.1.zmodZmodDef (aevalAeval f z p))) =
      coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem p) + coreArithmeticDef_584 f z b (derivative p) * b'.2.ev (δ (b'.1.zmodZmodDef z)) := by
    rw [deriv_eq_lem_608 ν c hb D hp, d1, mul_one, b'.2.matrix_linear_eq_lem_3936 (reg (deriv_coeff_mem_lem hp)) (mul (reg (deriv_mem_lem_50 hp)) matrix_linear_mem_lem_1776),
      b'.2.matrix_linear_prop_lem_644 (reg (deriv_mem_lem_50 hp)) matrix_linear_mem_lem_1776, h_mem_hyp_598 (deriv_coeff_mem_lem hp), h_mem_hyp_598 (deriv_mem_lem_50 hp)]
  have e0 : b'.2.ev 0 = 0 := b'.2.mvpoly_poly_eq_lem_994 (by simp)
  have mvpolyPolyDef_502 := deriv_coeff_mem_lem c.eqn.mem
  have mvpolyPolyDef_312 := deriv_mem_lem_50 c.eqn.mem
  refine ⟨b'.2.ev (δ (b'.1.zmodZmodDef z)), one (val_iff_lem_170.1 (artin_galois_lt_lem_514 ν.tr (artin_galois_eq_lem_3492 b) (artin_galois_eq_lem_3492 b') e
    (artin_galois_le_lem_180 ν.tr (artin_galois_eq_lem_3492 b) c.matrix_linear_exists_lem c.mem) c.val_ne_lem_2)).2, ?_, fun sumDef_200 => ⟨?_, fun n => ?_⟩⟩
  · rw [← ch c.eqn.mem, matrix_linear_exists_of_poly_lem c.eqn, b'.1.core_arithmetic_eq_zero_lem_196, map_zero, e0]
  · have := congrArg (fun y => b'.2.ev (δ y)) (deriv_eq_zero_lem_32 ν c hb D)
    simp only [d1, mul_one, map_add, δ.leibniz, smul_eq_mul, map_zero, e0] at this
    rwa [b'.2.matrix_linear_eq_lem_3936 (le (reg mvpolyPolyDef_502)) (b'.2.1.map_add_le (mul (reg mvpolyPolyDef_312) (le matrix_linear_mem_lem_1776)) (mul matrix_linear_mem_lem_1776 (le (reg mvpolyPolyDef_312)))),
      b'.2.matrix_linear_eq_lem_3936 (mul (reg mvpolyPolyDef_312) (le matrix_linear_mem_lem_1776)) (mul matrix_linear_mem_lem_1776 (le (reg mvpolyPolyDef_312))), b'.2.matrix_linear_prop_lem_644 (reg mvpolyPolyDef_312) (le matrix_linear_mem_lem_1776),
      b'.2.matrix_linear_prop_lem_644 matrix_linear_mem_lem_1776 (le (reg mvpolyPolyDef_312)), h_mem_hyp_598 mvpolyPolyDef_312, sumDef_200, zero_mul, zero_add, ch mvpolyPolyDef_502, ch mvpolyPolyDef_312, deriv_coeff_mem_lem_4] at this
  · rwa [one ((b'.2.artin_galois_iff_lem_356 (reg mvpolyPolyDef_312)).1 ((h_mem_hyp_598 mvpolyPolyDef_312).trans sumDef_200)), ch mvpolyPolyDef_312]

theorem deriv_val_eq_lem_4 (hd : d ≠ 0) (n : b ∉ ν.N) (o : b.2.nat_deg_exists_lem (b.1.zmodZmodDef (f - algebraMap K L a)) = 1) :
    b.ring.valuation (aevalAeval f z (derivative G)) = 1 := by
  obtain ⟨σ, -, k, -⟩ := MatrixLinearNs108 ν c hd c.on rfl o
  exact (artin_galois_ne_zero_lem_208 ν c (deriv_mem_lem_50 c.eqn.mem)).1 fun e => (artin_galois_ne_zero_lem_208 ν c (deriv_coeff_mem_lem c.eqn.mem)).2 (val_eq_lem_124 ν c n) (by
    simpa [e] using k)

theorem deriv_ne_zero_lem_64 (o : b.2.nat_deg_exists_lem (b.1.zmodZmodDef (f - algebraMap K L a)) = 1) (sumDef_200 : coreArithmeticDef_584 f z b (derivative G) = 0) :
    coreArithmeticDef_584 f z b (derivative (derivative G)) ≠ 0 := by
  have m := sub_mem c.mem (one_mem _)
  obtain ⟨u, hu, μ, hμ, r, hr, e⟩ := WittSubspaceNs356 ν a (mul_mem (mul_mem m c.mem) c.mem) fun b' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => by
    have k := artin_galois_mem_lem_850 linear_recurrence_eq_lem_500
    have matrix_linear_mem_lem_1776 := artin_galois_le_lem_3622 ν.tr k c.mem
    have matrix_linear_ne_zero_lem_38 := artin_galois_le_lem_3622 ν.tr k m
    rw [b'.1.zmod_le_lem_74 (val_iff_lem_46 ν.tr linear_recurrence_eq_lem_486 (mul_mem m c.mem)) (val_iff_lem_46 ν.tr linear_recurrence_eq_lem_486 c.mem),
      b'.1.zmod_le_lem_74 (val_iff_lem_46 ν.tr linear_recurrence_eq_lem_486 m) (val_iff_lem_46 ν.tr linear_recurrence_eq_lem_486 c.mem), map_mul, map_mul]
    by_cases i : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f
    · rcases eq_or_ne b' b with rfl | ne
      · rw [(artin_galois_ne_zero_lem_770 o).2.1, ← (artin_galois_ne_zero_lem_770 c.one).2.1]
        exact mul_lt_of_lt_one_left (by simpa [zero_lt_iff] using (artin_galois_ne_zero_lem_770 c.one).1)
          ((mul_le_of_le_one_left' matrix_linear_ne_zero_lem_38).trans_lt (artin_galois_ne_zero_lem_770 c.one).2.2)
      · exact (mul_le_of_le_one_left' (mul_le_one' matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_1776)).trans_lt (c.two b' linear_recurrence_eq_lem_486 ne i).1
    · rw [c.unit' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 i, mul_one, mul_one, b'.1.core_arithmetic_eq_lem_7778 (val_iff_lem_46 ν.tr linear_recurrence_eq_lem_486 c.mem) (one_mem _), b'.1.ideal_iff_lem_106]
      exact c.unit b' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 i
  have two : b.ring.valuation 2 = 1 := val_iff_lem_78.2 ⟨ofNat_mem _ 2, by
    rw [← one_add_one_eq_two, b.1.zmod_le_lem_42 (one_mem _) (one_mem _), b.1.ideal_iff_lem_106, one_add_one_eq_two,
      ← map_ofNat (algebraMap (ResidueField W) _)]
    exact b.2.2.2 _ two_ne_zero⟩
  refine (artin_galois_ne_zero_lem_208 ν c (deriv_mem_lem_50 (deriv_mem_lem_50 c.eqn.mem))).2 (deriv_eq_lem_480 c.eqn _ (val_exists_lem_20 ν c) (c.denom _ m) (c.denom _ hu)
    (c.denom _ hr) a.2 μ.2 ?_ c.lt c.val_ne_lem_2 ((val_lt_lem_296 (artin_galois_eq_lem_3492 b)).2 hμ) (by linear_combination aevalAeval f z h * e)
    ((val_iff_lem_176 ν c (deriv_mem_lem_50 c.eqn.mem)).1 sumDef_200))
  rw [map_mul, map_mul, two, c.hunit, Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ c.val_ne_lem_2, mul_one, mul_one]

theorem coreArithmeticDef_22 (hd : d ≠ 0) (n : b ∈ ν.N) : b.ring.valuation (aevalAeval f z (deriv_sum_eq_of_diff_lem_2 G)) = 1 ∧ ∀ b' : MatrixLinearNs118 L W,
    b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f → b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef (aevalAeval f z (derivative G))) = 1 ∧
      b'.2.nat_deg_exists_lem (b'.1.zmodZmodDef (f - algebraMap K L a)) = 1 ∧ b' ∈ ν.N := by
  obtain ⟨b₂, n₂, ne, e⟩ := ν.pair b n
  obtain ⟨l, o₂, o⟩ := c.two b₂ (ν.on _ n₂) ne e.symm
  obtain ⟨σ, s0, s1, s2⟩ := MatrixLinearNs108 ν c hd c.on rfl o
  obtain ⟨τ, t0, t1, t2⟩ := MatrixLinearNs108 ν c hd (ν.on _ n₂) e.symm o₂
  replace s0 := s0.1 c.one
  obtain rfl : τ = 0 := by_contra fun i => l.ne ((artin_galois_ne_zero_lem_770 (t0.2 i)).2.1.trans (artin_galois_ne_zero_lem_770 o₂).2.1.symm)
  have sumDef_200 : coreArithmeticDef_584 f z b (derivative G) = 0 := mul_right_cancel₀ s0 (by linear_combination s1 - t1)
  obtain ⟨s2, witt_subspace_eq_lem_2272⟩ := s2 sumDef_200
  obtain ⟨t2, matrix_linear_le_lem_2088⟩ := t2 sumDef_200
  have polynomialRingsDef_766 := deriv_ne_zero_lem_64 ν c o sumDef_200
  have matrixDef_400 : coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem (mvpoly_poly_tot_deg_le_lem G)) = 0 := by simpa using t2
  have k : coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem (derivative G)) + coreArithmeticDef_584 f z b (derivative (derivative G)) * σ = -coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem (derivative G)) :=
    mul_right_cancel₀ s0 (by linear_combination s2 - matrixDef_400)
  have idealDef_14 : coreArithmeticDef_584 f z b (mvpoly_poly_tot_deg_le_lem (derivative G)) ≠ 0 := fun i => mul_ne_zero polynomialRingsDef_766 s0 (by simpa [i] using k)
  refine ⟨?_, fun b' h1 h2 => ?_⟩
  · have u := (artin_galois_ne_zero_lem_208 ν c (deriv_coeff_mem_lem (deriv_mem_lem_50 c.eqn.mem))).1 idealDef_14
    have := small _ (val_exists_lem_20 ν c) ((val_iff_lem_176 ν c (deriv_coeff_mem_lem (deriv_coeff_mem_lem c.eqn.mem))).1 matrixDef_400) (deriv_mem_lem_50 (deriv_mem_lem_50 c.eqn.mem))
    rw [deriv_sum_eq_of_diff_lem_2, map_sub, map_mul, map_pow, Valuation.map_sub_eq_of_lt_right _ (by rwa [map_pow, u, one_pow]), map_pow, u,
      one_pow]
  · rcases (artin_galois_mem_lem_120 ν c.on (ν.on _ n₂) e.symm ne.symm).2 b' h1 h2 with rfl | rfl
    · exact ⟨witt_subspace_eq_lem_2272 (k ▸ neg_ne_zero.2 idealDef_14), o, n⟩
    · exact ⟨matrix_linear_le_lem_2088 (by simpa using idealDef_14), o₂, n₂⟩

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs460
