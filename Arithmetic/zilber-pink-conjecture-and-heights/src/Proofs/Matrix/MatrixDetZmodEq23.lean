module
public import Proofs.Measure.MeasureMvpolyPoly20
import Proofs.Measure.MeasureIntegrableIntegralEq60

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs968
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem eq_of_zmod_lem_214 (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : zmodDef_95 p y (aux_sym_138 p t) = y t :=
  congrArg y (Function.leftInverse_invFun (aux_sym_138 p).injective t)
theorem sum_eq_lem_750 (g : OnePoint K → ℝ) : ∑ v ∈ zmodFinsetDef_31 p K, g v = ∑ t, g (aux_sym_138 p t) :=
  Finset.sum_map _ _ _
theorem zmod_sum_eq_lem_6 (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g
theorem zmod_sum_eq_lem_16 (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [zmod_sum_eq_lem_6, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
theorem sum_eq_lem_701 (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift (s b : ZMod p) : ∑ a, g s (a + s * b) = ∑ a, g s a :=
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have swap : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, g s (a + s * b) =
      ∑ b : ZMod p, ∑ s : ZMod p, ∑ a : ZMod p, g s (a + s * b) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [Finset.sum_add_distrib, swap, shift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, zmod_sum_eq_lem_6 (fun j => ∑ a, g j a)]
  ring

variable [Infinite K]
theorem sum_eq_of_zmod_lem_4 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, AuxNs2652 (y t) R) (s : OnePoint K) :
    (aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p y) R s).aux_sym_181 = ∑ t, (y t).aux_sym_181 := by
  delta aux_sym_7634
  rw [AuxStruct29.sum_eq_lem_765 _ (aux_ne_zero_lem_515 s)]
  delta detFinsetCardDef
  rw [Fintype.sum_equiv (zmodFinsetDef_31 p K).equivFin.symm _ (fun v => (aux_decl_664 R (zmodDef_95 p y v.1)).aux_sym_181)
      fun _ => rfl, Finset.sum_coe_sort (zmodFinsetDef_31 p K) fun v => (aux_decl_664 R (zmodDef_95 p y v)).aux_sym_181, sum_eq_lem_750]
  exact Finset.sum_congr rfl fun t _ => by rw [eq_of_zmod_lem_214, (hy t).aux_decl_664]
omit [Infinite K] in
theorem eq_of_matrix_det_lem_80 (b : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : AuxNs66 M) (s : OnePoint K) :
    (b.auxDef_6872 g hg c).aux_sym_181 = (b.aux_sym_347 (aux_sym_283 s)).aux_sym_181 := by
  rw [aux_sym_6440.integral_lt_lem_2, aux_sym_6440.integral_lt_lem_2]
  congr 1 with a
  delta AuxStruct209.auxDef_6872 AuxStruct209.aux_sym_347
  simp only [AuxNs639.aux_sym_1662, aux_sym_3844.aux_eq_lem_4150, AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_515 s), AuxNs4727.aux_eq_lem_5322 hg]
variable (P : AuxNs1909 p M)
theorem sum_eq_of_zmod_lem_17 (j : OnePoint (ZMod p)) : (P.aux_sym_477 j).aux_sym_181 = P.c.z.aux_sym_181 + ∑ a, (P.z j a).aux_sym_181 := by
  have hy (t : OnePoint (ZMod p)) : AuxNs2652 (t.elim P.c.z (P.z j)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.c.int | coe a => exact P.int j a
  exact (sum_eq_of_zmod_lem_4 hy OnePoint.infty).trans (zmod_sum_eq_lem_6 _)
theorem zmod_sum_eq_lem_15 (a b : ZMod p) :
    (P.aux_sym_5603 a b).aux_sym_181 = (P.z OnePoint.infty b).aux_sym_181 + ∑ s : ZMod p, (P.z s (a + s * b)).aux_sym_181 := by
  have hy (t : OnePoint (ZMod p)) : AuxNs2652 (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.int _ b | coe s => exact P.int s _
  exact (sum_eq_of_zmod_lem_4 hy OnePoint.infty).trans (zmod_sum_eq_lem_6 _)
theorem aux_lem_19306 (j : OnePoint (ZMod p)) : (P.H j).aux_sym_181 = P.c.z.aux_sym_181 + ∑ a, (P.z j a).aux_sym_181 :=
  (eq_of_matrix_det_lem_80 _ _ _ OnePoint.infty).trans (sum_eq_of_zmod_lem_17 P j)
theorem sum_eq_lem_730 (hH : ∀ j, AuxNs2652 (P.H j) ((p + 1) * P.c.R)) :
    P.aux_sym_318.aux_sym_181 = P.c.z.aux_sym_181 + ∑ j, ∑ a, (P.z j a).aux_sym_181 := by
  delta AuxNs1909.aux_sym_318
  rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, sum_eq_of_zmod_lem_4 hH, P.c.aux_sym_2786.aux_sym_181,
    Finset.sum_congr rfl fun j _ => aux_lem_19306 P j, Finset.sum_add_distrib, zmod_sum_eq_lem_16, NNReal.coe_natCast]
  ring
theorem sum_lem_93 : ∑ j, (P.aux_sym_477 j).aux_sym_181 + ∑ a, ∑ b, (P.aux_sym_5603 a b).aux_sym_181 =
    (p + 1) * (P.c.z.aux_sym_181 + ∑ j, ∑ a, (P.z j a).aux_sym_181) := by
  rw [Finset.sum_congr rfl fun j _ => sum_eq_of_zmod_lem_17 P j,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => zmod_sum_eq_lem_15 P a b,
    sum_eq_lem_701 fun j a => (P.z j a).aux_sym_181, Finset.sum_add_distrib, zmod_sum_eq_lem_16]
  ring

end AuxNs968
end aux_sym_4249.aux_sym_1256
