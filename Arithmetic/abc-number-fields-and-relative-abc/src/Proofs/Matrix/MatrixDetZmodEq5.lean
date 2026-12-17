module

public import Proofs.Measure.MeasureMvpolyPoly3
import Proofs.Measure.MeasureIntegrableIntegral28

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs968
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem eq_of_zmod_lem_214 (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : zmodDef_95 p y (aux_sym_138 p t) = y t :=
  congrArg y (Function.leftInverse_invFun (aux_sym_138 p).injective t)

theorem sum_eq_lem_750 (g : OnePoint K → ℝ) : ∑ v ∈ zmodFinsetDef_31 p K, g v = ∑ t, g (aux_sym_138 p t) := Finset.sum_map ..

theorem zmod_sum_eq_lem_6 (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g

theorem zmod_sum_eq_lem_16 (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [zmod_sum_eq_lem_6, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem sum_eq_lem_701 (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift : ∀ s b : ZMod p, ∑ a, g s (a + s * b) = ∑ a, g s a := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) (g s)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a (s : ZMod p) => g s (a + s * _)), shift,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, zmod_sum_eq_lem_6, mul_add]

variable [Infinite K]

theorem sum_eq_of_zmod_lem_4 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, AuxNs2652 (y t) R) (s : OnePoint K) :
    (aux_sym_7634 (zmodFinsetDef_31 p K) (zmodDef_95 p y) R s).aux_sym_181 = ∑ t, (y t).aux_sym_181 := by
  have aux_sym_5829 : ∀ v, (detFinsetCardDef (zmodFinsetDef_31 p K) (zmodDef_95 p y) R).z v = zmodDef_95 p y ((zmodFinsetDef_31 p K).equivFin.symm v).1 := fun v =>
    (hy _).aux_decl_664
  rw [aux_sym_7634, AuxStruct29.sum_eq_lem_765 _ (aux_ne_zero_lem_515 s)]
  simp only [aux_sym_5829]
  rw [(zmodFinsetDef_31 p K).equivFin.symm.sum_comp fun v => (zmodDef_95 p y v.1).aux_sym_181,
    Finset.sum_coe_sort _ fun v => (zmodDef_95 p y v).aux_sym_181, sum_eq_lem_750]
  simp only [eq_of_zmod_lem_214]

omit [Infinite K] in
theorem eq_of_matrix_det_lem_80 (b : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : AuxNs66 M) (s : OnePoint K) :
    (b.auxDef_6872 g hg c).aux_sym_181 = (b.aux_sym_347 (aux_sym_283 s)).aux_sym_181 := by
  simp only [aux_sym_6440.integral_lt_lem_2, AuxStruct209.auxDef_6872, AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662, aux_sym_3844.aux_eq_lem_4150, AuxNs4727.aux_eq_lem_5322 hg,
    AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_515 s)]

variable (P : AuxNs1909 p M)

theorem sum_eq_of_zmod_lem_17 (j : OnePoint (ZMod p)) : (P.aux_sym_477 j).aux_sym_181 = P.c.z.aux_sym_181 + ∑ a, (P.z j a).aux_sym_181 :=
  (sum_eq_of_zmod_lem_4 (fun t => by cases t; exacts [P.c.int, P.int j _]) _).trans (zmod_sum_eq_lem_6 _)

theorem zmod_sum_eq_lem_15 (a b : ZMod p) :
    (P.aux_sym_5603 a b).aux_sym_181 = (P.z OnePoint.infty b).aux_sym_181 + ∑ s : ZMod p, (P.z s (a + s * b)).aux_sym_181 :=
  (sum_eq_of_zmod_lem_4 (fun t => by cases t <;> exact P.int _ _) _).trans (zmod_sum_eq_lem_6 _)

theorem aux_lem_19306 (j : OnePoint (ZMod p)) : (P.H j).aux_sym_181 = P.c.z.aux_sym_181 + ∑ a, (P.z j a).aux_sym_181 :=
  (eq_of_matrix_det_lem_80 _ _ _ OnePoint.infty).trans (sum_eq_of_zmod_lem_17 P j)

theorem sum_eq_lem_730 (hH : ∀ j, AuxNs2652 (P.H j) ((p + 1) * P.c.R)) :
    P.aux_sym_318.aux_sym_181 = P.c.z.aux_sym_181 + ∑ j, ∑ a, (P.z j a).aux_sym_181 := by
  rw [AuxNs1909.aux_sym_318, aux_sym_6440.aux_eq_lem_2289, sum_eq_of_zmod_lem_4 hH, aux_sym_6440.aux_sym_1080]
  simp only [aux_lem_19306, Finset.sum_add_distrib, zmod_sum_eq_lem_16, NNReal.coe_natCast]
  linear_combination p * P.c.aux_sym_2786.aux_lem_19603

theorem sum_lem_93 : ∑ j, (P.aux_sym_477 j).aux_sym_181 + ∑ a, ∑ b, (P.aux_sym_5603 a b).aux_sym_181 =
    (p + 1) * (P.c.z.aux_sym_181 + ∑ j, ∑ a, (P.z j a).aux_sym_181) := by
  simp only [sum_eq_of_zmod_lem_17, zmod_sum_eq_lem_15]
  rw [sum_eq_lem_701 fun j a => (P.z j a).aux_sym_181, Finset.sum_add_distrib, zmod_sum_eq_lem_16]
  ring

end AuxNs968
end aux_sym_4249.aux_sym_1256
