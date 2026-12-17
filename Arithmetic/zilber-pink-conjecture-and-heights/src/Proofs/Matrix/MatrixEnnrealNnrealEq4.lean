module

public import Proofs.Metric.DistLogSqrt
import Proofs.Measure.MeasureIntegralMatrixEq7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_5167.E.AuxNs1675
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxStruct315

private theorem aux_lem_30169 (A : aux_sym_279) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.aux_sym_9838 P U

private theorem aux_le_lem_2575 (A : aux_sym_279) (d : AuxNs273 A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.AuxNs457 U) (h' : A.AuxNs457 U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.auxDef_9267 P U U' := by
  have fin := aux_sym_279.aux_ne_lem_227 P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (aux_sym_279.aux_lem_33532 h h'))
  have cast : ∀ (K : Type) [CommRing K],
      aux_sym_9362 K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.aux_sym_8319 P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (aux_sym_279.aux_decl_764 U U')
  have bound := ENNReal.toReal_mono fin index
  rw [aux_sym_3844.aux_eq_lem_7888 le, ← aux_sym_279.eq_of_matrix_lem_838, ← aux_sym_279.matrix_eq_lem_88] at bound
  simpa only [aux_sym_279.aux_decl_764, cast, A.aux_sym_1430, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, aux_sym_3844.aux_eq_lem_4150] using bound

theorem aux_lem_21671 : aux_sym_6736 := by
  intro A d P U U' h h'
  have bound := aux_le_lem_2575 A d P h h'
  rw [aux_eq_lem_10867, aux_eq_lem_3923 ((A.red P).mono.le_map_sup U U'), aux_eq_lem_3923 ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := aux_sym_4634 U U'
  have below := aux_sym_4634 (A.red P U) (A.red P U')
  simp only [aux_lem_30169] at bound below ⊢
  linarith

private theorem aux_le_lem_7228 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    aux_decl_247 (a ⊔ a') (b ⊔ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  have right := aux_le_lem_9554 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [aux_le_lem_7107 (a ⊔ a') (b ⊔ a') (b ⊔ b'), aux_le_lem_9554 a b a']

private theorem aux_le_lem_6183 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  have right := aux_le_lem_9678 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [aux_le_lem_7107 (a ⊓ a') (b ⊓ a') (b ⊓ b'), aux_le_lem_9678 a b a']

private theorem eval_lem_12 (A : aux_sym_279) {α : Type} (f : α → A.M.Sub Unit) (x : aux_sym_7815 α)
    (hx : x.AuxNs366 (fun a => A.AuxNs457 (f a))) : A.AuxNs457 (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact aux_sym_279.aux_lem_28282 (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact aux_sym_279.aux_lem_2807 (ih hx.1) (ih' hx.2)

theorem aux_lem_31476 : auxDef_11971 := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show aux_decl_247 (A.red P (f a)) (V a) ≤ aux_decl_247 (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (eval_lem_12 A f x hx.1) (eval_lem_12 A f y hx.2)
    have t := aux_le_lem_7107 (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := aux_le_lem_7228 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have aux_sym_7635 := ih hx.1
    have aux_sym_4725 := ih' hx.2
    show aux_decl_247 (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (aux_sym_10681 (fun a => aux_decl_247 (A.red P (f a)) (V a)) x + aux_sym_10681 (fun a => aux_decl_247 (A.red P (f a)) (V a)) y) +
      (evalDef_8 A P f x + evalDef_8 A P f y + A.auxDef_9267 P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (eval_lem_12 A f x hx.1) (eval_lem_12 A f y hx.2)
    have t := aux_le_lem_7107 (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := aux_le_lem_6183 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have aux_sym_7635 := ih hx.1
    have aux_sym_4725 := ih' hx.2
    show aux_decl_247 (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (aux_sym_10681 (fun a => aux_decl_247 (A.red P (f a)) (V a)) x + aux_sym_10681 (fun a => aux_decl_247 (A.red P (f a)) (V a)) y) +
      (evalDef_8 A P f x + evalDef_8 A P f y + A.auxDef_9267 P (x.eval f) (y.eval f))
    linarith [e.2]

end aux_sym_5167.E.AuxNs1675
