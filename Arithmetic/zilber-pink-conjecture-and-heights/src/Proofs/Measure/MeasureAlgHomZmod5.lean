module

public import Proofs.Measure.MeasureMatrixZmodDefs2
public import Proofs.Measure.MeasurePolyMatrixLe6
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.Measure.MeasurePolyPrimeLe3
public import Proofs.Measure.MeasurePolyFilterEq4
import Proofs.Measure.MeasurePrimeFilter20
import Proofs.Measure.MeasureZmodPrimeEq31

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open Classical in
def aux_sym_6767 (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) : M.F :=
  aux_sym_10283 p (Finset.univ.map (aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_138 p) v)) t
def aux_sym_10836 (z : OnePoint (ZMod p) → M.F) : ℝ := aux_sym_2804 (aux_sym_6767 z OnePoint.infty)
namespace AuxNs112
def star (X : AuxNs112 a) (l : ℝ≥0) (t : OnePoint K) : M.F := aux_sym_6767 (fun s => l • X.aux_sym_9018 s) t
def S (X : AuxNs112 a) : ℝ := aux_sym_2804 (X.star 1 OnePoint.infty)
def AuxNs5483 (X : AuxNs112 a) : Prop :=
  aux_sym_2804 (X.star 1 OnePoint.infty) = (p - 1) * aux_sym_2804 (X.aux_sym_9018 OnePoint.infty)
def auxDef_10489 (X : AuxNs112 a) : M.F := aux_sym_6767 (fun s => X.F (zmodDef_275 s)) OnePoint.infty
def aux_sym_153 (X : AuxNs112 a) : ℝ := aux_sym_2804 X.auxDef_10489 ^ 2
def aux_sym_10411 (X L : AuxNs112 a) : ℝ :=
  dist (((p : ℝ≥0) + 1) • X.aux_sym_9018 OnePoint.infty) ((2 : ℝ≥0) • L.aux_sym_9018 OnePoint.infty)
structure AuxNs6722 (X P : AuxNs112 a) : Prop where
  compat : AuxNs415 X P
  aux_sym_4357 : P.AuxNs5483
  eq : X.S = aux_sym_10411 X P
end AuxNs112

section AuxNs5259
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem eq_of_zmod_lem_284 (s : OnePoint (ZMod p)) : Function.invFun (aux_sym_138 (K := K) p) (aux_sym_138 p s) = s :=
    Function.leftInverse_invFun (aux_sym_138 p).injective s

theorem finset_card_eq_lem_37 : (Finset.univ.map (aux_sym_138 (K := K) p)).card = p + 1 := by rw [Finset.card_map,
    Finset.card_univ, card_eq_lem_126]

theorem sum_eq_lem_235 {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (aux_sym_138 (K := K) p), f (Function.invFun (aux_sym_138 p) v) = ∑ s, f s := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ => by rw [eq_of_zmod_lem_284]

private theorem finset_card_le_lem_31 : 3 ≤ (Finset.univ.map (aux_sym_138 (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [finset_card_eq_lem_37]; omega

private theorem card_eq_lem_4 : ((Finset.univ.map (aux_sym_138 (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [finset_card_eq_lem_37]; push_cast; ring

private theorem finset_of_zmod_lem_8 {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → aux_sym_6440.aux_sym_9799 (z s) (z t))
    {n : ℝ}
    (hn : ∀ s, aux_sym_2804 (z s) = n) : AuxNs3321 (Finset.univ.map (aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_138
        p) v)) n := ⟨by simpa [eq_of_zmod_lem_284] using ho, by simpa [eq_of_zmod_lem_284] using hn⟩

private theorem AuxNs112.finset_lem_25 (X : AuxNs112 a) : AuxNs3321 (Finset.univ.map (aux_sym_138 p))
    (fun v => X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)) (aux_sym_2804 (X.aux_sym_9018 OnePoint.infty)) := finset_of_zmod_lem_8 (fun _
        _ h => X.aux_lem_15396 h) fun s => X.aux_eq_lem_4830 s OnePoint.infty

end AuxNs5259
theorem finset_eq_of_zmod_lem_10 (z : OnePoint (ZMod p) → M.F) :
    aux_sym_10836 z = aux_sym_2804 (aux_sym_48 p (Finset.univ.map (aux_sym_138 p)) fun v => z (Function.invFun (aux_sym_138 p) v)) := (aux_eq_lem_12179
        p _ _ OnePoint.infty).symm

theorem eq_of_zmod_lem_2 (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (h : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) =
    aux_sym_3844.aux_sym_6360 A)
    (z : OnePoint (ZMod p) → M.F) : aux_sym_10836 (fun s => aux_sym_3844.aux_decl_926 φ h (z s)) = aux_sym_10836 z := by
  simp only [aux_sym_10836, aux_sym_6767]
  rw [aux_eq_lem_12801]
  set x := aux_sym_10283 p (Finset.univ.map (aux_sym_138 (K := K) p)) (fun v => z (Function.invFun (aux_sym_138 p) v))
      OnePoint.infty
  exact (aux_sym_6440.aux_le_lem_396 _ _ _ x x).2

theorem of_zmod_lem_168 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : aux_sym_10836 (fun s => z (γ • s)) =
    aux_sym_10836 z := by
  classical
  set h_step_28931 := (γ⁻¹).map (algebraMap (ZMod p) K) with h_step_1670
  have hr : ∀ s, aux_sym_138 (K := K) p (γ⁻¹ • s) = h_step_28931 • aux_sym_138 p s := fun s => OnePoint.map_smul _ γ⁻¹ s
  have hN : (Finset.univ.map (aux_sym_138 (K := K) p)).image (h_step_28931 • ·) = Finset.univ.map (aux_sym_138 p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    have e : ((h_step_28931 • ·) ∘ aux_sym_138 (K := K) p) = aux_sym_138 p ∘ (γ⁻¹ • ·) := funext fun s => (hr s).symm
    rw [e, ← Finset.image_image, Finset.image_univ_of_surjective (MulAction.surjective γ⁻¹)]
  simp only [aux_sym_10836, aux_sym_6767]
  symm
  rw [← aux_eq_lem_11481 p _ (fun v => z (Function.invFun (aux_sym_138 p) v)) OnePoint.infty h_step_28931,
    aux_eq_lem_14450 p _ _ (h_step_28931 • OnePoint.infty) OnePoint.infty, hN]
  refine congrArg aux_sym_2804 (aux_eq_lem_12947 p _ _ _ _ fun v aux_sym_6589 => ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  have e : h_step_28931⁻¹ • aux_sym_138 (K := K) p s = aux_sym_138 p (γ • s) := by
    rw [h_step_1670, ← map_inv, inv_inv]; exact (OnePoint.map_smul _ γ s).symm
  simp only [e, eq_of_zmod_lem_284]

theorem nnreal_eq_of_zmod_lem_3 (z : OnePoint (ZMod p) → M.F) : aux_sym_10836 (fun s => (p : ℝ≥0) • z s) = p * aux_sym_10836 z := by
  have h := nnreal_of_zmod_finset_lem (p := p) (z := fun v => z (Function.invFun (aux_sym_138 p) v)) (s := OnePoint.infty)
    (C := Finset.univ) (e := 1)
  simp only [pow_one] at h
  simp only [aux_sym_10836, aux_sym_6767]
  rw [aux_eq_lem_14450 p _ _ OnePoint.infty (aux_sym_196 p 1 OnePoint.infty), h, aux_eq_lem_14871, NNReal.coe_natCast]

theorem AuxNs112.aux_eq_lem_11036 (X : AuxNs112 a) : X.S = aux_sym_10836 X.aux_sym_9018 := by simp only [S, star, aux_sym_10836, _root_.one_smul]

theorem AuxNs112.aux_iff_lem_1399 (X : AuxNs112 a) : X.AuxNs5483 ↔ X.S = (p - 1) * aux_sym_2804 (X.aux_sym_9018
    OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
theorem le_of_zmod_lem_66 (hM : M.aux_sym_127 = 1) (d : aux_sym_3844.AuxStruct334 M N) (z : OnePoint (ZMod p) → M.F) :
    aux_sym_10836 z ≤ aux_sym_10836 fun s => d.aux_sym_4638 (z s) := aux_le_lem_10288 p _ _ _ d _

theorem dist_sum_le_of_zmod_lem_5 (hM : M.aux_sym_127 = 1) (z z' : OnePoint (ZMod p) → M.F) :
    aux_sym_10836 z ≤ aux_sym_10836 z' + ∑ s, dist (z s) (z' s) := by
  set A := aux_sym_10283 p (Finset.univ.map (aux_sym_138 (K := K) p)) (fun v => z (Function.invFun (aux_sym_138 p) v))
      OnePoint.infty
  set B := aux_sym_10283 p (Finset.univ.map (aux_sym_138 (K := K) p)) (fun v => z' (Function.invFun (aux_sym_138 p) v))
      OnePoint.infty
  have t : aux_sym_2804 A ≤ aux_sym_2804 B + dist A B := (dist_triangle A B 0).trans_eq (add_comm _ _)
  have l := dist_sum_le_lem_6 p (Finset.univ.map (aux_sym_138 (K := K) p)) (fun v => z (Function.invFun (aux_sym_138 p) v))
    (fun v => z' (Function.invFun (aux_sym_138 p) v)) OnePoint.infty
  rw [sum_eq_lem_235 (fun s => dist (z s) (z' s))] at l
  simp only [aux_sym_10836, aux_sym_6767]
  linarith

theorem le_of_zmod_lem_5 (hM : M.aux_sym_127 = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, aux_sym_2804
    (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → aux_sym_6129 (z s) (z s') = t) : aux_sym_10836 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t :=
        le_of_card_lem_23 (z := fun v => z (Function.invFun (aux_sym_138 p) v)) finset_card_eq_lem_37
    (Fact.out : p.Prime).pos (by simpa [eq_of_zmod_lem_284] using hn) (by simpa [eq_of_zmod_lem_284] using ht) _

theorem eq_of_zmod_sum_lem_2 (hM : M.aux_sym_127 = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : aux_sym_6440.aux_sym_9799
    n n')
    (hk : ∀ s, aux_sym_6440.AuxNs5301 n n' (z s)) (h0 : ∑ s, aux_sym_6129 (z s) n = 0) :
    aux_sym_10836 (fun s => z s ⊞₂ n) ^ 2 = aux_sym_10836 z ^ 2 + (p + 1) ^ 2 * aux_sym_2804 n ^ 2 := by
  have hk' : ∀ v ∈ Finset.univ.map (aux_sym_138 (K := K) p), aux_sym_6440.AuxNs5301 n n' (z (Function.invFun (aux_sym_138 p)
      v)) :=
    fun v _ => hk _
  have e := sum_eq_of_nnreal_lem_13 p _ _ OnePoint.infty h hk' fun _ => 1
  simp only [one_smul, Finset.sum_const, nsmul_eq_mul, mul_one, finset_card_eq_lem_37] at e
  have i0 := sum_eq_lem_550 h hk' OnePoint.infty
  rw [sum_eq_lem_235 (fun s => aux_sym_6129 (z s) n), h0] at i0
  simp only [aux_sym_10836, aux_sym_6767]
  rw [e, aux_eq_lem_15214, eq_of_nnreal_lem_359, i0, aux_eq_lem_14871]
  push_cast
  ring

theorem nnreal_eq_zero_of_zmod_lem_2 (hM : M.aux_sym_127 = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → aux_sym_6440.aux_sym_9799 (z s)
    (z t)) {n : ℝ}
    (hn : ∀ s, aux_sym_2804 (z s) = n) (h : (p - 1) * n ≤ aux_sym_10836 z) : aux_sym_10836 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s)
        = 0 := by
  rw [finset_eq_of_zmod_lem_10]
  refine (finset_of_zmod_lem_8 ho hn).eq_zero_of_nnreal_card_lem finset_card_le_lem_31 (by rw [card_eq_lem_4, ← finset_eq_of_zmod_lem_10]; exact h)
      ?_
  rw [finset_card_eq_lem_37]; push_cast; field_simp

namespace AuxNs112
variable {X Y Z L : AuxNs112 a} (hM : M.aux_sym_127 = 1)
include hM
theorem eq_of_nnreal_lem_5 (X : AuxNs112 a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by simp only
    [star, eq_of_nnreal_lem_429, _root_.one_smul]

theorem eq_of_nnreal_lem_110 (X : AuxNs112 a) (l : ℝ≥0) (t) : aux_sym_2804 (X.star l t) = (l • X).S := by
  rw [eq_of_nnreal_lem_5 hM, S, star, star, aux_sym_6767, aux_sym_6767, aux_eq_lem_14450 p _ _ t OnePoint.infty]

theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [AuxNs112.star, h.aux_sym_9018]

theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := by rw [AuxNs112.S, AuxNs112.S, Eqv.star hM h]

theorem aux_eq_lem_13272 (i : AuxNs651 a b) (X : AuxNs112 a) (l t) : (X.aux_decl_668 i).star l t = i.aux_sym_4638 (X.star l t)
    := by
  simp only [star, aux_sym_6767, aux_eq_lem_9823, AuxNs651.aux_sym_4638, ← aux_sym_10195]
  rw [aux_eq_lem_12801]

theorem aux_eq_lem_657 (i : AuxNs651 a b) (X : AuxNs112 a) : (X.aux_decl_668 i).S = X.S := by
  rw [S, S, aux_eq_lem_13272 hM]
  exact aux_eq_lem_7493 i.hom (i.aux_sym_6360 Unit) _

theorem aux_eq_lem_5670 (X : AuxNs112 a) : X.aux_decl_343.S = X.S := by
  obtain ⟨γ, hγ⟩ := matrix_zmod_eq_lem_21 (K := K) (p := p)
  rw [aux_eq_lem_11036, aux_eq_lem_11036, show X.aux_decl_343.aux_sym_9018 = fun s => X.aux_sym_9018 (γ • s) from funext (hγ X), of_zmod_lem_168]

theorem aux_eq_lem_8527 (X : AuxNs112 a) (ι) : (X.aux_sym_81 ι).S = X.S := by
  obtain ⟨g, hg⟩ := aux_eq_lem_1233 (a := a) ι
  rw [aux_eq_lem_11036, aux_eq_lem_11036, show (X.aux_sym_81 ι).aux_sym_9018 = fun s => a.aux_sym_4638 g (X.aux_sym_9018 s) from funext (hg X)]
  exact eq_of_zmod_lem_2 _ _ _

theorem aux_le_lem_3560 {d : AuxNs1852 a b} {X' : AuxNs112 b} (h : d.aux_sym_9908 X X') : X.S ≤ X'.S := by
  rw [aux_eq_lem_11036, aux_eq_lem_11036, show X'.aux_sym_9018 = fun s => d.aux_sym_4638 (X.aux_sym_9018 s) from funext h.aux_sym_9018]
  exact le_of_zmod_lem_66 hM d.toAuxStruct334 X.aux_sym_9018

theorem aux_lem_28527 (X : AuxNs112 a) : X.aux_sym_153 = (p + 1) ^ 2 * aux_sym_2804 (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have e : X.auxDef_10489 = aux_sym_6767 (fun s => X.aux_sym_9018 s ⊞₂ (1 / 2 : ℝ≥0) • X.V) OnePoint.infty := by
    rw [auxDef_10489]; congr 1; funext s; exact (X.nnreal_eq_lem_35 s).1.symm
  have key := eq_of_zmod_sum_lem_2 hM X.aux_sym_9018 (X.aux_lem_27520.smul (1 / 2))
    (fun s => X.aux_lem_27520.of_nnreal_lem_149 ((aux_sym_9629 X).aux_lem_11901 s).1 (1 / 2))
    (Finset.sum_eq_zero fun s _ => X.aux_eq_zero_lem_525 s)
  rw [aux_sym_153, e]
  change aux_sym_10836 _ ^ 2 = _
  rw [key, ← aux_eq_lem_11036, aux_eq_lem_14871, mul_pow, aux_eq_lem_9153]
  push_cast
  ring

theorem aux_sym_9409 (X : AuxNs112 a) : X.S ≤ (p - 1) * aux_sym_2804 (X.aux_sym_9018 OnePoint.infty) := by
  rw [aux_eq_lem_11036, finset_eq_of_zmod_lem_10, ← card_eq_lem_4 (K := K)]
  exact X.finset_lem_25.aux_le_lem_8581 (by have := finset_card_le_lem_31 (K := K) (p := p); omega)

theorem aux_sym_2650 (X Y : AuxNs112 a) : X.S ≤ Y.S + (p + 1) * dist (X.aux_sym_9018 OnePoint.infty) (Y.aux_sym_9018
    OnePoint.infty) := by
  rw [aux_eq_lem_11036, aux_eq_lem_11036]
  refine (dist_sum_le_of_zmod_lem_5 hM X.aux_sym_9018 Y.aux_sym_9018).trans_eq ?_
  rw [Finset.sum_congr rfl fun s _ => dist_eq_lem_80 X Y s OnePoint.infty, Finset.sum_const,
      Finset.card_univ,
    card_eq_lem_126, nsmul_eq_mul]
  push_cast
  ring

theorem nnreal_eq_lem_50 (X : AuxNs112 a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [aux_eq_lem_11036, aux_eq_lem_11036, ← nnreal_eq_of_zmod_lem_3, show ((p : ℝ≥0) • X).aux_sym_9018 = fun s => (p : ℝ≥0) • X.aux_sym_9018 s from funext
      (eq_of_nnreal_lem_429 _ X)]

omit [IsAlgClosed K] hM in
theorem aux_lem_21209 (h : AuxNs415 X L) : aux_sym_10411 X L ^ 2 =
    ((p + 1) ^ 2 * aux_sym_2804 (X.f 0) ^ 2 - 4 * (p + 1) * aux_sym_1324 X L + 4 * aux_sym_2804 (L.f 0) ^ 2) / 2 := by
  rw [aux_sym_10411, dist_lem, aux_eq_lem_14871, aux_eq_lem_14871, aux_sym_3973, mul_pow, mul_pow, aux_eq_lem_3986, aux_eq_lem_3986,
    h.aux_eq_lem_4255]
  push_cast
  ring

theorem AuxNs5483.nnreal_eq_zero_lem_10 (h : L.AuxNs5483) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [aux_eq_lem_11036, show ((2 / ((p : ℝ≥0) + 1)) • L).aux_sym_9018 = fun s => (2 / ((p : ℝ≥0) + 1)) • L.aux_sym_9018 s from
    funext (eq_of_nnreal_lem_429 _ L)]
  exact nnreal_eq_zero_of_zmod_lem_2 hM L.aux_sym_9018 (fun _ _ hst => L.aux_lem_15396 hst) (fun s => L.aux_eq_lem_4830 s OnePoint.infty)
    (by rw [← aux_eq_lem_11036]; exact h.ge)

theorem aux_le_lem_7613 (X : AuxNs112 a) (h : L.AuxNs5483) : X.S ≤ aux_sym_10411 X L := by
  have hc : ((p : ℝ≥0) + 1) * (2 / ((p : ℝ≥0) + 1)) = 2 := by field_simp
  refine (aux_sym_2650 hM X ((2 / ((p : ℝ≥0) + 1)) • L)).trans_eq ?_
  rw [h.nnreal_eq_zero_lem_10 hM, zero_add, aux_sym_10411, eq_of_nnreal_lem_429]
  conv_rhs => rw [← hc, ← _root_.smul_smul, aux_sym_10020.dist_eq_of_nnreal_lem]
  push_cast
  rfl

omit [IsAlgClosed K] hM in
private theorem AuxNs5483.aux_exists_lem_401 (h : X.AuxNs5483) : ∃ w : aux_sym_3096 p M, aux_sym_5497 (Finset.univ.map
    (aux_sym_138 p))
    (fun v => X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)) (aux_sym_2804 (X.aux_sym_9018 OnePoint.infty)) w :=
        X.finset_lem_25.aux_exists_lem_401 finset_card_le_lem_31
    (by rw [card_eq_lem_4, ← finset_eq_of_zmod_lem_10, ← aux_eq_lem_11036]; exact h.ge)

theorem aux_lem_14470 (h : (p - 1) * aux_sym_2804 (X.aux_sym_9018 OnePoint.infty) ≤ X.S) : X.AuxNs5483 :=
    le_antisymm (aux_sym_9409 hM X) h

theorem aux_lem_20888 (h : (p - 1) ^ 2 * aux_sym_2804 (X.aux_sym_9018 OnePoint.infty) ^ 2 ≤ X.S ^ 2) :
    X.AuxNs5483 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine aux_lem_14470 hM ((pow_le_pow_iff_left₀ ?_ (show 0 ≤ X.S from aux_sym_6881 _) two_ne_zero).1
    (by rw [mul_pow]; exact h))
  exact mul_nonneg (by linarith) (aux_sym_6881 _)

open Classical in
theorem AuxNs5483.aux_sym_162 (h : X.AuxNs5483) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    aux_sym_10283 p (T.map (aux_sym_138 p)) (fun v => X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s) = X.aux_sym_9018 s := by
  obtain ⟨w, hw⟩ := h.aux_exists_lem_401
  have hT' : T.map (aux_sym_138 p) ⊆ Finset.univ.map (aux_sym_138 (K := K) p) := Finset.map_subset_map.2
      (Finset.subset_univ _)
  have hc : (T.map (aux_sym_138 (K := K) p)).card = 3 := by rw [Finset.card_map, hT]
  rw [← aux_eq_lem_14502, (hw.mono hT').card_eq_lem_92 (X.finset_lem_25.mono hT') (by omega), hc]
  have h1 : ((3 - 2 : ℕ) : ℝ≥0) = 1 := by norm_num
  rw [h1, _root_.one_smul, hw.aux_sym_347 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.aux_eq_lem_4830 _ _),
      eq_of_zmod_lem_284]

theorem AuxNs5483.congr (h : X.AuxNs5483) (e : Eqv X Y) : Y.AuxNs5483 := by
  unfold AuxNs5483 at *
  rwa [← Eqv.star hM e, ← e.aux_sym_9018]

theorem nnreal_iff_lem_2 : ((p : ℝ≥0) • X).AuxNs5483 ↔ X.AuxNs5483 := by
  rw [aux_iff_lem_1399, aux_iff_lem_1399, nnreal_eq_lem_50 hM, eq_of_nnreal_lem_429, aux_eq_lem_14871, NNReal.coe_natCast,
    show ((p : ℝ) - 1) * (p * aux_sym_2804 (X.aux_sym_9018 OnePoint.infty)) = p * ((p - 1) * aux_sym_2804 (X.aux_sym_9018
        OnePoint.infty)) by ring,
    mul_right_inj' (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem AuxNs5483.nnreal_lem_42 (h : X.AuxNs5483) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).AuxNs5483 := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, AuxNs112.nnreal_eq_lem]; exact h
  | succ k ih =>
    rw [zpow_add_one₀ hp, mul_comm, ← AuxNs112.eq_of_nnreal_lem_3]
    exact (nnreal_iff_lem_2 hM).2 ih
  | pred k ih =>
    refine (nnreal_iff_lem_2 hM).1 ?_
    rw [AuxNs112.eq_of_nnreal_lem_3, zpow_sub_one₀ hp, mul_comm, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    exact ih

theorem nnreal_lem_68 (X : AuxNs112 a) : ((0 : ℝ≥0) • X).AuxNs5483 := by
  rw [aux_iff_lem_1399, aux_eq_lem_11036, show ((0 : ℝ≥0) • X).aux_sym_9018 = fun _ => 0 from
    funext fun s => by rw [eq_of_nnreal_lem_429, aux_sym_10020.nnreal_eq_zero_lem_2]]
  simp only [aux_sym_10836, aux_sym_6767, aux_eq_zero_lem_1539, aux_eq_zero_lem_2150, mul_zero]

theorem AuxNs5483.of_tendsto_nhds_lem_27 {X : ℕ → AuxNs112 a} (h : ∀ n, (X n).AuxNs5483)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop
        (𝓝 (Y.h 0))) :
    Y.AuxNs5483 := by
  have hd : Tendsto (fun n => dist ((X n).aux_sym_9018 OnePoint.infty) (Y.aux_sym_9018 OnePoint.infty)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => dist_le_lem_75 _ _ _) (by
      simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1
          hh)).div_const 2)
  have hS : Tendsto (fun n => (X n).S) atTop (𝓝 Y.S) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using hd.const_mul ((p : ℝ) + 1)))
    have a₂ := aux_sym_2650 hM Y (X n)
    rw [dist_comm] at a₂
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [aux_sym_2650 hM (X n) Y]
  exact tendsto_nhds_unique hS ((((tendsto_iff_dist_tendsto_zero.2 hd).dist
      tendsto_const_nhds).const_mul
    ((p : ℝ) - 1)).congr fun n => (h n).symm)

theorem AuxNs5483.aux_sym_7052 {d : AuxNs1852 a b} {X' : AuxNs112 b} (h : X.AuxNs5483) (hd : d.aux_sym_9908 X X') :
    X'.AuxNs5483 := by
  refine aux_lem_14470 (d.toAuxStruct334.aux_sym_127.trans hM) ?_
  rw [hd.aux_sym_9018, AuxNs1852.aux_sym_4638, aux_sym_3844.AuxStruct334.aux_eq_lem_13179]
  exact h.ge.trans (aux_le_lem_3560 hM hd)

theorem aux_iff_lem_1170 (i : AuxNs651 a b) : (X.aux_decl_668 i).AuxNs5483 ↔ X.AuxNs5483 := by
  rw [aux_iff_lem_1399, aux_iff_lem_1399, aux_eq_lem_657 hM, aux_eq_lem_9823, AuxNs651.aux_sym_4638, aux_eq_lem_7493 i.hom (i.aux_sym_6360 Unit)]

theorem AuxNs5483.aux_decl_343 (h : X.AuxNs5483) : X.aux_decl_343.AuxNs5483 := by
  obtain ⟨γ, hγ⟩ := matrix_zmod_eq_lem_21 (K := K) (p := p)
  rw [aux_iff_lem_1399, aux_eq_lem_5670 hM, hγ, X.aux_eq_lem_4830 (γ • OnePoint.infty) OnePoint.infty]
  exact h

theorem AuxNs5483.aux_sym_81 (h : X.AuxNs5483) (ι) : (X.aux_sym_81 ι).AuxNs5483 := by
  obtain ⟨g, hg⟩ := aux_eq_lem_1233 (a := a) ι
  rw [aux_iff_lem_1399, aux_eq_lem_8527 hM, hg, AuxStruct247.aux_sym_4638, aux_eq_lem_7493 (a.hom g) (a.aux_sym_6360 g Unit)]
  exact h

omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem AuxNs3724.aux_eq_lem_3986 (h : AuxNs3724 X Y Z) (h0 : AuxNs112.aux_sym_1324 X Y = 0) (s) :
    aux_sym_2804 (Z.aux_sym_9018 s) ^ 2 = aux_sym_2804 (X.aux_sym_9018 s) ^ 2 + aux_sym_2804 (Y.aux_sym_9018 s) ^ 2 := by
  rw [h.aux_sym_9018, aux_eq_lem_15214, h.1.aux_eq_zero_lem_183 h0 s s]
  ring

theorem AuxNs5483.aux_sym_39 (h : AuxNs3724 X Y Z) (h0 : aux_sym_1324 X Y = 0) (hX : X.AuxNs5483) (hY : Y.AuxNs5483) :
    Z.AuxNs5483 := by
  obtain ⟨h_step_53111, h_step_9326⟩ := hX.aux_exists_lem_401
  obtain ⟨h_step_25286, h_step_21484⟩ := hY.aux_exists_lem_401
  refine aux_lem_20888 hM ?_
  rw [AuxNs3724.aux_eq_lem_3986 h h0, aux_eq_lem_11036, finset_eq_of_zmod_lem_10, ← card_eq_lem_4 (K := K)]
  simpa only [h.aux_sym_9018] using
    h_step_9326.card_le_lem_305 h_step_21484 X.finset_lem_25 Y.finset_lem_25 finset_card_le_lem_31 fun _ _ _ _ => h.1.aux_eq_zero_lem_183 h0 _ _

theorem AuxNs5483.aux_decl_365 (h : AuxNs3724 X Y Z) (h0 : aux_sym_1324 X Y = 0) (aux_sym_5944 : Z.AuxNs5483) : X.AuxNs5483 := by
  have key := card_le_lem_382 (p := p) (z := fun v => X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)) hM
      Y.finset_lem_25
    (by have := finset_card_le_lem_31 (K := K) (p := p); omega) (fun _ _ _ _ => h.1.aux_eq_zero_lem_183 h0 _ _)
        OnePoint.infty
  simp only [← h.aux_sym_9018, card_eq_lem_4] at key
  change aux_sym_10836 Z.aux_sym_9018 ^ 2 ≤ aux_sym_10836 X.aux_sym_9018 ^ 2 + _ at key
  rw [← aux_eq_lem_11036, ← aux_eq_lem_11036, (aux_iff_lem_1399 Z).1 aux_sym_5944, mul_pow, AuxNs3724.aux_eq_lem_3986 h h0] at key
  exact aux_lem_20888 hM (by linarith)

theorem aux_lem_15477 (h : (p ^ 2 + 1) * aux_sym_2804 (X.f 0) ^ 2 ≤ X.aux_sym_153) : X.AuxNs5483 := by
  refine aux_lem_20888 hM ?_
  rw [aux_lem_28527 hM] at h
  rw [aux_eq_lem_3986]
  nlinarith

theorem AuxNs6722.aux_sym_7052 {d : AuxNs1852 a b} {P : AuxNs112 a} {X' P' : AuxNs112 b} (h : AuxNs6722 X P) (hX :
    d.aux_sym_9908 X X')
    (hP : d.aux_sym_9908 P P') : AuxNs6722 X' P' := by
  have hP' := h.aux_sym_4357.aux_sym_7052 hM hP
  refine ⟨(hX.aux_sym_258 hP h.compat).1, hP', le_antisymm (aux_le_lem_7613 (d.toAuxStruct334.aux_sym_127.trans hM) X' hP')
      ?_⟩
  have hg : aux_sym_10411 X' P' ≤ aux_sym_10411 X P := by
    rw [aux_sym_10411, aux_sym_10411, hX.aux_sym_9018, hP.aux_sym_9018, AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, ← aux_sym_3844.AuxStruct334.eq_of_nnreal_lem_300, ←
        aux_sym_3844.AuxStruct334.eq_of_nnreal_lem_300]
    exact (d.toAuxStruct334.aux_lem_6366.dist_le_mul _ _).trans_eq (by rw [NNReal.coe_one, one_mul])
  exact hg.trans (h.eq.symm.trans_le (aux_le_lem_3560 hM hX))

end AuxNs112

end aux_sym_4249.aux_sym_1256
