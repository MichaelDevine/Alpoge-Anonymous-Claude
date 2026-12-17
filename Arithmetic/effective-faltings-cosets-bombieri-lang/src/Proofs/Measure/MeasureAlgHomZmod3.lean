module

public import Proofs.Measure.MeasureMatrixLinearMapDefs
public import Proofs.Measure.MeasurePolyMatrixLe
public import Proofs.Measure.MeasurePolyPrime2
public import Proofs.Measure.MeasurePolyPrimeLe2
public import Proofs.Measure.MeasurePolyFilterEq
import Proofs.Measure.MeasurePrimeFilterEq3
import Proofs.Measure.MeasureLinearMapZmodEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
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
theorem finset_card_eq_lem_37 : (Finset.univ.map (aux_sym_138 (K := K) p)).card = p + 1 := by
  rw [Finset.card_map, Finset.card_univ, card_eq_lem_126]
theorem sum_eq_lem_235 {A : Type*} [AddCommMonoid A] (f : OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (aux_sym_138 (K := K) p), f (Function.invFun (aux_sym_138 p) v) = ∑ s, f s := by
  simp only [Finset.sum_map, eq_of_zmod_lem_284]
private theorem finset_card_le_lem_31 : 3 ≤ (Finset.univ.map (aux_sym_138 (K := K) p)).card := by
  have := (Fact.out : p.Prime).two_le
  rw [finset_card_eq_lem_37]; omega
private theorem card_eq_lem_4 : ((Finset.univ.map (aux_sym_138 (K := K) p)).card : ℝ) - 2 = p - 1 := by
  rw [finset_card_eq_lem_37]; push_cast; ring
private theorem finset_of_zmod_lem_8 {z : OnePoint (ZMod p) → M.F} (ho : ∀ s t, s ≠ t → aux_sym_6440.aux_sym_9799 (z s) (z t)) {n : ℝ}
    (hn : ∀ s, aux_sym_2804 (z s) = n) : AuxNs3321 (Finset.univ.map (aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_138 p) v)) n := by
  refine ⟨fun a ha b hb hab => ho _ _ ?_, fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hb
  rw [eq_of_zmod_lem_284, eq_of_zmod_lem_284]
  exact fun e => hab (congrArg _ e)
private theorem AuxNs112.finset_lem_25 (X : AuxNs112 a) : AuxNs3321 (Finset.univ.map (aux_sym_138 p))
    (fun v => X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)) (aux_sym_2804 (X.aux_sym_9018 OnePoint.infty)) :=
  finset_of_zmod_lem_8 (fun _ _ h => X.aux_lem_15396 h) fun s => X.aux_eq_lem_4830 s _
end AuxNs5259
theorem finset_eq_of_zmod_lem_10 (z : OnePoint (ZMod p) → M.F) :
    aux_sym_10836 z = aux_sym_2804 (aux_sym_48 p (Finset.univ.map (aux_sym_138 p)) fun v => z (Function.invFun (aux_sym_138 p) v)) := (aux_eq_lem_12179 p _ _ _).symm
theorem eq_of_zmod_lem_2 (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (h : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
    (z : OnePoint (ZMod p) → M.F) : aux_sym_10836 (fun s => aux_sym_3844.aux_decl_926 φ h (z s)) = aux_sym_10836 z :=
  (congrArg aux_sym_2804 (aux_eq_lem_12801 p _ _ _ φ h)).trans (aux_eq_lem_7493 φ h _)
theorem of_zmod_lem_168 (γ : GL (Fin 2) (ZMod p)) (z : OnePoint (ZMod p) → M.F) : aux_sym_10836 (fun s => z (γ • s)) = aux_sym_10836 z := by
  classical
  set γ' : GL (Fin 2) K := γ.map (algebraMap (ZMod p) K) with hγ
  have move : ∀ s, γ' • aux_sym_138 p s = aux_sym_138 p (γ • s) := fun s => (OnePoint.map_smul _ γ s).symm
  have nodes : (Finset.univ.map (aux_sym_138 p)).image (γ' • ·) = Finset.univ.map (aux_sym_138 (K := K) p) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, exists_exists_eq_and, move]
    exact ⟨fun ⟨s, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨γ⁻¹ • s, by rwa [smul_inv_smul]⟩⟩
  have h := aux_eq_lem_11481 p (Finset.univ.map (aux_sym_138 p)) (fun v => z (γ • Function.invFun (aux_sym_138 p) v)) OnePoint.infty γ'
  rw [nodes, aux_eq_lem_12947 p _ _ (fun v => z (Function.invFun (aux_sym_138 p) v)) _ fun v aux_sym_6589 => ?_] at h
  · exact (congrArg aux_sym_2804 h).symm.trans (aux_eq_lem_14450 p _ _ _ _)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm, eq_of_zmod_lem_284, eq_of_zmod_lem_284,
      smul_inv_smul]
theorem nnreal_eq_of_zmod_lem_3 (z : OnePoint (ZMod p) → M.F) : aux_sym_10836 (fun s => (p : ℝ≥0) • z s) = p * aux_sym_10836 z := by
  have h := nnreal_of_zmod_finset_lem p (fun v : OnePoint K => z (Function.invFun (aux_sym_138 p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (aux_eq_lem_14450 p _ _ _ _).trans ((congrArg aux_sym_2804 h).trans (aux_eq_lem_14871 _ _))
theorem AuxNs112.aux_eq_lem_11036 (X : AuxNs112 a) : X.S = aux_sym_10836 X.aux_sym_9018 := by simp only [S, star, _root_.one_smul, aux_sym_10836]
theorem AuxNs112.aux_iff_lem_1399 (X : AuxNs112 a) : X.AuxNs5483 ↔ X.S = (p - 1) * aux_sym_2804 (X.aux_sym_9018 OnePoint.infty) := Iff.rfl

variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem le_of_zmod_lem_66 (hM : M.aux_sym_127 = 1) (d : aux_sym_3844.AuxStruct334 M N) (z : OnePoint (ZMod p) → M.F) :
    aux_sym_10836 z ≤ aux_sym_10836 fun s => d.aux_sym_4638 (z s) := aux_le_lem_10288 p _ _ _ d _
theorem dist_sum_le_of_zmod_lem_5 (hM : M.aux_sym_127 = 1) (z z' : OnePoint (ZMod p) → M.F) :
    aux_sym_10836 z ≤ aux_sym_10836 z' + ∑ s, dist (z s) (z' s) := by
  have h := dist_sum_le_lem_6 p (Finset.univ.map (aux_sym_138 p)) (fun v : OnePoint K => z (Function.invFun (aux_sym_138 p) v))
    (fun v => z' (Function.invFun (aux_sym_138 p) v)) OnePoint.infty
  rw [sum_eq_lem_235 fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (aux_sym_6767 z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
theorem le_of_zmod_lem_5 (hM : M.aux_sym_127 = 1) (z : OnePoint (ZMod p) → M.F) {n t : ℝ} (hn : ∀ s, aux_sym_2804 (z s) ^ 2 = n)
    (ht : ∀ s s', s ≠ s' → aux_sym_6129 (z s) (z s') = t) : aux_sym_10836 z ^ 2 ≤ (p ^ 2 + 1) * n + 2 * p * t := by
  refine le_of_card_lem_23 finset_card_eq_lem_37 (Fact.out : p.Prime).pos (fun _ _ => hn _) (fun v aux_sym_6589 v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  obtain ⟨s', -, rfl⟩ := Finset.mem_map.1 hv'
  rw [eq_of_zmod_lem_284, eq_of_zmod_lem_284]
  exact fun e => h (congrArg _ e)
theorem eq_of_zmod_sum_lem_2 (hM : M.aux_sym_127 = 1) (z : OnePoint (ZMod p) → M.F) {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n')
    (hk : ∀ s, aux_sym_6440.AuxNs5301 n n' (z s)) (h0 : ∑ s, aux_sym_6129 (z s) n = 0) :
    aux_sym_10836 (fun s => z s ⊞₂ n) ^ 2 = aux_sym_10836 z ^ 2 + (p + 1) ^ 2 * aux_sym_2804 n ^ 2 := by
  have h₁ := nnreal_sum_eq_lem_11 (p := p) (N := Finset.univ.map (aux_sym_138 p))
    (z := fun v : OnePoint K => z (Function.invFun (aux_sym_138 p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [sum_eq_lem_235 fun s => aux_sym_6129 (z s) n, h0] at h₁
  simpa [card_eq_lem_126, aux_sym_10836, aux_sym_6767] using h₁
theorem nnreal_eq_zero_of_zmod_lem_2 (hM : M.aux_sym_127 = 1) (z : OnePoint (ZMod p) → M.F) (ho : ∀ s t, s ≠ t → aux_sym_6440.aux_sym_9799 (z s) (z t)) {n : ℝ}
    (hn : ∀ s, aux_sym_2804 (z s) = n) (h : (p - 1) * n ≤ aux_sym_10836 z) : aux_sym_10836 (fun s => (2 / ((p : ℝ≥0) + 1)) • z s) = 0 := by
  rw [finset_eq_of_zmod_lem_10] at h ⊢
  refine (finset_of_zmod_lem_8 ho hn).eq_zero_of_nnreal_card_lem finset_card_le_lem_31 (by rwa [card_eq_lem_4]) ?_
  rw [finset_card_eq_lem_37]
  push_cast
  field_simp
namespace AuxNs112
variable {X Y Z L : AuxNs112 a} (hM : M.aux_sym_127 = 1)
include hM
theorem eq_of_nnreal_lem_5 (X : AuxNs112 a) (l : ℝ≥0) (t) : X.star l t = (l • X).star 1 t := by
  simp only [star, eq_of_nnreal_lem_429, _root_.one_smul]
theorem eq_of_nnreal_lem_110 (X : AuxNs112 a) (l : ℝ≥0) (t) : aux_sym_2804 (X.star l t) = (l • X).S := by
  rw [eq_of_nnreal_lem_5 hM]
  exact aux_eq_lem_14450 p _ _ _ _
theorem Eqv.star (h : Eqv X Y) (l t) : X.star l t = Y.star l t := by simp only [AuxNs112.star, h.aux_sym_9018]
theorem Eqv.S (h : Eqv X Y) : X.S = Y.S := congrArg aux_sym_2804 (h.star hM 1 _)
theorem aux_eq_lem_13272 (i : AuxNs651 a b) (X : AuxNs112 a) (l t) : (X.aux_decl_668 i).star l t = i.aux_sym_4638 (X.star l t) := by
  simp only [star, aux_sym_6767, aux_eq_lem_9823, AuxNs651.aux_sym_4638, ← aux_sym_10195, aux_eq_lem_12801]
theorem aux_eq_lem_657 (i : AuxNs651 a b) (X : AuxNs112 a) : (X.aux_decl_668 i).S = X.S :=
  (congrArg aux_sym_2804 (aux_eq_lem_13272 hM i X 1 _)).trans (aux_eq_lem_7493 _ _ _)
theorem aux_eq_lem_5670 (X : AuxNs112 a) : X.aux_decl_343.S = X.S := by
  obtain ⟨γ, h⟩ := matrix_zmod_eq_lem_21 (K := K) (p := p)
  rw [aux_eq_lem_11036, aux_eq_lem_11036, funext (h X), of_zmod_lem_168]
theorem aux_eq_lem_8527 (X : AuxNs112 a) (ι) : (X.aux_sym_81 ι).S = X.S := by
  obtain ⟨g, h⟩ := aux_eq_lem_1233 (a := a) ι
  rw [aux_eq_lem_11036, aux_eq_lem_11036, funext (h X)]
  exact eq_of_zmod_lem_2 _ _ _
theorem aux_le_lem_3560 {d : AuxNs1852 a b} {X' : AuxNs112 b} (h : d.aux_sym_9908 X X') : X.S ≤ X'.S := by
  rw [aux_eq_lem_11036, aux_eq_lem_11036, funext h.aux_sym_9018]
  exact le_of_zmod_lem_66 hM d.toAuxStruct334 _
theorem aux_lem_28527 (X : AuxNs112 a) : X.aux_sym_153 = (p + 1) ^ 2 * aux_sym_2804 (X.f 0) ^ 2 / 2 + X.S ^ 2 := by
  have ho : aux_sym_6440.aux_sym_9799 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') := aux_lem_20007 X.aux_lem_27520 _
  have h := eq_of_zmod_sum_lem_2 hM X.aux_sym_9018 ho (fun s => (aux_iff_lem_232 ho).2
    (((aux_iff_lem_232 X.aux_lem_27520).1 (X.aux_sym_9629.aux_lem_11901 s).1).aux_lem_238 _))
    (Finset.sum_eq_zero fun s _ => X.aux_eq_zero_lem_525 s)
  simp only [(X.nnreal_eq_lem_35 _).1] at h
  rw [aux_eq_lem_14871, mul_pow, aux_eq_lem_9153, ← aux_eq_lem_11036] at h
  refine h.trans ?_
  push_cast
  ring
theorem aux_sym_9409 (X : AuxNs112 a) : X.S ≤ (p - 1) * aux_sym_2804 (X.aux_sym_9018 OnePoint.infty) := by
  rw [aux_eq_lem_11036, finset_eq_of_zmod_lem_10, ← card_eq_lem_4 (K := K)]
  exact X.finset_lem_25.aux_le_lem_8581 (Nat.le_of_succ_le finset_card_le_lem_31)
theorem aux_sym_2650 (X Y : AuxNs112 a) : X.S ≤ Y.S + (p + 1) * dist (X.aux_sym_9018 OnePoint.infty) (Y.aux_sym_9018 OnePoint.infty) := by
  have h := dist_sum_le_of_zmod_lem_5 hM X.aux_sym_9018 Y.aux_sym_9018
  rw [Finset.sum_congr rfl fun s _ => dist_eq_lem_80 X Y s OnePoint.infty, Finset.sum_const, Finset.card_univ, card_eq_lem_126,
    nsmul_eq_mul, Nat.cast_succ] at h
  rwa [aux_eq_lem_11036, aux_eq_lem_11036]
theorem nnreal_eq_lem_50 (X : AuxNs112 a) : ((p : ℝ≥0) • X).S = p * X.S := by
  rw [aux_eq_lem_11036, aux_eq_lem_11036, funext (eq_of_nnreal_lem_429 _ X), nnreal_eq_of_zmod_lem_3]
omit [IsAlgClosed K] hM in
theorem aux_lem_21209 (h : AuxNs415 X L) : aux_sym_10411 X L ^ 2 =
    ((p + 1) ^ 2 * aux_sym_2804 (X.f 0) ^ 2 - 4 * (p + 1) * aux_sym_1324 X L + 4 * aux_sym_2804 (L.f 0) ^ 2) / 2 := by
  rw [aux_sym_10411, dist_lem, aux_eq_lem_14871, aux_eq_lem_14871, aux_sym_3973, mul_pow, mul_pow, aux_eq_lem_3986, aux_eq_lem_3986, h.aux_eq_lem_4255]
  push_cast
  ring
theorem AuxNs5483.nnreal_eq_zero_lem_10 (h : L.AuxNs5483) : ((2 / ((p : ℝ≥0) + 1)) • L).S = 0 := by
  rw [aux_eq_lem_11036, funext (eq_of_nnreal_lem_429 _ L)]
  exact nnreal_eq_zero_of_zmod_lem_2 hM L.aux_sym_9018 (fun _ _ h => L.aux_lem_15396 h) (fun s => L.aux_eq_lem_4830 s _) (aux_eq_lem_11036 L ▸ (aux_iff_lem_1399 L).1 h).ge
theorem aux_le_lem_7613 (X : AuxNs112 a) (h : L.AuxNs5483) : X.S ≤ aux_sym_10411 X L := by
  have h₁ := aux_sym_2650 hM X ((2 / ((p : ℝ≥0) + 1)) • L)
  have h₂ := aux_sym_10020.dist_eq_of_nnreal_lem ((p : ℝ≥0) + 1) (X.aux_sym_9018 OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • L.aux_sym_9018 OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rwa [h.nnreal_eq_zero_lem_10 hM, zero_add, eq_of_nnreal_lem_429, ← h₂] at h₁
omit [IsAlgClosed K] hM in
private theorem AuxNs5483.aux_exists_lem_401 (h : X.AuxNs5483) : ∃ w : aux_sym_3096 p M, aux_sym_5497 (Finset.univ.map (aux_sym_138 p))
    (fun v => X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)) (aux_sym_2804 (X.aux_sym_9018 OnePoint.infty)) w :=
  X.finset_lem_25.aux_exists_lem_401 finset_card_le_lem_31 (by rw [card_eq_lem_4, ← finset_eq_of_zmod_lem_10, ← aux_eq_lem_11036]; exact ((aux_iff_lem_1399 X).1 h).ge)
theorem aux_lem_14470 (h : (p - 1) * aux_sym_2804 (X.aux_sym_9018 OnePoint.infty) ≤ X.S) : X.AuxNs5483 := le_antisymm (aux_sym_9409 hM X) h
theorem aux_lem_20888 (h : (p - 1) ^ 2 * aux_sym_2804 (X.aux_sym_9018 OnePoint.infty) ^ 2 ≤ X.S ^ 2) : X.AuxNs5483 :=
  aux_lem_14470 hM (le_of_sq_le_sq (by rwa [mul_pow]) (aux_sym_6881 _))
open Classical in
theorem AuxNs5483.aux_sym_162 (h : X.AuxNs5483) (T : Finset (OnePoint (ZMod p))) (hT : T.card = 3) (s) :
    aux_sym_10283 p (T.map (aux_sym_138 p)) (fun v => X.aux_sym_9018 (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s) = X.aux_sym_9018 s := by
  obtain ⟨w, hw⟩ := h.aux_exists_lem_401
  have sub : T.map (aux_sym_138 (K := K) p) ⊆ Finset.univ.map (aux_sym_138 p) := Finset.map_subset_map.2 T.subset_univ
  rw [← aux_eq_lem_14502, (hw.mono sub).card_eq_lem_92 (X.finset_lem_25.mono sub) (by simp [hT]), Finset.card_map, hT,
    show ((3 - 2 : ℕ) : ℝ≥0) = 1 by norm_num, _root_.one_smul,
    hw.aux_sym_347 (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.aux_eq_lem_4830 _ _), eq_of_zmod_lem_284]
theorem AuxNs5483.congr (h : X.AuxNs5483) (e : Eqv X Y) : Y.AuxNs5483 := by
  rwa [aux_iff_lem_1399, ← e.S hM, ← e.aux_sym_9018]
theorem nnreal_iff_lem_2 : ((p : ℝ≥0) • X).AuxNs5483 ↔ X.AuxNs5483 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_iff_lem_1399, aux_iff_lem_1399, nnreal_eq_lem_50 hM, eq_of_nnreal_lem_429, aux_eq_lem_14871, NNReal.coe_natCast, mul_left_comm,
    mul_right_inj' hp]
theorem AuxNs5483.nnreal_lem_42 (h : X.AuxNs5483) (n : ℤ) : (((p : ℝ≥0) ^ n) • X).AuxNs5483 := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have step : ∀ n : ℤ, (((p : ℝ≥0) ^ (n + 1)) • X).AuxNs5483 ↔ (((p : ℝ≥0) ^ n) • X).AuxNs5483 := fun n => by
    rw [zpow_add_one₀ hp, mul_comm, ← AuxNs112.eq_of_nnreal_lem_3, nnreal_iff_lem_2 hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero, AuxNs112.nnreal_eq_lem]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
theorem nnreal_lem_68 (X : AuxNs112 a) : ((0 : ℝ≥0) • X).AuxNs5483 := aux_lem_14470 hM <| by
  rw [eq_of_nnreal_lem_429, aux_sym_10020.nnreal_eq_zero_lem_2, aux_eq_zero_lem_2150, mul_zero]
  exact aux_sym_6881 _
theorem AuxNs5483.of_tendsto_nhds_lem_27 {X : ℕ → AuxNs112 a} (h : ∀ n, (X n).AuxNs5483)
    (hf : Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh : Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.AuxNs5483 := by
  have lim : Tendsto (fun n => dist ((X n).aux_sym_9018 OnePoint.infty) (Y.aux_sym_9018 OnePoint.infty)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => dist_le_lem_75 (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁ := ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x := (0 : M.F)))).const_mul ((p : ℝ) - 1)
  have h₂ := (lim.const_mul ((p : ℝ) + 1)).const_add Y.S
  rw [mul_zero, add_zero] at h₂
  exact aux_lem_14470 hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((aux_iff_lem_1399 _).1 (h n)).ge.trans (aux_sym_2650 hM (X n) Y))
theorem AuxNs5483.aux_sym_7052 {d : AuxNs1852 a b} {X' : AuxNs112 b} (h : X.AuxNs5483) (hd : d.aux_sym_9908 X X') :
    X'.AuxNs5483 := by
  have hN : N.aux_sym_127 = 1 := (aux_eq_lem_13353 d.toAuxStruct334).trans hM
  refine aux_lem_14470 hN (le_trans ?_ (aux_le_lem_3560 hM hd))
  rw [hd.aux_sym_9018, AuxNs1852.aux_sym_4638, aux_eq_lem_5348, (aux_iff_lem_1399 X).1 h]
theorem aux_iff_lem_1170 (i : AuxNs651 a b) : (X.aux_decl_668 i).AuxNs5483 ↔ X.AuxNs5483 := by
  rw [aux_iff_lem_1399, aux_iff_lem_1399, aux_eq_lem_657 hM, aux_eq_lem_9823, AuxNs651.aux_sym_4638, aux_eq_lem_7493]
theorem AuxNs5483.aux_decl_343 (h : X.AuxNs5483) : X.aux_decl_343.AuxNs5483 := by
  obtain ⟨γ, hγ⟩ := matrix_zmod_eq_lem_21 (K := K) (p := p)
  rwa [aux_iff_lem_1399, aux_eq_lem_5670 hM, hγ, aux_eq_lem_4830 X _ OnePoint.infty]
theorem AuxNs5483.aux_sym_81 (h : X.AuxNs5483) (ι) : (X.aux_sym_81 ι).AuxNs5483 := by
  obtain ⟨g, hg⟩ := aux_eq_lem_1233 (a := a) ι
  rwa [aux_iff_lem_1399, aux_eq_lem_8527 hM, hg, AuxStruct247.aux_sym_4638, aux_eq_lem_7493]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem AuxNs3724.aux_eq_lem_3986 (h : AuxNs3724 X Y Z) (h0 : AuxNs112.aux_sym_1324 X Y = 0) (s) :
    aux_sym_2804 (Z.aux_sym_9018 s) ^ 2 = aux_sym_2804 (X.aux_sym_9018 s) ^ 2 + aux_sym_2804 (Y.aux_sym_9018 s) ^ 2 := by
  rw [h.aux_sym_9018, aux_eq_lem_15214, h.1.aux_eq_zero_lem_183 h0, mul_zero, add_zero]
theorem AuxNs5483.aux_sym_39 (h : AuxNs3724 X Y Z) (h0 : aux_sym_1324 X Y = 0) (hX : X.AuxNs5483) (hY : Y.AuxNs5483) :
    Z.AuxNs5483 := by
  obtain ⟨w, hw⟩ := hX.aux_exists_lem_401
  obtain ⟨w', hw'⟩ := hY.aux_exists_lem_401
  refine aux_lem_20888 hM ?_
  rw [h.aux_eq_lem_3986 h0, aux_eq_lem_11036, funext h.aux_sym_9018, finset_eq_of_zmod_lem_10, ← card_eq_lem_4 (K := K)]
  exact hw.card_le_lem_305 hw' X.finset_lem_25 Y.finset_lem_25 finset_card_le_lem_31 fun _ _ _ _ => h.1.aux_eq_zero_lem_183 h0 _ _
theorem AuxNs5483.aux_decl_365 (h : AuxNs3724 X Y Z) (h0 : aux_sym_1324 X Y = 0) (aux_sym_5944 : Z.AuxNs5483) : X.AuxNs5483 := by
  have h₁ : aux_sym_10836 (fun s => X.aux_sym_9018 s ⊞₂ Y.aux_sym_9018 s) ^ 2 ≤ aux_sym_10836 X.aux_sym_9018 ^ 2 + _ :=
    card_le_lem_382 hM Y.finset_lem_25 (Nat.le_of_succ_le finset_card_le_lem_31) (fun _ _ _ _ => h.1.aux_eq_zero_lem_183 h0 _ _) _
  rw [← funext h.aux_sym_9018, ← aux_eq_lem_11036, ← aux_eq_lem_11036, (aux_iff_lem_1399 Z).1 aux_sym_5944, mul_pow, h.aux_eq_lem_3986 h0, card_eq_lem_4] at h₁
  exact aux_lem_20888 hM (by linarith)
theorem aux_lem_15477 (h : (p ^ 2 + 1) * aux_sym_2804 (X.f 0) ^ 2 ≤ X.aux_sym_153) : X.AuxNs5483 := by
  rw [aux_lem_28527 hM] at h
  refine aux_lem_20888 hM ?_
  rw [aux_eq_lem_3986]
  linarith
theorem AuxNs6722.aux_sym_7052 {d : AuxNs1852 a b} {P : AuxNs112 a} {X' P' : AuxNs112 b} (h : AuxNs6722 X P) (hX : d.aux_sym_9908 X X')
    (hP : d.aux_sym_9908 P P') : AuxNs6722 X' P' := by
  have hN : N.aux_sym_127 = 1 := (aux_eq_lem_13353 d.toAuxStruct334).trans hM
  obtain ⟨hc, hip⟩ := hX.aux_sym_258 hP h.compat
  have hu := h.aux_sym_4357.aux_sym_7052 hM hP
  have hg : aux_sym_10411 X' P' = aux_sym_10411 X P := (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change aux_sym_10411 X' P' ^ 2 = aux_sym_10411 X P ^ 2
    rw [aux_lem_21209 hc, aux_lem_21209 h.compat, hip, hX.1, hP.1, AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, aux_eq_lem_5348, aux_eq_lem_5348]
  exact ⟨hc, hu, le_antisymm (aux_le_lem_7613 hN X' hu) (by rw [hg, ← h.eq]; exact aux_le_lem_3560 hM hX)⟩
end AuxNs112

end aux_sym_4249.aux_sym_1256
