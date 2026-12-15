import Proofs.CoreArithmetic.Subspace2CoreArithmetic2518
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEq
import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraph214

namespace Arithmetic2.Roth.Subspace2
open Arithmetic2.E.CoreArithmeticNs3956
open AbcStatement (tower)

def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

namespace ExplicitConstantsForm
section
variable {y h c c' a n d t k H D : ℕ}

theorem abs_eq_lem_1276 (h x : ℕ) : tower (h + 1) x = tower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [tower, ih, tower]

theorem core_arithmetic_eq_lem_23508 (ha : Below (h + 1) y c a) : Below h (2 ^ (y + c)) 0 a := by
  rwa [Below, add_zero, ← abs_eq_lem_1276]

theorem core_arithmetic_le_lem_1748 (ha : Below h (2 ^ (y + c)) c' a) : Below (h + 1) y (c + c') a := by
  rw [Below, abs_eq_lem_1276, ← add_assoc]
  exact ha.trans (core_arithmetic_le_lem_5722 (h + 2) (abs_le_lem_2044 1 (y + c) c'))

theorem core_arithmetic_eq_lem_11686 {f : ℕ → ℕ} (hf : ∀ i ≤ n, Below h y c (f i)) : Below h y c ((Finset.range (n + 1)).sup f) :=
  Finset.sup_le fun i hi => hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem core_arithmetic_le_lem_3880 (ha : Below h y c a) : Below (h + 1) y (c + 2) a.factorial :=
  ((ha.up.core_arithmetic_eq_lem_310 ha).core_arithmetic_le_lem_78 (Nat.factorial_le_pow a)).mono (by omega)

variable (hy : 20 ≤ y)
include hy

theorem core_arithmetic_le_lem_5062 (hd : d + 1 ≤ y) : Below 0 y 2 (torsionBound d) := by
  rw [torsionBound, mul_pow]
  exact ((combinatorics_graph_le_lem_1100 (by omega) (by omega) hd : Below 0 y 0 (2 ^ (d + 1))).mul
    (combinatorics_graph_le_lem_1100 (by omega) (by omega) hd : Below 0 y 0 (d ^ (d + 1)))).mono (by decide)

theorem core_arithmetic_eq_lem_14430 (hk : k ≤ y) (hH : H ≤ y) (hd : d + 1 ≤ y) : Below 0 y 20 (linearRecurrenceDef_160 k H d) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have linear_recurrence_eq_lem_476 : Below 0 y 0 k := combinatorics_graph_le_lem_2300 hk
  have H0 : Below 0 y 0 H := combinatorics_graph_le_lem_2300 hH
  exact (linear_recurrence_eq_lem_476.mul (((((c 8).mul (linear_recurrence_eq_lem_476.pow 3)).mul (H0.add (c 1))).add ((core_arithmetic_le_lem_5062 hy hd).mul H0)).add (c 1))).mono
    (by decide)

theorem core_arithmetic_prop_lem_480 {m : ℕ} (hd : Below 0 y 0 d) (hn : Below 0 y 0 n) (hm : Below 0 y 2 m) (hD : Below 1 y 50 D)
    (ha : Below 0 y 30 a) : Below 3 y 100 (linearRecurrenceDef_18 d n m D a) := by
  have c1 := @core_arithmetic_eq_lem_1576 1 y hy
  have c2 := @core_arithmetic_eq_lem_1576 2 y hy
  have matrix_linear_eq_lem_12938 := @core_arithmetic_eq_lem_1576 3 y hy
  have side := ((c1 2).mul hn.up).mul hD
  have N : Below 1 y 60 ((2 * linearRecurrenceDef_132 n D) ^ n) := (((c1 2).mul (side.add (c1 1))).core_arithmetic_eq_lem_310 hn).mono (by decide)
  have T : Below 1 y 65 (linearRecurrenceDef_234 n D) :=
    (((hn.up.mul ((side.add ((c1 2).mul hD)).add (c1 1))).add (c1 1)).mul (hn.up.add (c1 1))).mono (by decide)
  have box : Below 2 y 80 (polyMatrixDef n m D a) :=
    (hm.up.up.mul (((((hm.up.up.add (c2 1)).core_arithmetic_eq_lem_310 T).mul
      ((T.mul ((ha.up.add hD).add (c1 1))).add (c1 1)).up).add ha.up.up).add (c2 1))).mono (by decide)
  have det : Below 2 y 90 (linearRecurrenceDef_114 ((2 * linearRecurrenceDef_132 n D) ^ n) (linearRecurrenceDef_234 n D) (polyMatrixDef n m D a)) :=
    (((core_arithmetic_le_lem_3880 N).mul ((T.add (c1 2)).up.core_arithmetic_eq_lem_310 N)).mul ((N.up.mul box).add (c2 1))).mono (by decide)
  exact ((N.add (c1 1)).up.up.mul ((matrix_linear_eq_lem_12938 3).core_arithmetic_eq_lem_310 (((c2 2).mul hd.up.up).mul det))).mono (by decide)

theorem core_arithmetic_eq_lem_9974 (hn : n ≤ y) (hd : d + 1 ≤ y) (ha : Below 0 y 20 a) : Below 4 y 150 (linearRecurrenceDef_178 n d a) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have c1 := @core_arithmetic_eq_lem_1576 1 y hy
  have matrix_linear_eq_lem_12938 := @core_arithmetic_eq_lem_1576 3 y hy
  have combinatoricsGraphDef_634 := @core_arithmetic_eq_lem_1576 4 y hy
  have n0 : Below 0 y 0 n := combinatorics_graph_le_lem_2300 hn
  have d0 : Below 0 y 0 d := combinatorics_graph_le_lem_2300 (by omega)
  have L := core_arithmetic_le_lem_5062 hy hd
  have ν : Below 0 y 24 (2 * a * torsionBound d) := (((c 2).mul ha).mul L).mono (by decide)
  have e : Below 0 y 30 (2 * a + 2 * a * torsionBound d + 2) := ((((c 2).mul ha).add ν).add (c 2)).mono (by decide)
  have h_step_hyp_9338 : Below 1 y 12 (linearRecurrenceDef_144 d) :=
    (((c1 4).mul (d0.up.pow 2)).mul (((d0.add (c 2)).exp.add (c1 1)).core_arithmetic_eq_lem_310 (d0.add (c 1)))).mono (by decide)
  have rel : Below 1 y 40 (linearRecurrenceDef_194 n d (2 * a * torsionBound d)) :=
    ((((((n0.mul ν).up.mul h_step_hyp_9338).add ((c 2).mul n0).up).add (c1 2)).core_arithmetic_eq_lem_310 n0).add (c1 1)).mono (by decide)
  have par : Below 1 y 50 (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n d (2 * a * torsionBound d))) :=
    ((core_arithmetic_le_lem_3880 n0).mul ((rel.add (c1 1)).core_arithmetic_eq_lem_310 n0)).mono (by decide)
  have δ := core_arithmetic_prop_lem_480 hy d0 n0 (((c 2).mul n0).mono (by decide)) par e
  have κ := (((((c 2).mul n0).up.mul ((c1 3).core_arithmetic_eq_lem_310 (d0.mul e))).up.up.mul δ).add (matrix_linear_eq_lem_12938 1)).mono (show _ ≤ 110 by decide)
  have R := (((c 16).mul ((n0.add (c 1)).pow 2)).up.up.up.mul (κ.pow 4)).mono (show _ ≤ 120 by decide)
  have E := ((combinatoricsGraphDef_634 3).core_arithmetic_eq_lem_310 (d0.up.up.up.mul (((n0.up.up.up.mul R).mul ν.up.up.up).add (matrix_linear_eq_lem_12938 1)))).mono
    (show _ ≤ 135 by decide)
  exact (((c 2).mul L).up.up.up.up.mul (((((combinatoricsGraphDef_634 4).mul E).mul
    ((((matrix_linear_eq_lem_12938 2).mul R).add (matrix_linear_eq_lem_12938 1)).core_arithmetic_eq_lem_310 n0.up.up).up).add (combinatoricsGraphDef_634 1)).add (combinatoricsGraphDef_634 2))).mono (by decide)

variable {S R : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
  (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → Below 0 y 0 t → Below 4 y 380 (S n d t))
  (hR : ∀ n d, n ≤ y → d ≤ y → Below 4 y 420 (R n 0 d)) (hK : ∀ d, d ≤ y → Below 1 y 20 (K d))
include hS hR hK

theorem core_arithmetic_eq_lem_18142 (hn : n ≤ y) (hd : d ≤ y) (ht : Below 1 y 40 t) : Below 5 y 450 (wittSubspaceDef_844 S R K n 0 d t) := by
  have c1 := @core_arithmetic_eq_lem_1576 1 y hy
  have combinatoricsGraphDef_290 := @core_arithmetic_eq_lem_1576 5 y hy
  have n1 : Below 1 y 0 n := combinatorics_graph_le_lem_2300 hn
  have d1 : Below 1 y 0 d := combinatorics_graph_le_lem_2300 hd
  have K1 := hK d hd
  have q : Below 1 y 50 (4 * d * (t + 1)) := (((c1 4).mul d1).mul (ht.add (c1 1))).mono (by decide)
  have le : y ≤ 2 ^ (y + 50) := (Nat.le_add_right y 50).trans Nat.lt_two_pow_self.le
  have s : Below 5 y (50 + 380) (wittSubspaceDef_530 S n d t) := core_arithmetic_eq_lem_11686 fun m hm =>
    core_arithmetic_le_lem_1748 (hS _ m d _ (hy.trans le) ((hm.trans hn).trans le) (hd.trans le) (core_arithmetic_eq_lem_23508 q))
  have r : Below 4 y 420 (wittSubspaceDef_826 R n 0 d) := core_arithmetic_eq_lem_11686 fun m hm => hR m d (hm.trans hn) hd
  have p := ((((c1 6).mul K1).mul (ht.add (c1 1))).mul d1).mul (n1.pow 3)
  have one := (c1 1).add (c1 0)
  have two := (c1 2).mul K1
  have first := (((c1 2).mul (p.mul one)).add ((p.mul (c1 0)).pow 2)).add (c1 1)
  have second := (((combinatoricsGraphDef_290 2).mul ((K1.up.up.up.up.mul s).add (two.mul one).up.up.up.up)).add
    ((two.mul (c1 0)).pow 2).up.up.up.up).add (combinatoricsGraphDef_290 1)
  exact (((first.up.up.up.up.add second).add r.up).add (combinatoricsGraphDef_290 1)).mono (by decide)

theorem core_arithmetic_prop_lem_978 (hn : n ≤ y) (hd : d ≤ y) (ha : Below 0 y 20 a) (hD : Below 0 y 20 D) :
    Below 5 y 460 (linearRecurrenceDef_124 (wittSubspaceDef_844 S R K) n d a D) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have c1 := @core_arithmetic_eq_lem_1576 1 y hy
  have n0 : Below 0 y 0 n := combinatorics_graph_le_lem_2300 hn
  have d0 : Below 0 y 0 d := combinatorics_graph_le_lem_2300 hd
  have G : Below 1 y 32 (2 * linearRecurrenceDef_52 d a) :=
    ((c1 2).mul ((c1 2).mul ((c1 3).core_arithmetic_eq_lem_310 (d0.mul (((c 4).mul ha).add (c 1)))))).mono (by decide)
  have t : Below 1 y 40 (2 * linearRecurrenceDef_52 d a * n * a) := ((G.mul n0.up).mul ha.up).mono (by decide)
  have s := core_arithmetic_eq_lem_11686 fun m (hm : m ≤ n) => core_arithmetic_eq_lem_18142 hy hS hR hK (hm.trans hn) hd t
  exact (((s.mul (((c 1).add (((c 2).mul n0).mul ha)).add hD).up.up.up.up.up).add
    (G.mul (n0.add (((c 2).mul d0).mul ha)).up).up.up.up.up).add (core_arithmetic_eq_lem_1576 hy 1)).mono (by decide)

theorem core_arithmetic_prop_lem_1858 (hk : k.factorial + 1 ≤ y) (hH : H ≤ y) :
    Below 5 y 470 (linearRecurrenceDef_22 (wittSubspaceDef_844 S R K) abelianHeightsDef_574 k H) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have le : k ≤ y := (Nat.self_le_factorial k).trans (by omega)
  refine core_arithmetic_eq_lem_11686 fun d hd => ?_
  have d0 : Below 0 y 0 d := combinatorics_graph_le_lem_2300 (by omega)
  have a := core_arithmetic_eq_lem_14430 (d := d) hy le hH (by omega)
  have D : Below 0 y 20 (abelianHeightsDef_574 k d * (1 + k * H)) :=
    (((c 2).mul (d0.pow 3)).mul ((c 1).add ((combinatorics_graph_le_lem_2300 le).mul (combinatorics_graph_le_lem_2300 hH)))).mono (by decide)
  have s := core_arithmetic_eq_lem_11686 fun n (hn : n ≤ k) => (core_arithmetic_prop_lem_978 (d := d) hy hS hR hK (hn.trans le) (by omega) a D).add
    (core_arithmetic_eq_lem_9974 (d := d) hy (hn.trans le) (by omega) a).up
  exact ((core_arithmetic_le_lem_5062 (d := d) hy (by omega)).up.up.up.up.up.mul (s.add (core_arithmetic_eq_lem_1576 hy 1))).mono (by decide)

omit hy hS hR hK in
theorem core_arithmetic_le_lem_3942 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) :
    linearRecurrenceDef_170 A C k H ≤ linearRecurrenceDef_22 A C k H :=
  Finset.sup_mono_fun fun _ _ => Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Finset.sup_mono_fun fun _ _ => Nat.le_add_right _ _))

omit hS hR hK in
theorem core_arithmetic_eq_lem_25736 (hd : d ≤ y) : Below 1 y 20 (IsFinPlaceLePred2 d) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have c1 := @core_arithmetic_eq_lem_1576 1 y hy
  have d0 : Below 0 y 0 d := combinatorics_graph_le_lem_2300 hd
  exact (((c1 2).mul d0.up).mul ((d0.up.mul ((((c 2).mul (combinatorics_graph_le_lem_1100 (by omega) (by omega) hd :
    Below 0 y 0 (6 ^ d))).add (c 1)).up.core_arithmetic_eq_lem_310 (d0.add (c 1)))).add (c1 1))).mono (by decide)

end

theorem abs_le_lem_1492 (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = tower h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, tower]

theorem core_arithmetic_le_lem_3294 {S R : ℕ → ℕ → ℕ → ℕ}
    (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → Below 0 y 0 t → Below 4 y 380 (S n d t))
    (hR : ∀ y n d, 20 ≤ y → n ≤ y → d ≤ y → Below 4 y 420 (R n 0 d)) (k H : ℕ) :
    linearRecurrenceDef_22 (wittSubspaceDef_844 S R IsFinPlaceLePred2) abelianHeightsDef_574 k H ≤ signsExplicit k H := by
  have hy : 20 ≤ k.factorial + H + 20 := by omega
  have key := core_arithmetic_prop_lem_1858 (k := k) (H := H) hy hS (fun n d => hR _ n d hy) (fun _ => core_arithmetic_eq_lem_25736 hy)
    (by omega) (by omega)
  rw [signsExplicit, abs_le_lem_1492, tower, tower, show k.factorial + H + 490 = k.factorial + H + 20 + 470 by omega]
  exact key

end ExplicitConstantsForm

theorem core_arithmetic_eq_lem_25694 : PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit := by
  obtain ⟨threshold, finite⟩ := core_arithmetic_eq_lem_21934 _ _ (witt_subspace_prop_lem_42 combinatorics_graph_prop_lem_934
    combinatorics_graph_prop_lem_184 finrank_lt_lem_6 witt_subspace_lt_lem_78 combinatorics_graph_eq_lem_4550
    finrank_lt_lem_62 core_arithmetic_le_lem_2402) core_arithmetic_eq_lem_14702
  have le := ExplicitConstantsForm.core_arithmetic_le_lem_3294
    (S := kappa39 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)
    (R := coreArithmeticDef_2168 (kappa40 (kappa39 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36)) IsFinPlaceLePred2) (fun _ _ _ _ => ExplicitConstantsForm.combinatorics_graph_prop_lem_640)
    fun _ _ _ hy hn hd => ExplicitConstantsForm.combinatorics_graph_prop_lem_1284 hy hn (Nat.zero_le _) hd
  exact ⟨fun k H a u simple eventually m hm => threshold k H a u simple eventually m
      (((ExplicitConstantsForm.core_arithmetic_le_lem_3942 _ _ k H).trans (le k H)).trans hm),
    fun k H a u simple initial => finite k H a u simple fun m hm => initial m (hm.trans (le k H))⟩

end Arithmetic2.Roth.Subspace2
