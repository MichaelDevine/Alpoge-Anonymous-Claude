import Proofs.CoreArithmetic.CoreArithmeticNs200ArtinGalois10
import Proofs.CombinatoricsGraph.Subspace2Kappa41
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart7
import Proofs.WittSubspace.Subspace2WittSubspaceLePart5

namespace Arithmetic2.Roth.Subspace2
open Arithmetic2.E

def combinatoricsGraphDef_214 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30 (kappa29 (kappa31 CoreArithmeticNs200.artinGaloisDef_10 blockSize) kappa28)

theorem combinatorics_graph_eq_lem_2718 : IsInfPlaceFinPlaceFinrankNeZeroPred combinatoricsGraphDef_214 :=
  polynomial_rings_prop_lem_1330 CoreArithmeticNs200.core_arithmetic_eq_lem_12952 core_arithmetic_prop_lem_326 core_arithmetic_le_lem_3774 polynomial_rings_le_lem_1314 matrix_linear_eq_lem_2388
    discr_log_abs_le_lem_30 combinatorics_graph_eq_lem_4882 combinatorics_graph_eq_lem_5840 matrix_linear_le_lem_730

theorem combinatorics_graph_prop_lem_934 :
    IsWittSubspaceLePred142
      (kappa39 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36) :=
  core_arithmetic_prop_lem_1724 combinatorics_graph_eq_lem_2718 witt_subspace_eq_lem_3196 combinatorics_graph_ne_zero_lem_130 witt_subspace_eq_lem_2730 combinatorics_graph_eq_lem_4042
    combinatorics_graph_eq_lem_3422 combinatorics_graph_eq_lem_1382 matrix_det_prod_le_lem_4 combinatorics_graph_le_lem_2728 witt_subspace_eq_lem_1148 combinatorics_graph_eq_lem_5730
    witt_subspace_eq_lem_1466 matrix_linear_eq_lem_454

theorem combinatorics_graph_prop_lem_184 :
    IsWittSubspaceEqPred1536 (coreArithmeticDef_2168 (kappa40 (kappa39 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36)) IsFinPlaceLePred2) :=
  core_arithmetic_prop_lem_3758 combinatorics_graph_prop_lem_934

theorem combinatorics_graph_eq_lem_5268 {n e d A A' : ℕ} (h : PolyDiscrFinrankStruct n e d A) (hA : A ≤ A') : PolyDiscrFinrankStruct n e d A' := by
  intro K _ _ hK α P hα hP k hk coeff_ne_zero_of_val_lem
  refine (h K hK α P hα hP k hk coeff_ne_zero_of_val_lem).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA) ?_)
  have h₁ := witt_subspace_le_lem_472 α
  have h₂ : 0 ≤ ∑ i, formHeight (fun j : Fin (e + 1) => (P i).coeff j) := Finset.sum_nonneg fun i _ => witt_subspace_le_lem_472 _
  have h₃ := discr_abs_le_lem_22 (K := K)
  simp only [coeffSumPolyDef]
  linarith

def IsCombinatoricsGraphLePred26 (n e d : ℕ) : ℕ := 2 ^ 2 ^ AbcStatement.tower 4 (n + e + d + 440)

namespace ExplicitConstantsForm
open CoreArithmeticNs3956

variable {y n N q d t s u : ℕ}

theorem core_arithmetic_le_lem_1956 (hy : 4 ≤ y) : y * y ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

theorem core_arithmetic_le_lem_5468 {h a : ℕ} (ha : a ≤ 2 ^ y) : Below h y 0 a := core_arithmetic_le_lem_2822 ha

theorem combinatorics_graph_le_lem_2300 {h a : ℕ} (ha : a ≤ y) : Below h y 0 a :=
  core_arithmetic_le_lem_5468 (ha.trans Nat.lt_two_pow_self.le)

theorem combinatorics_graph_le_lem_1100 {h a b : ℕ} (hy : 4 ≤ y) (ha : a ≤ y + 1) (hb : b ≤ y) : Below h y 0 (a ^ b) :=
  calc a ^ b ≤ (2 ^ y) ^ y :=
        (Nat.pow_le_pow_left (ha.trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)) b).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos y) hb)
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ 2 ^ 2 ^ AbcStatement.tower h y :=
        Nat.pow_le_pow_right two_pos ((core_arithmetic_le_lem_1956 hy).trans (Nat.pow_le_pow_right two_pos (core_arithmetic_le_lem_5170 h y)))

theorem matrix_linear_le_of_matrix_abs_lem_8 (m : ℕ) : 4 ^ m ≤ 2 ^ (2 * m) := by rw [pow_mul]; norm_num

theorem combinatorics_graph_le_lem_838 (m : ℕ) : 4 ^ (m / 2) - 1 ≤ 2 ^ (2 * m) :=
  (Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)).trans (matrix_linear_le_of_matrix_abs_lem_8 m))

theorem combinatorics_graph_eq_lem_1376 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) : Below 0 y 10 (kappa6 N q) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  exact ((((c 8).mul (hq.add (c 1))).mul hN |>.core_arithmetic_le_lem_78 (Nat.log_le_self 2 _)).add (c 1)).mono (by decide)

theorem combinatorics_graph_eq_lem_1146 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) : Below 0 y 20 (kappa7 N q) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have hb := combinatorics_graph_eq_lem_1376 hy hN hq
  exact ((hN.add ((hb.add (c 1)).mul hN)).add hb).mono (by decide)

theorem combinatorics_graph_eq_lem_1870 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) : Below 0 y 30 (kappa8 N q) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  exact (((combinatorics_graph_eq_lem_1376 hy hN hq).add ((c 2).mul (combinatorics_graph_eq_lem_1146 hy hN hq))).add (c 4)).mono (by decide)

theorem combinatorics_graph_prop_lem_190 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (ht : Below 0 y 0 t) :
    Below 0 y 40 (kappa9 N q t) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  exact ((((c 16).mul hN).mul (combinatorics_graph_eq_lem_1870 hy hN hq)).mul (ht.add (c 1))).mono (by decide)

theorem combinatorics_graph_eq_lem_3570 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (ht : Below 0 y 0 t) : Below 0 y 15 (kappa5 N t) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  exact (((((c 24).mul hN).mul (hN.add (c 1))).mul (ht.add (c 1))).pow 2).mono (by decide)

theorem combinatorics_graph_prop_lem_344 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (ht : Below 0 y 0 t) :
    Below 1 y 50 (kappa10 N q t) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  exact (((c 2).mul ((((combinatorics_graph_prop_lem_190 hy hN hq ht).add (c 3)).add (combinatorics_graph_eq_lem_1376 hy hN hq)).add (c 1))).exp.core_arithmetic_le_lem_78
    (combinatorics_graph_le_lem_838 _)).mono (by decide)

theorem combinatorics_graph_prop_lem_584 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) : Below 0 y 50 (kappa11 N q d t) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  exact (((((c 2).mul hd).mul (hN.pow 2)).mul ((combinatorics_graph_prop_lem_190 hy hN hq ht).add (combinatorics_graph_eq_lem_1870 hy hN hq))).add
    (c 1)).mono (by decide)

theorem combinatorics_graph_prop_lem_1042 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) : Below 1 y 70 (kappa12 N q d t) := by
  have c := @core_arithmetic_eq_lem_1576 1 y hy
  have hm := combinatorics_graph_prop_lem_344 hy hN hq ht
  exact ((((((c 4).mul hm).add (c 1)).mul (hm.add (c 1))).mul ((combinatorics_graph_eq_lem_3570 hy hN ht).up.add (c 1))).add
    ((c 8).mul (combinatorics_graph_prop_lem_584 hy hN hq hd ht).up) |>.add (c 5)).mono (by decide)

theorem combinatorics_graph_prop_lem_1592 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) : Below 1 y 70 (kappa13 N q d t) := by
  have c := @core_arithmetic_eq_lem_1576 1 y hy
  exact (hd.up.mul (((((combinatorics_graph_prop_lem_344 hy hN hq ht).add (c 1)).mul hN.up).mul
    ((combinatorics_graph_prop_lem_190 hy hN hq ht).add (combinatorics_graph_eq_lem_1870 hy hN hq)).up).add (c 1))).mono (by decide)

theorem combinatorics_graph_prop_lem_114 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) : Below 1 y 80 (kappa14 N q d t) :=
  ((hN.mul ((combinatorics_graph_prop_lem_190 hy hN hq ht).add (combinatorics_graph_eq_lem_1870 hy hN hq))).up.mul (combinatorics_graph_prop_lem_1042 hy hN hq hd ht)).mono
    (by decide)

theorem combinatorics_graph_prop_lem_1570 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (ht : Below 0 y 0 t) :
    Below 0 y 50 (kappa15 N q t) :=
  (((combinatorics_graph_prop_lem_190 hy hN hq ht).mul hN).mul (combinatorics_graph_eq_lem_3570 hy hN ht)).mono (by decide)

theorem combinatorics_graph_prop_lem_1580 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) : Below 3 y 90 (kappa16 N q d t) := by
  have c := @core_arithmetic_eq_lem_1576 1 y hy
  have hm := combinatorics_graph_prop_lem_344 hy hN hq ht
  have hds := combinatorics_graph_prop_lem_114 hy hN hq hd ht
  have four : Below 2 y 52 (4 ^ kappa10 N q t) := (((c 2).mul hm).exp.core_arithmetic_le_lem_78 (matrix_linear_le_of_matrix_abs_lem_8 _)).mono (by decide)
  have base : Below 3 y 84 (2 * kappa14 N q d t + 2) := (((c 2).mul hds).add (c 2)).up.up.mono (by decide)
  exact ((base.core_arithmetic_eq_lem_310 four).add ((hm.add (c 1)).mul hds).up.up).mono (by decide)

theorem combinatorics_graph_prop_lem_1536 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) (hu : Below 0 y 0 u) : Below 3 y 100 (kappa17 N q d t u) := by
  have c := @core_arithmetic_eq_lem_1576 3 y hy
  have a3 := (combinatorics_graph_prop_lem_584 hy hN hq hd ht).up.up.up
  have PolynomialRingsNs1402 := (combinatorics_graph_prop_lem_1042 hy hN hq hd ht).up.up
  have matrix_linear_eq_lem_9940 := (combinatorics_graph_prop_lem_1592 hy hN hq hd ht).up.up
  have MatrixLinearNs1366 := hN.up.up.up
  have x := ((((c 2).mul PolynomialRingsNs1402).mul ((((c 2).mul a3).mul matrix_linear_eq_lem_9940).add ((c 2).mul a3))).add PolynomialRingsNs1402).add
    (((c 2).mul (combinatorics_graph_prop_lem_1580 hy hN hq hd ht)).mul MatrixLinearNs1366)
  exact (((hd.up.up.up.mul MatrixLinearNs1366).mul (hu.up.up.up.add (c 1))).mul x).mono (by decide)

def IsCombinatoricsGraphLePred16 (N q d t u : ℕ) : ℕ := d * kappa16 N q d t + kappa16 N q d t + kappa17 N q d t u + 2

theorem combinatorics_graph_le_lem_2074 (N q d t u j : ℕ) :
    kappa18 N q d t u (j + 1) + IsCombinatoricsGraphLePred16 N q d t u ≤ (5 * d + 5) * (kappa18 N q d t u j + IsCombinatoricsGraphLePred16 N q d t u) := by
  have hk : kappa16 N q d t + 2 + kappa17 N q d t u ≤ IsCombinatoricsGraphLePred16 N q d t u := by unfold IsCombinatoricsGraphLePred16; omega
  have hk' : d * kappa16 N q d t ≤ IsCombinatoricsGraphLePred16 N q d t u := by unfold IsCombinatoricsGraphLePred16; omega
  cases j with
  | zero =>
    show d * kappa16 N q d t + IsCombinatoricsGraphLePred16 N q d t u ≤ (5 * d + 5) * (0 + IsCombinatoricsGraphLePred16 N q d t u)
    nlinarith
  | succ j =>
    show kappa18 N q d t u (j + 1) + kappa16 N q d t +
        (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) + IsCombinatoricsGraphLePred16 N q d t u ≤
      (5 * d + 5) * (kappa18 N q d t u (j + 1) + IsCombinatoricsGraphLePred16 N q d t u)
    have h₁ : (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) ≤
        d * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) :=
      Nat.mul_le_mul_right _ (Nat.sub_le d 1)
    have h₂ := Nat.mul_le_mul_left d hk
    have h₃ : kappa16 N q d t ≤ IsCombinatoricsGraphLePred16 N q d t u := by omega
    have h₄ := Nat.mul_le_mul_left d h₃
    nlinarith

theorem combinatorics_graph_le_lem_354 (N q d t u j : ℕ) :
    kappa18 N q d t u j + IsCombinatoricsGraphLePred16 N q d t u ≤ (5 * d + 5) ^ j * IsCombinatoricsGraphLePred16 N q d t u := by
  induction j with
  | zero => simp [kappa18]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (combinatorics_graph_le_lem_2074 N q d t u j).trans (Nat.mul_le_mul_left _ ih)

theorem combinatorics_graph_le_lem_2258 (N q d t u : ℕ) {j : ℕ} (hj : j ≤ d + 1) :
    kappa18 N q d t u j ≤ (5 * d + 5) ^ (d + 1) * IsCombinatoricsGraphLePred16 N q d t u :=
  (Nat.le_add_right _ _).trans ((combinatorics_graph_le_lem_354 N q d t u j).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj)))

theorem combinatorics_graph_prop_lem_1438 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) (hu : Below 0 y 0 u) {j : ℕ} (hj : j ≤ d + 1) : Below 3 y 120 (kappa18 N q d t u j) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have hk := combinatorics_graph_prop_lem_1580 hy hN hq hd ht
  have hS : Below 3 y 110 (IsCombinatoricsGraphLePred16 N q d t u) :=
    ((((hd.up.up.up.mul hk).add hk).add (combinatorics_graph_prop_lem_1536 hy hN hq hd ht hu)).add (core_arithmetic_eq_lem_1576 (h := 3) hy 2)).mono
      (by decide)
  have hP : Below 3 y 6 ((5 * d + 5) ^ (d + 1)) :=
    ((((c 5).mul hd).add (c 5)).up.core_arithmetic_eq_lem_310 (hd.add (c 1))).up.up.mono (by decide)
  exact ((hP.mul hS).core_arithmetic_le_lem_78 (combinatorics_graph_le_lem_2258 N q d t u hj)).mono (by decide)

theorem combinatorics_graph_prop_lem_1618 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) (hu : Below 0 y 0 u) : Below 3 y 130 (kappa19 N q d t u (d + 1)) := by
  have c := @core_arithmetic_eq_lem_1576 3 y hy
  exact ((((c 4).mul ((combinatorics_graph_prop_lem_1438 hy hN hq hd ht hu (j := d + 1 - 1) (by omega)).add
    (combinatorics_graph_prop_lem_1580 hy hN hq hd ht))).add (c 2)).add (combinatorics_graph_prop_lem_1536 hy hN hq hd ht hu)).mono (by decide)

theorem combinatorics_graph_prop_lem_232 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (ht : Below 0 y 0 t) :
    Below 1 y 25 (kappa20 N q t) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  exact (hq.up.mul (((combinatorics_graph_eq_lem_3570 hy hN ht).add (c 1)).up.core_arithmetic_eq_lem_310 hN)).mono (by decide)

theorem combinatorics_graph_prop_lem_1446 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) : Below 1 y 90 (kappa21 N q d t) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have c1 := @core_arithmetic_eq_lem_1576 1 y hy
  have a1 := (combinatorics_graph_prop_lem_584 hy hN hq hd ht).up
  exact (((((((c1 4).mul a1).mul (combinatorics_graph_prop_lem_1592 hy hN hq hd ht)).add ((c1 4).mul a1)).add
    (((combinatorics_graph_prop_lem_1570 hy hN hq ht).up.mul (combinatorics_graph_prop_lem_232 hy hN hq ht)).mul ((((c 8).mul hd).mul hN).add (c 8)).up)).add
    ((c1 4).mul hN.up)).add (c1 4)).mono (by decide)

theorem combinatorics_graph_prop_lem_360 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) (hu : Below 0 y 0 u) : Below 3 y 150 (kappa22 N q d t u) := by
  have c := @core_arithmetic_eq_lem_1576 3 y hy
  have hm := (combinatorics_graph_prop_lem_344 hy hN hq ht).up.up
  have hr := (combinatorics_graph_eq_lem_3570 hy hN ht).up.up.up
  have ha := (combinatorics_graph_prop_lem_584 hy hN hq hd ht).up.up.up
  have hT := (combinatorics_graph_prop_lem_1042 hy hN hq hd ht).up.up
  have he := (combinatorics_graph_prop_lem_1592 hy hN hq hd ht).up.up
  have hg := (combinatorics_graph_prop_lem_1570 hy hN hq ht).up.up.up
  have hds := (combinatorics_graph_prop_lem_114 hy hN hq hd ht).up.up
  have hw := (combinatorics_graph_prop_lem_1446 hy hN hq hd ht).up.up
  have hn := (combinatorics_graph_prop_lem_232 hy hN hq ht).up.up
  exact (((((((((((((((((((hN.up.up.up.add hq.up.up.up).add hd.up.up.up).add ht.up.up.up).add hu.up.up.up).add
    hm).add hr).add ha).add hT).add he).add hg).add hds).add (combinatorics_graph_prop_lem_1580 hy hN hq hd ht)).add
    (combinatorics_graph_prop_lem_1536 hy hN hq hd ht hu)).add (combinatorics_graph_prop_lem_1438 hy hN hq hd ht hu le_rfl)).add
    (combinatorics_graph_prop_lem_1618 hy hN hq hd ht hu)).add hw).add hn).add (c 10)).pow 8).mono (by decide)

theorem combinatorics_graph_prop_lem_1218 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) (hu : Below 0 y 0 u) : Below 1 y 90 (kappa28 N q d t u) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have c1 := @core_arithmetic_eq_lem_1576 1 y hy
  have he := combinatorics_graph_prop_lem_1592 hy hN hq hd ht
  have hg := (combinatorics_graph_prop_lem_1570 hy hN hq ht).up
  have hr := (combinatorics_graph_eq_lem_3570 hy hN ht).up
  have hn := combinatorics_graph_prop_lem_232 hy hN hq ht
  have hW : Below 0 y 20 (kappa24 N d) :=
    (((((((c 16).mul ((hd.add (c 1)).pow 2)).add ((hd.add (c 1)).mul (hN.pow 2))).add ((hd.add (c 1)).mul hN)).add
      ((c 2).mul hN)).add hd).add (c 3)).mono (by decide)
  have hI : Below 1 y 80 (kappa25 N q d t u) :=
    (((((c 8).mul (hN.add (c 1))).up.mul (he.add (c1 1))).mul hW.up)).mono (by decide)
  have hF : Below 1 y 80 (kappa26 N q d t u) :=
    (((((c 16).mul ((hd.add (c 1)).pow 2)).up.mul (((((((c1 2).add (hn.mul hd.up)).add
      (((hd.add (c 2)).up.mul hg).mul hn)).add ((hg.mul hn).mul hd.up)).add hn).add ((hr.mul hn).mul hd.up)).add
      (hr.mul hd.up))).add hN.up).add (c1 1)).mono (by decide)
  have hP : Below 1 y 20 (kappa27 N q d t u) :=
    (((c1 2).mul ((hN.up.core_arithmetic_eq_lem_310 hN).core_arithmetic_le_lem_78 (Nat.factorial_le_pow N))).add
      ((((c1 64).mul ((hd.add (c 1)).pow 3).up).mul (hu.add (c 1)).up).mul hN.up)).mono (by decide)
  exact (((((hg.add hr).add (he.mul hd.up)).add hd.up).add (c1 4)).mul (((hI.add hF).add hP).add (c1 1))).mono
    (by decide)

theorem combinatorics_graph_prop_lem_1160 (hy : 20 ≤ y) (hN : Below 0 y 0 N) (hq : Below 0 y 0 q) (hd : Below 0 y 0 d)
    (ht : Below 0 y 0 t) (hu : Below 0 y 0 u) : Below 4 y 340 (combinatoricsGraphDef_214 N q d t u) := by
  have combinatoricsGraphDef_634 := @core_arithmetic_eq_lem_1576 4 y hy
  have hk : Below 3 y 160 (5 * kappa22 N q d t u ^ 2) :=
    ((core_arithmetic_eq_lem_1576 (h := 3) hy 5).mul ((combinatorics_graph_prop_lem_360 hy hN hq hd ht hu).pow 2)).mono (by decide)
  have hs : Below 3 y 190 (blockSize (5 * kappa22 N q d t u ^ 2)) := (core_arithmetic_eq_lem_10482 (by omega) hk.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624.mono (by decide)
  have hB : Below 4 y 320 (CoreArithmeticNs200.artinGaloisDef_10 (blockSize (5 * kappa22 N q d t u ^ 2))) :=
    (CoreArithmeticNs200.core_arithmetic_prop_lem_2190 (by omega) hs.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624.mono (by decide)
  exact ((((((hB.add (combinatoricsGraphDef_634 1)).mul (hs.up.add (combinatoricsGraphDef_634 1))).add (combinatoricsGraphDef_634 1)).mul
    ((combinatorics_graph_prop_lem_1218 hy hN hq hd ht hu).up.up.up.add (combinatoricsGraphDef_634 1))).add (hu.up.up.up.up.add (combinatoricsGraphDef_634 1))).add
    (((combinatoricsGraphDef_634 6).mul (hd.up.up.up.up.pow 2)).mul (hN.up.up.up.up.pow 2))).mono (by decide)

theorem combinatorics_graph_prop_lem_1116 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (hs : Below 0 y 10 s) (hu : Below 0 y 20 u) :
    Below 4 y 370 (kappa37 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32) n (n + 1) d s u) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have combinatoricsGraphDef_634 := @core_arithmetic_eq_lem_1576 4 y hy
  have core_arithmetic_le_lem_1142 : Below 0 y 0 n := combinatorics_graph_le_lem_2300 hn
  have core_arithmetic_exists_lem_828 : Below 0 y 0 d := combinatorics_graph_le_lem_2300 hd
  have hR : Below 0 y 0 ((n + 1) ^ n) := combinatorics_graph_le_lem_1100 (by omega) (by omega) hn
  have hnR : Below 0 y 10 (n + (n + 1) + 1) := ((core_arithmetic_le_lem_1142.add (core_arithmetic_le_lem_1142.add (c 1))).add (c 1)).mono (by decide)
  have primeSpectrumIdealPrimeDef : Below 0 y 20 (2 * (n + (n + 1) + 1) * (s + 1) - 1) :=
    ((((c 2).mul hnR).mul (hs.add (c 1))).core_arithmetic_le_lem_78 (Nat.sub_le _ _)).mono (by decide)
  have h_le_hyp_2816 := fun k =>
    (combinatorics_graph_prop_lem_1160 (y := y + 20) (by omega)
      ((core_arithmetic_le_lem_5468 ((Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right two_pos hn)) :
        Below 0 y 0 (n.choose k)).mono (by decide)).core_arithmetic_prop_lem_1400
      (hR.mono (by decide)).core_arithmetic_prop_lem_1400 (core_arithmetic_exists_lem_828.mono (by decide)).core_arithmetic_prop_lem_1400 primeSpectrumIdealPrimeDef.core_arithmetic_prop_lem_1400 hu.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  have hsum := Finset.sum_le_card_nsmul (Finset.range n)
    (fun k => combinatoricsGraphDef_214 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) _
    fun k _ => h_le_hyp_2816 k
  have h_step_hyp_47116 : Below 4 y 362 (∑ k ∈ Finset.range n,
      combinatoricsGraphDef_214 (n.choose k) ((n + 1) ^ n) d (2 * (n + (n + 1) + 1) * (s + 1) - 1) u) :=
    (((combinatorics_graph_le_lem_2300 hn : Below 4 y 0 n).mul (le_rfl : Below 4 y (20 + 340) _)).core_arithmetic_le_lem_78
      (hsum.trans_eq (by rw [Finset.card_range, smul_eq_mul]))).mono (by decide)
  have val_fld_1626 : Below 0 y 12 (kappa34 n (n + 1) d) :=
    ((c 6).mul ((((core_arithmetic_le_lem_1142.add (c 1)).pow 2).mul ((core_arithmetic_exists_lem_828.add (c 1)).pow 2)).mul ((hR.add core_arithmetic_exists_lem_828).add (c 2)))).mono
      (by decide)
  have hCe : Below 0 y 10 (kappa33 kappa32 n (n + 1) d) :=
    ((((combinatorics_graph_le_lem_1100 (by omega) (by omega) hn : Below 0 y 0 (2 ^ n)).mul core_arithmetic_le_lem_1142).add (core_arithmetic_le_lem_1142.pow 2)).add
      (core_arithmetic_le_lem_1142.mul (((c 2).mul core_arithmetic_exists_lem_828).mul (core_arithmetic_exists_lem_828.add (c 1))))).mono (by decide)
  have h_le_hyp_9768 : Below 0 y 0 n.factorial :=
    (combinatorics_graph_le_lem_1100 (by omega) (by omega) hn : Below 0 y 0 (n ^ n)).core_arithmetic_le_lem_78 (Nat.factorial_le_pow n)
  have hsq := ((core_arithmetic_le_lem_1142.add (core_arithmetic_le_lem_1142.add (c 1))).add (c 2)).pow 2
  have hpre := ((((((val_fld_1626.add hCe).add (c 1)).mul hsq).mul (core_arithmetic_exists_lem_828.add (c 1))).mul (h_le_hyp_9768.add (c 1))).mul (hs.add (c 1)))
  exact (hpre.up.up.up.up.mul ((combinatoricsGraphDef_634 1).add h_step_hyp_47116)).mono (by decide)

theorem combinatorics_graph_prop_lem_640 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) (ht : Below 0 y 0 t) :
    Below 4 y 380
      (kappa39 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36 n d t) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have combinatoricsGraphDef_634 := @core_arithmetic_eq_lem_1576 4 y hy
  have core_arithmetic_le_lem_1142 : Below 0 y 0 n := combinatorics_graph_le_lem_2300 hn
  have core_arithmetic_exists_lem_828 : Below 0 y 0 d := combinatorics_graph_le_lem_2300 hd
  have hR : Below 0 y 0 ((n + 1) ^ n) := combinatorics_graph_le_lem_1100 (by omega) (by omega) hn
  have hnR : Below 0 y 10 (n + (n + 1) + 1) := ((core_arithmetic_le_lem_1142.add (core_arithmetic_le_lem_1142.add (c 1))).add (c 1)).mono (by decide)
  have hs : Below 0 y 10 (n ^ 2 * (t + 1) - 1) :=
    (((core_arithmetic_le_lem_1142.pow 2).mul (ht.add (c 1))).core_arithmetic_le_lem_78 (Nat.sub_le _ _)).mono (by decide)
  have hu : Below 0 y 20 (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1) :=
    ((((((c 2).mul hR).mul (core_arithmetic_le_lem_1142.pow 2)).mul hnR).mul (ht.add (c 1))).core_arithmetic_le_lem_78 (Nat.sub_le _ _)).mono (by decide)
  have val_fld_1626 : Below 0 y 12 (kappa34 n (n + 1) d) :=
    ((c 6).mul ((((core_arithmetic_le_lem_1142.add (c 1)).pow 2).mul ((core_arithmetic_exists_lem_828.add (c 1)).pow 2)).mul ((hR.add core_arithmetic_exists_lem_828).add (c 2)))).mono
      (by decide)
  have h_eq_hyp_8464 : Below 0 y 20 (kappa35 kappa34 n (n + 1) d) :=
    ((core_arithmetic_le_lem_1142.mul val_fld_1626).add ((((c 16).mul (hR.add (c 1))).mul (combinatorics_graph_le_lem_1100 (by omega) (by omega) hn :
      Below 0 y 0 (2 ^ n))).mul ((core_arithmetic_le_lem_1142.add (c 1)).pow 3))).mono (by decide)
  have hB : Below 0 y 40 ((kappa34 n (n + 1) d + kappa35 kappa34 n (n + 1) d + kappa36 d + 1) *
      (0 + 1) * (n + (n + 1) + 1) * (d + 1) * ((n + 1) ^ n + 1)) :=
    (((((((val_fld_1626.add h_eq_hyp_8464).add ((c 2).mul core_arithmetic_exists_lem_828 |>.add (c 2))).add (c 1)).mul ((c 0).add (c 1))).mul hnR).mul
      (core_arithmetic_exists_lem_828.add (c 1))).mul (hR.add (c 1))).mono (by decide)
  have hG := combinatorics_graph_prop_lem_1116 hy hn hd hs hu
  exact ((((((c 8).mul (core_arithmetic_le_lem_1142.pow 2)).mul (ht.add (c 1))).mul hB).up.up.up.up.mul (hG.add (combinatoricsGraphDef_634 1))).add
    (((combinatorics_graph_le_lem_1100 (by omega) (by omega) hn : Below 0 y 0 (4 ^ n)).mul core_arithmetic_le_lem_1142).mul
      ((((c 2).mul (c 0)).add core_arithmetic_le_lem_1142).add (c 1))).up.up.up.up).mono (by decide)

theorem combinatorics_graph_prop_lem_1064 (hy : 20 ≤ y) (hn : n ≤ y) (hd : d ≤ y) :
    Below 4 y 400 (kappa40 (kappa39 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36) n d 0) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have ht : Below 0 y 10 ((0 + 1) * (n.choose 2 + 1)) :=
    (((c 0).add (c 1)).mul ((core_arithmetic_le_lem_5468 ((Nat.choose_le_two_pow n 2).trans
      (Nat.pow_le_pow_right two_pos hn)) : Below 0 y 0 (n.choose 2)).add (c 1))).mono (by decide)
  have hA := (combinatorics_graph_prop_lem_640 (y := y + 10) (n := n) (d := d) (by omega) (by omega) (by omega) ht.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  exact ((hA.add (((core_arithmetic_eq_lem_1576 (h := 4) hy 2).mul (combinatorics_graph_le_lem_2300 hn)).mul (combinatorics_graph_le_lem_2300 hn)))).mono
    (by decide)

theorem combinatorics_graph_prop_lem_1284 {e : ℕ} (hy : 20 ≤ y) (hn : n ≤ y) (he : e ≤ y) (hd : d ≤ y) :
    Below 4 y 420 (coreArithmeticDef_2168 (kappa40 (kappa39 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36)) IsFinPlaceLePred2 n e d) := by
  have c := @core_arithmetic_eq_lem_1576 0 y hy
  have c1 := @core_arithmetic_eq_lem_1576 1 y hy
  have combinatoricsGraphDef_634 := @core_arithmetic_eq_lem_1576 4 y hy
  have core_arithmetic_exists_lem_828 : Below 0 y 0 d := combinatorics_graph_le_lem_2300 hd
  have hK : Below 1 y 20 (IsFinPlaceLePred2 d) :=
    (((c1 2).mul core_arithmetic_exists_lem_828.up).mul ((core_arithmetic_exists_lem_828.up.mul ((((c 2).mul (combinatorics_graph_le_lem_1100 (by omega) (by omega) hd :
      Below 0 y 0 (6 ^ d))).add (c 1)).up.core_arithmetic_eq_lem_310 (core_arithmetic_exists_lem_828.add (c 1)))).add (c1 1))).mono (by decide)
  have hM : Below 4 y 400 (wittSubspaceDef_238 (kappa40 (kappa39 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32)
      (kappa35 kappa34) kappa36)) n d) := by
    unfold wittSubspaceDef_238
    exact Finset.sup_le fun m hm => combinatorics_graph_prop_lem_1064 hy ((Finset.mem_range.1 hm).le.trans hn) hd
  have polynomial_rings_le_lem_1608 : Below 4 y 0 n := combinatorics_graph_le_lem_2300 hn
  have matrix_linear_eq_lem_662 : Below 4 y 0 e := combinatorics_graph_le_lem_2300 he
  have MatrixLinearNs2844 := hK.up.up.up
  have p := (combinatoricsGraphDef_634 2).mul ((polynomial_rings_le_lem_1608.pow 2).add (combinatoricsGraphDef_634 2))
  exact ((((combinatoricsGraphDef_634 2).mul MatrixLinearNs2844).mul ((p.mul ((polynomial_rings_le_lem_1608.add (combinatoricsGraphDef_634 1)).add (polynomial_rings_le_lem_1608.mul matrix_linear_eq_lem_662))).add hM)).add
    ((MatrixLinearNs2844.mul ((p.mul polynomial_rings_le_lem_1608).mul matrix_linear_eq_lem_662)).pow 2)).mono (by decide)

theorem combinatorics_graph_le_lem_902 (n e d : ℕ) :
    coreArithmeticDef_2168 (kappa40 (kappa39 combinatoricsGraphDef_214 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36)) IsFinPlaceLePred2 n e d ≤ IsCombinatoricsGraphLePred26 n e d := by
  have key := combinatorics_graph_prop_lem_1284 (n := n) (e := e) (d := d) (y := n + e + d + 20) (by omega) (by omega) (by omega) (by omega)
  unfold IsCombinatoricsGraphLePred26
  rw [show n + e + d + 440 = n + e + d + 20 + 420 by omega]
  exact key

end ExplicitConstantsForm

theorem combinatorics_graph_eq_lem_2946 : IsWittSubspaceEqPred1536 IsCombinatoricsGraphLePred26 := fun n e d =>
  combinatorics_graph_eq_lem_5268 (combinatorics_graph_prop_lem_184 n e d) (ExplicitConstantsForm.combinatorics_graph_le_lem_902 n e d)

end Arithmetic2.Roth.Subspace2
