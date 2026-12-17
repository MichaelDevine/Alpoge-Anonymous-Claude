import Proofs.NumberField.NumberFieldMatrixFinrank3

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_10020 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4141

theorem aux_eq_zero_lem_1641 (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) : A.B.aux_sym_7820 q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 q).aux_eq_lem_7196, aux_sym_223.aux_eq_zero_lem_1671 n.pt.2]

theorem aux_eq_zero_lem_800 (A : AuxStruct6) (q : Nat.Primes) {n : A.X q} (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0) :
    A.B.aux_sym_7820 q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := aux_sym_223.card_eq_lem_13 (ι := Unit) n.pt.2
  rw [aux_sym_223.aux_eq_lem_16223] at top
  rw [AuxNs4244.aux_sym_7820, A.B.fld_2772, (A.aux_sym_68 q).aux_eq_lem_9487, top]
  exact mul_eq_zero_of_right _ hn

theorem aux_eq_zero_lem_1612 (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) : auxDef_9464 A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [auxDef_9464, aux_eq_zero_lem_1641 A q n, mul_zero, add_zero]
  exact A.aux_lem_32774

theorem aux_eq_zero_lem_1192 (A : AuxStruct6) (q : Nat.Primes) {n : A.X q} (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0) :
    auxDef_9464 A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [auxDef_9464, aux_eq_zero_lem_800 A q hn, mul_zero, add_zero]
  exact A.aux_eq_zero_lem_858

theorem integral_eq_lem_50 (A : AuxStruct6) (q : Nat.Primes) {n : A.X q} {y : A.M.F} (hn : (A.aux_sym_68 q).aux_sym_10069 n = 0)
    (hy : A.AuxNs1526 y) : A.logDef_120 q n y = -∫ a, auxDef_9464 A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.aux_sym_7820 q (y.step a) n :=
    (aux_sym_6440.integrable_lem_55 hy.1 (fun S => A.B.aux_sym_7820 q S n) (aux_eq_zero_lem_1641 A q n) (aux_eq_zero_lem_800 A q hn)).const_mul _
  have h_step_41791 : (A.aux_sym_68 q).b y n = ∫ a, A.B.aux_sym_7820 q (y.step a) n := by
    simp only [(A.aux_sym_68 q).integral_eq_lem_105 y hy.1 n hn, AuxNs4244.aux_sym_7820, A.B.fld_2772]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrable_lem_83 hy
  simp only [AuxStruct6.logDef_120, AuxStruct6.D, auxDef_9464, h_step_41791]
  rw [integral_add hd hb, integral_const_mul]
  simp only [AuxStruct6.aux_sym_377]
  ring

theorem finset_sum_eq_lem_159 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end AuxNs4141

open AuxNs4141 in
theorem aux_lem_26457 : AuxNs4141 := by
  intro A q n y R hn hy hR
  rw [integral_eq_lem_50 A q hn hy,
    hR.integral_lem_8 (auxDef_9464 A q n) (aux_eq_zero_lem_1612 A q n) (aux_eq_zero_lem_1192 A q hn),
    finset_sum_eq_lem_159 R fun a => auxDef_9464 A q n (y.step a)]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
