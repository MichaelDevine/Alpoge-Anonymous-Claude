module

public import Proofs.Measure.MeasureEventuallyFilter10
public import Proofs.Polynomial.PolyMatrixSubmoduleEq
import Proofs.Matrix.MatrixFilterEnnrealEqZero
import Proofs.Measure.MeasurableMeasureIntegrableEq13
import Proofs.Measure.MeasureIntegrableIntegralDefs
import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs4651
open AuxStruct26 AuxStruct26.Sub aux_sym_223 aux_sym_10033 aux_sym_279 aux_sym_10020

section aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {z : aux_sym_6440 𝔏}

theorem le_of_nnreal_lem_62 (z : aux_sym_6440 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [aux_sym_10020.zero_smul', NNReal.coe_zero, zero_mul, aux_sym_6440.aux_sym_8603, ite_eq_left le_rfl]
    exact le_top
  · rw [aux_sym_6440.aux_sym_10291 hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]

theorem le_of_nnreal_lem_7 (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.aux_sym_9569 (i * q) (v.aux_sym_2528 (z.step (R - i))) ≤ v.T.aux_sym_9569 (R * q) (v.fld_2693 (q • z)).pt.1 := by
  have mem : ∀ S, v.aux_sym_2528 S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.fld_791 _ (aux_sym_6440.of_nnreal_lem_266 hz q)).1 ⟨q * (R - i), rfl⟩
  rw [show i * q = R * q + -(q * (R - i)) by ring, aux_lem_19528 _ _ (mem _),
    aux_sym_4375 _ (v.T.aux_sym_7336 _ _ (mem _)) (v.T.fld_1412 _ (v.fld_2693 (q • z)).pt.2)]
  exact ((aux_sym_4375 _ (mem _) (mem _)).2 (v.aux_sym_2528.mono (le_of_nnreal_lem_62 z q _))).trans h

theorem le_of_nnreal_lem_15 {S : v.T.Sub Unit} (hS : v.T.AuxNs94 S) (z : aux_sym_6440 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.aux_sym_181) * q * v.T.aux_sym_332 S - (v.T.rel S (v.T.aux_sym_9569 (R * q) (v.fld_2693 (q • z)).pt.1)).toReal ≤
      v.T.aux_sym_6907 S (v.aux_sym_344 (q • z)).pt.1 := by
  have hL := (v.fld_2693 (q • z)).pt.2
  have h_step_32601 := aux_mem_lem_1060 (R * q) hL
  have h := aux_le_lem_7345 hS h_step_32601 (φ := 0) (X := S ⊓ v.T.aux_sym_9569 (R * q) (v.fld_2693 (q • z)).pt.1)
    (inf_le_right.trans_eq (aux_sym_223.aux_eq_lem_16223 _).symm) (by rw [neg_zero, aux_eq_lem_845 hS.1]; exact inf_le_left)
    (by rw [v.T.fld_2898]; exact AuxNs3247.aux_ne_lem_71 hS.1 h_step_32601)
  rw [AuxNs3247.aux_eq_lem_16171 inf_le_left, v.T.fld_2898] at h
  rw [v.aux_eq_lem_4658, aux_sym_6440.aux_sym_1080, show q * z.aux_sym_181 = -((R - z.aux_sym_181) * q) + R * q by ring, aux_lem_19528 _ _ (v.T.fld_1412 _ hL),
    aux_eq_lem_15594 hS h_step_32601]
  linarith
end aux_sym_9762

variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem aux_le_lem_2640 (e n : ℕ) : aux_sym_4418 (trunc ℤ n e) (E.aux_decl_973 e) ≤ (E.aux_sym_7152 e).aux_sym_3864 1 n := by
  refine le_iSup_of_le e ?_
  rw [matrix_eq_lem_212, aux_lem_27450, aux_sym_4418, aux_eq_lem_13288]
  exact aux_lem_91 _ (E.aux_le_lem_2179 le_rfl)

theorem aux_eq_lem_6395 (h : E.aux_sym_10349 (u, 1)) (e : ℕ) : aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev u e) (E.aux_decl_973 e)) = E.aux_sym_7793 e := by
  rw [aux_sym_4418, aux_eq_lem_6986]
  exact E.aux_eq_lem_6395 h e

include d in
theorem nnreal_le_lem_58 (h₀ : E.aux_sym_10349 (0, 1)) (hu : u ≠ 0) (hoff : E.aux_sym_10349 (u, 1)) (fin : A.AuxNs1526 z) (hz : AuxNs2652 z R)
    (e : ℕ) : padicValInt ℓ u * ((E.aux_sym_7152 e).matrixDef_241 1 z R - z.aux_sym_181 * E.aux_sym_7793 e) -
      2 * R * A.aux_sym_9836 ℓ (ev 0 e) (E.aux_decl_973 e) ≤
      A.aux_sym_7820 ℓ (aux_sym_4418 (ev u e) (E.aux_decl_973 e)) ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have det : (1 : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := ennreal_le_lem_27 ℓ hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.aux_sym_9569 (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).fld_2693 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.fld_2772]; exact le_of_nnreal_lem_7 (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.aux_decl_973 e) (by rw [aux_eq_lem_6395 E hoff, aux_eq_lem_6395 E (by exact_mod_cast h₀)]) (aux_le_lem_2640 E e _)
    (by rw [aux_sym_4418, aux_eq_lem_5640]; exact (E.aux_sym_7152 e).aux_lem_29262 det _ _)
  have h_step_53941 := aux_ne_lem_227 ℓ (d.summable (ev 0 e) _ (aux_lem_26930 E.toAuxStruct29 E.fin e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * aux_sym_3844.aux_sym_6360 S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 S)
  have aux_sym_618 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_step_53941,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * aux_sym_3844.aux_sym_6360 ((E.aux_sym_7152 e).aux_sym_3864 1 (2 * R)))⟩
  have aux_sym_4918 := ENNReal.toReal_mono aux_sym_618 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top aux_sym_618 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 aux_sym_618).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← eq_of_matrix_lem_838, AuxNs4727.aux_eq_lem_8157 _ det,
    E.aux_eq_lem_9195] at aux_sym_4918
  have low := le_of_nnreal_lem_15 (A.pl ℓ) (A.fld_288 ℓ (aux_sym_4418 (ev u e) (E.aux_decl_973 e))).1 z (padicValInt ℓ u) R
  rw [(A.fld_288 ℓ _).2, aux_eq_lem_6395 E hoff] at low
  rw [AuxNs4727.matrixDef_241, aux_sym_640, E.aux_eq_lem_9195, aux_sym_7820]
  push_cast at aux_sym_4918 low
  linarith

theorem sum_lem_28 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, f (E.aux_sym_204 i) =
    ∑ e ∈ Finset.range (2 * E.aux_sym_5734), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.aux_sym_5734 - i).toNat) (fun e => E.aux_sym_5734 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, AuxStruct29.aux_sym_204, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_lem_208 : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), E.aux_sym_7793 (e + 1) = E.aux_sym_5734 + ∑ v, (E.z v).aux_sym_181 := by
  have aux_sym_9646 := E.sum_eq_lem_808 0
  have zero : aux_sym_3844.aux_sym_6360 (E.aux_decl_973 0) = 0 := by rw [aux_eq_lem_13290 (E.aux_decl_973 0) ⊥, aux_sym_3844.aux_eq_zero_lem_1398]
  rw [zero_add (2 * E.aux_sym_5734)] at aux_sym_9646
  refine (Finset.sum_range_sub (fun e => aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) _).trans ?_
  rw [zero, aux_sym_9646, A.mass, Finset.sum_add_distrib]
  simp [AuxStruct29.aux_sym_5734, add_comm]

theorem aux_eq_zero_lem_496 (z : A.M.F) (R : ℕ) : (E.aux_sym_7152 0).matrixDef_241 1 z R = 0 := by
  have e : E.aux_sym_7152 0 = AuxNs4727.const ⊥ := AuxNs4727.ext (funext fun e' => (E.aux_eq_lem_9561 e').trans (AuxNs4727.aux_eq_lem_1469 e').symm)
  rw [e, AuxNs4727.matrixDef_241, AuxNs4727.aux_eq_lem_8431 _ (by simp), AuxNs4727.aux_eq_lem_12304, aux_eq_lem_12432, bot_inf_eq, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_zero_lem_1398,
    mul_zero, sub_zero]

theorem aux_eq_lem_12541 (hz : AuxNs2652 z R) {e : ℕ} (he : 2 * E.aux_sym_5734 < e) : (E.aux_sym_7152 e).matrixDef_241 1 z R = z.aux_sym_181 := by
  have top : E.aux_sym_7152 e = AuxNs4727.const ⊤ := AuxNs4727.ext (funext fun e' => (E.aux_eq_lem_7189 he e').trans (AuxNs4727.aux_eq_lem_15885 e').symm)
  rw [top, AuxNs4727.matrixDef_241, AuxNs4727.aux_eq_lem_8431 _ (by simp), AuxNs4727.aux_eq_lem_12304, aux_eq_lem_13467, top_inf_eq, aux_sym_640, sum_eq_lem_866,
    Fin.sum_univ_eq_sum_range fun i => aux_sym_3844.aux_sym_6360 (z.step (R - i)), ← hz.aux_sym_5814, aux_sym_3844.aux_sym_127, add_sub_cancel_right]

theorem finset_sum_mem_lem_89 (hz : AuxNs2652 z R) : (E.h A.mass).matrixDef_241 1 z R =
    ∑ e ∈ Finset.range (2 * E.aux_sym_5734), (E.aux_sym_7152 (e + 1)).matrixDef_241 1 z R - E.aux_sym_5734 * z.aux_sym_181 := by
  have ae : (fun a : ℝ => (E.aux_sym_7152 (E.aux_sym_204 a)).matrixDef_241 1 z R - if a < 0 then z.aux_sym_181 else 0) =ᵐ[volume]
      fun a => (E.aux_sym_7152 (E.aux_sym_204 a)).matrixDef_241 1 z R - if a ≤ 0 then z.aux_sym_181 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, (if (i : ℝ) ≤ 0 then z.aux_sym_181 else 0) = E.aux_sym_5734 * z.aux_sym_181 := by
    have : (Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.aux_sym_5734 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_lem_28 E fun e => (E.aux_sym_7152 e).matrixDef_241 1 z R]
  · simp only [div_one, one_mul, AuxStruct29.aux_sym_204, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.aux_sym_5734 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [aux_eq_lem_12541 E hz (by rw [AuxStruct29.aux_sym_204]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.aux_sym_5734 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.aux_sym_204 a = 0 by rw [AuxStruct29.aux_sym_204]; omega, aux_eq_zero_lem_496,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

include d in
theorem nnreal_finset_le_lem_3 (h₀ : E.aux_sym_10349 (0, 1)) (hu : u ≠ 0) (hoff : E.aux_sym_10349 (u, 1)) (fin : A.AuxNs1526 z) (hz : AuxNs2652 z R) :
    padicValInt ℓ u * ((E.h A.mass).matrixDef_241 1 z R - z.aux_sym_181 * ∑ v, (E.z v).aux_sym_181) -
      2 * R * ∑ e ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_9836 ℓ (ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) ≤
      (A.pl ℓ).b (E.aux_sym_347 (u, 1)) ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have aux_sym_5829 := E.aux_lem_3719 hoff.1
  rw [E.aux_eq_lem_13012 hoff] at aux_sym_5829
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.aux_sym_5734)) =>
    nnreal_le_lem_58 d E ℓ h₀ hu hoff fin hz (e + 1)
  rw [finset_sum_eq_lem_53 ℓ aux_sym_5829 _ ((A.pl ℓ).dist_nnreal_eq_zero_lem _ 0).2.1]
  simp only [E.aux_eq_lem_9223 hoff, ← aux_eq_lem_6986]
  rw [sum_lem_28 E fun e => A.aux_sym_7820 ℓ (aux_sym_4418 (ev u e) (E.aux_decl_973 e)) _, finset_sum_mem_lem_89 E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_lem_208]
  ring

end aux_sym_4249.AuxNs4651
