module
public import Proofs.Measure.MeasureRingHomEventually
public import Proofs.Polynomial.PolyMatrixSubmoduleEq6
import Proofs.Matrix.MatrixFilterEnnrealEqZero2
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasurableMeasureIntegrableEq41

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
  · simp [aux_sym_6440.aux_sym_8603]
  · rw [aux_sym_6440.aux_sym_10291 hq, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hq)]

theorem le_of_nnreal_lem_7 (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.aux_sym_9569 (i * q) (v.aux_sym_2528 (z.step (R - i))) ≤ v.T.aux_sym_9569 (R * q) (v.fld_2693 (q • z)).pt.1 := by
  have hC : ∀ S, v.aux_sym_2528 S ∈ v.T.C Unit := fun S => (v.pure S).1
  refine ((aux_sym_223.aux_sym_4375 _ (hC _) (hC _)).2 (v.aux_sym_2528.monotone (le_of_nnreal_lem_62 z q (R - i)))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, aux_sym_223.aux_lem_19528 _ _ (hC _)]
  exact (aux_sym_223.aux_sym_4375 _ (v.T.aux_sym_7336 _ _ (hC _)) (v.T.fld_1412 Unit (v.fld_2693 (q • z)).pt.2)).2
    ((v.fld_791 (q • z) (aux_sym_6440.of_nnreal_lem_266 hz q)).1 ⟨q * (R - i), rfl⟩)

theorem le_of_nnreal_lem_15 {S : v.T.Sub Unit} (hS : v.T.AuxNs94 S) (z : aux_sym_6440 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.aux_sym_181) * q * v.T.aux_sym_332 S - (v.T.rel S (v.T.aux_sym_9569 (R * q) (v.fld_2693 (q • z)).pt.1)).toReal ≤
      v.T.aux_sym_6907 S (v.aux_sym_344 (q • z)).pt.1 := by
  set 𝔫 := v.T.aux_sym_9569 (R * q) (v.fld_2693 (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := aux_sym_223.aux_mem_lem_1060 _ (v.fld_2693 (q • z)).pt.2
  have h := aux_sym_223.aux_le_lem_7345 (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by rw [AuxStruct26.Sub.aux_eq_lem_16223]; exact inf_le_right) (by rw [neg_zero, aux_sym_223.aux_eq_lem_845 hS.1]; exact inf_le_left)
    (by rw [AuxStruct318.fld_2898]; exact AuxNs3247.aux_ne_lem_71 hS.1 hL)
  rw [AuxNs3247.aux_eq_lem_16171 inf_le_left, AuxStruct318.fld_2898] at h
  rw [aux_sym_9762.aux_eq_lem_4658, aux_sym_6440.aux_sym_1080, show v.T.aux_sym_9569 _ _ = v.T.aux_sym_9569 (-((R - z.aux_sym_181) * q)) 𝔫 by
    rw [← aux_sym_223.aux_lem_19528 _ _ (v.T.fld_1412 Unit (v.fld_2693 (q • z)).pt.2)]; ring_nf, aux_sym_223.aux_eq_lem_15594 hS hL]
  linarith
end aux_sym_9762

variable {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem aux_le_lem_2640 (e n : ℕ) : aux_sym_4418 (trunc ℤ n e) (E.aux_decl_973 e) ≤ (E.aux_sym_7152 e).aux_sym_3864 1 n := by
  unfold aux_sym_4418 aux_sym_10033.AuxNs4727.aux_sym_3864
  rw [aux_eq_lem_13288]
  refine le_trans ?_ (le_iSup _ e)
  rw [aux_sym_10033.matrix_eq_lem_212, AuxStruct26.Sub.aux_lem_27450]
  exact AuxStruct26.Sub.iff_of_matrix_lem_2.2 ((E.aux_le_lem_2179 le_rfl).trans (AuxStruct26.Sub.le_of_matrix_lem_7 _ _))

theorem aux_eq_lem_6395 (h : E.aux_sym_10349 (u, 1)) (e : ℕ) : aux_sym_3844.aux_sym_6360 (aux_sym_4418 (ev u e) (E.aux_decl_973 e)) = E.aux_sym_7793 e := by
  unfold aux_sym_4418; rw [aux_eq_lem_6986]; exact E.aux_eq_lem_6395 h e

include d in
theorem nnreal_le_lem_58 (h₀ : E.aux_sym_10349 (0, 1)) (hu : u ≠ 0) (hoff : E.aux_sym_10349 (u, 1)) (fin : A.AuxNs1526 z) (hz : AuxNs2652 z R)
    (e : ℕ) : padicValInt ℓ u * ((E.aux_sym_7152 e).matrixDef_241 1 z R - z.aux_sym_181 * E.aux_sym_7793 e) -
      2 * R * A.aux_sym_9836 ℓ (ev 0 e) (E.aux_decl_973 e) ≤
      A.aux_sym_7820 ℓ (aux_sym_4418 (ev u e) (E.aux_decl_973 e)) ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  set q : ℝ≥0 := (padicValInt ℓ u : ℝ≥0)
  have hqr : (q : ℝ) = (padicValInt ℓ u : ℝ) := NNReal.coe_natCast _
  set U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have key := ennreal_le_lem_27 (n := 2 * R) (U := U)
    (𝔫 := (A.pl ℓ).T.aux_sym_9569 (R * q) ((A.pl ℓ).fld_2693 (q • z)).pt.1) ℓ hu
    (fun i j hij => z.anti (sub_le_sub_left (Nat.cast_le.2 hij) _))
    (by simp only [U]; rw [← hz.2.1]; congr 1; push_cast; ring)
    (fun i => by rw [aux_sym_279.fld_2772, ← hqr]; exact le_of_nnreal_lem_7 (A.pl ℓ) fin.1 q R i)
    (by rw [aux_eq_lem_6395 E hoff e, aux_eq_lem_6395 E (u := 0) (by exact_mod_cast h₀) e])
    (aux_le_lem_2640 E e _) (by unfold aux_sym_4418; rw [aux_eq_lem_5640]; exact aux_sym_10033.AuxNs4727.aux_lem_29262 _ (by simp) _ _)
  have h_step_13495 : A.matrixEnnrealNnrealDef_2 ℓ (ev 0 e) (E.aux_decl_973 e) ≠ ∞ :=
    aux_sym_279.aux_ne_lem_227 ℓ (d.summable _ _ (aux_sym_279.aux_lem_26930 E.toAuxStruct29 E.fin e))
  have hfin := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_step_13495,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * aux_sym_3844.aux_sym_6360 ((E.aux_sym_7152 e).aux_sym_3864 1 (2 * R)))⟩
  have h_step_38824 := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h_step_13495) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (aux_sym_3844.aux_le_lem_9167 _)),
    ENNReal.toReal_natCast, aux_sym_279.fld_2772, aux_sym_10033.AuxNs4727.aux_eq_lem_8157 _ (by simp), aux_sym_10033.AuxStruct29.aux_eq_lem_9195,
    ← hqr] at h_step_38824
  have hb := le_of_nnreal_lem_15 (A.pl ℓ) ((A.pl ℓ).pure (aux_sym_4418 (ev u e) (E.aux_decl_973 e))) z q R
  rw [(A.pl ℓ).aux_sym_3865, aux_sym_3844.aux_eq_lem_4150, aux_eq_lem_6395 E hoff] at hb
  have hcon : aux_sym_640 z R = aux_sym_3244 fun j : Fin (2 * R) => U j := rfl
  change _ ≤ (A.pl ℓ).T.aux_sym_6907 (A.aux_sym_2528 ℓ (aux_sym_4418 (ev u e) (E.aux_decl_973 e))) ((A.pl ℓ).aux_sym_344 (q • z)).pt.1
  rw [aux_sym_279.fld_2772, aux_sym_10033.AuxNs4727.matrixDef_241, hcon, aux_sym_10033.AuxStruct29.aux_eq_lem_9195, aux_sym_279.eq_of_matrix_lem_838, ← hqr]
  push_cast at h_step_38824 hb ⊢
  linarith

theorem sum_lem_28 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, f (E.aux_sym_204 i) =
    ∑ e ∈ Finset.range (2 * E.aux_sym_5734), f (e + 1) := by
  refine Finset.sum_bij' (fun i _ => (E.aux_sym_5734 - i).toNat) (fun e _ => (E.aux_sym_5734 : ℤ) - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢
  all_goals first | omega | (simp only [aux_sym_10033.AuxStruct29.aux_sym_204, Int.ceil_intCast]; congr 1; omega)

theorem sum_lem_208 : ∑ e ∈ Finset.range (2 * E.aux_sym_5734), E.aux_sym_7793 (e + 1) = E.aux_sym_5734 + ∑ v, (E.z v).aux_sym_181 := by
  have h0 : aux_sym_3844.aux_sym_6360 (E.aux_decl_973 0) = 0 :=
    le_antisymm ((aux_sym_3844.aux_le_lem_1915 le_top).trans (by simp [aux_sym_3844.aux_eq_lem_930])) (aux_sym_3844.aux_le_lem_9167 _)
  have hl := E.sum_eq_lem_808 0
  rw [zero_add] at hl
  refine (Finset.sum_range_sub (fun e => aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) _).trans ?_
  simpa [h0, A.mass, Finset.sum_add_distrib, show E.aux_sym_5734 = ∑ v, E.R v from rfl, add_comm] using hl

theorem aux_eq_zero_lem_496 (z : A.M.F) (R : ℕ) : (E.aux_sym_7152 0).matrixDef_241 1 z R = 0 := by
  have hrk : (E.aux_sym_7152 0).aux_sym_332 = 0 := by simp [aux_sym_10033.AuxStruct29.aux_eq_lem_9195, aux_sym_10033.AuxStruct29.aux_sym_7793]
  have h_step_31635 := (E.aux_sym_7152 0).aux_eq_lem_8157 (g := 1) (by simp) (2 * R)
  simp only [aux_sym_10033.AuxNs4727.matrixDef_241, hrk, mul_zero, sub_zero] at h_step_31635 ⊢
  exact le_antisymm ((aux_sym_3844.aux_le_lem_1915 inf_le_left).trans h_step_31635.le) (aux_sym_3844.aux_le_lem_9167 _)

theorem aux_eq_lem_12541 (hz : AuxNs2652 z R) {e : ℕ} (he : 2 * E.aux_sym_5734 < e) : (E.aux_sym_7152 e).matrixDef_241 1 z R = z.aux_sym_181 := by
  have hb : E.aux_sym_7152 e = aux_sym_10033.AuxNs4727.const ⊤ := by
    unfold aux_sym_10033.AuxStruct29.aux_sym_7152 aux_sym_10033.AuxNs4727.const
    congr 1
    funext e'
    rw [E.aux_eq_lem_7189 he, aux_sym_10033.aux_eq_lem_13467]
  rw [hb, aux_sym_10033.AuxNs4727.matrixDef_241, aux_sym_10033.AuxNs4727.aux_eq_lem_8431 _ (by simp), aux_sym_10033.AuxNs4727.aux_eq_lem_12304, aux_sym_10033.aux_eq_lem_13467, top_inf_eq,
    aux_sym_10033.aux_sym_640, aux_sym_10033.sum_eq_lem_866, Fin.sum_univ_eq_sum_range (fun i => aux_sym_3844.aux_sym_6360 (z.step ((R : ℝ) - i))),
    ← hz.aux_sym_5814]
  simp [aux_sym_3844.aux_sym_127]

theorem finset_sum_mem_lem_89 (hz : AuxNs2652 z R) : (E.h A.mass).matrixDef_241 1 z R =
    ∑ e ∈ Finset.range (2 * E.aux_sym_5734), (E.aux_sym_7152 (e + 1)).matrixDef_241 1 z R - E.aux_sym_5734 * z.aux_sym_181 := by
  set c : ℕ → ℝ := fun e => (E.aux_sym_7152 e).matrixDef_241 1 z R with hc
  have hae : (fun a : ℝ => c (E.aux_sym_204 a) - if a < 0 then z.aux_sym_181 else 0) =ᵐ[volume]
      fun a => c (E.aux_sym_204 a) - if a ≤ 0 then z.aux_sym_181 else 0 := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    simp [lt_iff_le_and_ne, show a ≠ 0 from ha]
  rw [show (E.h A.mass).matrixDef_241 1 z R = ∫ a, c (E.aux_sym_204 a) - if a ≤ 0 then z.aux_sym_181 else 0 from
    integral_congr_ae hae, integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734)]
  · have hneg : Finset.filter (fun i : ℤ => (i : ℝ) ≤ 0) (Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734) =
        Finset.Ioc (-(E.aux_sym_5734 : ℤ)) 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]; omega
    simp only [mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite, hneg, Int.card_Ioc,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, sum_lem_28 E c]
    simp [hc]
  · intro a
    simp only [div_one, one_mul, aux_sym_10033.AuxStruct29.aux_sym_204, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_le,
      Int.cast_zero]
  · intro a ha
    have hidx : 2 * E.aux_sym_5734 < E.aux_sym_204 a := by
      have : ⌈a⌉ ≤ -(E.aux_sym_5734 : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
      simp only [aux_sym_10033.AuxStruct29.aux_sym_204]; omega
    simp [hc, aux_eq_lem_12541 E hz hidx, show a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.aux_sym_5734]]
  · intro a ha
    have hidx : E.aux_sym_204 a = 0 := by
      have : (E.aux_sym_5734 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; linarith)
      simp only [aux_sym_10033.AuxStruct29.aux_sym_204]; omega
    simp [hc, hidx, aux_eq_zero_lem_496, show ¬ a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.aux_sym_5734]]

include d in
theorem nnreal_finset_le_lem_3 (h₀ : E.aux_sym_10349 (0, 1)) (hu : u ≠ 0) (hoff : E.aux_sym_10349 (u, 1)) (fin : A.AuxNs1526 z) (hz : AuxNs2652 z R) :
    padicValInt ℓ u * ((E.h A.mass).matrixDef_241 1 z R - z.aux_sym_181 * ∑ v, (E.z v).aux_sym_181) -
      2 * R * ∑ e ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_9836 ℓ (ev 0 (e + 1)) (E.aux_decl_973 (e + 1)) ≤
      (A.pl ℓ).b (E.aux_sym_347 (u, 1)) ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have hI : AuxNs2652 (E.aux_sym_347 (u, 1)) E.aux_sym_5734 := E.aux_eq_lem_13012 hoff ▸ E.aux_lem_3719 hoff.1
  rw [aux_sym_279.finset_sum_eq_lem_53 ℓ hI _ (((A.pl ℓ).dist_nnreal_eq_zero_lem _ z).2.1)]
  have aux_sym_5024 : ∀ i : ℤ, (E.aux_sym_347 (u, 1)).step i = aux_sym_4418 (ev u (E.aux_sym_204 i)) (E.aux_decl_973 (E.aux_sym_204 i)) :=
    fun i => by rw [E.aux_eq_lem_9223 hoff, aux_sym_4418, aux_eq_lem_6986]
  simp only [aux_sym_5024]
  rw [sum_lem_28 E fun e => A.aux_sym_7820 ℓ (aux_sym_4418 (ev u e) (E.aux_decl_973 e)) ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))]
  refine (le_of_eq ?_).trans (Finset.sum_le_sum fun e _ => nnreal_le_lem_58 d E ℓ h₀ hu hoff fin hz (e + 1))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_lem_208, finset_sum_mem_lem_89 E hz]
  ring

end aux_sym_4249.AuxNs4651
