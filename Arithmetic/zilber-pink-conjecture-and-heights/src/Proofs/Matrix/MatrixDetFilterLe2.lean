module

public import Proofs.Polynomial.PolyMatrixDet49
public import Proofs.Prime.PrimeCoprimeLogEq5
import Proofs.Matrix.MatrixFilterEnnrealEqZero2
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Matrix.MatrixSubmoduleEnnrealEq11

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_279 AuxStruct26.Sub Matrix aux_sym_223

theorem aux_le_lem_3041 {T : aux_sym_223} {S n : T.toAuxStruct26.Sub Unit} (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) :
    T.aux_sym_6907 S n - T.toAuxStruct262.aux_sym_10069 n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  refine le_of_tendsto ((tendsto_nhds_lem_52 hS hn).sub_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hP : T.aux_sym_9569 (-φ) S ⊓ T.o.pow Unit = S := by
    simpa only [aux_eq_lem_845 hS.1, aux_eq_lem_845 aux_mem_lem_2553] using AuxNs3247.aux_lem_4442 hS (neg_nonpos.2 hφ)
  obtain ⟨h1, e1⟩ := aux_mem_lem_1117 hS hn φ
  obtain ⟨h2, e2⟩ := aux_mem_lem_1117 hS AuxNs3247.aux_mem_lem_1934 φ
  rw [inf_comm, hP, AuxNs3247.aux_eq_zero_lem_307, AuxStruct262.aux_eq_zero_lem_1065] at e2
  have h3 := T.aux_le_lem_7067 T.o (n ⊔ S) (T.aux_sym_9569 (-φ) S)
  rw [sup_assoc, sup_eq_right.2 (hP.symm.le.trans inf_le_left)] at h3
  have h4 := (AuxStruct262.aux_eq_lem_9990 ⟨_, h2⟩ ⟨_, h1⟩).trans_le (sub_le_self _ ENNReal.toReal_nonneg)
  simp only [AuxStruct26.Sub.aux_eq_lem_16223] at *
  have := ENNReal.toReal_mono (AuxNs3247.aux_ne_lem_8 (AuxNs3247.aux_ne_lem_71 (T.fld_1412 _ AuxNs3247.aux_mem_lem_1934) hn)
    ((T.aux_sym_7315 le_sup_left).trans_ne ENNReal.zero_ne_top)) h3
  linarith
variable {A : aux_sym_279} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def aux_sym_5846 (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toAuxStruct26.Sub Unit :=
  (A.pl ℓ).T.aux_sym_9569 (q * (R₀ - j)) ((A.pl ℓ).fld_2693 ((q : ℝ≥0) • y)).pt.1

theorem aux_mem_lem_1627 (q j : ℕ) : aux_sym_5846 ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := by
  exact aux_mem_lem_1060 _ ((A.pl ℓ).fld_2693 _).pt.2
theorem nnreal_lem_40 (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.aux_sym_6907 (A.aux_sym_2528 ℓ S) (aux_sym_5846 ℓ q y R₀ j) - (A.pl ℓ).T.toAuxStruct262.aux_sym_10069 (aux_sym_5846 ℓ q y R₀ j) =
      A.aux_sym_7820 ℓ S ((A.pl ℓ).aux_sym_344 ((q : ℝ≥0) • y)) + q * ((1 - aux_sym_3844.aux_sym_6360 S) * (R₀ - j - y.aux_sym_181)) := by
  have hN := ((A.pl ℓ).fld_2693 ((q : ℝ≥0) • y)).pt.2
  have h := fun t => aux_eq_lem_15594 (A.fld_288 ℓ S).1 hN (-t)
  have h0 := (A.pl ℓ).aux_eq_lem_679 ((q : ℝ≥0) • y)
  simp only [neg_neg, aux_sym_9762.aux_sym_10069, aux_sym_6440.aux_sym_1080] at h h0
  rw [aux_sym_5846, aux_sym_7820, aux_sym_9762.aux_eq_lem_4658, h, h, card_eq_lem_172 _ hN, h0, aux_sym_6440.aux_sym_1080, (A.fld_288 ℓ S).2]
  push_cast [Fintype.card_unit]; ring
theorem matrix_le_lem_10 (hy : A.AuxNs1526 y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ}
    (hw : u ^ (i - j) ∣ w) :
    (A.aux_sym_2528 ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤
      aux_sym_5846 ℓ (padicValInt ℓ u) y R₀ j := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  set q := padicValInt ℓ u
  have hq' : q ≠ 0 := by simp [q, padicValInt.eq_zero_iff, hu, hℓ, ℓ.2.ne_one]
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hq'
  have aux_sym_6589 := ((padicValInt_dvd_iff_of_ne_one ℓ.2.ne_one (q * (i - j)) w).1
    ((pow_mul (ℓ : ℤ) q (i - j) ▸ pow_dvd_pow_of_dvd (padicValInt_dvd u) _).trans hw)).resolve_left
      hw0
  have hB := (A.fld_288 ℓ (y.step (R₀ - i))).1.1
  have hN := (A.pl ℓ).T.fld_1412 _ ((A.pl ℓ).fld_2693 ((q : ℝ≥0) • y)).pt.2
  have h1 := ((A.pl ℓ).fld_791 _ (hy.1.subset (Set.range_subset_iff.2 fun a =>
    ⟨_, (aux_sym_6440.aux_sym_10291 hq y a).symm⟩))).1 ⟨q * (R₀ - i), rfl⟩
  dsimp only at h1
  rw [aux_sym_6440.aux_sym_10291 hq, NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hq'),
    ← A.fld_2772] at h1
  rw [A.aux_sym_3447 ℓ _ hB w hw0]
  refine (aux_sym_9837 (s := q * (R₀ - j) + -(q * (R₀ - i))) ?_ hB).trans ?_
  · have := (Nat.cast_le (α := ℝ)).2 aux_sym_6589; push_cast at this
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      (by exact_mod_cast le_tsub_add : (i : ℝ) ≤ (i - j : ℕ) + j)]
  · rw [aux_lem_19528 _ _ hB, aux_sym_5846]; exact (aux_sym_4375 _ ((A.pl ℓ).T.aux_sym_7336 _ _ hB) hN).2 h1
theorem aux_mem_lem_2360 {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x}
    (hx : x ∈ (A.aux_sym_2528 ℓ (aux_sym_10033.aux_sym_3244 U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.aux_sym_2528 ℓ (U j)).1 := by
  classical
  rw [finset_lem_87] at hx
  exact (aux_iff_lem_77 (f := fun _ => j)).1 (iff_of_finset_lem_65.1 hx j (Finset.mem_univ j))
theorem eq_of_matrix_det_lem_19 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.aux_sym_2528 ℓ (aux_sym_118 (aux_sym_9362 ℚ g) y R₀ e) = (A.aux_sym_2528 ℓ (aux_decl_4 y R₀ e)).map (aux_sym_10033.matrixDef_277 g e) := by
  have h : aux_sym_10033.matrixDef_277 (adjugate g) e * aux_sym_10033.matrixDef_277 g e = 1 := by
    rw [← aux_sym_10033.eq_of_matrix_lem_552, mul_adjugate, hg, one_smul, aux_sym_10033.matrix_eq_lem_212]
  rw [aux_sym_118, show aux_sym_10033.matrixDef_277 (aux_sym_9362 ℚ g) e = aux_sym_9362 ℚ (aux_sym_10033.matrixDef_277 g e) from
    (aux_sym_10033.eq_of_matrix_ring_hom_lem_38 (Int.castRingHom ℚ) g e).symm]
  exact eq_of_matrix_lem_125 ℓ h _
variable (d : AuxNs273 A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ}
  {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem le_of_matrix_lem_169 (hΓ : A.AuxNs457 Γ) (hy : A.AuxNs1526 y) (hz : A.AuxNs1526 z) (hR : aux_sym_10033.AuxNs2652 z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ aux_sym_118 (aux_sym_9362 ℚ g) y R₀ e)
    (top : aux_sym_4418 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * aux_sym_10033.matrixDef_277 g e) j i)
    (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, auxDef_3518 z R₁ j * (R₀ - j - y.aux_sym_181) ≤
      A.aux_sym_9836 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) := by
  set q := padicValInt ℓ u
  have h0 := ((A.pl ℓ).dist_nnreal_eq_zero_lem ((q : ℝ≥0) • y) 0).2.1
  have hX : (A.aux_sym_2528 ℓ (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁))).map (fromCols r 1) ≤
      (A.aux_sym_2528 ℓ (aux_decl_4 y R₀ e)).map (r * aux_sym_10033.matrixDef_277 g e) ⊔ A.aux_sym_2528 ℓ (aux_sym_10033.aux_sym_640 z R₁) := by
    rw [aux_decl_764, A.fld_2377, matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78, ← AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_det_lem_19 ℓ hg]
    exact sup_le_sup_right (AuxStruct26.Sub.aux_lem_91 _ ((A.aux_sym_2528 ℓ).mono le)) _
  have hs := ((A.pl ℓ).T.sum_le_lem_446 (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => aux_sym_5846 ℓ q y R₀ j ⊔ A.aux_sym_2528 ℓ (z.step (R₁ - j))) fun x hx j => by
      obtain ⟨a, ha, b, hb, rfl⟩ := aux_iff_lem_4.1 (hX hx)
      obtain ⟨c, hc, rfl⟩ := aux_sym_206.1 ha
      exact aux_iff_lem_4.2 ⟨_, aux_sym_9938 j (aux_mem_lem_2360 ℓ hc) fun i => matrix_le_lem_10 ℓ hy hu hℓ (dvd j i), _,
        aux_mem_lem_2360 ℓ hb j, rfl⟩).trans_eq (by rw [← aux_eq_lem_9487 ℓ, ← top])
  have hf := aux_ne_lem_227 ℓ (d.summable (fromCols r 1) (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁))
    (aux_lem_33532 hΓ (aux_lem_25029 fun _ => hz.2 _)))
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun j _ =>
    aux_le_lem_3041 (A.fld_288 ℓ _).1 (aux_mem_lem_1627 ℓ _ _)).trans ((ENNReal.toReal_sum
    (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top hf hs))).symm.trans_le (ENNReal.toReal_mono hf hs)))
  rw [aux_sym_9762.integral_eq_lem_105 _ _ hz.1 _ h0, (aux_iff_lem_984.2 hR).integral_lem_8 one_pos
    (fun S => (A.pl ℓ).T.aux_sym_6907 ((A.pl ℓ).aux_sym_2528 S) ((A.pl ℓ).aux_sym_344 ((q : ℝ≥0) • y)).pt.1)
    (by rw [aux_sym_9762.aux_eq_lem_7196, aux_eq_zero_lem_1671 ((A.pl ℓ).aux_sym_344 _).pt.2])
    (by rw [aux_sym_9762.aux_eq_lem_9487, ← AuxStruct26.Sub.aux_eq_lem_16223 (A.pl ℓ).T.o, card_eq_lem_13 ((A.pl ℓ).aux_sym_344 _).pt.2]
        simpa [aux_sym_9762.aux_sym_10069] using h0) (r := R₁) (by simp), one_mul]
  simp only [mul_one]
  rw [finset_sum_eq_lem_166 R₁ fun a =>
      (A.pl ℓ).T.aux_sym_6907 ((A.pl ℓ).aux_sym_2528 (z.step a)) ((A.pl ℓ).aux_sym_344 ((q : ℝ≥0) • y)).pt.1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [nnreal_lem_40]
  simp only [auxDef_3518, aux_sym_7820, A.fld_2772]
theorem matrix_log_le_of_det_lem (hΓ : A.AuxNs457 Γ) (hy : A.AuxNs1526 y) (hz : A.AuxNs1526 z) (hR : aux_sym_10033.AuxNs2652 z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ aux_sym_118 (aux_sym_9362 ℚ g) y R₀ e)
    (top : aux_sym_4418 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * aux_sym_10033.matrixDef_277 g e) j i) :
    A.aux_sym_5421 u z y + Real.log u * ∑ j, auxDef_3518 z R₁ j * (R₀ - j - y.aux_sym_181) ≤ ∑ ℓ ∈ aux_sym_5528 u, Real.log ℓ *
      A.aux_sym_9836 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) := by
  rw [aux_lem_23968 hu, ← log_sum_eq_lem_43 hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [logNnrealDef, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (le_of_matrix_lem_169 ℓ d hΓ hy hz hR hg le top (by exact_mod_cast hu) dvd
    (Int.natCast_dvd_natCast.2 ((aux_iff_lem_533 hu).1 hℓ)))
    (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end AuxNs2728
end aux_sym_4249
