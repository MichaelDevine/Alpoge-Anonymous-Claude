module

public import Proofs.Polynomial.PolyMatrixDet16
public import Proofs.Prime.PrimeCoprimeLogEq
import Proofs.Matrix.MatrixFilterEnnrealEqZero
import Proofs.Measure.MeasurableMeasureIntegrableEq13
import Proofs.Matrix.MatrixEnnrealSumEq

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace aux_sym_4249
namespace AuxNs2728
open aux_sym_279 AuxStruct26.Sub Matrix aux_sym_223

theorem aux_le_lem_3041 {T : aux_sym_223} {S n : T.toAuxStruct26.Sub Unit} (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) :
    T.aux_sym_6907 S n - T.toAuxStruct262.aux_sym_10069 n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  have ho : T.o ∈ T.L Unit := AuxNs3247.aux_mem_lem_1934
  have lim := (tendsto_nhds_lem_52 hS hn).sub (tendsto_nhds_lem_52 hS ho)
  rw [aux_eq_zero_lem_824 hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨aux_sym_6924, hnφ⟩ := aux_mem_lem_1117 hS hn φ
  obtain ⟨h_step_31796, h_step_24612⟩ := aux_mem_lem_1117 hS ho φ
  have le : S ≤ T.aux_sym_9569 (-φ) S := (aux_eq_lem_845 hS.1).ge.trans (aux_sym_9837 (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.aux_le_lem_7067 T.o (n ⊔ S) (T.aux_sym_9569 (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (AuxNs3247.aux_ne_lem_71 (T.fld_1412 _ ho)
    ((aux_iff_lem_990 ((T.C _).sup_mem (T.fld_1412 _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.aux_le_lem_9646 _ le_sup_left)))) h₁
  have h₃ := aux_eq_lem_10697 h_step_31796 aux_sym_6924
  have h₄ : 0 ≤ (T.rel (n ⊔ T.aux_sym_9569 (-φ) S) (T.o ⊔ T.aux_sym_9569 (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, h_step_24612, AuxStruct262.aux_eq_zero_lem_1065]
  simp only [aux_sym_204, AuxStruct26.Sub.aux_eq_lem_16223] at h₃ ⊢
  linarith

variable {A : aux_sym_279} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def aux_sym_5846 (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toAuxStruct26.Sub Unit :=
  (A.pl ℓ).T.aux_sym_9569 (q * (R₀ - j)) ((A.pl ℓ).fld_2693 ((q : ℝ≥0) • y)).pt.1

theorem aux_mem_lem_1627 (q j : ℕ) : aux_sym_5846 ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := aux_mem_lem_1060 _ ((A.pl ℓ).fld_2693 _).pt.2

theorem nnreal_lem_40 (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.aux_sym_6907 (A.aux_sym_2528 ℓ S) (aux_sym_5846 ℓ q y R₀ j) - (A.pl ℓ).T.toAuxStruct262.aux_sym_10069 (aux_sym_5846 ℓ q y R₀ j) =
      A.aux_sym_7820 ℓ S ((A.pl ℓ).aux_sym_344 ((q : ℝ≥0) • y)) + q * ((1 - aux_sym_3844.aux_sym_6360 S) * (R₀ - j - y.aux_sym_181)) := by
  have hν := ((A.pl ℓ).aux_sym_344 ((q : ℝ≥0) • y)).pt.2
  have e : aux_sym_5846 ℓ q y R₀ j = (A.pl ℓ).T.aux_sym_9569 (-(-(q * (R₀ - j - y.aux_sym_181)))) ((A.pl ℓ).aux_sym_344 ((q : ℝ≥0) • y)).pt.1 := by
    rw [aux_sym_9762.aux_eq_lem_4658, ← aux_lem_19528 _ _ ((A.pl ℓ).T.fld_1412 _ ((A.pl ℓ).fld_2693 _).pt.2), aux_sym_6440.aux_sym_1080, aux_sym_5846]
    congr 1
    push_cast
    ring
  have aux_sym_10069 : (A.pl ℓ).T.toAuxStruct262.aux_sym_10069 ((A.pl ℓ).aux_sym_344 ((q : ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).dist_nnreal_eq_zero_lem _ y).2.1
  rw [e, aux_eq_lem_15594 (A.fld_288 ℓ S).1 hν, card_eq_lem_172 _ hν, aux_sym_10069, (A.fld_288 ℓ S).2, aux_sym_7820, Fintype.card_unit]
  push_cast
  ring

theorem matrix_le_lem_10 (hy : A.AuxNs1526 y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ} (hw : u ^ (i - j) ∣ w) :
    (A.aux_sym_2528 ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤ aux_sym_5846 ℓ (padicValInt ℓ u) y R₀ j := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀ : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.fld_288 ℓ (y.step (R₀ - i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val : padicValInt ℓ (u ^ (i - j)) = (i - j) * q := by
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow, hq, padicValInt]
  have h₂ : (q : ℝ) * (R₀ - j) + -(q * (R₀ - i)) ≤ ((i - j) * q : ℕ) := by
    have : (i : ℝ) ≤ (i - j : ℕ) + j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).fld_791 _ (hy.smul q).1).1 ⟨q * (R₀ - i), rfl⟩
  simp only [aux_sym_6440.aux_sym_10291 hq₀, NNReal.coe_natCast, ← A.fld_2772] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (aux_le_lem_6595 _ _ _).trans (le_trans ?_
    ((aux_sym_4375 _ ((A.pl ℓ).T.aux_sym_7336 _ _ hC) ((A.pl ℓ).T.fld_1412 _ ((A.pl ℓ).fld_2693 _).pt.2)).2 h₃))
  rw [← aux_lem_19528 _ _ hC, A.aux_sym_3447 ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact aux_sym_9837 h₂ hC

theorem aux_mem_lem_2360 {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x} (hx : x ∈ (A.aux_sym_2528 ℓ (aux_sym_10033.aux_sym_3244 U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.aux_sym_2528 ℓ (U j)).1 := by
  rw [finset_lem_87] at hx
  exact aux_iff_lem_77.1 (iff_of_finset_lem_65.1 hx j (Finset.mem_univ j))

theorem eq_of_matrix_det_lem_19 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.aux_sym_2528 ℓ (aux_sym_118 (aux_sym_9362 ℚ g) y R₀ e) = (A.aux_sym_2528 ℓ (aux_decl_4 y R₀ e)).map (aux_sym_10033.matrixDef_277 g e) := by
  have split : aux_sym_10033.matrixDef_277 g.adjugate e * aux_sym_10033.matrixDef_277 g e = 1 := by
    rw [← aux_sym_10033.eq_of_matrix_lem_552, mul_adjugate, hg, one_smul, aux_sym_10033.matrix_eq_lem_212]
  rw [← eq_of_matrix_lem_125 ℓ split, aux_sym_118]
  exact congrArg (fun t => A.aux_sym_2528 ℓ (AuxStruct26.Sub.map t _)) (aux_sym_10033.eq_of_matrix_ring_hom_lem_38 (Int.castRingHom ℚ) g e).symm

variable (d : AuxNs273 A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ} {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem le_of_matrix_lem_169 (hΓ : A.AuxNs457 Γ) (hy : A.AuxNs1526 y) (hz : A.AuxNs1526 z) (hR : aux_sym_10033.AuxNs2652 z R₁) (hg : g.det = 1)
    (le : Γ ≤ aux_sym_118 (aux_sym_9362 ℚ g) y R₀ e)
    (top : aux_sym_4418 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * aux_sym_10033.matrixDef_277 g e) j i) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, auxDef_3518 z R₁ j * (R₀ - j - y.aux_sym_181) ≤
      A.aux_sym_9836 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) := by
  have fin := aux_ne_lem_227 ℓ (d.summable (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) _
    (aux_lem_33532 hΓ (aux_lem_25029 fun j : Fin (2 * R₁) => hz.2 (R₁ - j))))
  have image : (A.aux_sym_2528 ℓ Γ).map r ≤ (A.aux_sym_2528 ℓ (aux_decl_4 y R₀ e)).map (r * aux_sym_10033.matrixDef_277 g e) := by
    rw [← AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_det_lem_19 ℓ hg]
    exact aux_lem_91 r ((A.aux_sym_2528 ℓ).mono le)
  have coords := (A.pl ℓ).T.sum_le_lem_446 (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => aux_sym_5846 ℓ (padicValInt ℓ u) y R₀ j ⊔ A.aux_sym_2528 ℓ (z.step (R₁ - j)))
    (X := (A.aux_sym_2528 ℓ Γ).map r ⊔ A.aux_sym_2528 ℓ (aux_sym_10033.aux_sym_640 z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := aux_iff_lem_4.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact aux_iff_lem_4.2 ⟨_, aux_sym_9938 j (aux_mem_lem_2360 ℓ hc) fun i => matrix_le_lem_10 ℓ hy hu hℓ (dvd j i), _,
        aux_mem_lem_2360 ℓ hs j, rfl⟩
  have tau : A.matrixEnnrealNnrealDef_2 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.aux_sym_2528 ℓ Γ).map r ⊔ A.aux_sym_2528 ℓ (aux_sym_10033.aux_sym_640 z R₁)) := by
    rw [matrixEnnrealNnrealDef_2, show AuxStruct26.Sub.map _ _ = _ from top, aux_eq_lem_9487, A.fld_2377, matrix_eq_lem_72, AuxStruct26.Sub.aux_lem_78]
  rw [← tau] at coords
  rw [finset_sum_eq_lem_53 ℓ hR _ ((A.pl ℓ).dist_nnreal_eq_zero_lem _ y).2.1, finset_sum_eq_lem_166 R₁ fun a => A.aux_sym_7820 ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (nnreal_lem_40 ℓ _ j _).ge.trans
    (aux_le_lem_3041 (A.fld_288 ℓ _).1 (aux_mem_lem_1627 ℓ _ _))

theorem matrix_log_le_of_det_lem (hΓ : A.AuxNs457 Γ) (hy : A.AuxNs1526 y) (hz : A.AuxNs1526 z) (hR : aux_sym_10033.AuxNs2652 z R₁) (hg : g.det = 1)
    (le : Γ ≤ aux_sym_118 (aux_sym_9362 ℚ g) y R₀ e)
    (top : aux_sym_4418 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * aux_sym_10033.matrixDef_277 g e) j i) :
    A.aux_sym_5421 u z y + Real.log u * ∑ j, auxDef_3518 z R₁ j * (R₀ - j - y.aux_sym_181) ≤ ∑ ℓ ∈ aux_sym_5528 u, Real.log ℓ *
      A.aux_sym_9836 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (aux_decl_764 Γ (aux_sym_10033.aux_sym_640 z R₁)) := by
  rw [aux_lem_23968 hu, ← log_sum_eq_lem_43 hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [logNnrealDef, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (le_of_matrix_lem_169 ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((aux_iff_lem_533 hu).1 hℓ))) (Real.log_natCast_nonneg _)

end AuxNs2728
end aux_sym_4249
