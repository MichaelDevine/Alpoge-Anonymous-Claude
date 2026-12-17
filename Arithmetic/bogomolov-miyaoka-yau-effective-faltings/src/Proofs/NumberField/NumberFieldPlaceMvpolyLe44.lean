module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq39
public import Proofs.NumberField.NumberFieldMvpolyAlgHomNeZero2
public import Proofs.NumberField.NumberFieldDerivationMvpolyLe6
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero4
public import Proofs.NumberField.NumberFieldPlaceMvpolyLt3
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldMvpolyPolyEq21
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq4
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_7270 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (y b : ℕ) :
    auxDef_10971 (auxDef_6495 G) y + b ≤ G^[99] (y + b) := by
  have h1 : 1 ≤ G^[16] (y + b) := le_trans (by omega) (hG.aux_le_lem_9459 16 (y + b))
  have ha : auxDef_6495 G y + 1 ≤ G^[17] (y + b) :=
    hG.aux_sym_266 (hG.aux_sym_3857 le_rfl (Nat.le_add_right y b)) h1
  have hp : (auxDef_6495 G y + 1) ^ (auxDef_6495 G y + 1) ≤ G^[18] (y + b) := hG.aux_sym_32 ha ha
  have hy : y ≤ G^[18] (y + b) := (Nat.le_add_right y b).trans (hG.aux_sym_582 18 _)
  have hb : b ≤ G^[18] (y + b) := (Nat.le_add_left b y).trans (hG.aux_sym_582 18 _)
  exact hG.up (hG.aux_sym_266 (max_le hy hp) hb) (by norm_num)

private theorem aux_le_lem_6785 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 4 G G') {g b c m x : ℕ} (hgb : g ≤ b)
    (hc : c ≤ G g) (hm : m ≤ (auxDef_10971 (auxDef_6495 G))^[c] (G g)) (hx : x ≤ G^[99] (m + b)) :
    x ≤ G' b := by
  have hG := aux_sym_5952.1
  refine hx.trans ((hG.1.iterate 99 (Nat.add_le_add_right hm b)).trans ?_)
  refine (hG.aux_sym_2861 (b := b) (n := c)
    (x := fun j => (auxDef_10971 (auxDef_6495 G))^[j] (G g) + b) ?_ ?_ ?_).trans ?_
  · exact hc.trans (hG.aux_sym_3857 (i := 1) (by norm_num) hgb)
  · have h1 : G g ≤ G^[1] b := hG.1 hgb
    exact hG.up (hG.aux_sym_266 h1 (hG.aux_sym_582 1 b)) (by norm_num)
  · intro j _
    simp only [Function.iterate_succ_apply']
    exact aux_le_lem_7270 hG _ _
  · have h := hG.aux_sym_4452 1 3 b
    simp only [Function.iterate_one] at h
    exact h.trans (aux_sym_5952.2 b)

private lemma log_le_lem_246 {a a' M U : ℝ} (ha : 0 ≤ a) (aux_sym_9233 : a ≤ a') (ha' : 1 ≤ a') (hM : 1 ≤ M)
    (hMU : M ≤ U) :
    Real.log (a * M) ≤ Real.log a' + Real.log U := by
  rw [← Real.log_mul (by positivity) (by linarith)]
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, Real.log_zero]
    exact Real.log_nonneg (by nlinarith)
  · exact Real.log_le_log (by positivity) (mul_le_mul aux_sym_9233 hMU (by linarith) (by linarith))

end aux_sym_7037

open aux_sym_7037 aux_sym_5167.V.aux_sym_7037 in
theorem aux_lem_28240 : auxDef_9913 := by
  classical
  intro G G' aux_sym_5952 h_step_53332 hlift hgen htan h_step_16316 aux_sym_5102 h_step_21768 g k _ _ θ r ι _ ρ deg hρ ω h_step_15124 qs e hq
    he aux_sym_7719 hs F _ _ _ z hz aux_sym_2965
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hL : AuxNs32.AuxNs263 G := h_step_53332 G fun _ => le_rfl
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    apply aux_sym_2965
    have h := hs.aeval_eq_of_mvpoly_lem_2 (0 : F) (0 : Fin (r + 1) → F)
    simp only [zero_mul, zero_pow he.ne'] at h
    exact h
  obtain ⟨o, ho⟩ := Function.ne_iff.mp h_step_18726
  set B : Finset (Fin (r + 1)) := Finset.univ.filter fun b => z b ≠ 0 with h_step_18648
  have hB : ∀ b, b ∈ B ↔ z b ≠ 0 := fun b => by simp [h_step_18648]
  obtain ⟨_, -, -, ⟨aux_sym_5538⟩⟩ := mvpoly_aeval_eq_zero_of_intermediate_field_lem_3 hG hL hlift hgen htan (h_step_16316 G fun _ => le_rfl)
    h_step_15124.aux_sym_5582 h_step_15124.aeval_ne_zero_lem_14 h_step_15124.aux_le_lem_9187 ρ deg hρ h_step_15124.aux_lem_12398 qs hq aux_sym_7719
    z hz o ho B hB
  obtain ⟨N, h_step_4515, S, R, aux_sym_6804, hN, hR, h_step_15706, h_step_2369, aux_sym_2568, h_step_9445⟩ :=
    mvpoly_alg_hom_ne_zero_of_number_field_lem hG hL hρ ω h_step_15124 hs aux_sym_2965 hB le_rfl aux_sym_5538 (aux_sym_5102 G fun _ => le_rfl)
  obtain ⟨h_step_4231, aux_sym_4641, aux_sym_8433, hframes⟩ :=
    alg_hom_finset_ne_zero_of_number_field_lem hG hL hρ ω h_step_15124 hq hs aux_sym_2965 hB le_rfl aux_sym_5538
  have h_step_44751 : Field.AuxNs1384 (G^[12] aux_sym_5538.m) (fun t : aux_sym_5538.T => aux_sym_5538.w t) (h_step_4515 ∪ h_step_4231) := by
    have h_step_47875 : G^[11] aux_sym_5538.m ≤ G^[12] aux_sym_5538.m := hG.aux_sym_3857 (by norm_num) le_rfl
    refine ⟨(Finset.card_union_le _ _).trans (hG.aux_sym_266 aux_sym_2568.1 aux_sym_4641.1), fun x hx => ?_⟩
    obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := (Finset.mem_union.mp hx).elim (aux_sym_2568.2 x) (aux_sym_4641.2 x)
    exact ⟨H, h_step_8519, h_step_53716.mono h_step_47875, h_step_39941⟩
  obtain ⟨φ, h_step_31185, hφ⟩ := aux_sym_5538.points _ h_step_44751
  have h_step_10852 : aux_sym_5538.Z.AuxNs5610 h_step_4515 z φ := AuxNs455.AuxNs5610.mono aux_sym_5538.Z Finset.subset_union_left h_step_31185
  have h_step_29787 : aux_sym_5538.Z.AuxNs5610 h_step_4231 z φ := AuxNs455.AuxNs5610.mono aux_sym_5538.Z Finset.subset_union_right h_step_31185
  obtain ⟨hγ, hloc⟩ := h_step_9445 φ h_step_10852 hφ
  have hD : ∀ j i, aux_sym_5538.Z.D j (aux_sym_5538.w i) ∈ φ.A := fun j i =>
    h_step_31185.2.1 _ (Finset.mem_union_right _ (aux_sym_8433 j i))
  choose bv hbv using fun v : AbsoluteValue F ℝ =>
    Finset.exists_max_image Finset.univ (fun b => v (z b)) Finset.univ_nonempty
  have h_step_42149 : ∀ (v : AbsoluteValue F ℝ) b', v (z b') ≤ v (z (bv v)) := fun v b' =>
    (hbv v).2 b' (Finset.mem_univ _)
  choose h_step_38223 hI using fun v => hframes φ h_step_29787 hφ v (bv v) (h_step_42149 v)
  have hpos : ∀ v : AbsoluteValue F ℝ,
      0 < numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ v (bv v) := by
    intro v
    obtain ⟨I, hI0⟩ := Function.ne_iff.mp hγ
    have hmem : aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I ∈
        aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e (bv v) :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
    exact (v.pos hI0).trans_le (le_ciSup (f := fun f : aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω)
      (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e (bv v) => v (φ.val f))
        (Set.finite_range _).bddAbove ⟨_, hmem⟩)
  have hsum := place_finrank_le_of_number_field_lem_2 hG ω h_step_15124 hq hs aux_sym_2965 hB le_rfl aux_sym_5538 h_step_21768 φ hφ hD bv hpos h_step_38223 hI
  have hxz : (fun l => z l / z o) = (z o)⁻¹ • z := funext fun l => by simp [div_eq_inv_mul]
  have hx0 : (fun l => z l / z o) ≠ 0 := by rw [hxz]; exact smul_ne_zero (inv_ne_zero ho) h_step_18726
  have ht : aeval (fun l => z l / z o) (aux_sym_9076 θ qs) ≠ 0 := by
    have h := hs.aeval_eq_of_mvpoly_lem_2 (z o)⁻¹ z
    rw [show (fun l => z l / z o) = fun i => (z o)⁻¹ * z i from hxz, h]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ho)) aux_sym_2965
  let y : Option S → F := fun c => c.elim 1 fun c => algebraMap k F c.1
  have hy1 : ∀ v : AbsoluteValue F ℝ, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove none (by simp [y])
  have hnA : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w => FinitePlace.add_le w
  have h_step_28353 : ∀ v : AbsoluteValue F ℝ, (e : ℝ) * Real.log (⨆ i, v ((fun l => z l / z o) i)) +
      (N : ℝ) * Real.log (⨆ I, v ((fun I => φ.val (aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I)) I)) +
        (-1) * Real.log (v (aeval (fun l => z l / z o) (aux_sym_9076 θ qs))) ≤
      (N : ℝ) * Real.log (numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ v (bv v)) +
        (Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) + Real.log (⨆ i, v (y i))) := by
    intro v
    have h := hloc v (bv v) (h_step_42149 v)
    have hM : max 1 (⨆ c : S, v (algebraMap k F c)) ≤ ⨆ i, v (y i) := by
      refine max_le (hy1 v) ?_
      rcases isEmpty_or_nonempty S with hS | hS
      · rw [Real.iSup_of_isEmpty]
        linarith [hy1 v]
      · exact ciSup_le fun c => le_ciSup_of_le (Set.finite_range _).bddAbove (some c) le_rfl
    have hc := log_le_lem_246 (a := if IsNonarchimedean v then 1 else (R : ℝ))
      (a' := if IsNonarchimedean v then 1 else max 1 (R : ℝ)) (by split_ifs <;> positivity)
      (by split_ifs <;> simp) (by split_ifs <;> simp) (le_max_left _ _) hM
    simp only at h ⊢
    linarith
  have h_step_19621 : (Function.support fun w : FinitePlace F =>
      (N : ℝ) *
        Real.log (numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ w.1 (bv w.1))).Finite :=
    (Set.finite_iUnion fun b => place_log_of_number_field_lem_9 (fun f : aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω)
      (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b => φ.val f.1)).subset fun w hw =>
        Set.mem_iUnion.mpr ⟨bv w.1, right_ne_zero_of_mul hw⟩
  have h_step_54472 : (Function.support fun w : FinitePlace F =>
      Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
        Real.log (⨆ i, w.1 (y i))).Finite := by
    refine (place_log_of_number_field_lem_9 y).subset fun w hw => ?_
    simpa [hnA w] using hw
  have key := place_sum_le_of_number_field_lem (fun l => z l / z o)
    (fun I => φ.val (aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I))
    (aeval (fun l => z l / z o) (aux_sym_9076 θ qs)) hx0 hγ ht (e : ℝ) (N : ℝ) (-1) _ _ h_step_28353 h_step_19621
    h_step_54472
  have h_step_45637 : ∀ v : AbsoluteValue F ℝ, Real.log (if IsNonarchimedean v then 1 else max 1 (R : ℝ)) ≤
      Real.log (max 1 (R : ℝ)) := fun v => by
    split_ifs
    · rw [Real.log_one]
      exact Real.log_nonneg (le_max_left _ _)
    · exact le_rfl
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((N : ℝ) * Real.log (numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) ≤
      N * ∑ w : InfinitePlace F, (w.mult : ℝ) *
          Real.log (numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ w.1 (bv w.1)) +
        finrank ℚ F * Real.log (max 1 (R : ℝ)) +
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (⨆ i, w.1 (y i)) := by
    have hd : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [← hd, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h0 : (0 : ℝ) ≤ w.mult := by positivity
    have := mul_le_mul_of_nonneg_left (h_step_45637 w.1) h0
    linarith
  have hfin : ∑ᶠ w : FinitePlace F,
      ((N : ℝ) * Real.log (numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ w.1 (bv w.1)) +
        (Real.log (if IsNonarchimedean w.1 then 1 else max 1 (R : ℝ)) +
          Real.log (⨆ i, w.1 (y i)))) =
      N * ∑ᶠ w : FinitePlace F,
          Real.log (numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ w.1 (bv w.1)) +
        ∑ᶠ w : FinitePlace F, Real.log (⨆ i, w.1 (y i)) := by
    simp only [hnA, ite_true, Real.log_one, zero_add]
    rw [finsum_add_distrib h_step_19621 (place_log_of_number_field_lem_9 y), mul_finsum]
  have hy := place_log_eq_of_number_field_lem_5 (x := y) fun h => one_ne_zero (congrFun h none)
  have h_step_44179 : 1 ≤ G^[11] aux_sym_5538.m := le_trans (by omega) (hG.aux_le_lem_9459 11 aux_sym_5538.m)
  have hyh : logHeight y ≤ ((S.card + 1) * G^[11] aux_sym_5538.m : ℕ) * finrank ℚ F := by
    have h := finrank_card_le_of_number_field_lem_4 (x := y) (g := G^[11] aux_sym_5538.m) fun c => by
      rcases c with _ | c
      · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.X_sub_C_ne_zero 1, by simp [y], ?_⟩
        have h2 : 2 ≤ 2 ^ G^[11] aux_sym_5538.m := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos h_step_44179)
        have h2' : ∑ k ∈ Finset.range (1 + 1),
            ((Polynomial.X - Polynomial.C 1 : Polynomial ℤ).coeff k).natAbs = 2 := by
          simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
        rw [Polynomial.natDegree_X_sub_C, h2']
        exact h2
      · obtain ⟨p, hp0, hpb, hpc⟩ := h_step_2369 c c.2
        refine poly_finset_ne_zero_of_mvpoly_lem hp0 hpb ?_
        have h := congrArg (algebraMap k F) hpc
        rw [map_zero, ← MvPolynomial.aeval_algebraMap_apply] at h
        exact h
    simpa [Fintype.card_option] using h
  have hgm : G g ≤ aux_sym_5538.m := aux_sym_5538.aux_sym_4744
  have aux_sym_3668 : g + 2 ≤ aux_sym_5538.m := (hG.aux_le_lem_2123 g).trans hgm
  have hcard : Fintype.card (aux_sym_4987 r B) ≤ G g := card_le_lem_349 hG h_step_15124.aux_le_lem_9187
  have aux_sym_7610 : Fintype.card (aux_sym_4987 r B) ≤ aux_sym_5538.m := hcard.trans hgm
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h_step_18230 :
      (N : ℝ) * (((Fintype.card (aux_sym_4987 r B) * (e + 2) : ℕ) : ℝ) / (auxDef_4349 G aux_sym_5538.m + 1)) ≤
        e / 2 := by
    have aux_sym_1276 : 2 * N * (Fintype.card (aux_sym_4987 r B) * (e + 2)) ≤ auxDef_4349 G aux_sym_5538.m := by
      have hmm : aux_sym_5538.m * aux_sym_5538.m ≤ G^[1] aux_sym_5538.m := hG.aux_sym_351 (i := 0) le_rfl le_rfl
      have h_step_242 : aux_sym_5538.m * (aux_sym_5538.m * aux_sym_5538.m) ≤ G^[2] aux_sym_5538.m := hG.aux_sym_351 (hG.aux_sym_582 1 _) hmm
      have hQ : 2 * (Fintype.card (aux_sym_4987 r B) * (e + 2)) ≤ G^[8] aux_sym_5538.m :=
        hG.up ((Nat.mul_le_mul (by omega) (Nat.mul_le_mul aux_sym_7610 (by omega))).trans h_step_242) (by norm_num)
      calc 2 * N * (Fintype.card (aux_sym_4987 r B) * (e + 2))
          = N * (2 * (Fintype.card (aux_sym_4987 r B) * (e + 2))) := by ring
        _ ≤ G^[9] aux_sym_5538.m := hG.aux_sym_351 hN hQ
        _ ≤ auxDef_4349 G aux_sym_5538.m := hG.aux_sym_3857 (by norm_num) le_rfl
    have hden : (0 : ℝ) < auxDef_4349 G aux_sym_5538.m + 1 := by positivity
    have h_step_46839 : ((2 * N * (Fintype.card (aux_sym_4987 r B) * (e + 2)) : ℕ) : ℝ) ≤
        auxDef_4349 G aux_sym_5538.m := by
      exact_mod_cast aux_sym_1276
    rw [← mul_div_assoc, div_le_iff₀ hden]
    push_cast at h_step_46839 ⊢
    nlinarith
  have hA : 2 * N ≤ G' g := by
    refine aux_le_lem_6785 aux_sym_5952 le_rfl hcard aux_sym_5538.aux_sym_2600 (hG.up (hG.aux_sym_351 (i := 8) ?_ ?_) (by norm_num))
    · exact (by omega : 2 ≤ aux_sym_5538.m + g).trans (hG.aux_sym_582 8 _)
    · exact hN.trans (hG.aux_sym_3857 le_rfl (Nat.le_add_right _ _))
  set d := finrank ℚ F with hd
  have hK : 2 * N * auxDef_1834 G aux_sym_5538.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] aux_sym_5538.m * d) ≤
      auxDef_4561 G' g d := by
    refine aux_le_lem_6785 aux_sym_5952 (Nat.le_add_right g d) hcard aux_sym_5538.aux_sym_2600 ?_
    set T := aux_sym_5538.m + (g + d) with hT
    have h_step_35827 : ∀ i x, x ≤ T → x ≤ G^[i] T := fun i x hx => hx.trans (hG.aux_sym_582 i T)
    have h_step_25893 : ∀ i, G^[i] aux_sym_5538.m ≤ G^[i] T := fun i => hG.aux_sym_3857 le_rfl (Nat.le_add_right _ _)
    have h_step_44630 : 2 ≤ T := by omega
    have hfc : auxDef_1834 G aux_sym_5538.m d ≤ G^[15] T :=
      hG.aux_sym_351 (h_step_35827 14 2 h_step_44630) (hG.aux_le_lem_6 (hG.aux_sym_266 (h_step_25893 12) (h_step_35827 12 d (by omega))))
    have h₁ : 2 * N * auxDef_1834 G aux_sym_5538.m d ≤ G^[17] T :=
      hG.aux_sym_351 (hG.aux_sym_351 (h_step_35827 15 2 h_step_44630) (hG.up (hN.trans (h_step_25893 8)) (by norm_num)))
        (hG.up hfc (by norm_num))
    have h₂ : 2 * (d * R) ≤ G^[17] T :=
      hG.up (hG.aux_sym_351 (h_step_35827 12 2 h_step_44630) (hG.aux_sym_351 (h_step_35827 11 d (by omega)) (hR.trans (h_step_25893 11))))
        (by norm_num)
    have h₃ : 2 * ((S.card + 1) * G^[11] aux_sym_5538.m * d) ≤ G^[17] T := by
      have hS1 : S.card + 1 ≤ G^[12] T := hG.aux_sym_266 (h_step_15706.trans (h_step_25893 11)) (h_step_35827 11 1 (by omega))
      have h_step_50624 : (S.card + 1) * G^[11] aux_sym_5538.m ≤ G^[13] T :=
        hG.aux_sym_351 hS1 (hG.up (h_step_25893 11) (by norm_num))
      exact hG.up (hG.aux_sym_351 (h_step_35827 14 2 h_step_44630) (hG.aux_sym_351 h_step_50624 (h_step_35827 13 d (by omega)))) (by norm_num)
    exact hG.up (hG.aux_sym_266 (hG.aux_sym_266 h₁ (hG.up h₂ (by norm_num))) (hG.up h₃ (by norm_num)))
      (by norm_num)
  have h_step_39941 : logHeight (fun l => z l / z o) = logHeight z := by
    rw [hxz, logHeight_smul_eq_logHeight z (inv_ne_zero ho)]
  have h_step_29846 := logHeight_nonneg (fun I => φ.val (aux_sym_5538.Z.aux_sym_14 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) I))
  have h_step_8519 := logHeight_nonneg z
  have hZC := le_of_number_field_lem_80 z (aeval z (aux_sym_9076 θ qs)) e
  have h_step_14704 := log_le_lem_384 F
  have h_step_12408 : (0 : ℝ) ≤ R := by positivity
  have hmax : max 1 (R : ℝ) ≤ 1 + R := max_le (by linarith) (by linarith)
  have h_step_33487 : Real.log (max 1 (R : ℝ)) ≤ R :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < max 1 (R : ℝ))).trans (by linarith)
  have aux_sym_4295 := key.trans (add_le_add hinf hfin.le)
  rw [h_step_39941] at aux_sym_4295
  have aux_sym_8200 := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h_step_12212 := mul_le_mul_of_nonneg_right h_step_18230 h_step_8519
  have h_step_3007 := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) h_step_29846
  have hdR := mul_le_mul_of_nonneg_left h_step_33487 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hA' : ((2 * N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hA
  have hK' : ((2 * N * auxDef_1834 G aux_sym_5538.m d + 2 * (d * R) + 2 * ((S.card + 1) * G^[11] aux_sym_5538.m * d) :
      ℕ) : ℝ) ≤ auxDef_4561 G' g d := by
    exact_mod_cast hK
  have hH : logHeight z ≤ e * logHeight z := le_mul_of_one_le_left h_step_8519 he1
  push_cast at hyh hA' hK' ⊢
  have h₁ := mul_le_mul_of_nonneg_right hA' hZC
  have h₂ := mul_le_mul_of_nonneg_right hK' (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h₃ := mul_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * (d * R) + 2 * ((S.card + 1) * G^[11] aux_sym_5538.m * d)) h_step_14704
  linarith

end AuxNs3019.AuxNs4389
