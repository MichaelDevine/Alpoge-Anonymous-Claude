import Mathlib
import Proofs.Measure.MeasurableMeasureIntegrable162
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)

open Metric

def auxDef_12012 {m : ℕ} (Q : aux_sym_5046 m ℝ) (v : Fin m → ℝ) : ℝ := v ⬝ᵥ Q *ᵥ v
def auxDef_5773 {m : ℕ} (a : Fin m → ℤ) : Fin m → ℝ := fun k => (a k : ℝ)
def auxDef_9193 {m : ℕ} (P : aux_sym_5046 m ℤ) (i : Fin m) : Fin m → ℤ := fun k => P k i
def auxDef_7060 {m : ℕ} (P : aux_sym_5046 m ℤ) : aux_sym_5046 m ℝ := P.map (Int.cast : ℤ → ℝ)

theorem aux_eq_lem_4741 {m : ℕ} (P : aux_sym_5046 m ℤ) (a : Fin m → ℤ) :
    auxDef_5773 (P *ᵥ a) = auxDef_7060 P *ᵥ auxDef_5773 a := by
  ext k
  simp [auxDef_5773, auxDef_7060, Matrix.mulVec, dotProduct]

theorem aux_eq_lem_15206 {m : ℕ} (Q A : aux_sym_5046 m ℝ) (v : Fin m → ℝ) :
    auxDef_12012 (Aᵀ * Q * A) v = auxDef_12012 Q (A *ᵥ v) := by
  simp only [auxDef_12012, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem aux_eq_lem_12536 {m : ℕ} (A B : aux_sym_5046 m ℤ) (j : Fin m) : auxDef_9193 (A * B) j = A *ᵥ auxDef_9193 B j := by
  ext k
  simp [auxDef_9193, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem aux_sym_516 {m : ℕ} (P : aux_sym_5527 m) : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit

theorem det_eq_lem_7 {m : ℕ} (P : aux_sym_5046 m ℤ) : (auxDef_7060 P).det = ((P.det : ℤ) : ℝ) := by
  have h := (Int.castRingHom ℝ).map_det P
  simpa [auxDef_7060] using h.symm

theorem det_eq_lem_9 {m : ℕ} (P : aux_sym_5527 m) : (auxDef_7060 P.1).det ^ 2 = 1 := by
  rw [det_eq_lem_7]
  rcases Int.isUnit_iff.mp (aux_sym_516 P) with h1 | h1 <;> simp [h1]

theorem det_eq_of_matrix_lem_14 {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h : ∀ i : Fin m, M i.succ 0 = 0) : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

theorem sum_eq_lem_198 {m : ℕ} (Q : aux_sym_5046 m ℝ) : auxDef_12012 Q = fun v => ∑ i, v i * ∑ j, Q i j * v j := by
  funext v
  simp [auxDef_12012, dotProduct, Matrix.mulVec]

theorem norm_le_lem_92 {m : ℕ} (Q : aux_sym_5046 m ℝ) (hQ : Q.PosDef) :
    ∃ c > 0, ∀ v : Fin m → ℝ, c * ‖v‖ ^ 2 ≤ auxDef_12012 Q v := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    simp [this, auxDef_12012]
  · have hcont : Continuous (auxDef_12012 Q) := by
      rw [sum_eq_lem_198]
      fun_prop
    have hsne : (sphere (0 : Fin m → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu, aux_sym_2099⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hsne hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu
      simp at hu
    have hpos : 0 < auxDef_12012 Q u := by
      have := hQ.dotProduct_mulVec_pos hu0
      simpa [auxDef_12012] using this
    refine ⟨auxDef_12012 Q u, hpos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | aux_sym_6589
    · simp [auxDef_12012]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr aux_sym_6589
      set w := ‖v‖⁻¹ • v with h_step_1823
      have hw : w ∈ sphere (0 : Fin m → ℝ) 1 := by
        simp [w, norm_smul, hn.ne']
      have h1 : auxDef_12012 Q u ≤ auxDef_12012 Q w := aux_sym_2099 hw
      have hvw : v = ‖v‖ • w := by simp [w, smul_smul, hn.ne']
      have h2 : auxDef_12012 Q v = ‖v‖ ^ 2 * auxDef_12012 Q w := by
        conv_lhs => rw [hvw]
        simp only [auxDef_12012, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)]

theorem aux_le_lem_2563 {m : ℕ} (Q : aux_sym_5046 m ℝ) (hQ : Q.PosDef) (R : ℝ) :
    {a : Fin m → ℤ | auxDef_12012 Q (auxDef_5773 a) ≤ R}.Finite := by
  obtain ⟨c, hc, aux_sym_8282⟩ := norm_le_lem_92 Q hQ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (|R| / c))
  apply (Set.finite_Icc (fun _ : Fin m => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro a ha
  have ha' : auxDef_12012 Q (auxDef_5773 a) ≤ R := ha
  have hn : ‖auxDef_5773 a‖ ≤ N := by
    have h1 : c * ‖auxDef_5773 a‖ ^ 2 ≤ |R| := (aux_sym_8282 _).trans (ha'.trans (le_abs_self R))
    have h2 : ‖auxDef_5773 a‖ ^ 2 ≤ |R| / c := by
      rw [le_div_iff₀ hc]
      linarith
    have h3 : ‖auxDef_5773 a‖ ≤ Real.sqrt (|R| / c) := Real.le_sqrt_of_sq_le h2
    linarith
  have hk : ∀ k, |(a k : ℝ)| ≤ N := fun k => by
    have := (norm_le_pi_norm (auxDef_5773 a) k).trans hn
    simpa [auxDef_5773, Real.norm_eq_abs] using this
  rw [Set.mem_Icc]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := (abs_le.mp (hk k)).1
    exact_mod_cast this
  · have := (abs_le.mp (hk k)).2
    exact_mod_cast this

theorem aux_le_lem_9670 {m : ℕ} (Q : aux_sym_5046 (m + 1) ℝ) (hQ : Q.PosDef) : ∃ P₀ : aux_sym_5527 (m + 1), ∀ P : aux_sym_5527 (m + 1), ∀ i,
    auxDef_12012 Q (auxDef_5773 (auxDef_9193 P₀.1 0)) ≤ auxDef_12012 Q (auxDef_5773 (auxDef_9193 P.1 i)) := by
  let f : (Fin (m + 1) → ℤ) → ℝ := fun a => auxDef_12012 Q (auxDef_5773 a)
  let R := f (auxDef_9193 (1 : aux_sym_5527 (m + 1)).1 0)
  let T : Set (Fin (m + 1) → ℤ) := {a | f a ≤ R} ∩ {a | ∃ P : aux_sym_5527 (m + 1), ∃ i, auxDef_9193 P.1 i = a}
  have hT : T.Finite := (aux_le_lem_2563 Q hQ R).subset Set.inter_subset_left
  have aux_sym_8036 : T.Nonempty := ⟨auxDef_9193 (1 : aux_sym_5527 (m + 1)).1 0, show f _ ≤ R from le_refl _, 1, 0, rfl⟩
  obtain ⟨a, ⟨h_step_19706, P₁, i₁, hP₁⟩, aux_sym_2099⟩ := Set.exists_min_image T f hT aux_sym_8036
  let σ := Equiv.swap (0 : Fin (m + 1)) i₁
  have hd : IsUnit (P₁.1.submatrix id σ).det := by
    rw [Matrix.det_permute']
    exact (Units.isUnit _).mul (aux_sym_516 P₁)
  refine ⟨Matrix.nonsingInvUnit _ hd, fun P i => ?_⟩
  have hc : auxDef_9193 (Matrix.nonsingInvUnit _ hd).1 0 = a := by
    rw [← hP₁]
    ext k
    simp [auxDef_9193, Matrix.nonsingInvUnit, σ]
  rw [hc]
  by_cases h : f (auxDef_9193 P.1 i) ≤ R
  · exact aux_sym_2099 _ ⟨h, P, i, rfl⟩
  · push_neg at h
    exact h_step_19706.trans h.le

theorem det_prod_le_lem : ∀ m : ℕ, ∀ Q : aux_sym_5046 m ℝ, Q.PosDef →
    ∃ P : aux_sym_5527 m, ∏ i, auxDef_12012 Q (auxDef_5773 (auxDef_9193 P.1 i)) ≤ 2 ^ (m * m) * Q.det := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨1, by simp⟩
  | succ m ih =>
    intro Q hQ
    obtain ⟨P₀, hP₀⟩ := aux_le_lem_9670 Q hQ
    set A := auxDef_7060 P₀.1 with hA
    have h_step_1139 : IsUnit A.det := by
      rw [hA, det_eq_lem_7]
      rcases Int.isUnit_iff.mp (aux_sym_516 P₀) with h1 | h1 <;> simp [h1]
    have h_step_21198 : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr h_step_1139)
    set Q₁ := Aᵀ * Q * A with hQ₁
    have h_step_54037 : Q₁.PosDef := by
      have := hQ.conjTranspose_mul_mul_same h_step_21198
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hsym : ∀ i j, Q₁ i j = Q₁ j i := fun i j => by
      have := h_step_54037.isHermitian.apply i j
      simpa using this.symm
    have h_step_2884 : ∀ v, v ≠ 0 → 0 < auxDef_12012 Q₁ v := fun v aux_sym_6589 => by
      have := h_step_54037.dotProduct_mulVec_pos aux_sym_6589
      simpa [auxDef_12012] using this
    have h_step_49784 : ∀ v, 0 ≤ auxDef_12012 Q₁ v := fun v => by
      have := h_step_54037.posSemidef.dotProduct_mulVec_nonneg v
      simpa [auxDef_12012] using this
    set l := Q₁ 0 0 with hl
    have h_step_25495 : l = auxDef_12012 Q (auxDef_5773 (auxDef_9193 P₀.1 0)) := by
      have e0 : auxDef_5773 (auxDef_9193 P₀.1 0) = A *ᵥ Pi.single 0 1 := by
        ext k
        simp [auxDef_5773, auxDef_9193, A, auxDef_7060]
      rw [e0, ← aux_eq_lem_15206]
      simp [auxDef_12012, Q₁, l]
    have h_step_21294 : 0 < l := h_step_54037.diag_pos
    set Q' : aux_sym_5046 m ℝ := Matrix.of fun i j => Q₁ i.succ j.succ - Q₁ i.succ 0 * Q₁ 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q₁ 0 j.succ * w j) / l with hβ
    have aux_sym_8526 : ∀ (t : ℝ) (w : Fin m → ℝ), auxDef_12012 Q₁ (Fin.cons t w) = l * (t + β w) ^ 2 + auxDef_12012 Q' w := by
      intro t w
      set S := ∑ j, Q₁ 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q₁ i.succ 0 * t + ∑ j, Q₁ i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j - S * S / l := by
        have aux_sym_7472 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q₁ i.succ j.succ * w j - (Q₁ 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q₁ i.succ j.succ * w j - Q₁ i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [aux_sym_7472, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [auxDef_12012, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have h_step_49579 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have h_step_50417 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos h_step_49579 fun w hw => ?_
      have aux_sym_8036 : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := h_step_2884 _ aux_sym_8036
      rw [aux_sym_8526] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [auxDef_12012] using h1
    have h_step_51601 : ∀ v, 0 ≤ auxDef_12012 Q' v := fun v => by
      have := h_step_50417.posSemidef.dotProduct_mulVec_nonneg v
      simpa [auxDef_12012] using this
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    have aux_sym_6395 : Q.det = l * Q'.det := by
      have h_step_11282 : Q₁.det = Q.det := by
        have hsq := det_eq_lem_9 P₀
        rw [← hA] at hsq
        rw [hQ₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        calc A.det * Q.det * A.det = Q.det * A.det ^ 2 := by ring
          _ = Q.det := by rw [hsq, mul_one]
      let E : aux_sym_5046 (m + 1) ℝ := Matrix.of fun i j =>
        if j = 0 then (if i = 0 then 1 else -(Q₁ i 0 / l)) else (if i = j then 1 else 0)
      have hE : E.det = 1 := by
        rw [← Matrix.det_transpose, det_eq_of_matrix_lem_14 _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
        have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
          ext i j
          simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
        rw [hsub]
        simp [E]
      have h_step_4984 : (E * Q₁).det = l * Q'.det := by
        rw [det_eq_of_matrix_lem_14]
        · congr 1
          · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
          · congr 1
            ext i j
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
            ring
        · intro i
          simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
          field_simp
          ring
      rw [← h_step_11282, ← h_step_4984, Matrix.det_mul E Q₁, hE, one_mul]
    obtain ⟨P', hP'⟩ := ih Q' h_step_50417
    set r : Fin m → ℤ := fun j => round (-(β (auxDef_5773 (auxDef_9193 P'.1 j)))) with hr
    let B : aux_sym_5046 (m + 1) ℤ := Matrix.of (Fin.cons (Fin.cons 1 r) (fun i => Fin.cons 0 (P'.1 i)))
    have h_step_14542 : IsUnit B.det := by
      rw [det_eq_of_matrix_lem_14 B (fun i => by simp [B])]
      have hsub : B.submatrix Fin.succ Fin.succ = P'.1 := by
        ext i j
        simp [B]
      rw [hsub]
      simpa [B] using aux_sym_516 P'
    let aux_sym_5777 : aux_sym_5527 (m + 1) := Matrix.nonsingInvUnit B h_step_14542
    refine ⟨P₀ * aux_sym_5777, ?_⟩
    have hcol : ∀ j, auxDef_12012 Q (auxDef_5773 (auxDef_9193 (P₀ * aux_sym_5777).1 j)) = auxDef_12012 Q₁ (auxDef_5773 (auxDef_9193 B j)) := by
      intro j
      show auxDef_12012 Q (auxDef_5773 (auxDef_9193 (P₀.1 * B) j)) = _
      rw [aux_eq_lem_12536, aux_eq_lem_4741, hQ₁, aux_eq_lem_15206]
    have aux_sym_8976 : ∀ j, l ≤ auxDef_12012 Q₁ (auxDef_5773 (auxDef_9193 B j)) := fun j => by
      rw [← hcol, h_step_25495]
      exact hP₀ _ j
    have hc0 : auxDef_12012 Q₁ (auxDef_5773 (auxDef_9193 B 0)) = l := by
      have e : auxDef_5773 (auxDef_9193 B 0) = Fin.cons (1 : ℝ) 0 := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, auxDef_5773, auxDef_9193]
      rw [e, aux_sym_8526]
      simp [hβ, auxDef_12012]
    have hcs : ∀ j, auxDef_12012 Q₁ (auxDef_5773 (auxDef_9193 B j.succ)) =
        l * ((r j : ℝ) + β (auxDef_5773 (auxDef_9193 P'.1 j))) ^ 2 + auxDef_12012 Q' (auxDef_5773 (auxDef_9193 P'.1 j)) := by
      intro j
      have e : auxDef_5773 (auxDef_9193 B j.succ) = Fin.cons (r j : ℝ) (auxDef_5773 (auxDef_9193 P'.1 j)) := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, auxDef_5773, auxDef_9193]
      rw [e, aux_sym_8526]
    have hb : ∀ j, auxDef_12012 Q₁ (auxDef_5773 (auxDef_9193 B j.succ)) ≤ 2 * auxDef_12012 Q' (auxDef_5773 (auxDef_9193 P'.1 j)) := by
      intro j
      have hs : |(r j : ℝ) + β (auxDef_5773 (auxDef_9193 P'.1 j))| ≤ 1 / 2 := by
        have := abs_sub_round (-(β (auxDef_5773 (auxDef_9193 P'.1 j))))
        rw [abs_sub_comm] at this
        simpa [hr, sub_neg_eq_add] using this
      have h_step_6837 : ((r j : ℝ) + β (auxDef_5773 (auxDef_9193 P'.1 j))) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hs
        nlinarith
      have h1 := aux_sym_8976 j.succ
      have h2 := hcs j
      have h3 := mul_le_mul_of_nonneg_left h_step_6837 h_step_21294.le
      have h4 := h_step_51601 (auxDef_5773 (auxDef_9193 P'.1 j))
      linarith
    rw [Fin.prod_univ_succ]
    simp only [hcol]
    rw [hc0]
    have aux_sym_5406 : (2 : ℝ) ^ m * 2 ^ (m * m) ≤ 2 ^ ((m + 1) * (m + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h_step_4178 := h_step_50417.det_pos
    calc l * ∏ j : Fin m, auxDef_12012 Q₁ (auxDef_5773 (auxDef_9193 B j.succ))
        ≤ l * ∏ j : Fin m, (2 * auxDef_12012 Q' (auxDef_5773 (auxDef_9193 P'.1 j))) := by
          apply mul_le_mul_of_nonneg_left _ h_step_21294.le
          exact Finset.prod_le_prod₀ (fun j _ => h_step_49784 _) (fun j _ => hb j)
      _ = l * (2 ^ m * ∏ j : Fin m, auxDef_12012 Q' (auxDef_5773 (auxDef_9193 P'.1 j))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ l * (2 ^ m * (2 ^ (m * m) * Q'.det)) := by gcongr
      _ = (2 ^ m * 2 ^ (m * m)) * (l * Q'.det) := by ring
      _ ≤ 2 ^ ((m + 1) * (m + 1)) * (l * Q'.det) := by gcongr
      _ = 2 ^ ((m + 1) * (m + 1)) * Q.det := by rw [aux_sym_6395]

theorem aux_lt_lem_760 (D : AuxStruct54) (hS : auxDef_194 D) : 0 < D.n := by
  rcases Nat.eq_zero_or_pos D.n with h | h
  · exfalso
    apply hS.1
    funext i
    have := i.2
    exact absurd this (by omega)
  · exact h

theorem aux_lem_5313 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : (D.aux_sym_6532 y).PosDef := by
  have h1 : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset (aux_sym_8060 D.L) D.y₀ hy
  simp only [aux_sym_8060, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem det_eq_lem_80 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) :
    (D.aux_sym_6532 y).det = |(((aux_sym_9261 D.L ℤ).det : ℤ) : ℝ)| := by
  have hpos := (aux_lem_5313 D hy).det_pos
  have h1 : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset (aux_sym_8060 D.L) D.y₀ hy
  simp only [aux_sym_8060, Set.mem_ofPred_eq] at h1
  obtain ⟨h3, -⟩ := h1
  set A := ad D.L ℝ y with hA
  have aux_sym_9466 : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  have hT : (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 := by
    calc (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
          module
      _ = 1 := by rw [aux_sym_9466, add_neg_cancel, smul_zero, add_zero]
  have h_step_53920 : (1 + (2 : ℝ) • A ^ 2).det * (1 + (2 : ℝ) • A ^ 2).det = 1 := by
    rw [← Matrix.det_mul, hT, Matrix.det_one]
  have h_step_31460 : |(1 + (2 : ℝ) • A ^ 2).det| = 1 := by
    have h := abs_mul_abs_self (1 + (2 : ℝ) • A ^ 2).det
    rw [h_step_53920] at h
    rcases mul_self_eq_one_iff.mp h with h' | h'
    · exact h'
    · have := abs_nonneg (1 + (2 : ℝ) • A ^ 2).det
      linarith
  have hK : aux_sym_9261 D.L ℝ = auxDef_7060 (aux_sym_9261 D.L ℤ) := by
    ext i j
    simp [aux_sym_9261, auxDef_7060]
  rw [← abs_of_pos hpos]
  show |(-(aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • A ^ 2))).det| = _
  rw [Matrix.det_neg, Matrix.det_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, h_step_31460,
    mul_one, hK, det_eq_lem_7]

theorem prod_le_lem_29 {n : ℕ} (f : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (hf : ∀ i, μ ≤ f i) (j : Fin n) :
    f j * μ ^ (n - 1) ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  apply mul_le_mul_of_nonneg_left _ (hμ.le.trans (hf j))
  have hc : (Finset.univ.erase j).card = n - 1 := by simp [Finset.card_erase_of_mem]
  calc μ ^ (n - 1) = ∏ _i ∈ Finset.univ.erase j, μ := by rw [Finset.prod_const, hc]
    _ ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.prod_le_prod₀ (fun i _ => hμ.le) (fun i _ => hf i)

theorem aux_eq_lem_7788 {m : ℕ} (a : Fin m → ℤ) : aux_sym_8218 (aux_sym_7755 a) = auxDef_5773 a := by
  ext k
  simp [aux_sym_8218, aux_sym_7755, auxDef_5773]

theorem le_of_det_lem_10 (N : ℕ) (D : AuxStruct54) (X : ℕ) (hn : D.n ≤ N) (hS : auxDef_194 D) (hX : |(aux_sym_9261 D.L ℤ).det| ≤ X)
    (Z : ℕ) (y : aux_sym_3583 D.n ℝ) (hT : AuxNs5263 D Z y) :
      ∃ P : aux_sym_5527 D.n, ∀ i, aux_sym_8639 D y (aux_sym_8218 (aux_sym_7755 (P.1ᵀ i))) ≤ (X + Z + 2) ^ (N * N + N + 1) := by
  obtain ⟨hy, h_step_7003⟩ := hT
  have hQ := aux_lem_5313 D hy
  obtain ⟨P, hP⟩ := det_prod_le_lem D.n (D.aux_sym_6532 y) hQ
  refine ⟨P, fun i => ?_⟩
  have hnpos := aux_lt_lem_760 D hS
  have e : ∀ i, aux_sym_8639 D y (aux_sym_8218 (aux_sym_7755 (P.1ᵀ i))) = auxDef_12012 (D.aux_sym_6532 y) (auxDef_5773 (auxDef_9193 P.1 i)) := by
    intro i
    rw [aux_eq_lem_7788]
    rfl
  have h_step_14893 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * auxDef_12012 (D.aux_sym_6532 y) (auxDef_5773 a) := by
    intro a ha
    have := h_step_7003 a ha
    rw [aux_eq_lem_7788] at this
    exact this
  have aux_sym_5944 : (1 : ℝ) ≤ Z := by
    have aux_sym_8036 : (Pi.single (⟨0, hnpos⟩ : Fin D.n) (1 : ℤ) : Fin D.n → ℤ) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hnpos⟩
      simp at this
    have h1 := h_step_14893 _ aux_sym_8036
    rcases Nat.eq_zero_or_pos Z with hz | hz
    · rw [hz] at h1
      simp at h1
      linarith
    · exact_mod_cast hz
  have h_step_13827 : (0 : ℝ) < Z := by linarith
  have hcol : ∀ i, auxDef_9193 P.1 i ≠ 0 := by
    intro i h
    have hc : auxDef_9193 P.1 i = P.1 *ᵥ Pi.single i 1 := by
      ext k
      simp [auxDef_9193, Matrix.mulVec_single_one]
    have h2 : (P⁻¹).1 *ᵥ (P.1 *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hc, h, Matrix.mulVec_zero] at h2
    have := congrFun h2 i
    simp at this
  have aux_sym_8976 : ∀ i, 1 / (Z : ℝ) ≤ auxDef_12012 (D.aux_sym_6532 y) (auxDef_5773 (auxDef_9193 P.1 i)) := by
    intro i
    rw [div_le_iff₀ h_step_13827]
    have := h_step_14893 _ (hcol i)
    linarith
  have aux_sym_6395 : (D.aux_sym_6532 y).det ≤ X := by
    rw [det_eq_lem_80 D hy]
    have : |(((aux_sym_9261 D.L ℤ).det : ℤ) : ℝ)| = ((|(aux_sym_9261 D.L ℤ).det| : ℤ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hX
  have hb := (prod_le_lem_29 _ (by positivity) aux_sym_8976 i).trans
    (hP.trans (mul_le_mul_of_nonneg_left aux_sym_6395 (by positivity)))
  rw [e]
  set q := auxDef_12012 (D.aux_sym_6532 y) (auxDef_5773 (auxDef_9193 P.1 i))
  set n := D.n
  have hq : q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := by
    have h_step_2415 : (0 : ℝ) < (Z : ℝ) ^ (n - 1) := by positivity
    rw [one_div, inv_pow] at hb
    have := mul_le_mul_of_nonneg_right hb h_step_2415.le
    rwa [mul_assoc, inv_mul_cancel₀ h_step_2415.ne', mul_one] at this
  set b : ℝ := X + Z + 2
  have h_step_54353 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_step_1054 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h_step_42629 : (X : ℝ) ≤ b := by show (X : ℝ) ≤ X + Z + 2; linarith
  have h_step_2853 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  calc q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := hq
    _ ≤ b ^ (n * n) * b ^ 1 * b ^ (n - 1) := by gcongr; rw [pow_one]; exact h_step_42629
    _ = b ^ (n * n + 1 + (n - 1)) := by rw [pow_add, pow_add]
    _ ≤ b ^ (N * N + N + 1) := by
        apply pow_le_pow_right₀ h1b
        have : n * n ≤ N * N := Nat.mul_le_mul hn hn
        omega

theorem det_le_lem_5 (N : ℕ) : ∃ c : ℕ, ∀ (D : AuxStruct54) (X : ℕ), D.n ≤ N → auxDef_194 D → |(aux_sym_9261 D.L ℤ).det| ≤ X →
    ∀ (Z : ℕ) (y : aux_sym_3583 D.n ℝ), AuxNs5263 D Z y →
      ∃ P : aux_sym_5527 D.n, ∀ i, aux_sym_8639 D y (aux_sym_8218 (aux_sym_7755 (P.1ᵀ i))) ≤ (X + Z + 2) ^ c :=
  ⟨N * N + N + 1, fun D X hn hS hX Z y hT => le_of_det_lem_10 N D X hn hS hX Z y hT⟩

def auxDef_2347 (D : AuxStruct54) (i : Fin D.n) : aux_sym_5046 D.n ℝ := (D.L.c i).map (Int.cast : ℤ → ℝ)
def auxDef_6639 (D : AuxStruct54) (a b : aux_sym_3583 D.n ℝ) : ℝ := a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ b

theorem sum_eq_lem_748 (D : AuxStruct54) (x : aux_sym_3583 D.n ℝ) : ad D.L ℝ x = ∑ i, x i • auxDef_2347 D i := rfl

theorem sum_eq_lem_744 (D : AuxStruct54) (i j : Fin D.n) :
    auxDef_2347 D i * auxDef_2347 D j - auxDef_2347 D j * auxDef_2347 D i = ∑ k, ((D.L.c i k j : ℤ) : ℝ) • auxDef_2347 D k := by
  ext p q
  have h := congrFun (congrFun (D.L.jac i j) p) q
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [auxDef_2347, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact_mod_cast h

theorem aux_eq_lem_3773 (D : AuxStruct54) (v w : aux_sym_3583 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ v *ᵥ w) = ad D.L ℝ v * ad D.L ℝ w - ad D.L ℝ w * ad D.L ℝ v := by
  have e1 : ad D.L ℝ v * ad D.L ℝ w = ∑ i, ∑ j, (v i * w j) • (auxDef_2347 D i * auxDef_2347 D j) := by
    rw [sum_eq_lem_748, sum_eq_lem_748, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have e2 : ad D.L ℝ w * ad D.L ℝ v = ∑ i, ∑ j, (v i * w j) • (auxDef_2347 D j * auxDef_2347 D i) := by
    rw [sum_eq_lem_748, sum_eq_lem_748, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (w _) (v _)]
  have aux_sym_7858 : ∑ i, ∑ j, (v i * w j) • (auxDef_2347 D i * auxDef_2347 D j - auxDef_2347 D j * auxDef_2347 D i) =
      ∑ k, (∑ i, ∑ j, v i * w j * (D.L.c i k j : ℝ)) • auxDef_2347 D k := by
    simp only [sum_eq_lem_744, Finset.smul_sum, smul_smul, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  rw [aux_sym_7858, sum_eq_lem_748]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, sum_eq_lem_748, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, auxDef_2347,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem trace_eq_lem_81 (D : AuxStruct54) (a b : aux_sym_3583 D.n ℝ) : auxDef_6639 D a b = (ad D.L ℝ a * ad D.L ℝ b).trace := by
  rw [sum_eq_lem_748, sum_eq_lem_748, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [auxDef_6639, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (aux_sym_9261 D.L ℝ) i j = (auxDef_2347 D i * auxDef_2347 D j).trace := by
    simp only [aux_sym_9261, Matrix.of_apply, auxDef_2347, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [this]
  ring

theorem aux_eq_lem_16024 (D : AuxStruct54) (a b : aux_sym_3583 D.n ℝ) : auxDef_6639 D a b = auxDef_6639 D b a := by
  rw [trace_eq_lem_81, trace_eq_lem_81, Matrix.trace_mul_comm]

theorem aux_eq_lem_8392 (D : AuxStruct54) (v a b : aux_sym_3583 D.n ℝ) :
    auxDef_6639 D (ad D.L ℝ v *ᵥ a) b = -auxDef_6639 D a (ad D.L ℝ v *ᵥ b) := by
  rw [trace_eq_lem_81, trace_eq_lem_81, aux_eq_lem_3773, aux_eq_lem_3773]
  simp only [sub_mul, mul_sub, Matrix.trace_sub]
  have h1 := Matrix.trace_mul_cycle (ad D.L ℝ a) (ad D.L ℝ b) (ad D.L ℝ v)
  simp only [mul_assoc] at h1 ⊢
  rw [← h1]
  ring

theorem aux_eq_lem_8479 (D : AuxStruct54) (x z : aux_sym_3583 D.n ℝ) : ad D.L ℝ (x + z) = ad D.L ℝ x + ad D.L ℝ z := by
  simp only [sum_eq_lem_748, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem aux_eq_lem_7378 (D : AuxStruct54) (x z : aux_sym_3583 D.n ℝ) : ad D.L ℝ (x - z) = ad D.L ℝ x - ad D.L ℝ z := by
  simp only [sum_eq_lem_748, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem aux_eq_lem_12400 (D : AuxStruct54) (x z : aux_sym_3583 D.n ℝ) : ad D.L ℝ x *ᵥ z = -(ad D.L ℝ z *ᵥ x) := by
  ext k
  simp only [sum_eq_lem_748, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, auxDef_2347, Matrix.map_apply,
    smul_eq_mul, Pi.neg_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.L.alt j i k]
  push_cast
  ring

theorem aux_eq_lem_6198 (D : AuxStruct54) (y u w : aux_sym_3583 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ w + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ w) := by
  rw [aux_eq_lem_3773, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

def auxDef_7410 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2

theorem aux_eq_lem_6859 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := by
  have h1 : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset (aux_sym_8060 D.L) D.y₀ hy
  simp only [aux_sym_8060, Set.mem_ofPred_eq] at h1
  exact h1.1

theorem aux_eq_lem_1325 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : auxDef_7410 D y * auxDef_7410 D y = 1 := by
  have h3 := aux_eq_lem_6859 D hy
  set A := ad D.L ℝ y
  have aux_sym_9466 : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  calc auxDef_7410 D y * auxDef_7410 D y = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
        simp only [auxDef_7410, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
        module
    _ = 1 := by rw [aux_sym_9466, add_neg_cancel, smul_zero, add_zero]

theorem aux_eq_lem_3550 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : D.aux_sym_6532 y = -(aux_sym_9261 D.L ℝ * auxDef_7410 D y) := rfl

theorem aux_eq_lem_324 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ v)) = -(ad D.L ℝ y *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← aux_eq_lem_6859 D hy]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem aux_eq_lem_9154 (D : AuxStruct54) (x : aux_sym_3583 D.n ℝ) : ad D.L ℝ (-x) = -ad D.L ℝ x := by
  simp only [sum_eq_lem_748, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem aux_eq_lem_9028 (D : AuxStruct54) (t : ℝ) (x : aux_sym_3583 D.n ℝ) : ad D.L ℝ (t • x) = t • ad D.L ℝ x := by
  simp only [sum_eq_lem_748, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem aux_eq_zero_lem_1762 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (u w : aux_sym_3583 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) = 0 := by
  have d : ∀ a b, ad D.L ℝ y *ᵥ (ad D.L ℝ a *ᵥ b) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ a) *ᵥ b + ad D.L ℝ a *ᵥ (ad D.L ℝ y *ᵥ b) := fun a b => aux_eq_lem_6198 D y a b
  have aux_sym_10146 := aux_eq_lem_324 D hy
  have e1 := d u w
  have e2 := d (ad D.L ℝ y *ᵥ u) w
  have aux_sym_7858 := d u (ad D.L ℝ y *ᵥ w)
  have aux_sym_755 := d (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) w
  have aux_sym_6595 := d (ad D.L ℝ y *ᵥ u) (ad D.L ℝ y *ᵥ w)
  have aux_sym_8197 := d u (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  have h_step_41257 : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [e1, Matrix.mulVec_add, e2, aux_sym_7858]
    module
  have h_step_13745 : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w))) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u))) *ᵥ w
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w))
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) := by
    rw [h_step_41257, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, aux_sym_755, aux_sym_6595, aux_sym_8197]
    module
  have h := aux_sym_10146 (ad D.L ℝ u *ᵥ w)
  rw [h_step_13745, e1, aux_sym_10146 u, aux_sym_10146 w, aux_eq_lem_9154, Matrix.neg_mulVec, Matrix.mulVec_neg] at h
  have h3 : (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) = 0 := by
    linear_combination (norm := module) h
  have h_step_54981 := congrArg (fun z => (3 : ℝ)⁻¹ • z) h3
  simpa [smul_smul] using h_step_54981

theorem aux_lem_26389 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (u w : aux_sym_3583 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  have h := aux_eq_zero_lem_1762 D hy (ad D.L ℝ y *ᵥ u) w
  rw [aux_eq_lem_324 D hy, aux_eq_lem_9154, Matrix.neg_mulVec] at h
  linear_combination (norm := module) -h

theorem aux_eq_lem_6799 {m : ℕ} (t : ℝ) (M : aux_sym_5046 m ℝ) (v : Fin m → ℝ) : (t • M) *ᵥ v = t • (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aux_eq_lem_15891 (D : AuxStruct54) (y z : aux_sym_3583 D.n ℝ) :
    auxDef_7410 D y *ᵥ z = z + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ z)) := by
  rw [auxDef_7410, Matrix.add_mulVec, Matrix.one_mulVec, aux_eq_lem_6799, pow_two, ← Matrix.mulVec_mulVec]

theorem aux_lem_7706 (D : AuxStruct54) (y u w : aux_sym_3583 D.n ℝ) : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
      + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  rw [aux_eq_lem_6198 D y u w, Matrix.mulVec_add, aux_eq_lem_6198 D y (ad D.L ℝ y *ᵥ u) w, aux_eq_lem_6198 D y u (ad D.L ℝ y *ᵥ w)]
  module

theorem aux_eq_lem_3368 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (u w : aux_sym_3583 D.n ℝ) :
    auxDef_7410 D y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (auxDef_7410 D y *ᵥ u) *ᵥ (auxDef_7410 D y *ᵥ w) := by
  rw [aux_eq_lem_15891, aux_eq_lem_15891, aux_eq_lem_15891, aux_lem_7706, aux_eq_lem_8479, aux_eq_lem_9028, Matrix.add_mulVec, aux_eq_lem_6799, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← aux_lem_26389 D hy]
  module

theorem aux_eq_lem_11159 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) :
    ad D.L ℝ (auxDef_7410 D y *ᵥ v) = auxDef_7410 D y * ad D.L ℝ v * auxDef_7410 D y := by
  have H : ∀ w, (auxDef_7410 D y * ad D.L ℝ v * auxDef_7410 D y) *ᵥ w = ad D.L ℝ (auxDef_7410 D y *ᵥ v) *ᵥ w := by
    intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, aux_eq_lem_3368 D hy, Matrix.mulVec_mulVec w (auxDef_7410 D y) (auxDef_7410 D y),
      aux_eq_lem_1325 D hy, Matrix.one_mulVec]
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this.symm

theorem aux_eq_lem_3392 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (a b : aux_sym_3583 D.n ℝ) :
    auxDef_6639 D (auxDef_7410 D y *ᵥ a) (auxDef_7410 D y *ᵥ b) = auxDef_6639 D a b := by
  rw [trace_eq_lem_81, trace_eq_lem_81, aux_eq_lem_11159 D hy, aux_eq_lem_11159 D hy]
  have hθ := aux_eq_lem_1325 D hy
  set θ := auxDef_7410 D y
  have e : θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by
    calc θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * ad D.L ℝ a * (θ * θ) * ad D.L ℝ b * θ := by
          simp only [mul_assoc]
      _ = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by rw [hθ, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hθ, one_mul]

def auxDef_9230 (D : AuxStruct54) (y a b : aux_sym_3583 D.n ℝ) : ℝ := a ⬝ᵥ D.aux_sym_6532 y *ᵥ b

theorem aux_eq_lem_2570 (D : AuxStruct54) (y a b : aux_sym_3583 D.n ℝ) : auxDef_9230 D y a b = -auxDef_6639 D a (auxDef_7410 D y *ᵥ b) := by
  simp only [auxDef_9230, aux_eq_lem_3550, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, auxDef_6639]

theorem aux_eq_lem_1969 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (a b : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D y a b = auxDef_9230 D y b a := by
  rw [aux_eq_lem_2570, aux_eq_lem_2570, ← aux_eq_lem_3392 D hy a, Matrix.mulVec_mulVec, aux_eq_lem_1325 D hy, Matrix.one_mulVec,
    aux_eq_lem_16024]

theorem aux_eq_lem_15112 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (v a b : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D y (ad D.L ℝ v *ᵥ a) b = -auxDef_9230 D y a (ad D.L ℝ (auxDef_7410 D y *ᵥ v) *ᵥ b) := by
  rw [aux_eq_lem_2570, aux_eq_lem_2570, aux_eq_lem_8392, aux_eq_lem_11159 D hy]
  have e : auxDef_7410 D y *ᵥ ((auxDef_7410 D y * ad D.L ℝ v * auxDef_7410 D y) *ᵥ b) = ad D.L ℝ v *ᵥ (auxDef_7410 D y *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, aux_eq_lem_1325 D hy, one_mul, ← Matrix.mulVec_mulVec]
  rw [e]

theorem aux_le_lem_5513 {m : ℕ} (M : aux_sym_5046 m ℝ) (hs : ∀ a b, a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a) (hp : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v)
    (a b : Fin m → ℝ) : (a ⬝ᵥ M *ᵥ b) ^ 2 ≤ (a ⬝ᵥ M *ᵥ a) * (b ⬝ᵥ M *ᵥ b) := by
  set A := a ⬝ᵥ M *ᵥ a
  set B := a ⬝ᵥ M *ᵥ b
  set C := b ⬝ᵥ M *ᵥ b
  have hq : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h := hp (a + t • b)
    have e : (a + t • b) ⬝ᵥ M *ᵥ (a + t • b) = A + 2 * t * B + t ^ 2 * C := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, A, B, C, hs b a]
      ring
    linarith
  have hC : 0 ≤ C := hp b
  rcases eq_or_lt_of_le hC with aux_sym_9176 | h_step_12434
  · by_cases hB : B = 0
    · rw [hB, ← aux_sym_9176]; simp
    · exfalso
      have h := hq (-(A + 1) / (2 * B))
      have e : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← aux_sym_9176]; field_simp; ring
      linarith
  · have h := hq (-B / C)
    have e : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [e] at h
    have : B ^ 2 / C ≤ A := by linarith
    rw [div_le_iff₀ h_step_12434] at this
    linarith

theorem aux_le_lem_8689 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) : 0 ≤ auxDef_9230 D y v v := by
  have := (aux_lem_5313 D hy).posSemidef.dotProduct_mulVec_nonneg v
  simpa [auxDef_9230] using this

theorem aux_le_lem_1049 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (a b : aux_sym_3583 D.n ℝ) :
    auxDef_6639 D a b ^ 2 ≤ auxDef_9230 D y a a * auxDef_9230 D y b b := by
  have h := aux_le_lem_5513 (D.aux_sym_6532 y) (fun a b => aux_eq_lem_1969 D hy a b) (fun v => aux_le_lem_8689 D hy v) a (auxDef_7410 D y *ᵥ b)
  have e1 : a ⬝ᵥ D.aux_sym_6532 y *ᵥ (auxDef_7410 D y *ᵥ b) = -auxDef_6639 D a b := by
    rw [← auxDef_9230, aux_eq_lem_2570, Matrix.mulVec_mulVec, aux_eq_lem_1325 D hy, Matrix.one_mulVec]
  have e2 : (auxDef_7410 D y *ᵥ b) ⬝ᵥ D.aux_sym_6532 y *ᵥ (auxDef_7410 D y *ᵥ b) = auxDef_9230 D y b b := by
    rw [← auxDef_9230, aux_eq_lem_2570, aux_eq_lem_2570, Matrix.mulVec_mulVec, aux_eq_lem_1325 D hy, Matrix.one_mulVec, aux_eq_lem_16024]
  rw [e1, e2, neg_sq] at h
  simpa [auxDef_9230] using h

theorem aux_eq_lem_7940 : ∀ m : ℕ, ∀ Q : aux_sym_5046 m ℝ, Q.PosDef → ∃ R : aux_sym_5046 m ℝ, Q = Rᵀ * R := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨0, by ext i; exact i.elim0⟩
  | succ m ih =>
    intro Q hQ
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have h_step_18664 : ∀ v, v ≠ 0 → 0 < auxDef_12012 Q v := fun v aux_sym_6589 => by
      have := hQ.dotProduct_mulVec_pos aux_sym_6589
      simpa [auxDef_12012] using this
    set l := Q 0 0 with hl
    have h_step_21294 : 0 < l := hQ.diag_pos
    set Q' : aux_sym_5046 m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have aux_sym_8526 : ∀ (t : ℝ) (w : Fin m → ℝ), auxDef_12012 Q (Fin.cons t w) = l * (t + β w) ^ 2 + auxDef_12012 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have aux_sym_7472 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [aux_sym_7472, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [auxDef_12012, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have h_step_49579 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have h_step_50417 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos h_step_49579 fun w hw => ?_
      have aux_sym_8036 : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := h_step_18664 _ aux_sym_8036
      rw [aux_sym_8526] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [auxDef_12012] using h1
    obtain ⟨S, hS⟩ := ih Q' h_step_50417
    have aux_sym_8119 : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt h_step_21294.le
    have h_step_26918 : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr h_step_21294).ne'
    let R : aux_sym_5046 (m + 1) ℝ := Matrix.of (Fin.cons (Fin.cons (Real.sqrt l) (fun j => Q 0 j.succ / Real.sqrt l))
      (fun i => Fin.cons 0 (S i)))
    refine ⟨R, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [R, aux_sym_8119, l]
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hsym i.succ 0]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      have h2 : Q' i j = ∑ k, S k i * S k j := by
        rw [hS]; simp [Matrix.mul_apply]
      rw [← h2]
      simp only [hQ', Matrix.of_apply]
      rw [hsym i.succ 0]
      field_simp
      rw [Real.sq_sqrt h_step_21294.le]
      ring

theorem trace_le_lem {m : ℕ} (N : aux_sym_5046 m ℝ) (z : Fin m → ℝ) :
    (N *ᵥ z) ⬝ᵥ (N *ᵥ z) ≤ (Nᵀ * N).trace * (z ⬝ᵥ z) := by
  have e : (Nᵀ * N).trace = ∑ i, ∑ j, N i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp [sq]
  rw [e, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N i) z
  simpa [sq] using h

theorem aux_eq_lem_1402 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) :
    (ad D.L ℝ v)ᵀ * D.aux_sym_6532 y = -(D.aux_sym_6532 y * ad D.L ℝ (auxDef_7410 D y *ᵥ v)) := by
  ext i j
  have h := aux_eq_lem_15112 D hy v (Pi.single i 1) (Pi.single j 1)
  simp only [auxDef_9230, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have e1 : ((ad D.L ℝ v)ᵀ * D.aux_sym_6532 y) i j = (ad D.L ℝ v).col i ⬝ᵥ (D.aux_sym_6532 y).col j := by
    simp [Matrix.mul_apply, dotProduct]
  have e2 : (D.aux_sym_6532 y * ad D.L ℝ (auxDef_7410 D y *ᵥ v)) i j =
      Pi.single i 1 ⬝ᵥ D.aux_sym_6532 y *ᵥ (ad D.L ℝ (auxDef_7410 D y *ᵥ v)).col j := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.neg_apply, e1, e2]
  exact h

theorem aux_le_lem_2609 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (v w : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D y (ad D.L ℝ v *ᵥ w) (ad D.L ℝ v *ᵥ w) ≤ auxDef_9230 D y v v * auxDef_9230 D y w w := by
  have hpd := aux_lem_5313 D hy
  obtain ⟨R, hR⟩ := aux_eq_lem_7940 D.n (D.aux_sym_6532 y) hpd
  have aux_sym_6395 : IsUnit R.det := by
    have h := hpd.det_pos
    rw [hR, Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h)
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R aux_sym_6395
  have h2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R aux_sym_6395
  set T := ad D.L ℝ v
  set N := R * T * R⁻¹
  have hnq : ∀ z, auxDef_9230 D y z z = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
    intro z
    have := aux_eq_lem_15206 1 R z
    simp only [Matrix.mul_one] at this
    rw [auxDef_9230, hR]
    simpa [auxDef_12012] using this
  have hN : N *ᵥ (R *ᵥ w) = R *ᵥ (T *ᵥ w) := by
    simp only [N, Matrix.mulVec_mulVec, mul_assoc, h2, mul_one]
  have hF := trace_le_lem N (R *ᵥ w)
  rw [hN, ← hnq, ← hnq] at hF
  have aux_sym_6778 : (Nᵀ * N).trace = auxDef_9230 D y v v := by
    have hadj := aux_eq_lem_1402 D hy v
    have e : Nᵀ * N = (R⁻¹)ᵀ * (Tᵀ * D.aux_sym_6532 y * T) * R⁻¹ := by
      simp only [N, Matrix.transpose_mul, hR, mul_assoc]
    have h_step_18062 : Tᵀ * D.aux_sym_6532 y * T = -(D.aux_sym_6532 y * ad D.L ℝ (auxDef_7410 D y *ᵥ v) * T) := by
      rw [hadj, Matrix.neg_mul]
    have h_step_17170 : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    have aux_sym_7858 : (R⁻¹)ᵀ * (Tᵀ * D.aux_sym_6532 y * T) * R⁻¹ = -(R * (ad D.L ℝ (auxDef_7410 D y *ᵥ v) * T) * R⁻¹) := by
      rw [h_step_18062, hR]
      calc (R⁻¹)ᵀ * -(Rᵀ * R * ad D.L ℝ (auxDef_7410 D y *ᵥ v) * T) * R⁻¹
          = -(((R⁻¹)ᵀ * Rᵀ) * R * (ad D.L ℝ (auxDef_7410 D y *ᵥ v) * T) * R⁻¹) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
        _ = -(R * (ad D.L ℝ (auxDef_7410 D y *ᵥ v) * T) * R⁻¹) := by rw [h_step_17170, one_mul]
    rw [e, aux_sym_7858, Matrix.trace_neg, Matrix.trace_mul_cycle, h2, one_mul, ← trace_eq_lem_81, aux_eq_lem_16024, aux_eq_lem_2570]
  rw [aux_sym_6778] at hF
  exact hF

theorem aux_eq_lem_3272 (D : AuxStruct54) (a b c : aux_sym_3583 D.n ℝ) : auxDef_6639 D a (b + c) = auxDef_6639 D a b + auxDef_6639 D a c := by
  simp [auxDef_6639, Matrix.mulVec_add, dotProduct_add]
theorem aux_eq_lem_8495 (D : AuxStruct54) (a b : aux_sym_3583 D.n ℝ) (t : ℝ) : auxDef_6639 D a (t • b) = t * auxDef_6639 D a b := by
  simp [auxDef_6639, Matrix.mulVec_smul, dotProduct_smul]
theorem aux_eq_lem_15827 (D : AuxStruct54) (a b c : aux_sym_3583 D.n ℝ) : auxDef_6639 D (a + b) c = auxDef_6639 D a c + auxDef_6639 D b c := by
  simp [auxDef_6639, add_dotProduct]

theorem aux_eq_lem_6148 (D : AuxStruct54) (x w : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D x w w = -auxDef_6639 D w w + 2 * auxDef_6639 D (ad D.L ℝ x *ᵥ w) (ad D.L ℝ x *ᵥ w) := by
  rw [aux_eq_lem_2570, aux_eq_lem_15891, aux_eq_lem_3272, aux_eq_lem_8495, aux_eq_lem_16024 D w (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w)),
    aux_eq_lem_8392]
  ring

theorem aux_eq_zero_lem_533 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : ad D.L ℝ y *ᵥ y = 0 := by
  have h := aux_eq_lem_12400 D y y
  have : (2 : ℝ) • (ad D.L ℝ y *ᵥ y) = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  have h2 := congrArg (fun z => (2 : ℝ)⁻¹ • z) this
  simpa [smul_smul] using h2

theorem aux_eq_lem_12686 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : auxDef_7410 D y *ᵥ y = y := by
  rw [aux_eq_lem_15891, aux_eq_zero_lem_533, Matrix.mulVec_zero, smul_zero, add_zero]

theorem aux_eq_lem_1460 (D : AuxStruct54) (y a b c : aux_sym_3583 D.n ℝ) : auxDef_9230 D y (a + b) c = auxDef_9230 D y a c + auxDef_9230 D y b c := by
  simp [auxDef_9230, add_dotProduct]
theorem aux_eq_lem_2789 (D : AuxStruct54) (y a b c : aux_sym_3583 D.n ℝ) : auxDef_9230 D y a (b + c) = auxDef_9230 D y a b + auxDef_9230 D y a c := by
  simp [auxDef_9230, Matrix.mulVec_add, dotProduct_add]
theorem aux_eq_lem_8705 (D : AuxStruct54) (y a b c : aux_sym_3583 D.n ℝ) : auxDef_9230 D y (a - b) c = auxDef_9230 D y a c - auxDef_9230 D y b c := by
  simp [auxDef_9230, sub_dotProduct]
theorem aux_eq_lem_2516 (D : AuxStruct54) (y a b c : aux_sym_3583 D.n ℝ) : auxDef_9230 D y a (b - c) = auxDef_9230 D y a b - auxDef_9230 D y a c := by
  simp [auxDef_9230, Matrix.mulVec_sub, dotProduct_sub]

theorem aux_le_lem_9864 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (w : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) ≤ auxDef_9230 D y w w := by
  have hadj : ∀ a b, auxDef_9230 D y (ad D.L ℝ y *ᵥ a) b = -auxDef_9230 D y a (ad D.L ℝ y *ᵥ b) := by
    intro a b
    have := aux_eq_lem_15112 D hy y a b
    rwa [aux_eq_lem_12686] at this
  have aux_sym_10146 := aux_eq_lem_324 D hy w
  have hneg : ∀ a b, auxDef_9230 D y a (-b) = -auxDef_9230 D y a b := fun a b => by simp [auxDef_9230, Matrix.mulVec_neg]
  have h1 : auxDef_9230 D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) =
      -auxDef_9230 D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := hadj w (ad D.L ℝ y *ᵥ w)
  have h2 : auxDef_9230 D y (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) =
      -auxDef_9230 D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [hadj (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)), aux_sym_10146, hneg, neg_neg, h1]
  have h3 := aux_le_lem_8689 D hy (w + ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  rw [aux_eq_lem_1460, aux_eq_lem_2789, aux_eq_lem_2789, h2,
    aux_eq_lem_1969 D hy (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) w] at h3
  rw [h1]
  linarith

theorem aux_le_lem_9151 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (a b : aux_sym_3583 D.n ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : auxDef_9230 D y a a * auxDef_9230 D y b b ≤ s ^ 2) : auxDef_6639 D a b ≤ s := by
  have h1 := (aux_le_lem_1049 D hy a b).trans h
  nlinarith

theorem aux_le_lem_1444 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (x w : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D x w w ≤ (1 + 4 * √(auxDef_9230 D y (x - y) (x - y)) + 2 * auxDef_9230 D y (x - y) (x - y)) * auxDef_9230 D y w w := by
  set d := auxDef_9230 D y (x - y) (x - y)
  set s := auxDef_9230 D y w w
  have hd : 0 ≤ d := aux_le_lem_8689 D hy _
  have hs : 0 ≤ s := aux_le_lem_8689 D hy _
  have hx : ad D.L ℝ x = ad D.L ℝ y + ad D.L ℝ (x - y) := by rw [← aux_eq_lem_8479]; congr 1; abel
  set a := ad D.L ℝ y *ᵥ w
  set b := ad D.L ℝ (x - y) *ᵥ w
  have hxw : ad D.L ℝ x *ᵥ w = a + b := by rw [hx, Matrix.add_mulVec]
  have ha : auxDef_9230 D y a a ≤ s := aux_le_lem_9864 D hy w
  have hb : auxDef_9230 D y b b ≤ d * s := aux_le_lem_2609 D hy (x - y) w
  have ha0 : 0 ≤ auxDef_9230 D y a a := aux_le_lem_8689 D hy _
  have aux_sym_989 : 0 ≤ auxDef_9230 D y b b := aux_le_lem_8689 D hy _
  have aux_sym_4289 : 0 ≤ √d := Real.sqrt_nonneg d
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd
  have hab : auxDef_6639 D a b ≤ s * √d := by
    apply aux_le_lem_9151 D hy a b (by positivity)
    calc auxDef_9230 D y a a * auxDef_9230 D y b b ≤ s * (d * s) := mul_le_mul ha hb aux_sym_989 hs
      _ = (s * √d) ^ 2 := by rw [mul_pow, hsq]; ring
  have h_step_51704 : auxDef_6639 D b b ≤ d * s := by
    apply aux_le_lem_9151 D hy b b (by positivity)
    calc auxDef_9230 D y b b * auxDef_9230 D y b b ≤ (d * s) * (d * s) := mul_le_mul hb hb aux_sym_989 (by positivity)
      _ = (d * s) ^ 2 := by ring
  have hy' := aux_eq_lem_6148 D y w
  have hx' := aux_eq_lem_6148 D x w
  rw [hxw, aux_eq_lem_15827, aux_eq_lem_3272, aux_eq_lem_3272, aux_eq_lem_16024 D b a] at hx'
  have : auxDef_9230 D x w w = s + 2 * (2 * auxDef_6639 D a b + auxDef_6639 D b b) := by
    rw [hx']
    have : s = -auxDef_6639 D w w + 2 * auxDef_6639 D a a := hy'
    rw [this]
    ring
  rw [this]
  nlinarith

theorem aux_eq_lem_15093 (D : AuxStruct54) (v : aux_sym_3583 D.n ℤ) : ad D.L ℝ (auxDef_5773 v) = auxDef_7060 (ad D.L ℤ v) := by
  ext p q
  simp only [ad, auxDef_5773, auxDef_7060, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

theorem aux_eq_lem_2788 {m : ℕ} (A B : aux_sym_5046 m ℤ) : auxDef_7060 (A * B) = auxDef_7060 A * auxDef_7060 B := by
  ext i j
  simp only [auxDef_7060, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem aux_eq_lem_380 (D : AuxStruct54) (g : aux_sym_5046 D.n ℝ) (h : ∀ i, g * auxDef_2347 D i = ad D.L ℝ (g *ᵥ Pi.single i 1) * g)
    (x : aux_sym_3583 D.n ℝ) : g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g := by
  have hx : g *ᵥ x = ∑ i, x i • (g *ᵥ Pi.single i 1) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hsum : ∀ (f : Fin D.n → aux_sym_3583 D.n ℝ), ad D.L ℝ (∑ i, f i) = ∑ i, ad D.L ℝ (f i) := by
    intro f
    simp only [sum_eq_lem_748, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [hx, hsum, sum_eq_lem_748 D x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, h i, aux_eq_lem_9028, smul_mul_assoc]

theorem aux_eq_lem_3678 (D : AuxStruct54) (γ : aux_sym_5527 D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (x : aux_sym_3583 D.n ℝ) :
    auxDef_7060 γ.1 * ad D.L ℝ x = ad D.L ℝ (auxDef_7060 γ.1 *ᵥ x) * auxDef_7060 γ.1 := by
  apply aux_eq_lem_380
  intro i
  have hi := congrArg auxDef_7060 (h (Pi.single i 1))
  have e1 : auxDef_2347 D i = ad D.L ℝ (auxDef_5773 (Pi.single i 1)) := by
    rw [aux_eq_lem_15093]
    ext p q
    simp [auxDef_2347, auxDef_7060, ad, Pi.single_apply, Matrix.sum_apply]
  have e2 : auxDef_7060 γ.1 *ᵥ Pi.single i 1 = auxDef_5773 (γ.1 *ᵥ Pi.single i 1) := by
    rw [aux_eq_lem_4741]
    congr 1
    ext k
    simp [auxDef_5773, Pi.single_apply]
  rw [e1, e2, aux_eq_lem_15093, aux_eq_lem_15093]
  rw [← aux_eq_lem_2788, ← aux_eq_lem_2788, hi]

theorem aux_eq_lem_4837 {m : ℕ} (γ : aux_sym_5527 m) : auxDef_7060 γ.1 * auxDef_7060 (γ⁻¹).1 = 1 ∧ auxDef_7060 (γ⁻¹).1 * auxDef_7060 γ.1 = 1 := by
  constructor
  · rw [← aux_eq_lem_2788, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp [auxDef_7060]
  · rw [← aux_eq_lem_2788, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp [auxDef_7060]

theorem aux_eq_lem_3292 (D : AuxStruct54) (γ : aux_sym_5527 D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (a b : aux_sym_3583 D.n ℝ) :
    auxDef_6639 D (auxDef_7060 γ.1 *ᵥ a) (auxDef_7060 γ.1 *ᵥ b) = auxDef_6639 D a b := by
  obtain ⟨h1, h2⟩ := aux_eq_lem_4837 γ
  set g := auxDef_7060 γ.1
  set g' := auxDef_7060 (γ⁻¹).1
  have hc : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g' := by
    intro x
    rw [aux_eq_lem_3678 D γ h x, mul_assoc, h1, mul_one]
  rw [trace_eq_lem_81, trace_eq_lem_81, hc, hc]
  have e : g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by
    calc g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * ad D.L ℝ a * (g' * g) * ad D.L ℝ b * g' := by
          simp only [mul_assoc]
      _ = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, h2, one_mul]

theorem aux_eq_lem_12316 (D : AuxStruct54) (γ : aux_sym_5527 D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (y v : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D (auxDef_7060 γ.1 *ᵥ y) (auxDef_7060 γ.1 *ᵥ v) (auxDef_7060 γ.1 *ᵥ v) = auxDef_9230 D y v v := by
  rw [aux_eq_lem_6148, aux_eq_lem_6148]
  have e : ad D.L ℝ (auxDef_7060 γ.1 *ᵥ y) *ᵥ (auxDef_7060 γ.1 *ᵥ v) = auxDef_7060 γ.1 *ᵥ (ad D.L ℝ y *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, aux_eq_lem_3678 D γ h y]
  rw [e, aux_eq_lem_3292 D γ h, aux_eq_lem_3292 D γ h]

theorem aux_le_lem_5701 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (γ : aux_sym_5527 D.n)
    (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (v : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D y v v ≤ (1 + 4 * √(auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ y - y) (auxDef_7060 γ.1 *ᵥ y - y)) +
      2 * auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ y - y) (auxDef_7060 γ.1 *ᵥ y - y)) * auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ v) (auxDef_7060 γ.1 *ᵥ v) := by
  have := aux_le_lem_1444 D hy (auxDef_7060 γ.1 *ᵥ y) (auxDef_7060 γ.1 *ᵥ v)
  rwa [aux_eq_lem_12316 D γ h] at this

theorem aux_eq_lem_11432 (D : AuxStruct54) {M : ℕ} {γ : aux_sym_5527 D.n} (hγ : γ ∈ D.aux_sym_5807 M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ aux_sym_2711 M γ.1 1 := by
  induction hγ using Subgroup.closure_induction with
  | mem g hg => exact ⟨hg.1.1, hg.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul g k _ _ hg hk =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, mul_assoc, hk.1 x, ← mul_assoc, hg.1, mul_assoc, Matrix.mulVec_mulVec]
    · have e : (g * k).1 - 1 = g.1 * (k.1 - 1) + (g.1 - 1) := by rw [Units.val_mul]; noncomm_ring
      rw [e, Matrix.add_apply, Matrix.mul_apply]
      exact dvd_add (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hk.2 l j) _) (hg.2 i j)
  | inv g _ hg =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · have h1 : g.1 * (g⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hx := hg.1 ((g⁻¹).1 *ᵥ x)
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hx
      calc (g⁻¹).1 * ad D.L ℤ x = (g⁻¹).1 * (ad D.L ℤ x * g.1) * (g⁻¹).1 := by
            rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = (g⁻¹).1 * (g.1 * ad D.L ℤ ((g⁻¹).1 *ᵥ x)) * (g⁻¹).1 := by rw [hx]
        _ = ad D.L ℤ ((g⁻¹).1 *ᵥ x) * (g⁻¹).1 := by simp only [← mul_assoc]; rw [h2, one_mul]
    · have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have e : (g⁻¹).1 - 1 = -((g⁻¹).1 * (g.1 - 1)) := by rw [mul_sub, h2, mul_one]; abel
      rw [e, Matrix.neg_apply, Matrix.mul_apply, dvd_neg]
      exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hg.2 l j) _

theorem aux_eq_lem_11851 (D : AuxStruct54) (y v : aux_sym_3583 D.n ℝ) (t : ℝ) : auxDef_9230 D y (t • v) (t • v) = t ^ 2 * auxDef_9230 D y v v := by
  simp [auxDef_9230, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

theorem aux_eq_lem_10218 (D : AuxStruct54) (y v : aux_sym_3583 D.n ℝ) : auxDef_9230 D y (-v) (-v) = auxDef_9230 D y v v := by
  simp [auxDef_9230, Matrix.mulVec_neg]

theorem aux_le_lem_2704 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (a b : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D y (a - b) (a - b) ≤ 2 * auxDef_9230 D y a a + 2 * auxDef_9230 D y b b := by
  have h := aux_le_lem_8689 D hy (a + b)
  have e1 : auxDef_9230 D y (a + b) (a + b) = auxDef_9230 D y a a + 2 * auxDef_9230 D y a b + auxDef_9230 D y b b := by
    rw [aux_eq_lem_1460, aux_eq_lem_2789, aux_eq_lem_2789, aux_eq_lem_1969 D hy b a]; ring
  have e2 : auxDef_9230 D y (a - b) (a - b) = auxDef_9230 D y a a - 2 * auxDef_9230 D y a b + auxDef_9230 D y b b := by
    rw [aux_eq_lem_8705, aux_eq_lem_2516, aux_eq_lem_2516, aux_eq_lem_1969 D hy b a]; ring
  rw [e2]
  rw [e1] at h
  have := aux_le_lem_8689 D hy a
  have := aux_le_lem_8689 D hy b
  linarith

theorem aux_le_lem_10048 (d : ℝ) (hd : 0 ≤ d) : 1 + 4 * √d + 2 * d ≤ 3 + 4 * d := by
  have h := Real.sq_sqrt hd
  have h0 := Real.sqrt_nonneg d
  nlinarith [sq_nonneg (√d - 1)]

theorem aux_le_lem_9834 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : aux_sym_5527 D.n} (hγ : γ ∈ D.aux_sym_5807 M)
    (u : aux_sym_3583 D.n ℝ) : auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ u) (auxDef_7060 γ.1 *ᵥ u) ≤
      16 * (1 + auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ y - y) (auxDef_7060 γ.1 *ᵥ y - y)) ^ 2 * auxDef_9230 D y u u := by
  set d := auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ y - y) (auxDef_7060 γ.1 *ᵥ y - y)
  have hd : 0 ≤ d := aux_le_lem_8689 D hy _
  have hA := (aux_eq_lem_11432 D hγ).1
  have hA' := (aux_eq_lem_11432 D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := aux_eq_lem_4837 γ
  set d' := auxDef_9230 D y (auxDef_7060 (γ⁻¹).1 *ᵥ y - y) (auxDef_7060 (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := aux_le_lem_8689 D hy _
  have hinv := aux_le_lem_5701 D hy γ hA (auxDef_7060 (γ⁻¹).1 *ᵥ y - y)
  have e : auxDef_7060 γ.1 *ᵥ (auxDef_7060 (γ⁻¹).1 *ᵥ y - y) = -(auxDef_7060 γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, aux_eq_lem_10218] at hinv
  have hF := aux_le_lem_10048 d hd
  have h_step_10337 : d' ≤ (3 + 4 * d) * d := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have h_step_32498 := aux_le_lem_5701 D hy γ⁻¹ hA' (auxDef_7060 γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h_step_32498
  have hF' := aux_le_lem_10048 d' hd'
  have hu := aux_le_lem_8689 D hy u
  have aux_sym_5024 : auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ u) (auxDef_7060 γ.1 *ᵥ u) ≤ (3 + 4 * d') * auxDef_9230 D y u u :=
    h_step_32498.trans (mul_le_mul_of_nonneg_right hF' hu)
  have : 3 + 4 * d' ≤ 16 * (1 + d) ^ 2 := by nlinarith
  exact aux_sym_5024.trans (mul_le_mul_of_nonneg_right this hu)

theorem aux_eq_lem_8403 {m : ℕ} (A : aux_sym_5046 m ℤ) : auxDef_7060 (A - 1) = auxDef_7060 A - 1 := by
  ext i j
  simp [auxDef_7060, Matrix.one_apply]

theorem le_of_det_lem_7 (N : ℕ) (D : AuxStruct54) (X : ℕ) (hn : D.n ≤ N) (hS : auxDef_194 D) (hX : |(aux_sym_9261 D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : aux_sym_3583 D.n ℝ) (hT : AuxNs5263 D Z y) (γ : aux_sym_5527 D.n) (hγ : γ ∈ D.aux_sym_5807 M) (aux_sym_8036 : γ ≠ 1) :
    (M : ℝ) ≤ (X + Z + 2) ^ (N * N + N + 8) * (1 + aux_decl_452 D y (aux_sym_47 γ y)) ^ (N * N + N + 8) := by
  obtain ⟨P, hP⟩ := le_of_det_lem_10 N D X hn hS hX Z y hT
  have hy := hT.1
  have h_step_14893 : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * auxDef_9230 D y (auxDef_5773 a) (auxDef_5773 a) := by
    intro a ha
    have := hT.2 a ha
    rw [aux_eq_lem_7788] at this
    exact this
  set b : ℝ := X + Z + 2
  set d := aux_decl_452 D y (aux_sym_47 γ y)
  have h_step_12493 : d = auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ y - y) (auxDef_7060 γ.1 *ᵥ y - y) := rfl
  have hd : 0 ≤ d := aux_le_lem_8689 D hy _
  have h_step_54353 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_step_1054 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  have h_step_2853 : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  rcases Nat.eq_zero_or_pos M with aux_sym_7333 | h_step_52482
  · rw [aux_sym_7333, Nat.cast_zero]; positivity
  have h_step_21196 := (aux_eq_lem_11432 D hγ).2
  set G : aux_sym_5046 D.n ℤ := γ.1 - 1
  obtain ⟨i, hi⟩ : ∃ i, G *ᵥ auxDef_9193 P.1 i ≠ 0 := by
    by_contra aux_sym_3246
    push_neg at aux_sym_3246
    apply aux_sym_8036
    have h_step_15831 : G * P.1 = 0 := by
      ext k i
      have := congrFun (aux_sym_3246 i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, auxDef_9193] using this
    have hG : G = 0 := by
      have : G = G * P.1 * (P⁻¹).1 := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [this, h_step_15831, zero_mul]
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp hG
  set v := auxDef_9193 P.1 i
  set w := G *ᵥ v
  have aux_sym_2075 : ∀ k, (M : ℤ) ∣ w k := by
    intro k
    simp only [w, Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h_step_21196 k j) _
  set a : Fin D.n → ℤ := fun k => w k / M
  have hwa : auxDef_5773 w = (M : ℝ) • auxDef_5773 a := by
    ext k
    simp only [auxDef_5773, Pi.smul_apply, smul_eq_mul, a]
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.mul_ediv_cancel' (aux_sym_2075 k)]
  have ha0 : a ≠ 0 := by
    intro h
    apply hi
    ext k
    have := Int.mul_ediv_cancel' (aux_sym_2075 k)
    have hk := congrFun h k
    simp only [a, Pi.zero_apply] at hk
    rw [hk, mul_zero] at this
    simp [w, ← this]
  have hw1 := h_step_14893 a ha0
  have hwv : auxDef_5773 w = auxDef_7060 γ.1 *ᵥ auxDef_5773 v - auxDef_5773 v := by
    rw [aux_eq_lem_4741, aux_eq_lem_8403, Matrix.sub_mulVec, Matrix.one_mulVec]
  have aux_sym_6589 : auxDef_9230 D y (auxDef_5773 v) (auxDef_5773 v) ≤ b ^ (N * N + N + 1) := by
    have := hP i
    rw [aux_eq_lem_7788] at this
    exact this
  have aux_sym_10642 := aux_le_lem_8689 D hy (auxDef_5773 v)
  have aux_sym_10764 := aux_le_lem_9834 D hy hγ (auxDef_5773 v)
  rw [← h_step_12493] at aux_sym_10764
  have aux_sym_5649 := aux_le_lem_2704 D hy (auxDef_7060 γ.1 *ᵥ auxDef_5773 v) (auxDef_5773 v)
  rw [← hwv, hwa, aux_eq_lem_11851] at aux_sym_5649
  set q := auxDef_9230 D y (auxDef_5773 a) (auxDef_5773 a)
  have aux_sym_2439 : 0 ≤ q := aux_le_lem_8689 D hy _
  have h_step_2764 : (1 : ℝ) ≤ M := by exact_mod_cast h_step_52482
  have hbe : (0 : ℝ) ≤ b ^ (N * N + N + 1) := by positivity
  have h_step_28296 : (1 : ℝ) ≤ (1 + d) ^ 2 := by nlinarith
  have hM2 : (M : ℝ) ^ 2 * q ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) := by
    have h1 : auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ auxDef_5773 v) (auxDef_7060 γ.1 *ᵥ auxDef_5773 v) ≤ 16 * (1 + d) ^ 2 * b ^ (N * N + N + 1) :=
      aux_sym_10764.trans (mul_le_mul_of_nonneg_left aux_sym_6589 (by positivity))
    nlinarith
  have hM3 : (M : ℝ) ^ 2 ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := by
    have : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (Z * q) := le_mul_of_one_le_right (by positivity) hw1
    nlinarith
  have h_step_24407 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have aux_sym_4030 : (34 : ℝ) ≤ b ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) h2b 6
    norm_num at this
    linarith
  have hfin : (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := by
    calc (M : ℝ) ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := h_step_24407.trans hM3
      _ ≤ b ^ 6 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * b := by gcongr
      _ = b ^ (N * N + N + 8) * (1 + d) ^ 2 := by ring
  calc (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := hfin
    _ ≤ b ^ (N * N + N + 8) * (1 + d) ^ (N * N + N + 8) := by
        gcongr
        · linarith
        · omega

def auxDef_3749 {m : ℕ} (d : ℤ) (A : aux_sym_5046 m ℤ) : Prop := ∀ i j, d ∣ A i j

theorem aux_lem_14481 {m : ℕ} {d : ℤ} {A B : aux_sym_5046 m ℤ} (hA : auxDef_3749 d A) (hB : auxDef_3749 d B) : auxDef_3749 d (A + B) :=
  fun i j => by rw [Matrix.add_apply]; exact dvd_add (hA i j) (hB i j)
theorem aux_lem_18907 {m : ℕ} {d : ℤ} {A : aux_sym_5046 m ℤ} (hA : auxDef_3749 d A) : auxDef_3749 d (-A) :=
  fun i j => by rw [Matrix.neg_apply]; exact (hA i j).neg_right
theorem aux_lem_21394 {m : ℕ} {d e : ℤ} {A B : aux_sym_5046 m ℤ} (hA : auxDef_3749 d A) (hB : auxDef_3749 e B) : auxDef_3749 (d * e) (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => mul_dvd_mul (hA i k) (hB k j)
theorem aux_lem_6555 {m : ℕ} {d e : ℤ} {A : aux_sym_5046 m ℤ} (h : d ∣ e) (hA : auxDef_3749 e A) : auxDef_3749 d A :=
  fun i j => h.trans (hA i j)
theorem aux_lem_29219 {m : ℕ} {d : ℤ} {A : aux_sym_5046 m ℤ} (c : ℤ) (hA : auxDef_3749 d A) : auxDef_3749 d (c • A) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hA i j) c

theorem aux_lem_973 {m : ℕ} {d : ℤ} {X : aux_sym_5046 m ℤ} (hX : auxDef_3749 d X) (q : ℕ) :
    auxDef_3749 (d ^ 2) ((1 + X) ^ q - 1 - (q : ℤ) • X) := by
  induction q with
  | zero => intro i j; simp
  | succ q ih =>
    have e : (1 + X) ^ (q + 1) - 1 - ((q + 1 : ℕ) : ℤ) • X =
        (1 + X) * ((1 + X) ^ q - 1 - (q : ℤ) • X) + (q : ℤ) • (X * X) := by
      rw [pow_succ']
      push_cast
      simp only [add_smul, one_smul, mul_sub, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_add]
      abel
    rw [e]
    refine aux_lem_14481 ?_ (aux_lem_29219 _ (by rw [sq]; exact aux_lem_21394 hX hX))
    have h1 : auxDef_3749 (1 : ℤ) (1 + X) := fun i j => one_dvd _
    simpa using aux_lem_21394 h1 ih

theorem aux_eq_zero_lem_1018 {m : ℕ} {X : aux_sym_5046 m ℤ} (h : ∀ t : ℕ, auxDef_3749 (3 ^ t) X) : X = 0 := by
  ext i j
  have hd := h (X i j).natAbs i j
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self (by norm_num)

theorem of_coprime_lem_2 {m : ℕ} {X : aux_sym_5046 m ℤ} {t : ℕ} (ht : 1 ≤ t) (hX : auxDef_3749 (3 ^ t) X) (q : ℕ)
    (hq : (1 + X) ^ q = 1) (hq3 : q.Coprime 3 ∨ q = 3) : auxDef_3749 (3 ^ (t + 1)) X := by
  intro i j
  obtain ⟨h, hh⟩ := hX i j
  have h_step_27146 : (3 : ℤ) ∣ 3 ^ t := dvd_pow_self 3 (by omega)
  have h_step_35379 : (3 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  suffices (3 : ℤ) ∣ h by
    obtain ⟨k, hk⟩ := this
    rw [hh, hk, pow_succ]
    exact ⟨k, by ring⟩
  rcases hq3 with aux_sym_8282 | rfl
  · have hR := aux_lem_973 hX q i j
    rw [hq] at hR
    have e : ((1 : aux_sym_5046 m ℤ) - 1 - (q : ℤ) • X) i j = -(q * X i j) := by
      rw [sub_self, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e, dvd_neg, hh, ← pow_mul, show t * 2 = t + t by ring, pow_add,
      show (q : ℤ) * (3 ^ t * h) = 3 ^ t * (q * h) by ring] at hR
    have h2 := (mul_dvd_mul_iff_left h_step_35379).mp hR
    have h3 : (3 : ℤ) ∣ q * h := h_step_27146.trans h2
    rcases Int.prime_three.dvd_or_dvd h3 with h4 | h4
    · exfalso
      have h5 : (3 : ℕ) ∣ q := by exact_mod_cast h4
      have aux_sym_10106 := Nat.Coprime.coprime_dvd_left h5 aux_sym_8282
      norm_num at aux_sym_10106
    · exact h4
  · have aux_sym_7858 : (1 + X) ^ 3 = 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X := by
      simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one]
      module
    rw [aux_sym_7858] at hq
    have hq' : (3 : ℤ) • X = -((3 : ℤ) • (X * X) + X * X * X) := by
      rw [← sub_eq_zero]
      have : 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X - 1 = 0 := by rw [hq, sub_self]
      rw [← this]
      abel
    have h_step_26865 : auxDef_3749 (3 ^ (t + t)) (X * X) := by rw [pow_add]; exact aux_lem_21394 hX hX
    have aux_sym_1538 : auxDef_3749 (3 ^ (t + 2)) ((3 : ℤ) • (X * X)) := by
      intro a b
      rw [Matrix.smul_apply, smul_eq_mul]
      have : (3 : ℤ) ^ (t + 2) ∣ 3 * 3 ^ (t + t) := by
        rw [← pow_succ']
        exact pow_dvd_pow 3 (by omega)
      exact this.trans (mul_dvd_mul_left 3 (h_step_26865 a b))
    have aux_sym_5488 : auxDef_3749 (3 ^ (t + 2)) (X * X * X) := by
      have := aux_lem_21394 h_step_26865 hX
      refine aux_lem_6555 ?_ this
      rw [← pow_add]
      exact pow_dvd_pow 3 (by omega)
    have hsum := (aux_lem_18907 (aux_lem_14481 aux_sym_1538 aux_sym_5488)) i j
    rw [← hq', Matrix.smul_apply, smul_eq_mul, hh, pow_succ, pow_succ,
      show (3 : ℤ) * (3 ^ t * h) = (3 ^ t * 3) * h by ring] at hsum
    exact (mul_dvd_mul_iff_left (mul_ne_zero h_step_35379 (by norm_num))).mp hsum

theorem eq_zero_of_coprime_lem_6 {m : ℕ} {X : aux_sym_5046 m ℤ} (hX : auxDef_3749 3 X) (q : ℕ) (hq : (1 + X) ^ q = 1)
    (hq3 : q.Coprime 3 ∨ q = 3) : X = 0 := by
  apply aux_eq_zero_lem_1018
  intro t
  induction t with
  | zero => intro i j; simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simpa using hX
    · exact of_coprime_lem_2 h ih q hq hq3

theorem aux_lem_11356 {m : ℕ} {X : aux_sym_5046 m ℤ} (hX : auxDef_3749 3 X) (k : ℕ) : auxDef_3749 3 ((1 + X) ^ k - 1) := by
  have h := aux_lem_973 hX k
  have : (1 + X) ^ k - 1 = ((1 + X) ^ k - 1 - (k : ℤ) • X) + (k : ℤ) • X := by abel
  rw [this]
  exact aux_lem_14481 (aux_lem_6555 (dvd_pow_self 3 (by norm_num)) h) (aux_lem_29219 _ hX)

theorem aux_eq_lem_6624 {m : ℕ} (g : aux_sym_5046 m ℤ) (hg : auxDef_3749 3 (g - 1)) (k : ℕ) (hk : 0 < k) (hgk : g ^ k = 1) : g = 1 := by
  have hX : ∀ j, auxDef_3749 3 ((1 + (g ^ j - 1)) - 1) := by
    intro j
    have e : g ^ j = (1 + (g - 1)) ^ j := by abel_nf
    rw [add_sub_cancel, e]
    exact aux_lem_11356 hg j
  have hX' : ∀ j, auxDef_3749 3 (g ^ j - 1) := fun j => by simpa using hX j
  obtain ⟨s, r, hr, h_step_20869⟩ : ∃ s r, r.Coprime 3 ∧ k = 3 ^ s * r :=
    ⟨k.factorization 3, k / 3 ^ k.factorization 3,
      Nat.coprime_ordCompl Nat.prime_three hk.ne' |>.symm, (Nat.ordProj_mul_ordCompl_eq_self k 3).symm⟩
  subst h_step_20869
  have h1 : g ^ (3 ^ s) = 1 := by
    have hm := eq_zero_of_coprime_lem_6 (hX' (3 ^ s)) r (by rw [add_sub_cancel, ← pow_mul, hgk]) (Or.inl hr)
    exact sub_eq_zero.mp hm
  clear hgk hk
  induction s with
  | zero => simpa using h1
  | succ s ih =>
    apply ih
    have hm := eq_zero_of_coprime_lem_6 (hX' (3 ^ s)) 3 (by rw [add_sub_cancel, ← pow_mul, ← pow_succ, h1]) (Or.inr rfl)
    exact sub_eq_zero.mp hm

theorem matrix_det_eq_lem_43 {m : ℕ} (Q : aux_sym_5046 (m + 1) ℝ) (hQ : Q.PosDef) :
    (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).PosDef ∧
    Q.det = Q 0 0 * (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).det := by
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have h_step_18664 : ∀ v, v ≠ 0 → 0 < auxDef_12012 Q v := fun v aux_sym_6589 => by
      have := hQ.dotProduct_mulVec_pos aux_sym_6589
      simpa [auxDef_12012] using this
    set l := Q 0 0 with hl
    have h_step_21294 : 0 < l := hQ.diag_pos
    set Q' : aux_sym_5046 m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have aux_sym_8526 : ∀ (t : ℝ) (w : Fin m → ℝ), auxDef_12012 Q (Fin.cons t w) = l * (t + β w) ^ 2 + auxDef_12012 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have aux_sym_7472 : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [aux_sym_7472, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [auxDef_12012, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have h_step_49579 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have h_step_50417 : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos h_step_49579 fun w hw => ?_
      have aux_sym_8036 : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := h_step_18664 _ aux_sym_8036
      rw [aux_sym_8526] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [auxDef_12012] using h1
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    refine ⟨h_step_50417, ?_⟩
    have aux_sym_6395 : Q.det = l * Q'.det := by
        let E : aux_sym_5046 (m + 1) ℝ := Matrix.of fun i j =>
          if j = 0 then (if i = 0 then 1 else -(Q i 0 / l)) else (if i = j then 1 else 0)
        have hE : E.det = 1 := by
          rw [← Matrix.det_transpose, det_eq_of_matrix_lem_14 _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
          have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
            ext i j
            simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
          rw [hsub]
          simp [E]
        have h_step_4984 : (E * Q).det = l * Q'.det := by
          rw [det_eq_of_matrix_lem_14]
          · congr 1
            · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
            · congr 1
              ext i j
              simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
              ring
          · intro i
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
            field_simp
            ring
        rw [← h_step_4984, Matrix.det_mul E Q, hE, one_mul]
    exact aux_sym_6395

theorem det_prod_le_lem_2 : ∀ m : ℕ, ∀ G : aux_sym_5046 m ℝ, G.PosDef → G.det ≤ ∏ i, G i i := by
  intro m
  induction m with
  | zero => intro G _; simp
  | succ m ih =>
    intro G hG
    obtain ⟨hpd, aux_sym_6395⟩ := matrix_det_eq_lem_43 G hG
    have hsym : ∀ i j, G i j = G j i := fun i j => by
      have := hG.isHermitian.apply i j
      simpa using this.symm
    have hl : 0 < G 0 0 := hG.diag_pos
    rw [aux_sym_6395, Fin.prod_univ_succ]
    apply mul_le_mul_of_nonneg_left _ hl.le
    refine (ih _ hpd).trans (Finset.prod_le_prod₀ (fun i _ => hpd.diag_pos.le) (fun i _ => ?_))
    simp only [Matrix.of_apply]
    rw [hsym i.succ 0]
    have : 0 ≤ G 0 i.succ * G 0 i.succ / G 0 0 := div_nonneg (mul_self_nonneg _) hl.le
    linarith

theorem le_of_det_lem_9 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (h_step_25974 : 1 ≤ (D.aux_sym_6532 y).det) (P : aux_sym_5527 D.n) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hP : ∀ j, auxDef_9230 D y (auxDef_5773 (auxDef_9193 P.1 j)) (auxDef_5773 (auxDef_9193 P.1 j)) ≤ T)
    (v : Fin D.n → ℤ) (aux_sym_6589 : auxDef_9230 D y (auxDef_5773 v) (auxDef_5773 v) ≤ R) (i : Fin D.n) :
    |((((P⁻¹).1 *ᵥ v) i : ℤ) : ℝ)| ≤ (R + T) ^ D.n := by
  set a := (P⁻¹).1 *ᵥ v with ha
  have hPa : P.1 *ᵥ a = v := by
    rw [ha, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  set U := P.1.updateCol i v with h_step_6651
  have hU : U.det = P.1.det * a i := by
    rw [h_step_6651, ← Matrix.cramer_apply, ← hPa, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul]
    have : (P.1.det • (1 : aux_sym_5046 D.n ℤ)) *ᵥ a = P.1.det • a := by
      ext k
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    rw [this, Pi.smul_apply, smul_eq_mul]
  have hdP : P.1.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (aux_sym_516 P) with h1 | h1 <;> simp [h1]
  have hai : a i ^ 2 = U.det ^ 2 := by rw [hU, mul_pow, hdP, one_mul]
  have hRT : 0 ≤ R + T := by linarith
  have hbound : ((U.det : ℤ) : ℝ) ^ 2 ≤ (R + T) ^ D.n := by
    by_cases h0 : U.det = 0
    · rw [h0]; simp; positivity
    · set aux_sym_8272 := auxDef_7060 U
      have hdU : aux_sym_8272.det = (U.det : ℝ) := det_eq_lem_7 U
      have hinj : Function.Injective aux_sym_8272.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det aux_sym_8272).mpr (isUnit_iff_ne_zero.mpr (by rw [hdU]; exact_mod_cast h0)))
      have hG := (aux_lem_5313 D hy).conjTranspose_mul_mul_same hinj
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hG
      have hH := det_prod_le_lem_2 D.n _ hG
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdU] at hH
      have hdiag : ∀ j, (aux_sym_8272ᵀ * D.aux_sym_6532 y * aux_sym_8272) j j ≤ R + T := by
        intro j
        have e : (aux_sym_8272ᵀ * D.aux_sym_6532 y * aux_sym_8272) j j = auxDef_9230 D y (aux_sym_8272 *ᵥ Pi.single j 1) (aux_sym_8272 *ᵥ Pi.single j 1) := by
          rw [auxDef_9230, ← auxDef_12012, ← aux_eq_lem_15206]
          simp [auxDef_12012, Matrix.mulVec_single_one]
        have e2 : aux_sym_8272 *ᵥ Pi.single j 1 = if j = i then auxDef_5773 v else auxDef_5773 (auxDef_9193 P.1 j) := by
          ext k
          simp only [aux_sym_8272, Matrix.mulVec_single_one, Matrix.col_apply, auxDef_7060, Matrix.map_apply, h_step_6651,
            Matrix.updateCol_apply]
          split_ifs <;> simp [auxDef_5773, auxDef_9193]
        rw [e, e2]
        split_ifs
        · linarith
        · linarith [hP j]
      have aux_sym_8200 : ∏ j, (aux_sym_8272ᵀ * D.aux_sym_6532 y * aux_sym_8272) j j ≤ (R + T) ^ D.n := by
        calc ∏ j, (aux_sym_8272ᵀ * D.aux_sym_6532 y * aux_sym_8272) j j ≤ ∏ _j : Fin D.n, (R + T) :=
              Finset.prod_le_prod₀ (fun j _ => hG.diag_pos.le) (fun j _ => hdiag j)
          _ = (R + T) ^ D.n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsq : (0 : ℝ) ≤ (U.det : ℝ) ^ 2 := sq_nonneg _
      nlinarith
  have habs : |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := by
    have h1 : |a i| ≤ |a i| ^ 2 := Int.le_self_sq _
    rw [sq_abs] at h1
    have h2 : ((|a i| : ℤ) : ℝ) ≤ ((a i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  calc |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := habs
    _ = ((U.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast hai
    _ ≤ (R + T) ^ D.n := hbound

theorem aux_le_lem_7932 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : aux_sym_5527 D.n} (hγ : γ ∈ D.aux_sym_5807 M)
    {δ : ℝ} (aux_sym_6035 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ y - y) (auxDef_7060 γ.1 *ᵥ y - y) ≤ δ) (u : aux_sym_3583 D.n ℝ) :
    auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ u) (auxDef_7060 γ.1 *ᵥ u) ≤ (1 + 26 * √δ) * auxDef_9230 D y u u := by
  set d := auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ y - y) (auxDef_7060 γ.1 *ᵥ y - y)
  have aux_sym_6653 : 0 ≤ d := aux_le_lem_8689 D hy _
  have hA := (aux_eq_lem_11432 D hγ).1
  have hA' := (aux_eq_lem_11432 D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := aux_eq_lem_4837 γ
  set d' := auxDef_9230 D y (auxDef_7060 (γ⁻¹).1 *ᵥ y - y) (auxDef_7060 (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := aux_le_lem_8689 D hy _
  have hinv := aux_le_lem_5701 D hy γ hA (auxDef_7060 (γ⁻¹).1 *ᵥ y - y)
  have e : auxDef_7060 γ.1 *ᵥ (auxDef_7060 (γ⁻¹).1 *ᵥ y - y) = -(auxDef_7060 γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, aux_eq_lem_10218] at hinv
  have hF := aux_le_lem_10048 d aux_sym_6653
  have h_step_10337 : d' ≤ 7 * δ := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have h_step_32498 := aux_le_lem_5701 D hy γ⁻¹ hA' (auxDef_7060 γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h_step_32498
  have hu := aux_le_lem_8689 D hy u
  have hs : √d' ≤ 3 * √δ := by
    rw [show (3 : ℝ) * √δ = √(9 * δ) by rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_step_353 : δ ≤ √δ := by
    have h := Real.sq_sqrt aux_sym_6035
    have h0 := Real.sqrt_nonneg δ
    have : √δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
    nlinarith
  have hfac : 1 + 4 * √d' + 2 * d' ≤ 1 + 26 * √δ := by nlinarith
  exact h_step_32498.trans (mul_le_mul_of_nonneg_right hfac hu)

theorem aux_le_lem_9318 (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : aux_sym_5527 D.n} (hγ : γ ∈ D.aux_sym_5807 M)
    {δ : ℝ} (aux_sym_6035 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : auxDef_9230 D y (auxDef_7060 γ.1 *ᵥ y - y) (auxDef_7060 γ.1 *ᵥ y - y) ≤ δ) (v : Fin D.n → ℤ) (j : ℕ) :
    auxDef_9230 D y (auxDef_5773 ((γ ^ j).1 *ᵥ v)) (auxDef_5773 ((γ ^ j).1 *ᵥ v)) ≤
      (1 + 26 * √δ) ^ j * auxDef_9230 D y (auxDef_5773 v) (auxDef_5773 v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : auxDef_5773 ((γ ^ (j + 1)).1 *ᵥ v) = auxDef_7060 γ.1 *ᵥ auxDef_5773 ((γ ^ j).1 *ᵥ v) := by
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, aux_eq_lem_4741]
    rw [e]
    have h := aux_le_lem_7932 D hy hγ aux_sym_6035 hδ1 hd (auxDef_5773 ((γ ^ j).1 *ᵥ v))
    have hpos : 0 ≤ 1 + 26 * √δ := by positivity
    calc _ ≤ (1 + 26 * √δ) * auxDef_9230 D y (auxDef_5773 ((γ ^ j).1 *ᵥ v)) (auxDef_5773 ((γ ^ j).1 *ᵥ v)) := h
      _ ≤ (1 + 26 * √δ) * ((1 + 26 * √δ) ^ j * auxDef_9230 D y (auxDef_5773 v) (auxDef_5773 v)) :=
          mul_le_mul_of_nonneg_left ih hpos
      _ = (1 + 26 * √δ) ^ (j + 1) * auxDef_9230 D y (auxDef_5773 v) (auxDef_5773 v) := by ring

theorem aux_le_lem_5960 (ε : ℝ) (hε : 0 ≤ ε) (j : ℕ) (hj : ε * j ≤ 1) : (1 + ε) ^ j ≤ 3 := by
  have h1 : (1 + ε) ^ j ≤ Real.exp ε ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp ε
    linarith
  have h2 : Real.exp ε ^ j = Real.exp (j * ε) := (Real.exp_nat_mul ε j).symm
  have h3 : Real.exp (j * ε) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h4 := Real.exp_one_lt_d9
  linarith

theorem le_of_det_lem (D : AuxStruct54) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (h_step_25974 : 1 ≤ (D.aux_sym_6532 y).det) (P : aux_sym_5527 D.n) {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ j, auxDef_9230 D y (auxDef_5773 (auxDef_9193 P.1 j)) (auxDef_5773 (auxDef_9193 P.1 j)) ≤ T)
    (γ : aux_sym_5527 D.n) (K J : ℕ) (hK : (4 * T) ^ D.n ≤ K) (aux_sym_5952 : J = (2 * K + 1) ^ D.n)
    (h_step_9405 : ∀ j ≤ J, ∀ i, auxDef_9230 D y (auxDef_5773 ((γ ^ j).1 *ᵥ auxDef_9193 P.1 i))
      (auxDef_5773 ((γ ^ j).1 *ᵥ auxDef_9193 P.1 i)) ≤ 3 * T) (i : Fin D.n) :
    ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ auxDef_9193 P.1 i = auxDef_9193 P.1 i := by
  set box : Finset (Fin D.n → ℤ) := Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ))
  have hcard : box.card = (2 * K + 1) ^ D.n := by
    rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  let f : ℕ → Fin D.n → ℤ := fun j => (P⁻¹).1 *ᵥ ((γ ^ j).1 *ᵥ auxDef_9193 P.1 i)
  have hmaps : ∀ j ∈ Finset.range (J + 1), f j ∈ box := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_Icc]
    have hc := le_of_det_lem_9 D hy h_step_25974 P hT (by linarith) (hP) _ (h_step_9405 j hj' i)
    have hb : ∀ k, |((f j k : ℤ) : ℝ)| ≤ K := fun k => by
      have := hc k
      have e : (3 * T + T) = 4 * T := by ring
      rw [e] at this
      exact this.trans hK
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := (abs_le.mp (hb k)).1; exact_mod_cast this
    · have := (abs_le.mp (hb k)).2; exact_mod_cast this
  have hlt : box.card < (Finset.range (J + 1)).card := by rw [hcard, Finset.card_range, ← aux_sym_5952]; omega
  obtain ⟨aux_sym_7167, hj1, aux_sym_4350, hj2, aux_sym_8036, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have h_step_1538 : ∀ u w : Fin D.n → ℤ, (P⁻¹).1 *ᵥ u = (P⁻¹).1 *ᵥ w → u = w := by
    intro u w h
    have := congrArg (fun z => P.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have hfix : ∀ a b, a < b → (γ ^ a).1 *ᵥ auxDef_9193 P.1 i = (γ ^ b).1 *ᵥ auxDef_9193 P.1 i →
      (γ ^ (b - a)).1 *ᵥ auxDef_9193 P.1 i = auxDef_9193 P.1 i := by
    intro a b hab h
    have e : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e, Units.val_mul, ← Matrix.mulVec_mulVec] at h
    have := congrArg (fun z => (γ ^ a)⁻¹.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this.symm
  have hJ1 : aux_sym_7167 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
  have hJ2 : aux_sym_4350 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
  have heq' := h_step_1538 _ _ heq
  rcases lt_or_gt_of_ne aux_sym_8036 with h | h
  · exact ⟨aux_sym_4350 - aux_sym_7167, by omega, by omega, hfix aux_sym_7167 aux_sym_4350 h heq'⟩
  · exact ⟨aux_sym_7167 - aux_sym_4350, by omega, by omega, hfix aux_sym_4350 aux_sym_7167 h heq'.symm⟩

theorem le_of_det_lem_2 (N : ℕ) (D : AuxStruct54) (X : ℕ) (hn : D.n ≤ N) (hS : auxDef_194 D) (hX : |(aux_sym_9261 D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : aux_sym_3583 D.n ℝ) (hT : AuxNs5263 D Z y) (γ : aux_sym_5527 D.n) (hγ : γ ∈ D.aux_sym_5807 M) (aux_sym_8036 : γ ≠ 1) (h3 : 3 ∣ M) :
    1 ≤ (X + Z + 2) ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) * aux_decl_452 D y (aux_sym_47 γ y) := by
  obtain ⟨P, hP0⟩ := le_of_det_lem_10 N D X hn hS hX Z y hT
  have hy := hT.1
  set b : ℝ := X + Z + 2 with hb
  set T : ℝ := b ^ (N * N + N + 1) with h_step_53689
  have hP : ∀ j, auxDef_9230 D y (auxDef_5773 (auxDef_9193 P.1 j)) (auxDef_5773 (auxDef_9193 P.1 j)) ≤ T := by
    intro j
    have := hP0 j
    rw [aux_eq_lem_7788] at this
    exact this
  have h_step_54353 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_step_1054 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by rw [hb]; linarith
  have h2b : (2 : ℝ) ≤ b := by rw [hb]; linarith
  have aux_sym_4786 : 0 ≤ T := by positivity
  have aux_sym_9572 : 1 ≤ T := one_le_pow₀ h1b
  have h_step_25974 : 1 ≤ (D.aux_sym_6532 y).det := by
    rw [det_eq_lem_80 D hy]
    have hpos := (aux_lem_5313 D hy).det_pos
    rw [det_eq_lem_80 D hy] at hpos
    have h_step_10306 : (aux_sym_9261 D.L ℤ).det ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have := Int.one_le_abs h_step_10306
    have h' : ((1 : ℤ) : ℝ) ≤ ((|(aux_sym_9261 D.L ℤ).det| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h'
  set A : ℝ := (4 * T) ^ D.n
  have h_step_37854 : 0 ≤ A := by positivity
  set K : ℕ := ⌈A⌉₊
  set J : ℕ := (2 * K + 1) ^ D.n
  have hK : A ≤ K := Nat.le_ceil A
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have h_step_48914 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  set B : ℝ := b ^ ((N * N + N + 1 + 2) * N + 3)
  have h_step_8061 : 4 * T ≤ b ^ (N * N + N + 1 + 2) := by
    rw [pow_add, h_step_53689]
    have : (4 : ℝ) ≤ b ^ 2 := by nlinarith
    nlinarith [one_le_pow₀ (n := N * N + N + 1) h1b]
  have hA : A ≤ b ^ ((N * N + N + 1 + 2) * N) := by
    calc A = (4 * T) ^ D.n := rfl
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ D.n := pow_le_pow_left₀ (by positivity) h_step_8061 _
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ N := pow_le_pow_right₀ (one_le_pow₀ h1b) hn
      _ = b ^ ((N * N + N + 1 + 2) * N) := by rw [← pow_mul]
  have hKr : (K : ℝ) ≤ 2 * b ^ ((N * N + N + 1 + 2) * N) := by
    have := Nat.ceil_lt_add_one h_step_37854
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    linarith
  have h2K : ((2 * K + 1 : ℕ) : ℝ) ≤ B := by
    push_cast
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    have h_step_21241 : (8 : ℝ) ≤ b ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2b 3
      norm_num at this; linarith
    calc 2 * (K : ℝ) + 1 ≤ 5 * b ^ ((N * N + N + 1 + 2) * N) := by linarith
      _ ≤ b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) := by nlinarith
      _ = B := by
          show b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) = b ^ ((N * N + N + 1 + 2) * N + 3)
          rw [← pow_add, Nat.add_comm 3]
  have hJB : (J : ℝ) ≤ B ^ N := by
    have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ h1b
    calc (J : ℝ) = ((2 * K + 1 : ℕ) : ℝ) ^ D.n := by rw [show J = (2 * K + 1) ^ D.n from rfl]; push_cast; ring
      _ ≤ B ^ D.n := pow_le_pow_left₀ (by positivity) h2K _
      _ ≤ B ^ N := pow_le_pow_right₀ hB1 hn
  have hc : (26 * (J : ℝ)) ^ 2 ≤ b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
    have h_step_42554 : (676 : ℝ) ≤ b ^ 10 := by
      have : (2 : ℝ) ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ (by norm_num) h2b 10
      norm_num at this; linarith
    calc (26 * (J : ℝ)) ^ 2 = 676 * (J : ℝ) ^ 2 := by ring
      _ ≤ b ^ 10 * (B ^ N) ^ 2 := by gcongr
      _ = b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  by_contra hlt
  push_neg at hlt
  set d := aux_decl_452 D y (aux_sym_47 γ y)
  have aux_sym_6653 : 0 ≤ d := aux_le_lem_8689 D hy _
  set δ : ℝ := (1 / (26 * (J : ℝ))) ^ 2
  have aux_sym_6035 : 0 ≤ δ := by positivity
  have h_step_15765 : (0 : ℝ) < 26 * J := by positivity
  have hδ1 : δ ≤ 1 := by
    have : 1 / (26 * (J : ℝ)) ≤ 1 := by rw [div_le_one h_step_15765]; linarith
    have h0 : 0 ≤ 1 / (26 * (J : ℝ)) := by positivity
    nlinarith
  have h_step_14344 : d ≤ δ := by
    have hbc : 0 < b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by positivity
    have h1 : d * (26 * (J : ℝ)) ^ 2 ≤ 1 := by
      calc d * (26 * (J : ℝ)) ^ 2 ≤ d * b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) :=
            mul_le_mul_of_nonneg_left hc aux_sym_6653
        _ ≤ 1 := by linarith
    rw [show δ = 1 / (26 * (J : ℝ)) ^ 2 by show (1 / (26 * (J : ℝ))) ^ 2 = 1 / (26 * (J : ℝ)) ^ 2; rw [div_pow, one_pow]]
    rw [le_div_iff₀ (by positivity)]
    exact h1
  have hsq : √δ = 1 / (26 * (J : ℝ)) := Real.sqrt_sq (by positivity)
  have h_step_9405 : ∀ j ≤ J, ∀ i, auxDef_9230 D y (auxDef_5773 ((γ ^ j).1 *ᵥ auxDef_9193 P.1 i))
      (auxDef_5773 ((γ ^ j).1 *ᵥ auxDef_9193 P.1 i)) ≤ 3 * T := by
    intro j hj i
    have h := aux_le_lem_9318 D hy hγ aux_sym_6035 hδ1 h_step_14344 (auxDef_9193 P.1 i) j
    have hε : 26 * √δ * j ≤ 1 := by
      rw [hsq]
      have : (j : ℝ) ≤ J := by exact_mod_cast hj
      rw [show 26 * (1 / (26 * (J : ℝ))) * j = j / J by field_simp]
      rw [div_le_one (by linarith)]
      exact this
    have h_step_54981 := aux_le_lem_5960 (26 * √δ) (by positivity) j hε
    have aux_sym_8999 := aux_le_lem_8689 D hy (auxDef_5773 (auxDef_9193 P.1 i))
    calc _ ≤ (1 + 26 * √δ) ^ j * auxDef_9230 D y (auxDef_5773 (auxDef_9193 P.1 i)) (auxDef_5773 (auxDef_9193 P.1 i)) := h
      _ ≤ 3 * T := mul_le_mul h_step_54981 (hP i) aux_sym_8999 (by norm_num)
  have hfix : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ auxDef_9193 P.1 i = auxDef_9193 P.1 i :=
    fun i => le_of_det_lem D hy h_step_25974 P aux_sym_4786 hP γ K J hK rfl h_step_9405 i
  have h_step_20489 : ∀ i, (γ ^ J.factorial).1 *ᵥ auxDef_9193 P.1 i = auxDef_9193 P.1 i := by
    intro i
    obtain ⟨k, aux_sym_6640, h_step_27728, hk⟩ := hfix i
    obtain ⟨m, hm⟩ := Nat.dvd_factorial aux_sym_6640 h_step_27728
    rw [hm, pow_mul]
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, hk, ih]
  have hL : (γ ^ J.factorial).1 = 1 := by
    have h1 : (γ ^ J.factorial).1 * P.1 = P.1 := by
      ext k i
      have := congrFun (h_step_20489 i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, auxDef_9193] using this
    calc (γ ^ J.factorial).1 = (γ ^ J.factorial).1 * P.1 * (P⁻¹).1 := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = 1 := by rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h_step_21196 := (aux_eq_lem_11432 D hγ).2
  have h_step_37899 : auxDef_3749 3 (γ.1 - 1) := by
    intro i j
    have := h_step_21196 i j
    exact (Int.natCast_dvd_natCast.mpr h3).trans this
  have hg := aux_eq_lem_6624 γ.1 h_step_37899 J.factorial (Nat.factorial_pos J) (by rw [← Units.val_pow_eq_pow_val, hL])
  exact aux_sym_8036 (Units.ext (by rw [hg, Units.val_one]))

theorem aux_lem_6024 : auxDef_4082 := by
  unfold auxDef_4082 AuxNs1431
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have h_step_54353 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_step_1054 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := le_of_det_lem_10 N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ aux_sym_8036 h3
    have aux_sym_6653 : 0 ≤ aux_decl_452 D y (aux_sym_47 γ y) := aux_le_lem_8689 D hT.1 _
    constructor
    · have h := le_of_det_lem_2 N D X hn hS hX M Z y hT γ hγ aux_sym_8036 h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) aux_sym_6653)
    · have h := le_of_det_lem_7 N D X hn hS hX M Z y hT γ hγ aux_sym_8036
      refine h.trans ?_
      have h_step_26893 : (1 : ℝ) ≤ 1 + aux_decl_452 D y (aux_sym_47 γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ h_step_26893 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)

end aux_sym_6671.aux_sym_10278
