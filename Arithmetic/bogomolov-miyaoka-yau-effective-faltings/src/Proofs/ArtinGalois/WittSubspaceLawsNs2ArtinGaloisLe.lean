import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs550

def IsArtinGaloisLePred2 {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : Fin s :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose

theorem artin_galois_le_lem_6 {s : ℕ} (g : Fin s → ℝ) (i₀ l : Fin s) : g (IsArtinGaloisLePred2 g i₀) ≤ g l :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose_spec.2 l (Finset.mem_univ _)

theorem artin_galois_eq_lem_5106 {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : ⨅ l, g l = g (IsArtinGaloisLePred2 g i₀) := by
  have : Nonempty (Fin s) := ⟨i₀⟩
  exact le_antisymm (ciInf_le (Set.finite_range g).bddBelow _) (le_ciInf fun l => artin_galois_le_lem_6 g i₀ l)

def pre (E : Type) [Field E] [Algebra E ArtinGaloisStruct462] (a : ArtinGaloisStruct462) : E :=
  if h : ArtinGaloisNs846 E a then h.choose else 0

theorem artin_galois_eq_lem_7018 {E : Type} [Field E] [Algebra E ArtinGaloisStruct462] {a : ArtinGaloisStruct462} (h : ArtinGaloisNs846 E a) :
    up (pre E a) = a := by
  unfold pre; rw [dif_pos h]; exact h.choose_spec

theorem artin_galois_eq_lem_4570 {E : Type} [Field E] [Algebra E ArtinGaloisStruct462] {a : ArtinGaloisStruct462} (h : ArtinGaloisNs846 E a) :
    algebraMap E ArtinGaloisStruct462 (pre E a) = a :=
  artin_galois_eq_lem_7018 h

section

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K]

theorem matrix_linear_le_lem_176 (hC : LinearRecurrenceNs64) (P : Place ArtinGaloisStruct462 K) {n : ℤ} (c : ArtinGaloisStruct462) {a : K} (h : P.suppSumProdDef n a) :
    P.suppSumProdDef n (algebraMap ArtinGaloisStruct462 K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap ArtinGaloisStruct462 K c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [hC.val_eq_lem_308 ArtinGaloisStruct462 K P _ _ hc' ha, hC.val_fld_270 ArtinGaloisStruct462 K P c hc, zero_add]
  exact h

theorem matrix_linear_eq_lem_226 (hC : LinearRecurrenceNs64) (P : Place ArtinGaloisStruct462 K) {a : K} {c : ArtinGaloisStruct462}
    (h : P.suppSumProdDef 1 (a - algebraMap ArtinGaloisStruct462 K c)) : P.val a = c := by
  have hex : ∃ c : ArtinGaloisStruct462, P.suppSumProdDef 1 (a - algebraMap ArtinGaloisStruct462 K c) := ⟨c, h⟩
  have h' := hex.choose_spec
  have core_arithmetic_eq_lem_15176 : P.val a = hex.choose := by unfold Place.val; rw [dif_pos hex]
  rw [core_arithmetic_eq_lem_15176]
  by_contra coeff_ne_zero_of_val_lem
  have hd : P.suppSumProdDef 1 (algebraMap ArtinGaloisStruct462 K (hex.choose - c)) := by
    have := hC.artinGaloisDef_482 ArtinGaloisStruct462 K P 1 _ _ h (matrix_linear_le_lem_176 hC P (-1) h')
    convert this using 1
    simp only [map_sub, map_neg, map_one]
    ring
  have hne' : hex.choose - c ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  rcases hd with hd | hd
  · exact hne' ((map_eq_zero _).mp hd)
  · rw [hC.val_fld_270 ArtinGaloisStruct462 K P _ hne'] at hd
    omega

theorem sum_mem_lem_4 (hC : LinearRecurrenceNs64) (P : Place ArtinGaloisStruct462 K) {r : ℕ} (c : Fin r → ArtinGaloisStruct462) (f : Fin r → K)
    (hf : ∀ j, P.suppSumProdDef 0 (f j)) : P.val (∑ j, c j • f j) = ∑ j, c j * P.val (f j) := by
  apply matrix_linear_eq_lem_226 hC P
  have e : ∑ j, c j • f j - algebraMap ArtinGaloisStruct462 K (∑ j, c j * P.val (f j)) =
      ∑ j, algebraMap ArtinGaloisStruct462 K (c j) * (f j - algebraMap ArtinGaloisStruct462 K (P.val (f j))) := by
    simp only [map_sum, map_mul, Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact Finset.sum_induction _ (P.suppSumProdDef 1) (fun x y hx hy => hC.artinGaloisDef_482 ArtinGaloisStruct462 K P 1 x y hx hy)
    (Or.inl rfl) fun j _ => matrix_linear_le_lem_176 hC P (c j) (hC.val_fld_4816 ArtinGaloisStruct462 K P (f j) (hf j))

end

section

variable {K E : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [Field E] [Algebra E ArtinGaloisStruct462] (v : E → ℝ)
  (X : Frame ArtinGaloisStruct462 K) {s N : ℕ} (b : Fin s → ArtinGaloisStruct462) (w : ℕ) {r : ℕ} (f : Fin r → K)

def sum_ne_zero_of_abs_lem (Q : {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}) : Fin s :=
  IsArtinGaloisLePred2 (fun l => v (pre E (Q.1.val X.x) - pre E (b l))) Q.2.2.choose

def artinGaloisDef_934 (i : Fin r) (Q : {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}) : E :=
  pre E (Q.1.val (f i)) * (pre E (Q.1.val X.x) - pre E (b (sum_ne_zero_of_abs_lem v X b Q))) ^ w

theorem matrix_det_prod_eq_lem_26 (Q : Fin r → {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}) :
    (Matrix.of fun i j => artinGaloisDef_934 v X b w f i (Q j)).det =
      (∏ j, (pre E ((Q j).1.val X.x) - pre E (b (sum_ne_zero_of_abs_lem v X b (Q j)))) ^ w) *
        (Matrix.of fun i j => pre E ((Q j).1.val (f i))).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [artinGaloisDef_934, mul_comm]

theorem artin_galois_eq_lem_90 (v' : AbsoluteValue ArtinGaloisStruct462 ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, ArtinGaloisNs846 E (b l)) (Q : {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q})
    (hx : ArtinGaloisNs846 E (Q.1.val X.x)) :
    ⨅ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b (sum_ne_zero_of_abs_lem v X b Q))) := by
  have hg : ∀ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b l)) := fun l => by
    rw [← hv']
    congr 1
    simp only [up, map_sub]
    exact (congrArg₂ (· - ·) (artin_galois_eq_lem_7018 hx) (artin_galois_eq_lem_7018 (hb l))).symm
  simp only [hg]
  exact artin_galois_eq_lem_5106 _ _

theorem matrix_det_eq_lem_182 (v : AbsoluteValue E ℝ) (v' : AbsoluteValue ArtinGaloisStruct462 ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, ArtinGaloisNs846 E (b l)) (hx : ∀ Q : {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}, ArtinGaloisNs846 E (Q.1.val X.x))
    (hfv : ∀ Q : {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}, ∀ i, ArtinGaloisNs846 E (Q.1.val (f i)))
    (Q : Fin r → {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}) :
    wittSubspaceDef_946 v' X b w f (fun j => (Q j).1) = v (Matrix.of fun i j => artinGaloisDef_934 v X b w f i (Q j)).det := by
  have hM : (Matrix.of fun i j => (Q j).1.val (f i)) =
      (algebraMap E ArtinGaloisStruct462).mapMatrix (Matrix.of fun i j => pre E ((Q j).1.val (f i))) := by
    ext i j
    simp [artin_galois_eq_lem_7018 (hfv _ _)]
  unfold wittSubspaceDef_946
  rw [matrix_det_prod_eq_lem_26, map_mul, map_prod, hM, ← RingHom.map_det, hv', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, artin_galois_eq_lem_90 v X b v' hv' hb (Q j) (hx (Q j))]

end

end ArtinGaloisNs550

theorem ArtinGaloisNs550 : IsWittSubspaceEqPred358 := by
  intro hC h_ne_zero_hyp_1314 hG h_eq_hyp_8192 N₀ N w K _ _ _ X s b hB IsPolyCoeffNatDegLePred6 hN hw r f hli hf
  obtain ⟨hfin, hsep⟩ := hG N₀ N w K X s b hB IsPolyCoeffNatDegLePred6 hN hw
  obtain ⟨Q₀, h_step_hyp_43780, h_det_ne_zero_hyp_64⟩ := hsep r f hli hf
  have : Finite {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q} := hfin.to_subtype
  refine ⟨hfin.toFinset.biUnion
    (fun Q => insert (Q.val X.x) (Finset.univ.image fun i => Q.val (f i)))
    ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ IsConvexMeasureExistsPred82
  have hb : ∀ l, ArtinGaloisNs846 E (b l) := fun l =>
    IsConvexMeasureExistsPred82 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hx : ∀ Q : {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}, ArtinGaloisNs846 E (Q.1.val X.x) := fun Q =>
    IsConvexMeasureExistsPred82 _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨Q.1, hfin.mem_toFinset.mpr Q.2, Finset.mem_insert_self _ _⟩))
  have hfv : ∀ Q : {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}, ∀ i, ArtinGaloisNs846 E (Q.1.val (f i)) := fun Q i =>
    IsConvexMeasureExistsPred82 _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Q.1, hfin.mem_toFinset.mpr Q.2,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))
  let Q₁ : Fin r → {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q} := fun j => ⟨Q₀ j, (h_step_hyp_43780 j).1⟩
  have h_exp_hyp_50 : (Matrix.of fun i j => ArtinGaloisNs550.pre E ((Q₁ j).1.val (f i))).det ≠ 0 := by
    intro h
    apply h_det_ne_zero_hyp_64
    have e : (Matrix.of fun i j => (Q₀ j).val (f i)) =
        (algebraMap E ArtinGaloisStruct462).mapMatrix
          (Matrix.of fun i j => ArtinGaloisNs550.pre E ((Q₁ j).1.val (f i))) := by
      ext i j
      exact (ArtinGaloisNs550.artin_galois_eq_lem_4570 (hfv (Q₁ j) i)).symm
    rw [e, ← RingHom.map_det, h, map_zero]
  have hc : ∀ j l, ArtinGaloisNs550.pre E ((Q₁ j).1.val X.x) - ArtinGaloisNs550.pre E (b l) ≠ 0 := by
    intro j l h
    apply (h_step_hyp_43780 j).2
    refine ⟨l, ?_⟩
    have e := congrArg (algebraMap E ArtinGaloisStruct462) h
    rw [map_sub, ArtinGaloisNs550.artin_galois_eq_lem_4570 (hx _), ArtinGaloisNs550.artin_galois_eq_lem_4570 (hb l), map_zero, sub_eq_zero] at e
    exact e.symm
  have hvol : ∀ v' : AbsoluteValue ArtinGaloisStruct462 ℝ, IsWittSubspaceEqPred1374 v' X b N w f =
      ⨆ Q : Fin r → {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}, wittSubspaceDef_946 v' X b w f (fun j => (Q j).1) := by
    intro v'
    rw [← (Equiv.subtypePiEquivPi (p := fun _ Q => IsWittSubspaceExistsPred130 X b N Q)).iSup_comp]
    rfl
  refine ⟨fun T => ?fin, fun v => ?inf⟩
  case inf =>
    have coeff_ne_zero_of_val_lem : (Matrix.of fun i j => ArtinGaloisNs550.artinGaloisDef_934 v X b w f i (Q₁ j)).det ≠ 0 := by
      rw [ArtinGaloisNs550.matrix_det_prod_eq_lem_26]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j _)) h_exp_hyp_50
    obtain ⟨γ, h_coeff_hyp_50, h_step_hyp_56298⟩ :=
      h_eq_hyp_8192 E {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q} v r (ArtinGaloisNs550.artinGaloisDef_934 v X b w f) ⟨Q₁, coeff_ne_zero_of_val_lem⟩
    refine ⟨γ, fun v' hv' => ⟨?_, fun i => ?_⟩⟩
    · rw [hvol]
      simp only [ArtinGaloisNs550.matrix_det_eq_lem_182 X b w f v v' hv' hb hx hfv]
      exact h_coeff_hyp_50
    · intro Q hQ
      by_cases hQb : Q.val X.x ∈ Set.range b
      · obtain ⟨l₀, hl₀⟩ := hQb
        have h0 : ⨅ l, v' (Q.val X.x - b l) = 0 := by
          have : Nonempty (Fin s) := ⟨l₀⟩
          refine le_antisymm ?_ (le_ciInf fun l => v'.nonneg _)
          refine (ciInf_le (Set.finite_range _).bddBelow l₀).trans ?_
          rw [hl₀, sub_self, map_zero]
        rw [h0, zero_pow hw.ne', mul_zero]
        exact zero_le_one
      · have IsSumExistsPred28 : ∀ j, Q.suppSumProdDef 0 (f j) := fun j =>
          (h_ne_zero_hyp_1314 K X s b hB w (f j) (hf j) Q hQ.1 hQb).1
        rw [ArtinGaloisNs550.sum_mem_lem_4 hC Q _ f IsSumExistsPred28, ArtinGaloisNs550.artin_galois_eq_lem_90 v X b v' hv' hb ⟨Q, hQ⟩ (hx ⟨Q, hQ⟩)]
        have e1 : ∑ j, γ i j * ArtinGaloisNs550.artinGaloisDef_934 v X b w f j ⟨Q, hQ⟩ =
            (∑ j, γ i j * ArtinGaloisNs550.pre E (Q.val (f j))) *
              (ArtinGaloisNs550.pre E (Q.val X.x) -
                ArtinGaloisNs550.pre E (b (ArtinGaloisNs550.sum_ne_zero_of_abs_lem v X b ⟨Q, hQ⟩))) ^ w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [ArtinGaloisNs550.artinGaloisDef_934]
          ring
        have e2 : v' (∑ j, up (γ i j) * Q.val (f j)) =
            v (∑ j, γ i j * ArtinGaloisNs550.pre E (Q.val (f j))) := by
          rw [← hv']
          congr 1
          simp only [up, map_sum, map_mul, ArtinGaloisNs550.artin_galois_eq_lem_4570 (hfv ⟨Q, hQ⟩ _)]
        rw [e2, ← map_pow, ← map_mul, ← e1]
        exact h_step_hyp_56298 i ⟨Q, hQ⟩
  case fin =>
    have key : ∀ e : E, {v : FinitePlace E | e ≠ 0 ∧ v e ≠ 1}.Finite := by
      intro e
      by_cases he : e = 0
      · simp [he]
      · have hs : (Function.mulSupport fun v : FinitePlace E => v e).Finite :=
          FinitePlace.hasFiniteMulSupport he
        exact hs.subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2
    have h_step_hyp_23802 : ((⋃ Q : Fin r → {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q},
        {v : FinitePlace E | (Matrix.of fun i j => ArtinGaloisNs550.pre E ((Q j).1.val (f i))).det ≠ 0 ∧
          v (Matrix.of fun i j => ArtinGaloisNs550.pre E ((Q j).1.val (f i))).det ≠ 1}) ∪
        ⋃ (Q : {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}) (l : Fin s),
          {v : FinitePlace E | ArtinGaloisNs550.pre E (Q.1.val X.x) - ArtinGaloisNs550.pre E (b l) ≠ 0 ∧
            v (ArtinGaloisNs550.pre E (Q.1.val X.x) - ArtinGaloisNs550.pre E (b l)) ≠ 1}).Finite :=
      (Set.finite_iUnion fun Q => key _).union
        (Set.finite_iUnion fun Q => Set.finite_iUnion fun l => key _)
    refine h_step_hyp_23802.subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra hnot
    apply core_arithmetic_eq_lem_15176
    have h1 : ∀ Q : Fin r → {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q},
        (Matrix.of fun i j => ArtinGaloisNs550.pre E ((Q j).1.val (f i))).det ≠ 0 →
          v.1 (Matrix.of fun i j => ArtinGaloisNs550.pre E ((Q j).1.val (f i))).det = 1 := fun Q h => by
      by_contra h'
      exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨Q, h, h'⟩))
    have h2 : ∀ (Q : {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}) (l : Fin s),
        ArtinGaloisNs550.pre E (Q.1.val X.x) - ArtinGaloisNs550.pre E (b l) ≠ 0 →
          v.1 (ArtinGaloisNs550.pre E (Q.1.val X.x) - ArtinGaloisNs550.pre E (b l)) = 1 := fun Q l h => by
      by_contra h'
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨Q, l, h, h'⟩))
    have hle : ∀ e : E, (e ≠ 0 → v.1 e = 1) → v.1 e ≤ 1 := fun e he => by
      by_cases h : e = 0
      · simp [h]
      · exact (he h).le
    rw [hvol]
    simp only [ArtinGaloisNs550.matrix_det_eq_lem_182 X b w f v.1 (T.fin v) (T.mvpoly_poly_exists_lem_152 v) hb hx hfv,
      ArtinGaloisNs550.matrix_det_prod_eq_lem_26, map_mul, map_prod, map_pow]
    have : Nonempty (Fin r → {Q : Place ArtinGaloisStruct462 K // IsWittSubspaceExistsPred130 X b N Q}) := ⟨Q₁⟩
    apply le_antisymm
    · refine ciSup_le fun Q => ?_
      exact mul_le_one₀ (Finset.prod_le_one₀ (fun j _ => pow_nonneg (v.1.nonneg _) _)
        fun j _ => pow_le_one₀ (v.1.nonneg _) (hle _ (h2 _ _))) (v.1.nonneg _) (hle _ (h1 Q))
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove Q₁ ?_
      rw [h1 Q₁ h_exp_hyp_50, Finset.prod_eq_one fun j _ => by rw [h2 _ _ (hc j _), one_pow], mul_one]

end Arithmetic2.Parshin.WittSubspaceLawsNs2
