import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs1376

def finsetDef_6 {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : Fin s :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose

theorem aux_le_lem_25 {s : ℕ} (g : Fin s → ℝ) (i₀ l : Fin s) : g (finsetDef_6 g i₀) ≤ g l :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose_spec.2 l (Finset.mem_univ _)

theorem i_inf_eq_lem_15 {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : ⨅ l, g l = g (finsetDef_6 g i₀) := by
  have : Nonempty (Fin s) := ⟨i₀⟩
  exact le_antisymm (ciInf_le (Set.finite_range g).bddBelow _) (le_ciInf fun l => aux_le_lem_25 g i₀ l)

def pre (E : Type) [Field E] [Algebra E aux_sym_7787] (a : aux_sym_7787) : E :=
  if h : AuxStruct101 E a then h.choose else 0

theorem aux_eq_lem_11157 {E : Type} [Field E] [Algebra E aux_sym_7787] {a : aux_sym_7787} (h : AuxStruct101 E a) :
    up (pre E a) = a := by
  unfold pre; rw [dif_pos h]; exact h.choose_spec

theorem alg_hom_eq_lem_173 {E : Type} [Field E] [Algebra E aux_sym_7787] {a : aux_sym_7787} (h : AuxStruct101 E a) :
    algebraMap E aux_sym_7787 (pre E a) = a :=
  aux_eq_lem_11157 h

section

variable {K : Type} [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]

theorem aux_sym_1014 (hC : AuxNs2638) (P : aux_sym_9762 aux_sym_7787 K) {n : ℤ} (c : aux_sym_7787) {a : K} (h : P.aux_decl_218 n a) :
    P.aux_decl_218 n (algebraMap aux_sym_7787 K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap aux_sym_7787 K c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [hC.aux_sym_7194 aux_sym_7787 K P _ _ hc' ha, hC.fld_124 aux_sym_7787 K P c hc, zero_add]
  exact h

theorem aux_lem_611 (hC : AuxNs2638) (P : aux_sym_9762 aux_sym_7787 K) {a : K} {c : aux_sym_7787}
    (h : P.aux_decl_218 1 (a - algebraMap aux_sym_7787 K c)) : P.val a = c := by
  have hex : ∃ c : aux_sym_7787, P.aux_decl_218 1 (a - algebraMap aux_sym_7787 K c) := ⟨c, h⟩
  have h' := hex.choose_spec
  have aux_sym_6589 : P.val a = hex.choose := by unfold aux_sym_9762.val; rw [dif_pos hex]
  rw [aux_sym_6589]
  by_contra aux_sym_8036
  have hd : P.aux_decl_218 1 (algebraMap aux_sym_7787 K (hex.choose - c)) := by
    have := hC.aux_sym_3120 aux_sym_7787 K P 1 _ _ h (aux_sym_1014 hC P (-1) h')
    convert this using 1
    simp only [map_sub, map_neg, map_one]
    ring
  have hne' : hex.choose - c ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  rcases hd with hd | hd
  · exact hne' ((map_eq_zero _).mp hd)
  · rw [hC.fld_124 aux_sym_7787 K P _ hne'] at hd
    omega

theorem sum_lem_4 (hC : AuxNs2638) (P : aux_sym_9762 aux_sym_7787 K) {r : ℕ} (c : Fin r → aux_sym_7787) (f : Fin r → K)
    (hf : ∀ j, P.aux_decl_218 0 (f j)) : P.val (∑ j, c j • f j) = ∑ j, c j * P.val (f j) := by
  apply aux_lem_611 hC P
  have e : ∑ j, c j • f j - algebraMap aux_sym_7787 K (∑ j, c j * P.val (f j)) =
      ∑ j, algebraMap aux_sym_7787 K (c j) * (f j - algebraMap aux_sym_7787 K (P.val (f j))) := by
    simp only [map_sum, map_mul, Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact Finset.sum_induction _ (P.aux_decl_218 1) (fun x y hx hy => hC.aux_sym_3120 aux_sym_7787 K P 1 x y hx hy)
    (Or.inl rfl) fun j _ => aux_sym_1014 hC P (c j) (hC.aux_sym_7926 aux_sym_7787 K P (f j) (hf j))

end

section

variable {K E : Type} [Field K] [Algebra aux_sym_7787 K] [Field E] [Algebra E aux_sym_7787] (v : E → ℝ)
  (X : Frame aux_sym_7787 K) {s N : ℕ} (b : Fin s → aux_sym_7787) (w : ℕ) {r : ℕ} (f : Fin r → K)

def aux_sym_3679 (Q : {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}) : Fin s :=
  finsetDef_6 (fun l => v (pre E (Q.1.val X.x) - pre E (b l))) Q.2.2.choose

def aux_sym_6188 (i : Fin r) (Q : {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}) : E :=
  pre E (Q.1.val (f i)) * (pre E (Q.1.val X.x) - pre E (b (aux_sym_3679 v X b Q))) ^ w

theorem matrix_det_lem_11 (Q : Fin r → {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}) :
    (Matrix.of fun i j => aux_sym_6188 v X b w f i (Q j)).det =
      (∏ j, (pre E ((Q j).1.val X.x) - pre E (b (aux_sym_3679 v X b (Q j)))) ^ w) *
        (Matrix.of fun i j => pre E ((Q j).1.val (f i))).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [aux_sym_6188, mul_comm]

theorem aux_lem_444 (v' : AbsoluteValue aux_sym_7787 ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, AuxStruct101 E (b l)) (Q : {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q})
    (hx : AuxStruct101 E (Q.1.val X.x)) :
    ⨅ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b (aux_sym_3679 v X b Q))) := by
  have hg : ∀ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b l)) := fun l => by
    rw [← hv']
    congr 1
    simp only [up, map_sub]
    exact (congrArg₂ (· - ·) (aux_eq_lem_11157 hx) (aux_eq_lem_11157 (hb l))).symm
  simp only [hg]
  exact i_inf_eq_lem_15 _ _

theorem matrix_det_eq_lem_67 (v : AbsoluteValue E ℝ) (v' : AbsoluteValue aux_sym_7787 ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, AuxStruct101 E (b l)) (hx : ∀ Q : {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}, AuxStruct101 E (Q.1.val X.x))
    (hfv : ∀ Q : {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}, ∀ i, AuxStruct101 E (Q.1.val (f i)))
    (Q : Fin r → {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}) :
    det_aux v' X b w f (fun j => (Q j).1) = v (Matrix.of fun i j => aux_sym_6188 v X b w f i (Q j)).det := by
  have hM : (Matrix.of fun i j => (Q j).1.val (f i)) =
      (algebraMap E aux_sym_7787).mapMatrix (Matrix.of fun i j => pre E ((Q j).1.val (f i))) := by
    ext i j
    simp [aux_eq_lem_11157 (hfv _ _)]
  unfold det_aux
  rw [matrix_det_lem_11, map_mul, map_prod, hM, ← RingHom.map_det, hv', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, aux_lem_444 v X b v' hv' hb (Q j) (hx (Q j))]

end

end AuxNs1376

theorem AuxNs1376 : auxDef_3097 := by
  intro hC h_step_36498 hG h_step_46992 N₀ N w K _ _ _ X s b hB aux_sym_8921 hN hw r f hli hf
  obtain ⟨hfin, hsep⟩ := hG N₀ N w K X s b hB aux_sym_8921 hN hw
  obtain ⟨Q₀, h_step_38679, h_step_53626⟩ := hsep r f hli hf
  have : Finite {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q} := hfin.to_subtype
  refine ⟨hfin.toFinset.biUnion
    (fun Q => insert (Q.val X.x) (Finset.univ.image fun i => Q.val (f i)))
    ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ aux_sym_5944
  have hb : ∀ l, AuxStruct101 E (b l) := fun l =>
    aux_sym_5944 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hx : ∀ Q : {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}, AuxStruct101 E (Q.1.val X.x) := fun Q =>
    aux_sym_5944 _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨Q.1, hfin.mem_toFinset.mpr Q.2, Finset.mem_insert_self _ _⟩))
  have hfv : ∀ Q : {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}, ∀ i, AuxStruct101 E (Q.1.val (f i)) := fun Q i =>
    aux_sym_5944 _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Q.1, hfin.mem_toFinset.mpr Q.2,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))
  let Q₁ : Fin r → {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q} := fun j => ⟨Q₀ j, (h_step_38679 j).1⟩
  have h_step_14710 : (Matrix.of fun i j => AuxNs1376.pre E ((Q₁ j).1.val (f i))).det ≠ 0 := by
    intro h
    apply h_step_53626
    have e : (Matrix.of fun i j => (Q₀ j).val (f i)) =
        (algebraMap E aux_sym_7787).mapMatrix
          (Matrix.of fun i j => AuxNs1376.pre E ((Q₁ j).1.val (f i))) := by
      ext i j
      exact (AuxNs1376.alg_hom_eq_lem_173 (hfv (Q₁ j) i)).symm
    rw [e, ← RingHom.map_det, h, map_zero]
  have hc : ∀ j l, AuxNs1376.pre E ((Q₁ j).1.val X.x) - AuxNs1376.pre E (b l) ≠ 0 := by
    intro j l h
    apply (h_step_38679 j).2
    refine ⟨l, ?_⟩
    have e := congrArg (algebraMap E aux_sym_7787) h
    rw [map_sub, AuxNs1376.alg_hom_eq_lem_173 (hx _), AuxNs1376.alg_hom_eq_lem_173 (hb l), map_zero, sub_eq_zero] at e
    exact e.symm
  have hvol : ∀ v' : AbsoluteValue aux_sym_7787 ℝ, iSupDef_4 v' X b N w f =
      ⨆ Q : Fin r → {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}, det_aux v' X b w f (fun j => (Q j).1) := by
    intro v'
    rw [← (Equiv.subtypePiEquivPi (p := fun _ Q => auxDef_6023 X b N Q)).iSup_comp]
    rfl
  refine ⟨fun T => ?fin, fun v => ?inf⟩
  case inf =>
    have aux_sym_8036 : (Matrix.of fun i j => AuxNs1376.aux_sym_6188 v X b w f i (Q₁ j)).det ≠ 0 := by
      rw [AuxNs1376.matrix_det_lem_11]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j _)) h_step_14710
    obtain ⟨γ, h_step_33313, h_step_49831⟩ :=
      h_step_46992 E {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q} v r (AuxNs1376.aux_sym_6188 v X b w f) ⟨Q₁, aux_sym_8036⟩
    refine ⟨γ, fun v' hv' => ⟨?_, fun i => ?_⟩⟩
    · rw [hvol]
      simp only [AuxNs1376.matrix_det_eq_lem_67 X b w f v v' hv' hb hx hfv]
      exact h_step_33313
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
      · have aux_sym_1561 : ∀ j, Q.aux_decl_218 0 (f j) := fun j =>
          (h_step_36498 K X s b hB w (f j) (hf j) Q hQ.1 hQb).1
        rw [AuxNs1376.sum_lem_4 hC Q _ f aux_sym_1561, AuxNs1376.aux_lem_444 v X b v' hv' hb ⟨Q, hQ⟩ (hx ⟨Q, hQ⟩)]
        have e1 : ∑ j, γ i j * AuxNs1376.aux_sym_6188 v X b w f j ⟨Q, hQ⟩ =
            (∑ j, γ i j * AuxNs1376.pre E (Q.val (f j))) *
              (AuxNs1376.pre E (Q.val X.x) -
                AuxNs1376.pre E (b (AuxNs1376.aux_sym_3679 v X b ⟨Q, hQ⟩))) ^ w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [AuxNs1376.aux_sym_6188]
          ring
        have e2 : v' (∑ j, up (γ i j) * Q.val (f j)) =
            v (∑ j, γ i j * AuxNs1376.pre E (Q.val (f j))) := by
          rw [← hv']
          congr 1
          simp only [up, map_sum, map_mul, AuxNs1376.alg_hom_eq_lem_173 (hfv ⟨Q, hQ⟩ _)]
        rw [e2, ← map_pow, ← map_mul, ← e1]
        exact h_step_49831 i ⟨Q, hQ⟩
  case fin =>
    have key : ∀ e : E, {v : FinitePlace E | e ≠ 0 ∧ v e ≠ 1}.Finite := by
      intro e
      by_cases he : e = 0
      · simp [he]
      · have hs : (Function.mulSupport fun v : FinitePlace E => v e).Finite :=
          FinitePlace.hasFiniteMulSupport he
        exact hs.subset fun v aux_sym_6589 => aux_sym_6589.2
    have h_step_21078 : ((⋃ Q : Fin r → {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q},
        {v : FinitePlace E | (Matrix.of fun i j => AuxNs1376.pre E ((Q j).1.val (f i))).det ≠ 0 ∧
          v (Matrix.of fun i j => AuxNs1376.pre E ((Q j).1.val (f i))).det ≠ 1}) ∪
        ⋃ (Q : {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}) (l : Fin s),
          {v : FinitePlace E | AuxNs1376.pre E (Q.1.val X.x) - AuxNs1376.pre E (b l) ≠ 0 ∧
            v (AuxNs1376.pre E (Q.1.val X.x) - AuxNs1376.pre E (b l)) ≠ 1}).Finite :=
      (Set.finite_iUnion fun Q => key _).union
        (Set.finite_iUnion fun Q => Set.finite_iUnion fun l => key _)
    refine h_step_21078.subset fun v aux_sym_6589 => ?_
    by_contra hnot
    apply aux_sym_6589
    have h1 : ∀ Q : Fin r → {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q},
        (Matrix.of fun i j => AuxNs1376.pre E ((Q j).1.val (f i))).det ≠ 0 →
          v.1 (Matrix.of fun i j => AuxNs1376.pre E ((Q j).1.val (f i))).det = 1 := fun Q h => by
      by_contra h'
      exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨Q, h, h'⟩))
    have h2 : ∀ (Q : {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}) (l : Fin s),
        AuxNs1376.pre E (Q.1.val X.x) - AuxNs1376.pre E (b l) ≠ 0 →
          v.1 (AuxNs1376.pre E (Q.1.val X.x) - AuxNs1376.pre E (b l)) = 1 := fun Q l h => by
      by_contra h'
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨Q, l, h, h'⟩))
    have hle : ∀ e : E, (e ≠ 0 → v.1 e = 1) → v.1 e ≤ 1 := fun e he => by
      by_cases h : e = 0
      · simp [h]
      · exact (he h).le
    rw [hvol]
    simp only [AuxNs1376.matrix_det_eq_lem_67 X b w f v.1 (T.fin v) (T.aux_sym_5051 v) hb hx hfv,
      AuxNs1376.matrix_det_lem_11, map_mul, map_prod, map_pow]
    have : Nonempty (Fin r → {Q : aux_sym_9762 aux_sym_7787 K // auxDef_6023 X b N Q}) := ⟨Q₁⟩
    apply le_antisymm
    · refine ciSup_le fun Q => ?_
      exact mul_le_one₀ (Finset.prod_le_one₀ (fun j _ => pow_nonneg (v.1.nonneg _) _)
        fun j _ => pow_le_one₀ (v.1.nonneg _) (hle _ (h2 _ _))) (v.1.nonneg _) (hle _ (h1 Q))
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove Q₁ ?_
      rw [h1 Q₁ h_step_14710, Finset.prod_eq_one fun j _ => by rw [h2 _ _ (hc j _), one_pow], mul_one]

end aux_sym_5167.AuxNs6225.aux_sym_3661
