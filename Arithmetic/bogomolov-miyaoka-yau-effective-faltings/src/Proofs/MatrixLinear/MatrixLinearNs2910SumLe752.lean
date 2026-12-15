import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearNs2910

open Module CoreArithmeticNs3662
open scoped NNReal

theorem sum_le_lem_752 (s : ℕ → ℝ) (n : ℕ) (k c : ℝ) (hc : 0 ≤ c)
    (hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + c)
    (hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k) :
    ∑ i ∈ Finset.range n, max 0 (s i) ≤ k + n * n * c := by
  classical
  by_cases h : ∃ j, j < n ∧ s j < 0
  · have hj : Nat.find h < n ∧ s (Nat.find h) < 0 := Nat.find_spec h
    set j := Nat.find h
    have hlt : ∀ i < j, 0 ≤ s i := fun i hi => by
      have := Nat.find_min h hi
      push Not at this
      exact this (hi.trans hj.1)
    have h_finrank_le_hyp_142 : ∀ i, j ≤ i → i < n → s i ≤ s j + ((i - j : ℕ) : ℝ) * c := by
      intro i hji
      induction i, hji using Nat.le_induction with
      | base => intro _; simp
      | succ i hji ih =>
        intro core_arithmetic_prop_lem_2620
        have h1 := hmono i core_arithmetic_prop_lem_2620
        have h2 := ih (by omega)
        have h3 : ((i + 1 - j : ℕ) : ℝ) = ((i - j : ℕ) : ℝ) + 1 := by
          rw [show i + 1 - j = (i - j) + 1 by omega]; push_cast; ring
        rw [h3]; linarith
    rw [← Finset.sum_range_add_sum_Ico _ hj.1.le]
    have h1 : ∑ i ∈ Finset.range j, max 0 (s i) = ∑ i ∈ Finset.range j, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (hlt i (Finset.mem_range.1 hi))
    have h2 : ∑ i ∈ Finset.Ico j n, max 0 (s i) ≤ ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hji, core_arithmetic_prop_lem_2620⟩ := Finset.mem_Ico.1 hi
      have hg := h_finrank_le_hyp_142 i hji core_arithmetic_prop_lem_2620
      have hb : ((i - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i - j ≤ n)
      have hb' := mul_le_mul_of_nonneg_right hb hc
      exact max_le (by positivity) (by linarith [hj.2])
    have h3 : ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) ≤ n * (n * c) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 := hpre j hj.1.le
    rw [h1]
    nlinarith
  · push Not at h
    have h1 : ∑ i ∈ Finset.range n, max 0 (s i) = ∑ i ∈ Finset.range n, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (h i (Finset.mem_range.1 hi))
    rw [h1]
    have h2 := hpre n le_rfl
    have h3 : 0 ≤ (n : ℝ) * n * c := by positivity
    linarith

theorem submodule_abs_lt_lem_6 {V : Type} (e : ℕ → V) (i : ℕ) : Set.range (fun j : Fin i => e j) = e '' {j | j < i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

variable (Ω) in
def IsSubmoduleAbsLtPred10 (e : ℕ → V) (i : ℕ) : Submodule Ω V := Submodule.span Ω (e '' {j | j < i})

theorem matrix_linear_eq_lem_11154 (e : ℕ → V) : IsSubmoduleAbsLtPred10 Ω e 0 = ⊥ := by simp [IsSubmoduleAbsLtPred10]

theorem abs_lt_lem_296 (e : ℕ → V) (i : ℕ) : IsSubmoduleAbsLtPred10 Ω e (i + 1) = IsSubmoduleAbsLtPred10 Ω e i ⊔ Ω ∙ e i := by
  have : e '' {j | j < i + 1} = insert (e i) (e '' {j | j < i}) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact Or.inr ⟨j, h, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Nat.lt_succ_self i, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  rw [IsSubmoduleAbsLtPred10, IsSubmoduleAbsLtPred10, this, Submodule.span_insert, sup_comm]

theorem submodule_le_lem_272 (e : ℕ → V) {i j : ℕ} (h : i ≤ j) : IsSubmoduleAbsLtPred10 Ω e i ≤ IsSubmoduleAbsLtPred10 Ω e j :=
  Submodule.span_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)

theorem submodule_le_lem_190 {e e' : ℕ → V} {i : ℕ} (h : ∀ j < i, e j = e' j) : IsSubmoduleAbsLtPred10 Ω e i = IsSubmoduleAbsLtPred10 Ω e' i := by
  simp only [IsSubmoduleAbsLtPred10]
  congr 1
  exact Set.image_congr fun j hj => h j hj

theorem finrank_lin_indep_submodule_le_lem {e : ℕ → V} {i : ℕ} {W : Submodule Ω V} (h : ∀ j < i, e j ∈ W) : IsSubmoduleAbsLtPred10 Ω e i ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)

theorem finrank_eq_of_lin_indep_lem_2 {e : ℕ → V} {i : ℕ} (h : LinearIndependent Ω (fun j : Fin i => e j)) :
    finrank Ω (IsSubmoduleAbsLtPred10 Ω e i) = i := by
  rw [IsSubmoduleAbsLtPred10, ← submodule_abs_lt_lem_6, finrank_span_eq_card h, Fintype.card_fin]

theorem lin_indep_eq_lem_32 {e : ℕ → V} {i m : ℕ} (h : LinearIndependent Ω (fun j : Fin m => e j)) (hi : i ≤ m) :
    LinearIndependent Ω (fun j : Fin i => e j) :=
  h.comp (Fin.castLE hi) (Fin.castLE_injective hi)

theorem lin_indep_le_of_finrank_submodule_lem (W : Submodule Ω V) [FiniteDimensional Ω W] (d : Submodule Ω V → ℝ) (k δ : ℝ)
    (hk : ∀ U ≤ W, d U ≤ k) (hδ : 0 < δ) : ∀ m ≤ finrank Ω W, ∃ e : ℕ → V, (∀ i < m, e i ∈ W) ∧
      LinearIndependent Ω (fun i : Fin m => e i) ∧
      ∀ i < m, ∀ v ∈ W, v ∉ IsSubmoduleAbsLtPred10 Ω e i → d (IsSubmoduleAbsLtPred10 Ω e i ⊔ Ω ∙ v) ≤ d (IsSubmoduleAbsLtPred10 Ω e (i + 1)) + δ := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨0, by simp, linearIndependent_empty_type, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, hW, hli, hmax⟩ := ih (by omega)
    have h_le_hyp_7178 : IsSubmoduleAbsLtPred10 Ω e m ≤ W := finrank_lin_indep_submodule_le_lem hW
    have hlt : IsSubmoduleAbsLtPred10 Ω e m < W := by
      refine lt_of_le_of_ne h_le_hyp_7178 fun h => ?_
      have := finrank_eq_of_lin_indep_lem_2 hli
      rw [h] at this
      omega
    obtain ⟨v₀, h_step_hyp_44716, h_step_hyp_62408⟩ := SetLike.exists_of_lt hlt
    let S : Set ℝ := {x | ∃ v ∈ W, v ∉ IsSubmoduleAbsLtPred10 Ω e m ∧ x = d (IsSubmoduleAbsLtPred10 Ω e m ⊔ Ω ∙ v)}
    have hS : S.Nonempty := ⟨_, v₀, h_step_hyp_44716, h_step_hyp_62408, rfl⟩
    have h_nat_deg_hyp_62 : BddAbove S := ⟨k, by
      rintro _ ⟨v, core_arithmetic_eq_lem_15176, -, rfl⟩
      exact hk _ (sup_le h_le_hyp_7178 ((Submodule.span_singleton_le_iff_mem _ _).2 core_arithmetic_eq_lem_15176))⟩
    obtain ⟨_, ⟨v, h_step_hyp_192, h_det_lt_hyp_2, rfl⟩, core_arithmetic_eq_lem_15176⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hδ)
    have tensorLiouvilleDef_128 : ∀ i < m, Function.update e m v i = e i := fun i hi =>
      Function.update_of_ne (Nat.ne_of_lt hi) _ _
    have hnew : Function.update e m v m = v := Function.update_self _ _ _
    have hpre : ∀ i ≤ m, IsSubmoduleAbsLtPred10 Ω (Function.update e m v) i = IsSubmoduleAbsLtPred10 Ω e i := fun i hi =>
      submodule_le_lem_190 fun j hj => tensorLiouvilleDef_128 j (by omega)
    refine ⟨Function.update e m v, fun i hi => ?_, ?_, fun i hi u hu hnot => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [tensorLiouvilleDef_128 i hi]; exact hW i hi
      · rw [hnew]; exact h_step_hyp_192
    · have h_eq_hyp_9734 : (fun i : Fin (m + 1) => Function.update e m v i) =
          Fin.snoc (fun i : Fin m => e i) v := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact tensorLiouvilleDef_128 i i.2
      rw [h_eq_hyp_9734]
      refine linearIndependent_finSnoc.2 ⟨hli, ?_⟩
      rw [submodule_abs_lt_lem_6]
      exact h_det_lt_hyp_2
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hpre i hi.le] at hnot ⊢
        rw [hpre (i + 1) hi]
        exact hmax i hi u hu hnot
      · rw [hpre i le_rfl] at hnot ⊢
        rw [abs_lt_lem_296, hpre i le_rfl, hnew]
        have := le_csSup h_nat_deg_hyp_62 ⟨u, hu, hnot, rfl⟩
        linarith

end Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearNs2910

namespace Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearNs2910

open Module CoreArithmeticNs3662
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem core_arithmetic_mem_lem_1252 (U : Submodule Ω V) (j : Fin (finrank Ω U)) : ArtinGaloisStruct12 U j ∈ U := by
  unfold ArtinGaloisStruct12
  split_ifs <;> simp

theorem artin_galois_eq_of_submodule_lem_18 {ν ν' : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {U : Submodule Ω V}
    (h : ∀ b, ∀ x ∈ U, ν b x = ν' b x) : submoduleDef_78 ν U = submoduleDef_78 ν' U := by
  unfold submoduleDef_78 convex_measure_eq_lem_7024
  congr 1
  funext b
  congr 2
  funext g
  exact Finset.prod_congr rfl fun i _ =>
    h b _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (core_arithmetic_mem_lem_1252 U j))

theorem artin_galois_prop_lem_1338 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) : submoduleDef_78 ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V) (b : ArtinGaloisDefsNs6 L t), r = 0 → convex_measure_eq_lem_7024 Ω (ν b) e = 1 := by
    rintro r e b rfl
    simp [convex_measure_eq_lem_7024]
  calc submoduleDef_78 ν (⊥ : Submodule Ω V) = integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 1)) := by
        unfold submoduleDef_78
        congr 1
        funext b
        rw [h _ _ b (finrank_bot Ω V), map_one]
    _ = 0 := (mvpolyPolySumDef_62.product 1 one_ne_zero).2

theorem matrix_linear_eq_of_submodule_lem_128 {V' : Type} [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0) (f : V →ₗ[Ω] V')
    {W₁ W₂ : Submodule Ω V} (h12 : W₁ ≤ W₂) (hk : W₂ ⊓ LinearMap.ker f ≤ W₁) {y : V'}
    (hy : y ∈ W₁.map f) : coreArithmeticDef_68 ν f W₁ y = coreArithmeticDef_68 ν f W₂ y := by
  obtain ⟨w, hw, rfl⟩ := hy
  unfold coreArithmeticDef_68
  congr 1
  ext s
  constructor
  · rintro ⟨v, core_arithmetic_eq_lem_15176, hfv, rfl⟩
    exact ⟨v, h12 core_arithmetic_eq_lem_15176, hfv, rfl⟩
  · rintro ⟨v, core_arithmetic_eq_lem_15176, hfv, rfl⟩
    refine ⟨v, ?_, hfv, rfl⟩
    have : v - w ∈ W₂ ⊓ LinearMap.ker f :=
      Submodule.mem_inf.2 ⟨W₂.sub_mem core_arithmetic_eq_lem_15176 (h12 hw), LinearMap.mem_ker.2 (by rw [map_sub, hfv, sub_self])⟩
    simpa using W₁.add_mem (hk this) hw

theorem submodule_le_of_witt_mvpoly_lem (la : DegStruct10) (hb : CoreArithmeticValuesNs L t) {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {W : Submodule Ω V}
    (hA : MatrixLinearLocalNs ν W) {δ : ℝ} (hδ : 0 < δ) {e : ℕ → V} {i : ℕ} (hW : IsSubmoduleAbsLtPred10 Ω e (i + 1 + 1) ≤ W)
    (hli : LinearIndependent Ω (fun j : Fin (i + 1 + 1) => e j))
    (hmax : ∀ v ∈ W, v ∉ IsSubmoduleAbsLtPred10 Ω e i → submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e i ⊔ Ω ∙ v) ≤ submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e (i + 1)) + δ) :
    submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e (i + 1 + 1)) - submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e (i + 1)) ≤
      submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e (i + 1)) - submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e i) + 4 * δ := by
  set A := IsSubmoduleAbsLtPred10 Ω e i
  set A₂ := IsSubmoduleAbsLtPred10 Ω e (i + 1 + 1)
  have h_le_hyp_5698 : A ≤ A₂ := submodule_le_lem_272 e (by omega)
  have D := la.degree L Ω t hb V (V ⧸ A) V
  have D' := la.degree L Ω t hb (V ⧸ A) V V
  have hA₂ : MatrixLinearLocalNs ν A₂ := D.sub ν W A₂ hA hW
  have det_exists_lem_30 : A₂ ⊓ LinearMap.ker A.mkQ = A := by rw [Submodule.ker_mkQ]; exact inf_eq_right.2 h_le_hyp_5698
  obtain ⟨hq, IsPolyCoeffNatDegLePred6⟩ := D.schemes_curves_prop_lem_1224 ν A.mkQ A₂ hA₂
  rw [det_exists_lem_30] at IsPolyCoeffNatDegLePred6
  have : FiniteDimensional Ω A₂ := FiniteDimensional.span_of_finite Ω ((Set.finite_lt_nat _).image e)
  have hfin : finrank Ω (A₂.map A.mkQ) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A.mkQ.domRestrict A₂)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe h_le_hyp_5698).finrank_eq, finrank_eq_of_lin_indep_lem_2 hli,
      finrank_eq_of_lin_indep_lem_2 (lin_indep_eq_lem_32 hli (by omega))] at h
    omega
  have coeff_ne_zero_of_val_lem : A₂.map A.mkQ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨y, hy, hy0, h_step_hyp_47216⟩ := D'.small _ _ δ hq coeff_ne_zero_of_val_lem hδ
  obtain ⟨v, h_step_hyp_27644, rfl⟩ := hy
  have h_det_lt_hyp_2 : v ∉ A := fun h => hy0 (by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h)
  have h_step_hyp_192 : v ∈ W := hW h_step_hyp_27644
  have h_mem_hyp_3230 : A ⊔ Ω ∙ v ≤ W := sup_le (h_le_hyp_5698.trans hW) ((Submodule.span_singleton_le_iff_mem _ _).2 h_step_hyp_192)
  have h_le_hyp_258 : A ⊔ Ω ∙ v ≤ A₂ := sup_le h_le_hyp_5698 ((Submodule.span_singleton_le_iff_mem _ _).2 h_step_hyp_27644)
  have hB : MatrixLinearLocalNs ν (A ⊔ Ω ∙ v) := D.sub ν W _ hA h_mem_hyp_3230
  obtain ⟨-, h_eq_hyp_3906⟩ := D.schemes_curves_prop_lem_1224 ν A.mkQ _ hB
  have h_eq_hyp_9742 : (A ⊔ Ω ∙ v) ⊓ LinearMap.ker A.mkQ = A := by
    rw [Submodule.ker_mkQ]; exact inf_eq_right.2 le_sup_left
  rw [h_eq_hyp_9742] at h_eq_hyp_3906
  have h_step_hyp_61394 : (A ⊔ Ω ∙ v).map A.mkQ = Ω ∙ A.mkQ v := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  have hcong : submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) A.mkQ (A ⊔ Ω ∙ v)) ((A ⊔ Ω ∙ v).map A.mkQ) =
      submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) A.mkQ A₂) ((A ⊔ Ω ∙ v).map A.mkQ) :=
    artin_galois_eq_of_submodule_lem_18 fun b y hy => matrix_linear_eq_of_submodule_lem_128 (ν b) A.mkQ h_le_hyp_258 (by rw [det_exists_lem_30]; exact le_sup_left) hy
  rw [h_step_hyp_61394] at hcong
  obtain ⟨-, h_step_hyp_45128⟩ := D'.line _ _ (A.mkQ v) hq (Submodule.mem_map_of_mem h_step_hyp_27644) hy0
  rw [h_step_hyp_61394] at h_eq_hyp_3906
  have h2 : ((finrank Ω (A₂.map A.mkQ) : ℕ) : ℝ) = 2 := by rw [hfin]; norm_num
  rw [h2, IsPolyCoeffNatDegLePred6] at h_step_hyp_47216
  have hm := hmax v h_step_hyp_192 h_det_lt_hyp_2
  linarith

end Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearNs2910

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 MatrixLinearNs2910
open scoped NNReal

theorem matrix_linear_eq_lem_5104 : IsMatrixLinearEqPred1550 := by
  intro matrix_linear_eq_lem_7804 L Ω _ _ _ t hb V _ _ ν W k ε hA hk hε
  have la := matrix_linear_eq_lem_7804.val_fld_1726
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, he, -⟩ := hA
    rw [← he]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  set n := finrank Ω W
  set δ := ε / (4 * ((n : ℝ) * n + 1)) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  obtain ⟨e, h_step_hyp_45142, hli, hmax⟩ := lin_indep_le_of_finrank_submodule_lem W (submoduleDef_78 ν) k δ hk hδ n le_rfl
  have h_le_hyp_11714 : ∀ j ≤ n, IsSubmoduleAbsLtPred10 Ω e j ≤ W := fun j hj => finrank_lin_indep_submodule_le_lem fun i hi => h_step_hyp_45142 i (by omega)
  refine ⟨n, fun i => e i, hli, ?_, ?_⟩
  · rw [submodule_abs_lt_lem_6]
    exact Submodule.eq_of_le_of_finrank_eq (h_le_hyp_11714 n le_rfl) (finrank_eq_of_lin_indep_lem_2 hli)
  · have h_step_hyp_6472 : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j ≤ i} = e '' {j | j < (i : ℕ) + 1} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hj), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) + 1 := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.le_iff_val_le_val.2 (show j ≤ (i : ℕ) by omega), rfl⟩
    have h_step_hyp_36506 : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j < i} = e '' {j | j < (i : ℕ)} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Fin.lt_def.1 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.lt_def.2 (show j < (i : ℕ) by omega), rfl⟩
    have core_arithmetic_exists_lem_630 : ∀ i : Fin n, matrix_linear_eq_lem_192 (Ω := Ω) ν (fun j : Fin n => e j) i =
        submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e ((i : ℕ) + 1)) - submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e i) := by
      intro i
      simp only [matrix_linear_eq_lem_192]
      rw [h_step_hyp_6472, h_step_hyp_36506]
      rfl
    let s : ℕ → ℝ := fun i => submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e (i + 1)) - submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e i)
    have hsum : ∑ i, max 0 (matrix_linear_eq_lem_192 (Ω := Ω) ν (fun j : Fin n => e j) i) =
        ∑ i ∈ Finset.range n, max 0 (s i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => max 0 (s i)) n]
      exact Finset.sum_congr rfl fun i _ => by rw [core_arithmetic_exists_lem_630 i]
    have hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + 4 * δ := fun i hi =>
      submodule_le_of_witt_mvpoly_lem la hb hA hδ (h_le_hyp_11714 _ (by omega)) (lin_indep_eq_lem_32 hli (by omega)) (hmax i (by omega))
    have hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k := by
      intro j hj
      rw [Finset.sum_range_sub (fun i => submoduleDef_78 ν (IsSubmoduleAbsLtPred10 Ω e i)) j, matrix_linear_eq_lem_11154,
        artin_galois_prop_lem_1338 (la.mean L Ω t hb) ν, sub_zero]
      exact hk _ (h_le_hyp_11714 j hj)
    have hbound := sum_le_lem_752 s n k (4 * δ) (by positivity) hmono hpre
    have h4 : 4 * δ * ((n : ℝ) * n + 1) = ε := by
      rw [h_step_hyp_59250]
      field_simp
    have h5 : (n : ℝ) * n * (4 * δ) = ε - 4 * δ := by rw [← h4]; ring
    rw [hsum]
    linarith

end Arithmetic2.Parshin.ArtinGaloisNs2
