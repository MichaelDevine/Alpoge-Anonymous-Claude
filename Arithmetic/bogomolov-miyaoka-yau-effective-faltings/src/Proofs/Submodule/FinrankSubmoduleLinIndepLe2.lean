import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs6894

open Module AuxNs6291
open scoped NNReal

theorem finset_sum_le_lem_62 (s : ℕ → ℝ) (n : ℕ) (k c : ℝ) (hc : 0 ≤ c)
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
    have h_step_47766 : ∀ i, j ≤ i → i < n → s i ≤ s j + ((i - j : ℕ) : ℝ) * c := by
      intro i hji
      induction i, hji using Nat.le_induction with
      | base => intro _; simp
      | succ i hji ih =>
        intro aux_sym_7472
        have h1 := hmono i aux_sym_7472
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
      obtain ⟨hji, aux_sym_7472⟩ := Finset.mem_Ico.1 hi
      have hg := h_step_47766 i hji aux_sym_7472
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

theorem aux_lt_lem_765 {V : Type} (e : ℕ → V) (i : ℕ) : Set.range (fun j : Fin i => e j) = e '' {j | j < i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

variable (Ω) in
def submoduleDef_127 (e : ℕ → V) (i : ℕ) : Submodule Ω V := Submodule.span Ω (e '' {j | j < i})

theorem aux_eq_lem_13108 (e : ℕ → V) : submoduleDef_127 Ω e 0 = ⊥ := by simp [submoduleDef_127]

theorem aux_eq_lem_9730 (e : ℕ → V) (i : ℕ) : submoduleDef_127 Ω e (i + 1) = submoduleDef_127 Ω e i ⊔ Ω ∙ e i := by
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
  rw [submoduleDef_127, submoduleDef_127, this, Submodule.span_insert, sup_comm]

theorem aux_le_lem_10649 (e : ℕ → V) {i j : ℕ} (h : i ≤ j) : submoduleDef_127 Ω e i ≤ submoduleDef_127 Ω e j :=
  Submodule.span_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)

theorem aux_eq_lem_11202 {e e' : ℕ → V} {i : ℕ} (h : ∀ j < i, e j = e' j) : submoduleDef_127 Ω e i = submoduleDef_127 Ω e' i := by
  simp only [submoduleDef_127]
  congr 1
  exact Set.image_congr fun j hj => h j hj

theorem le_of_submodule_lem_41 {e : ℕ → V} {i : ℕ} {W : Submodule Ω V} (h : ∀ j < i, e j ∈ W) : submoduleDef_127 Ω e i ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)

theorem finrank_eq_of_lin_indep_lem_2 {e : ℕ → V} {i : ℕ} (h : LinearIndependent Ω (fun j : Fin i => e j)) :
    finrank Ω (submoduleDef_127 Ω e i) = i := by
  rw [submoduleDef_127, ← aux_lt_lem_765, finrank_span_eq_card h, Fintype.card_fin]

theorem lin_indep_lem_30 {e : ℕ → V} {i m : ℕ} (h : LinearIndependent Ω (fun j : Fin m => e j)) (hi : i ≤ m) :
    LinearIndependent Ω (fun j : Fin i => e j) :=
  h.comp (Fin.castLE hi) (Fin.castLE_injective hi)

theorem aux_le_lem_1121 (W : Submodule Ω V) [FiniteDimensional Ω W] (d : Submodule Ω V → ℝ) (k δ : ℝ)
    (hk : ∀ U ≤ W, d U ≤ k) (hδ : 0 < δ) : ∀ m ≤ finrank Ω W, ∃ e : ℕ → V, (∀ i < m, e i ∈ W) ∧
      LinearIndependent Ω (fun i : Fin m => e i) ∧
      ∀ i < m, ∀ v ∈ W, v ∉ submoduleDef_127 Ω e i → d (submoduleDef_127 Ω e i ⊔ Ω ∙ v) ≤ d (submoduleDef_127 Ω e (i + 1)) + δ := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨0, by simp, linearIndependent_empty_type, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, hW, hli, hmax⟩ := ih (by omega)
    have h_step_25723 : submoduleDef_127 Ω e m ≤ W := le_of_submodule_lem_41 hW
    have hlt : submoduleDef_127 Ω e m < W := by
      refine lt_of_le_of_ne h_step_25723 fun h => ?_
      have := finrank_eq_of_lin_indep_lem_2 hli
      rw [h] at this
      omega
    obtain ⟨v₀, h_step_39484, h_step_55252⟩ := SetLike.exists_of_lt hlt
    let S : Set ℝ := {x | ∃ v ∈ W, v ∉ submoduleDef_127 Ω e m ∧ x = d (submoduleDef_127 Ω e m ⊔ Ω ∙ v)}
    have hS : S.Nonempty := ⟨_, v₀, h_step_39484, h_step_55252, rfl⟩
    have h_step_43592 : BddAbove S := ⟨k, by
      rintro _ ⟨v, aux_sym_6589, -, rfl⟩
      exact hk _ (sup_le h_step_25723 ((Submodule.span_singleton_le_iff_mem _ _).2 aux_sym_6589))⟩
    obtain ⟨_, ⟨v, h_step_144, h_step_3190, rfl⟩, aux_sym_6589⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hδ)
    have aux_sym_6193 : ∀ i < m, Function.update e m v i = e i := fun i hi =>
      Function.update_of_ne (Nat.ne_of_lt hi) _ _
    have hnew : Function.update e m v m = v := Function.update_self _ _ _
    have hpre : ∀ i ≤ m, submoduleDef_127 Ω (Function.update e m v) i = submoduleDef_127 Ω e i := fun i hi =>
      aux_eq_lem_11202 fun j hj => aux_sym_6193 j (by omega)
    refine ⟨Function.update e m v, fun i hi => ?_, ?_, fun i hi u hu hnot => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [aux_sym_6193 i hi]; exact hW i hi
      · rw [hnew]; exact h_step_144
    · have h_step_55675 : (fun i : Fin (m + 1) => Function.update e m v i) =
          Fin.snoc (fun i : Fin m => e i) v := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact aux_sym_6193 i i.2
      rw [h_step_55675]
      refine linearIndependent_finSnoc.2 ⟨hli, ?_⟩
      rw [aux_lt_lem_765]
      exact h_step_3190
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hpre i hi.le] at hnot ⊢
        rw [hpre (i + 1) hi]
        exact hmax i hi u hu hnot
      · rw [hpre i le_rfl] at hnot ⊢
        rw [aux_eq_lem_9730, hpre i le_rfl, hnew]
        have := le_csSup h_step_43592 ⟨u, hu, hnot, rfl⟩
        linarith

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs6894

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs6894

open Module AuxNs6291
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem aux_sym_10392 (U : Submodule Ω V) (j : Fin (finrank Ω U)) : aux_sym_363 U j ∈ U := by
  unfold aux_sym_363
  split_ifs <;> simp

theorem eq_of_submodule_nnreal_lem_2 {ν ν' : aux_sym_3292 L t → V → ℝ≥0} {U : Submodule Ω V}
    (h : ∀ b, ∀ x ∈ U, ν b x = ν' b x) : aux_sym_2348 ν U = aux_sym_2348 ν' U := by
  unfold aux_sym_2348 aux_sym_10069
  congr 1
  funext b
  congr 2
  funext g
  exact Finset.prod_congr rfl fun i _ =>
    h b _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (aux_sym_10392 U j))

theorem submodule_eq_zero_of_nnreal_lem (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) (ν : aux_sym_3292 L t → V → ℝ≥0) : aux_sym_2348 ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V) (b : aux_sym_3292 L t), r = 0 → aux_sym_10069 Ω (ν b) e = 1 := by
    rintro r e b rfl
    simp [aux_sym_10069]
  calc aux_sym_2348 ν (⊥ : Submodule Ω V) = aux_sym_181 (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 1)) := by
        unfold aux_sym_2348
        congr 1
        funext b
        rw [h _ _ b (finrank_bot Ω V), map_one]
    _ = 0 := (aux_sym_6281.product 1 one_ne_zero).2

theorem aux_lem_29761 {V' : Type} [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0) (f : V →ₗ[Ω] V')
    {W₁ W₂ : Submodule Ω V} (h12 : W₁ ≤ W₂) (hk : W₂ ⊓ LinearMap.ker f ≤ W₁) {y : V'}
    (hy : y ∈ W₁.map f) : aux_decl_310 ν f W₁ y = aux_decl_310 ν f W₂ y := by
  obtain ⟨w, hw, rfl⟩ := hy
  unfold aux_decl_310
  congr 1
  ext s
  constructor
  · rintro ⟨v, aux_sym_6589, hfv, rfl⟩
    exact ⟨v, h12 aux_sym_6589, hfv, rfl⟩
  · rintro ⟨v, aux_sym_6589, hfv, rfl⟩
    refine ⟨v, ?_, hfv, rfl⟩
    have : v - w ∈ W₂ ⊓ LinearMap.ker f :=
      Submodule.mem_inf.2 ⟨W₂.sub_mem aux_sym_6589 (h12 hw), LinearMap.mem_ker.2 (by rw [map_sub, hfv, sub_self])⟩
    simpa using W₁.add_mem (hk this) hw

theorem aux_lem_13978 (la : ValuationNormNnrealStruct) (hb : AuxNs311 L t) {ν : aux_sym_3292 L t → V → ℝ≥0} {W : Submodule Ω V}
    (hA : AuxNs1126 ν W) {δ : ℝ} (hδ : 0 < δ) {e : ℕ → V} {i : ℕ} (hW : submoduleDef_127 Ω e (i + 1 + 1) ≤ W)
    (hli : LinearIndependent Ω (fun j : Fin (i + 1 + 1) => e j))
    (hmax : ∀ v ∈ W, v ∉ submoduleDef_127 Ω e i → aux_sym_2348 ν (submoduleDef_127 Ω e i ⊔ Ω ∙ v) ≤ aux_sym_2348 ν (submoduleDef_127 Ω e (i + 1)) + δ) :
    aux_sym_2348 ν (submoduleDef_127 Ω e (i + 1 + 1)) - aux_sym_2348 ν (submoduleDef_127 Ω e (i + 1)) ≤
      aux_sym_2348 ν (submoduleDef_127 Ω e (i + 1)) - aux_sym_2348 ν (submoduleDef_127 Ω e i) + 4 * δ := by
  set A := submoduleDef_127 Ω e i
  set A₂ := submoduleDef_127 Ω e (i + 1 + 1)
  have h_step_20463 : A ≤ A₂ := aux_le_lem_10649 e (by omega)
  have D := la.degree L Ω t hb V (V ⧸ A) V
  have D' := la.degree L Ω t hb (V ⧸ A) V V
  have hA₂ : AuxNs1126 ν A₂ := D.sub ν W A₂ hA hW
  have aux_sym_5181 : A₂ ⊓ LinearMap.ker A.mkQ = A := by rw [Submodule.ker_mkQ]; exact inf_eq_right.2 h_step_20463
  obtain ⟨hq, aux_sym_8921⟩ := D.aux_sym_8109 ν A.mkQ A₂ hA₂
  rw [aux_sym_5181] at aux_sym_8921
  have : FiniteDimensional Ω A₂ := FiniteDimensional.span_of_finite Ω ((Set.finite_lt_nat _).image e)
  have hfin : finrank Ω (A₂.map A.mkQ) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A.mkQ.domRestrict A₂)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe h_step_20463).finrank_eq, finrank_eq_of_lin_indep_lem_2 hli,
      finrank_eq_of_lin_indep_lem_2 (lin_indep_lem_30 hli (by omega))] at h
    omega
  have aux_sym_8036 : A₂.map A.mkQ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨y, hy, hy0, h_step_41736⟩ := D'.small _ _ δ hq aux_sym_8036 hδ
  obtain ⟨v, h_step_24446, rfl⟩ := hy
  have h_step_3190 : v ∉ A := fun h => hy0 (by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h)
  have h_step_144 : v ∈ W := hW h_step_24446
  have h_step_41714 : A ⊔ Ω ∙ v ≤ W := sup_le (h_step_20463.trans hW) ((Submodule.span_singleton_le_iff_mem _ _).2 h_step_144)
  have h_step_941 : A ⊔ Ω ∙ v ≤ A₂ := sup_le h_step_20463 ((Submodule.span_singleton_le_iff_mem _ _).2 h_step_24446)
  have hB : AuxNs1126 ν (A ⊔ Ω ∙ v) := D.sub ν W _ hA h_step_41714
  obtain ⟨-, h_step_22057⟩ := D.aux_sym_8109 ν A.mkQ _ hB
  have h_step_55710 : (A ⊔ Ω ∙ v) ⊓ LinearMap.ker A.mkQ = A := by
    rw [Submodule.ker_mkQ]; exact inf_eq_right.2 le_sup_left
  rw [h_step_55710] at h_step_22057
  have h_step_54322 : (A ⊔ Ω ∙ v).map A.mkQ = Ω ∙ A.mkQ v := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  have hcong : aux_sym_2348 (fun b => aux_decl_310 (ν b) A.mkQ (A ⊔ Ω ∙ v)) ((A ⊔ Ω ∙ v).map A.mkQ) =
      aux_sym_2348 (fun b => aux_decl_310 (ν b) A.mkQ A₂) ((A ⊔ Ω ∙ v).map A.mkQ) :=
    eq_of_submodule_nnreal_lem_2 fun b y hy => aux_lem_29761 (ν b) A.mkQ h_step_941 (by rw [aux_sym_5181]; exact le_sup_left) hy
  rw [h_step_54322] at hcong
  obtain ⟨-, h_step_39849⟩ := D'.line _ _ (A.mkQ v) hq (Submodule.mem_map_of_mem h_step_24446) hy0
  rw [h_step_54322] at h_step_22057
  have h2 : ((finrank Ω (A₂.map A.mkQ) : ℕ) : ℝ) = 2 := by rw [hfin]; norm_num
  rw [h2, aux_sym_8921] at h_step_41736
  have hm := hmax v h_step_144 h_step_3190
  linarith

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs6894

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 AuxNs6894
open scoped NNReal

theorem aux_sym_4164 : auxDef_11048 := by
  intro aux_sym_6199 L Ω _ _ _ t hb V _ _ ν W k ε hA hk hε
  have la := aux_sym_6199.fld_761
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, he, -⟩ := hA
    rw [← he]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  set n := finrank Ω W
  set δ := ε / (4 * ((n : ℝ) * n + 1)) with h_step_52427
  have hδ : 0 < δ := by positivity
  obtain ⟨e, h_step_39866, hli, hmax⟩ := aux_le_lem_1121 W (aux_sym_2348 ν) k δ hk hδ n le_rfl
  have h_step_42121 : ∀ j ≤ n, submoduleDef_127 Ω e j ≤ W := fun j hj => le_of_submodule_lem_41 fun i hi => h_step_39866 i (by omega)
  refine ⟨n, fun i => e i, hli, ?_, ?_⟩
  · rw [aux_lt_lem_765]
    exact Submodule.eq_of_le_of_finrank_eq (h_step_42121 n le_rfl) (finrank_eq_of_lin_indep_lem_2 hli)
  · have h_step_5657 : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j ≤ i} = e '' {j | j < (i : ℕ) + 1} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hj), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) + 1 := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.le_iff_val_le_val.2 (show j ≤ (i : ℕ) by omega), rfl⟩
    have h_step_32214 : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j < i} = e '' {j | j < (i : ℕ)} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Fin.lt_def.1 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.lt_def.2 (show j < (i : ℕ) by omega), rfl⟩
    have aux_sym_5024 : ∀ i : Fin n, aux_sym_302 (Ω := Ω) ν (fun j : Fin n => e j) i =
        aux_sym_2348 ν (submoduleDef_127 Ω e ((i : ℕ) + 1)) - aux_sym_2348 ν (submoduleDef_127 Ω e i) := by
      intro i
      simp only [aux_sym_302]
      rw [h_step_5657, h_step_32214]
      rfl
    let s : ℕ → ℝ := fun i => aux_sym_2348 ν (submoduleDef_127 Ω e (i + 1)) - aux_sym_2348 ν (submoduleDef_127 Ω e i)
    have hsum : ∑ i, max 0 (aux_sym_302 (Ω := Ω) ν (fun j : Fin n => e j) i) =
        ∑ i ∈ Finset.range n, max 0 (s i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => max 0 (s i)) n]
      exact Finset.sum_congr rfl fun i _ => by rw [aux_sym_5024 i]
    have hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + 4 * δ := fun i hi =>
      aux_lem_13978 la hb hA hδ (h_step_42121 _ (by omega)) (lin_indep_lem_30 hli (by omega)) (hmax i (by omega))
    have hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k := by
      intro j hj
      rw [Finset.sum_range_sub (fun i => aux_sym_2348 ν (submoduleDef_127 Ω e i)) j, aux_eq_lem_13108,
        submodule_eq_zero_of_nnreal_lem (la.mean L Ω t hb) ν, sub_zero]
      exact hk _ (h_step_42121 j hj)
    have hbound := finset_sum_le_lem_62 s n k (4 * δ) (by positivity) hmono hpre
    have h4 : 4 * δ * ((n : ℝ) * n + 1) = ε := by
      rw [h_step_52427]
      field_simp
    have h5 : (n : ℝ) * n * (4 * δ) = ε - 4 * δ := by rw [← h4]; ring
    rw [hsum]
    linarith

end aux_sym_5167.AuxNs6225.AuxNs18
