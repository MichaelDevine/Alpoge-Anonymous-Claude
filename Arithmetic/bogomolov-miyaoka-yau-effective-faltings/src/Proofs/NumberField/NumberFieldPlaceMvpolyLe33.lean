import Proofs.NumberField.NumberFieldPlaceMvpoly56

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946 MvPolynomial
open scoped Classical

theorem log_i_sup_le_of_exp_lem {s : ℕ} (x y : Fin s → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, x i ≤ Real.exp c * max 1 (⨆ j, y j)) :
    Real.log (max 1 (⨆ i, x i)) ≤ Real.log (max 1 (⨆ j, y j)) + c := by
  have hM : 1 ≤ max 1 (⨆ j, y j) := le_max_left _ _
  have aux_sym_7333 : 0 < max 1 (⨆ j, y j) := lt_of_lt_of_le one_pos hM
  have he := Real.one_le_exp hc
  have h1 : 1 ≤ Real.exp c * max 1 (⨆ j, y j) := by nlinarith
  have hle : max 1 (⨆ i, x i) ≤ Real.exp c * max 1 (⨆ j, y j) :=
    max_le h1 (Real.iSup_le h (by linarith))
  calc Real.log (max 1 (⨆ i, x i)) ≤ Real.log (Real.exp c * max 1 (⨆ j, y j)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = _ := by rw [Real.log_mul (Real.exp_pos c).ne' aux_sym_7333.ne', Real.log_exp]; ring

theorem aux_lem_24987 : auxDef_12137 := by
  intro aux_sym_5374 aux_sym_2816 aux_sym_2288 d s
  obtain ⟨aux_sym_5273, h_step_42860, hCB⟩ := aux_sym_2288 d s
  refine ⟨aux_sym_5273 + 1, by linarith, ?_⟩
  intro F _ _ _ hd b r u η hη hP hM a
  obtain ⟨S, h_step_53826, h_step_22142⟩ := hCB F hd b hP
  obtain ⟨P⟩ := aux_sym_5374.aux_sym_5528 F
  obtain ⟨h_step_41510, h_step_18063⟩ := aux_sym_5374.aux_sym_654 F P
  have h_step_39467 : 0 ≤ aux_decl_142 F := (aux_sym_5374.plain F).2.2.2.1
  obtain ⟨E, _, _, _, hFE, aux_sym_5944⟩ :=
    (aux_sym_5374.plain F).2.1 (Finset.univ.image b ∪ Finset.univ.image (u a))
  have h_step_36039 : ∀ i, AuxStruct101 E (b i) := fun i => aux_sym_5944 _ (by simp)
  have h_step_15817 : ∀ i, AuxStruct101 E (u a i) := fun i => aux_sym_5944 _ (by simp)
  obtain ⟨T, hT⟩ := aux_sym_5374.ext E
  obtain ⟨aux_sym_2512⟩ := aux_sym_5374.below F E T hFE
  obtain ⟨-, h_step_35487, h_step_39423⟩ := aux_sym_5374.sum E T (Fin s) (u a) h_step_15817
  obtain ⟨-, aux_sym_7808, h_step_52307⟩ := aux_sym_5374.sum E T (Fin s) b h_step_36039
  simp only [Ext.aux_sym_134] at h_step_39423 h_step_52307
  obtain ⟨φ, hφ⟩ : ∃ φ : FinitePlace F → ℝ,
      ∀ l, φ l = P.aux_sym_5212 l + (↑S : Set (FinitePlace F)).indicator aux_sym_225 l := ⟨_, fun l => rfl⟩
  have h_step_24556 : ∀ l, 0 ≤ P.aux_sym_5212 l := by
    intro l
    have hp := P.prime l
    have h_step_38071 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have h_step_27787 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 h_step_38071
    have hle : 1 ≤ l (P.π l / P.p l) := by
      rw [map_div₀, le_div_iff₀ h_step_27787, one_mul]; exact P.top l _ (P.lt l)
    exact Real.log_nonneg hle
  have h_step_22071 : ∀ l, 0 ≤ aux_sym_225 l := fun l =>
    le_trans (Real.log_nonneg (by exact_mod_cast (P.prime l).one_lt.le)) (P.le l)
  have h_step_1004 : ∀ l, 0 ≤ φ l := fun l => by
    rw [hφ]; exact add_nonneg (h_step_24556 l) (Set.indicator_nonneg (fun l _ => h_step_22071 l) l)
  have h_step_27355 : (Function.support φ).Finite := by
    apply (h_step_41510.union S.finite_toSet).subset
    intro l hl
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not, Finset.mem_coe] at hc
    apply hl
    rw [hφ, hc.1, Set.indicator_of_notMem (by simpa using hc.2)]
    simp
  have h_step_41305 : ∑ᶠ l, φ l ≤ aux_decl_142 F + aux_sym_5273 * (ht b + 1) := by
    rw [finsum_congr hφ, finsum_add_distrib h_step_41510
      (S.finite_toSet.subset Set.support_indicator_subset), ← finsum_mem_def,
      finsum_mem_coe_finset]
    linarith
  have h_step_50163 : (Function.support fun w => aux_sym_2512.t w * φ (aux_sym_2512.fin w)).Finite := by
    refine (h_step_27355.preimage' fun l _ => aux_sym_2512.fibre l).subset ?_
    intro w hw
    simp only [Set.mem_preimage, Function.mem_support] at hw ⊢
    intro h0
    exact hw (by rw [h0, mul_zero])
  have hinf : ∀ v : InfinitePlace E, Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      Real.log (max 1 (⨆ i, T.inf v (b i))) + η := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    apply log_i_sup_le_of_exp_lem _ _ η hη
    intro i
    have hs := ((hM.inf σ) a).1 i
    have e1 : T.inf v (u a i) = T.inf v (u a i / b i) * T.inf v (b i) := by
      rw [← AbsoluteValue.map_mul, div_mul_cancel₀ _ (hP.ne i)]
    have hle : T.inf v (b i) ≤ max 1 (⨆ j, T.inf v (b j)) :=
      le_trans (le_ciSup (f := fun j => T.inf v (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    rw [e1, hσ (u a i / b i)]
    calc ‖σ (u a i / b i)‖ * T.inf v (b i) ≤ Real.exp η * T.inf v (b i) :=
          mul_le_mul_of_nonneg_right hs (AbsoluteValue.nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos η).le
  have hfin : ∀ w : FinitePlace E, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      Real.log (max 1 (⨆ i, T.fin w (b i))) + aux_sym_2512.t w * φ (aux_sym_2512.fin w) := by
    intro w
    set l := aux_sym_2512.fin w with hl
    have aux_sym_799 : 1 ≤ aux_sym_2512.t w := aux_sym_2512.pos w
    have h_step_25307 : AuxNs4698 (T.fin w) l := ⟨hT.fin w, aux_sym_2512.t w, by linarith, aux_sym_2512.aux_sym_5051 w⟩
    have hp := P.prime l
    have h_step_38071 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have h_step_27787 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 h_step_38071
    have h_step_51361 : l (P.p l) < 1 := P.lt l
    have h_step_32009 : l (P.π l) = Real.exp (-aux_sym_225 l) := P.size l
    have aux_sym_5293 : P.π l ≠ 0 :=
      NumberField.FinitePlace.pos_iff.1 (by rw [h_step_32009]; exact Real.exp_pos _)
    have h_step_5122 : P.aux_sym_5212 l = Real.log (l (P.π l)) - Real.log (l (P.p l)) := by
      unfold AuxNs72.aux_sym_5212
      rw [map_div₀, Real.log_div (by rw [h_step_32009]; exact (Real.exp_pos _).ne') h_step_27787.ne']
    have h_step_30129 : T.fin w (P.p l : aux_sym_7787) = l (P.p l) ^ aux_sym_2512.t w := by
      rw [← aux_sym_2512.aux_sym_5051 w, up, map_natCast (algebraMap F aux_sym_7787)]
    have hM1 : 1 ≤ max 1 (⨆ j, T.fin w (b j)) := le_max_left _ _
    have h_step_43635 : ∀ i, T.fin w (b i) ≤ max 1 (⨆ j, T.fin w (b j)) := fun i =>
      le_trans (le_ciSup (f := fun j => T.fin w (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    by_cases hS : l ∈ S
    · have h_step_51650 : φ l = P.aux_sym_5212 l + aux_sym_225 l := by
        rw [hφ, Set.indicator_of_mem (by simpa using hS)]
      rw [h_step_51650]
      apply log_i_sup_le_of_exp_lem _ _ _
        (mul_nonneg (by linarith) (add_nonneg (h_step_24556 l) (h_step_22071 l)))
      intro i
      have h_step_45126 := hM.fin (T.fin w) (hT.fin w) (P.p l) hp
        (by rw [h_step_30129]; exact Real.rpow_lt_one h_step_27787.le h_step_51361 (by linarith))
      have hc := h_step_45126.coord a i
      rw [AbsoluteValue.map_mul, h_step_30129] at hc
      have h_step_2030 : Real.exp (aux_sym_2512.t w * (P.aux_sym_5212 l + aux_sym_225 l)) * l (P.p l) ^ aux_sym_2512.t w = 1 := by
        rw [Real.rpow_def_of_pos h_step_27787, ← Real.exp_add, h_step_5122, h_step_32009, Real.log_exp, ← Real.exp_zero]
        congr 1
        ring
      calc T.fin w (u a i)
          = Real.exp (aux_sym_2512.t w * (P.aux_sym_5212 l + aux_sym_225 l)) * (l (P.p l) ^ aux_sym_2512.t w * T.fin w (u a i)) := by
            rw [← mul_assoc, h_step_2030, one_mul]
        _ ≤ Real.exp (aux_sym_2512.t w * (P.aux_sym_5212 l + aux_sym_225 l)) * T.fin w (b i) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (h_step_43635 i) (Real.exp_pos _).le
    · have h_step_51650 : φ l = P.aux_sym_5212 l := by
        rw [hφ, Set.indicator_of_notMem (by simpa using hS), add_zero]
      rw [h_step_51650]
      apply log_i_sup_le_of_exp_lem _ _ _ (mul_nonneg (by linarith) (h_step_24556 l))
      intro i
      have hU := aux_sym_2816 F P s r b u η (T.fin w) l hP hM h_step_25307 (h_step_22142 l hS (T.fin w) h_step_25307) a i
      rw [aux_sym_2512.aux_sym_5051 w] at hU
      have hpos : 0 < l (P.π l / P.p l) :=
        NumberField.FinitePlace.pos_iff.2 (div_ne_zero aux_sym_5293 h_step_38071)
      have e2 : l (P.π l / P.p l) ^ aux_sym_2512.t w = Real.exp (aux_sym_2512.t w * P.aux_sym_5212 l) := by
        rw [Real.rpow_def_of_pos hpos, AuxNs72.aux_sym_5212, mul_comm]
      calc T.fin w (u a i) ≤ Real.exp (aux_sym_2512.t w * P.aux_sym_5212 l) := hU.trans_eq e2
        _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le hM1
  have h_step_5457 : ∑ v : InfinitePlace E, (v.mult : ℝ) = (finrank ℚ E : ℝ) := by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq
  have h_step_42457 : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      (finrank ℚ E : ℝ) * η +
        ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) := by
    calc _ ≤ ∑ v : InfinitePlace E,
          ((v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) + (v.mult : ℝ) * η) :=
          Finset.sum_le_sum fun v _ => by
            have h1 := hinf v
            have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
            nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h_step_5457]; ring
  have h_step_27898 : ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (b i))) + ∑ᶠ w, aux_sym_2512.t w * φ (aux_sym_2512.fin w) := by
    rw [← finsum_add_distrib aux_sym_7808 h_step_50163]
    exact finsum_le_finsum h_step_35487 (Function.HasFiniteSupport.fun_add aux_sym_7808 h_step_50163) hfin
  have hg0 : 0 ≤ ∑ᶠ w, aux_sym_2512.t w * φ (aux_sym_2512.fin w) :=
    finsum_nonneg fun w => mul_nonneg (by linarith [aux_sym_2512.pos w]) (h_step_1004 _)
  have hDF : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have aux_sym_6822 := aux_sym_2512.aux_sym_5018 φ h_step_27355
  have h_step_48172 := mul_le_mul_of_nonneg_left h_step_41305 hDE.le
  have hg1 : ∑ᶠ w, aux_sym_2512.t w * φ (aux_sym_2512.fin w) ≤ (finrank ℚ E : ℝ) * (aux_decl_142 F + aux_sym_5273 * (ht b + 1)) := by
    nlinarith
  have key : (finrank ℚ E : ℝ) * ht (u a) ≤
      (finrank ℚ E : ℝ) * (η + ht b + (aux_decl_142 F + aux_sym_5273 * (ht b + 1))) := by
    nlinarith
  have h2 := le_of_mul_le_mul_left key hDE
  nlinarith [mul_nonneg h_step_42860 h_step_39467]

end aux_sym_5167.AuxNs6225.AuxNs9
