module
public import Proofs.Matrix.MatrixDetFinset

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs417.NumberFieldPlaceNs21
open Finset NumberField MvpolyMatrixNs3 MatrixDetNs26

variable (S : System)

theorem card_i_sup_ne_zero_of_sum_lem {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.AuxNs327 x v) {lead : S.B → S.σ} (hl : S.auxDef_12805 lead) (hN : S.auxDef_3065 lead x)
    (abv : AbsoluteValue F ℝ) (κ : ℝ) (h_step_9480 : 1 ≤ κ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m) :
    ∃ (aux_sym_3452 : S.B → S.σ ⊕ S.ν) (I : S.σ → S.σ ⊕ S.ν),
      (∀ t, abv (x (I t)) ≤ abv (x (aux_sym_3452 (S.β (.inl t))))) ∧ (∀ t, x (aux_sym_3452 (S.β (.inl t))) ≠ 0) ∧
      (∀ s, abv (x (aux_sym_3452 (S.β (.inl s)))) = ⨆ l : {l // S.β l = S.β (.inl s)}, abv (x l)) ∧
      ∀ c : S.σ → Fin 3, (∀ t, S.aux_sym_8902 lead x (aux_sym_3452, I, c) t ≠ 0) →
        S.matrixDetDef_8 lead x v (aux_sym_3452, I, c) ≠ 0 ∧ ∀ J, abv (S.aux_decl_650 v J) ≤ κ ^ Fintype.card S.σ *
          ((∏ s, abv (x (aux_sym_3452 (S.β (.inl s))))) * (∏ t, abv (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t)) *
            abv (S.matrixDetDef_8 lead x v (aux_sym_3452, I, c))) := by
  classical
  have hbl : ∀ B, ∃ b : S.σ ⊕ S.ν, (∃ s, S.β (.inl s) = B) →
      S.β b = B ∧ ∀ l, S.β l = B → abv (x l) ≤ abv (x b) := by
    intro B
    by_cases hB : ∃ s, S.β (.inl s) = B
    · obtain ⟨s, hs⟩ := hB
      obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (univ.filter fun l => S.β l = B) (fun l => abv (x l))
        ⟨.inl s, by simp [hs]⟩
      exact ⟨b, fun _ => ⟨(Finset.mem_filter.mp hb).2, fun l hl' => hmax l (by simp [hl'])⟩⟩
    · exact ⟨.inl (lead B), fun h' => absurd h' hB⟩
  choose aux_sym_3452 hbl using hbl
  have hb : ∀ s, S.β (aux_sym_3452 (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (aux_sym_3452 (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have aux_sym_3753 : ∀ s, 1 ≤ abv (x (aux_sym_3452 (S.β (.inl s)))) := by
    intro s
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rwa [hN.2 s, map_one] at h1
  have hxb : ∀ s, x (aux_sym_3452 (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have := aux_sym_3753 s
    rw [h0, map_zero] at this
    linarith
  obtain ⟨I, hI, hlead, h_step_36687⟩ := card_le_of_sum_lem S (lead := lead) h abv κ h_step_9480 hκ aux_sym_3452 hb hmax hxb
  refine ⟨aux_sym_3452, I, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨aux_sym_3452 (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac := prod_lem_27 S h hl hN (aux_sym_3452, I, c) hI hlead hxb hu
  have aux_sym_8526 : aux_sym_14 S v Sum.inl = 1 := by
    have aux_sym_6589 := h.2.2.1
    rw [aux_sym_14]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [aux_sym_6589, Matrix.one_apply]
  have hpos : 0 < abv (aux_sym_14 S v I) := by
    have h1 := h_step_36687 Sum.inl (fun _ => rfl)
    rw [aux_sym_8526, map_one] at h1
    by_contra hle
    push_neg at hle
    have h2 : κ ^ Fintype.card S.σ * abv (aux_sym_14 S v I) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  refine ⟨fun h_step_35628 => ?_, fun J => ?_⟩
  · have : aux_sym_14 S v I = 0 := by
      show aux_sym_14 S v (aux_sym_3452, I, c).2.1 = 0
      rw [hfac, h_step_35628, mul_zero]
    rw [this, map_zero] at hpos
    exact lt_irrefl _ hpos
  · have aux_sym_5952 : ∀ t, S.β (J.1 t) = S.β (.inl t) := fun t => congrFun J.2 t
    have h1 := h_step_36687 J.1 aux_sym_5952
    have h2 : abv (aux_sym_14 S v I) = (∏ s, abv (x (aux_sym_3452 (S.β (.inl s))))) *
        (∏ t, abv (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t)) * abv (S.matrixDetDef_8 lead x v (aux_sym_3452, I, c)) := by
      show abv (aux_sym_14 S v (aux_sym_3452, I, c).2.1) = _
      rw [hfac, map_mul, map_mul, map_prod, map_prod]
    rw [← h2]
    exact h1

theorem card_sum_le_lem_5 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (f : S.σ → F) (m : ℝ) (hm : 0 ≤ m)
    (hf : ∀ i, abv (f i) ≤ m) : abv (∑ i, f i) ≤ ((Fintype.card S.σ : ℝ) + 1) * m := by
  calc abv (∑ i, f i) ≤ ∑ i, abv (f i) := abv.sum_le _ _
    _ ≤ ∑ _i : S.σ, m := Finset.sum_le_sum fun i _ => hf i
    _ = (Fintype.card S.σ : ℝ) * m := by simp [Finset.card_univ]
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) * m := by nlinarith

theorem sum_le_of_place_finset_lem_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι : Type} (s : Finset ι)
    (f : ι → F) (m : ℝ) (hm : 0 ≤ m) (hf : ∀ i, w (f i) ≤ m) : w (∑ i ∈ s, f i) ≤ m := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le w _ _).trans (max_le (hf a) ih)

theorem of_number_field_place_lem_14 {F : Type} [Field F] [NumberField F] {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (h : S.AuxNs327 x v) {lead : S.B → S.σ} (hl : S.auxDef_12805 lead)
    (hN : S.auxDef_3065 lead x) (w : InfinitePlace F) :
    ∃ k : S.Frame, (S.matrixDetDef_8 lead x v k ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x k t ≠ 0) ∧
      ∀ J, w (S.aux_decl_650 v J) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v k)) := by
  classical
  have h_step_9480 : (1 : ℝ) ≤ (Fintype.card S.σ : ℝ) + 1 := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card S.σ)]
  obtain ⟨aux_sym_3452, I, hle, hxb, hsup, hfr⟩ := card_i_sup_ne_zero_of_sum_lem S h hl hN w.1 _ h_step_9480 (card_sum_le_lem_5 S w.1)
  set c : S.σ → Fin 3 := fun t => if x (I t) / x (aux_sym_3452 (S.β (.inl t))) + 1 = 0 then 2 else 1 with hc
  have h_step_8070 : ∀ t, (((c t : ℕ)) : F) = if x (I t) / x (aux_sym_3452 (S.β (.inl t))) + 1 = 0 then 2 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hu : ∀ t, S.aux_sym_8902 lead x (aux_sym_3452, I, c) t ≠ 0 := by
    intro t
    simp only [System.aux_sym_8902, h_step_8070]
    split_ifs with h0
    · intro h2
      have : (1 : F) = 0 := by linear_combination h2 - h0
      exact one_ne_zero this
    · exact h0
  have hu3 : ∀ t, w.1 (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t) ≤ 3 := by
    intro t
    simp only [System.aux_sym_8902, h_step_8070]
    have hr : w.1 (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    have h2 : w.1 (2 : F) ≤ 2 := by
      calc w.1 (2 : F) = w.1 (1 + 1) := by norm_num
        _ ≤ w.1 1 + w.1 1 := w.1.add_le _ _
        _ = 2 := by rw [map_one]; norm_num
    split_ifs
    · linarith [w.1.add_le (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) 2]
    · linarith [w.1.add_le (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) 1, map_one w.1]
  obtain ⟨h_step_35628, hbound⟩ := hfr c hu
  refine ⟨(aux_sym_3452, I, c), ⟨h_step_35628, hu⟩, fun J => ?_⟩
  have aux_sym_8200 : ∏ t, w.1 (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t) ≤ 3 ^ Fintype.card S.σ := by
    calc ∏ t, w.1 (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t) ≤ ∏ _t : S.aux_sym_311 lead, (3 : ℝ) :=
          Finset.prod_le_prod₀ (fun t _ => w.1.nonneg _) (fun t _ => hu3 t)
      _ = 3 ^ Fintype.card (S.aux_sym_311 lead) := by simp
      _ ≤ 3 ^ Fintype.card S.σ := pow_le_pow_right₀ (by norm_num) (Fintype.card_subtype_le _)
  have hP : 0 ≤ ∏ s, w.1 (x (aux_sym_3452 (S.β (.inl s)))) := Finset.prod_nonneg fun s _ => w.1.nonneg _
  have hb2 := hbound J
  have h_step_18868 : (0 : ℝ) ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ := by positivity
  calc w (S.aux_decl_650 v J) = w.1 (S.aux_decl_650 v J) := rfl
    _ ≤ _ := hb2
    _ ≤ ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ *
        ((∏ s, w.1 (x (aux_sym_3452 (S.β (.inl s))))) * 3 ^ Fintype.card S.σ * w.1 (S.matrixDetDef_8 lead x v (aux_sym_3452, I, c))) := by
      gcongr
    _ = _ := by
      simp only [InfinitePlace.coe_apply, hsup]
      ring

theorem of_number_field_place_lem_19 {F : Type} [Field F] [NumberField F] {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (h : S.AuxNs327 x v) {lead : S.B → S.σ} (hl : S.auxDef_12805 lead)
    (hN : S.auxDef_3065 lead x) (w : FinitePlace F) :
    ∃ k : S.Frame, (S.matrixDetDef_8 lead x v k ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x k t ≠ 0) ∧
      (∀ t, w (S.aux_sym_8902 lead x k t) = 1) ∧
      ∀ J, w (S.aux_decl_650 v J) ≤ (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v k) := by
  classical
  obtain ⟨aux_sym_3452, I, hle, hxb, hsup, hfr⟩ := card_i_sup_ne_zero_of_sum_lem S h hl hN w.1 1 le_rfl
    (fun f m hm hf => by rw [one_mul]; exact sum_le_of_place_finset_lem_3 w univ f m hm hf)
  set c : S.σ → Fin 3 := fun t => if w (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) = 1 then 0 else 1 with hc
  have h_step_8070 : ∀ t, (((c t : ℕ)) : F) = if w (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) = 1 then 0 else 1 := by
    intro t
    simp only [hc]
    split_ifs <;> simp
  have hu1 : ∀ t, w (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t) = 1 := by
    intro t
    simp only [System.aux_sym_8902, h_step_8070]
    have hr : w (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one (w.1.pos (hxb t))).mpr (hle t)
    split_ifs with h1
    · simpa using h1
    · have hlt : w (x (I t) / x (aux_sym_3452 (S.β (.inl t)))) < 1 := lt_of_le_of_ne hr h1
      apply le_antisymm
      · exact (FinitePlace.add_le w _ _).trans (max_le hr (by simp))
      · by_contra h_step_28252
        push_neg at h_step_28252
        have h3 : w (1 : F) ≤ max (w (x (I t) / x (aux_sym_3452 (S.β (.inl t))) + 1)) (w (-(x (I t) / x (aux_sym_3452 (S.β (.inl t)))))) := by
          have := FinitePlace.add_le w (x (I t) / x (aux_sym_3452 (S.β (.inl t))) + 1) (-(x (I t) / x (aux_sym_3452 (S.β (.inl t)))))
          simpa using this
        rw [map_one, map_neg_eq_map] at h3
        have := max_lt h_step_28252 hlt
        linarith
  have hu : ∀ t, S.aux_sym_8902 lead x (aux_sym_3452, I, c) t ≠ 0 := fun t h0 => by
    have := hu1 t
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨h_step_35628, hbound⟩ := hfr c hu
  refine ⟨(aux_sym_3452, I, c), ⟨h_step_35628, hu⟩, hu1, fun J => ?_⟩
  have hb2 := hbound J
  have hU : ∏ t, w.1 (S.aux_sym_8902 lead x (aux_sym_3452, I, c) t) = 1 := Finset.prod_eq_one fun t _ => hu1 t
  calc w (S.aux_decl_650 v J) = w.1 (S.aux_decl_650 v J) := rfl
    _ ≤ _ := hb2
    _ = _ := by
      rw [hU]
      simp only [FinitePlace.coe_apply, hsup, one_pow, one_mul, mul_one]

end aux_sym_5167.V.AuxNs417.NumberFieldPlaceNs21
