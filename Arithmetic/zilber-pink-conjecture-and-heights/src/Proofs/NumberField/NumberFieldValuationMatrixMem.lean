import Proofs.NumberField.NumberFieldMatrixFinrankEq43
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open NumberField
open aux_sym_9078.aux_sym_6091.aux_sym_5345 (aux_sym_5800)

theorem mem_of_ring_hom_complex_lem_10 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : AuxNs3849 O σ) {x : ℂ} (hx : IsAlgebraic ℚ x) (m : σ x ∈ O) :
    x ∈ O := by
  by_contra n
  have x0 : x ≠ 0 := fun e => n (e ▸ zero_mem O)
  have a := O.mem_nonunits_iff.1 (O.inv_mem_nonunits_iff.2 (.inr n))
  have b := O.valuation.map_add_lt (h _ hx.inv ((O.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, map_inv₀, ← O.mem_nonunits_iff, O.inv_mem_nonunits_iff] at b
  exact b.elim ((map_ne_zero σ).2 x0) (· m)
def aux_sym_6736 {k : AuxStruct297} (y y' : aux_sym_3063 g r M × aux_sym_3063 g r M → k) (i : aux_sym_6119 g M × Finset (aux_sym_3063 g r M) × aux_sym_3063 g r M) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ finsetDef_90 i.2.1 ∧ y (i.2.2, none, i.1) ≠ y' (i.2.2, none, i.1) ∧
  (∀ c, (y' (c, none, i.1) : ℂ) ∈ O) ∧ (∀ c ∈ i.2.1, O.valuation (y' (c, none, i.1) : ℂ) = 1) ∧
  (∀ c, O.valuation ((y (c, none, i.1) : ℂ) - y' (c, none, i.1)) ≤
    O.valuation ((y (i.2.2, none, i.1) : ℂ) - y' (i.2.2, none, i.1))) ∧ ∃ σ, AuxNs3849 O σ ∧ ∀ j, σ (y j) = y' j
theorem exists_of_complex_lem_46 (M0 : 0 < M) {T T' : aux_sym_3628 (g + r)} {k : AuxStruct297} {y y' : aux_sym_3063 g r M × aux_sym_3063 g r M → k} (hy : aux_sym_7939 M T k y)
    (hy' : aux_sym_7939 M T' k y') (off : ∃ c, aux_sym_2832.co M T' (none, c) ≠ 0) (ne : aux_sym_638 (aux_sym_2832.co M T') ≠ aux_sym_638 (aux_sym_2832.co M T))
    {O : ValuationSubring ℂ} (h_step_51333 : O.valuation (M : ℂ) = 1) (mv : complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O)
    (aux_sym_10007 : complexDef_463 M T' O) (aux_sym_4826 : ¬ AuxNs104 M ⊥ T' O) : ∃ i, aux_sym_6736 y y' i O := by
  classical
  haveI : Nonempty (aux_sym_6119 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  choose c hc using fun o => Finite.exists_max fun c => O.valuation (aux_sym_2832.co M T' (o, c))
  have d0 : O.valuation (aux_sym_2832.co M T' (none, c none)) ≠ 0 := fun e => by
    obtain ⟨c', h⟩ := off
    exact h ((map_eq_zero _).1 (le_zero_iff.1 (e ▸ hc none c')))
  have top : ∀ o, O.valuation (aux_sym_2832.co M T' (o, c o)) = O.valuation (aux_sym_2832.co M T' (none, c none)) := by
    rintro (_ | p)
    · rfl
    by_contra n
    refine aux_sym_4826 ⟨Pi.single p 1, c, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [aux_sym_7848], hc, ?_⟩
    rwa [Finset.prod_eq_single p (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zpow_zero]) (by simp), Pi.single_eq_same,
      zpow_one, map_div₀, Ne, div_eq_one_iff_eq d0]
  have v : ∀ x, O.valuation (y' (x, none, c none) : ℂ) =
      O.valuation (aux_sym_2832.co M T' x) / O.valuation (aux_sym_2832.co M T' (none, c none)) := fun x => by rw [hy'.2.2, aux_sym_638, map_div₀]
  obtain ⟨σ, s1, s2⟩ := mv
  have aux_sym_7098 : ∀ j, σ (y j) = y' j := fun j => by rw [hy.2.2, hy'.2.2, s2]
  obtain ⟨c₁, aux_sym_4537⟩ := Finite.exists_max fun x => O.valuation ((y (x, none, c none) : ℂ) - y' (x, none, c none))
  obtain ⟨U₀, u1, aux_sym_8753⟩ := aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_mem_lem_1854 M0 (fun x => O.valuation (y' ((none, x), none, c none) : ℂ) = 1) fun b =>
    (aux_sym_10007 b).imp fun x h => ⟨h.1, by rw [v, le_antisymm (hc none x) (h.2 _), div_self d0]⟩
  refine ⟨(c none, Finset.univ.filter fun x => O.valuation (y' (x, none, c none) : ℂ) = 1, c₁), h_step_51333,
    ⟨⟨U₀, u1, fun x h => Finset.mem_filter.2 ⟨Finset.mem_univ _, aux_sym_8753 x h⟩⟩,
      fun o => ⟨c o, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [v, top, div_self d0]⟩⟩⟩, fun e => ne ?_,
    fun x => (O.valuation_le_one_iff _).1 ?_, fun x h => (Finset.mem_filter.1 h).2, aux_sym_4537, σ, s1, aux_sym_7098⟩
  · have eq : ∀ x, aux_sym_2832.co M T x / aux_sym_2832.co M T (none, c none) = aux_sym_2832.co M T' x / aux_sym_2832.co M T' (none, c none) := fun x => by
      have := aux_sym_4537 x
      rw [show y (c₁, none, c none) = _ from e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero, hy.2.2,
        hy'.2.2] at this
      exact this
    have d' := (map_ne_zero _).1 d0
    have d : aux_sym_2832.co M T (none, c none) ≠ 0 := fun z => by
      have := eq (none, c none)
      rw [z, div_zero, div_self d'] at this
      exact zero_ne_one this
    funext j
    rw [aux_sym_638, aux_sym_638, ← div_div_div_cancel_right₀ d', ← eq, ← eq, div_div_div_cancel_right₀ d]
  · rw [v]; exact div_le_one_of_le₀ ((hc x.1 x.2).trans_eq (top _)) zero_le

set_option maxHeartbeats 600000 in
theorem aux_lem_28104 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) (h0 : auxDef_6) : auxDef_1351 := by
  intro lw hC h1 aux_sym_6922 aux_sym_1814 aux_sym_5952 wt hM _ g
  refine AuxNs1460.mono (lw g) fun M M0 lw r => ?_
  classical
  obtain ⟨m, I, hI⟩ := aux_eq_lem_16431 g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨N₀, diag⟩ := aux_le_lem_5177 aux_sym_1699 l g r
  obtain ⟨c', 𝒯, aux_sym_1573, -⟩ := lw.2.1 g (.inl rfl)
  have aux_sym_9404 := hM g r M c' 𝒯 aux_sym_1573
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (aux_sym_6119 g M × Finset (aux_sym_3063 g r M) × aux_sym_3063 g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_3063 g r M) = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := (aux_sym_5800.const (M + 1 + N₀)).add ((aux_sym_5800.const (n + 1)).mul
    (((((aux_sym_5800.const 2).mul aux_sym_5800.aux_decl_6).mul (aux_sym_5800.const (n * (m * (q + 6))))).add (aux_sym_5800.const 2)).pow c))
  refine ⟨2 * e, fun A A2 => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := aux_le_lem_8293 A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have aux_sym_6643 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have aux_sym_3055 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have aux_sym_2416 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have aux_sym_9490 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  refine ⟨B, fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  have h_step_44196 := aux_sym_6339 y
  have t0 : 0 ≤ ht y / A := by positivity
  have emp : T' ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T) → aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧
      (complexDef_463 M T' O ∧ ¬ AuxNs104 M ⊥ T' O) ∧ (T' ∉ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T) ∨ AuxNs104 M 𝔲 T' O)) (ht y / A + A ^ (2 * e)) :=
    fun h => aux_lem_29647 (by positivity) fun O ⟨_, p, q⟩ => q.elim (· h) fun ⟨χ, x, _, t⟩ =>
      p.2 ⟨χ, x, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [aux_sym_7848], t⟩
  by_cases eq : aux_sym_638 (aux_sym_2832.co M T') = aux_sym_638 (aux_sym_2832.co M T)
  · obtain ⟨x, hx⟩ := (aux_sym_9404.off T hy.1).2 none
    obtain ⟨γ, g1, g2⟩ := aux_sym_9404.sep T hy.1 T' hy'.1 (of_complex_lem_926 (fun z => hx (congrFun z _)) eq)
    exact ⟨.inr (g2 ▸ diag 𝔲 γ _ (aux_sym_9218 l g1) (by linarith) T hy.1), .inl (emp ⟨γ, g1, T, aux_mem_lem_1481 _ hy.1, g2⟩)⟩
  by_cases out : ∃ t, AuxStruct21 (M := M) 𝔲 (P ^ c) B T T' (.inl t)
  · obtain ⟨t, o⟩ := out
    obtain ⟨nb, 𝔫, n1, -, aux_sym_6544, aux_sym_1186, γ, g1, T₁, g2, aux_sym_8244⟩ := aux_lem_13950 o (by linarith : (P : ℝ) ^ c ≤ A ^ (2 * e))
    refine ⟨.inr nb, or_iff_not_imp_left.2 fun h => ⟨𝔫, n1, aux_sym_1186, fun s => h (emp ?_), aux_sym_6544⟩⟩
    have := aux_lem_25334 aux_sym_1699 l (aux_sym_9218 l g1) 𝔲 hy'.1 (s g2)
    rw [← aux_sym_8244] at this
    exact ⟨γ⁻¹, inv_mem g1, _, ⟨aux_sym_9938 aux_sym_1699 l (aux_sym_9218 l g1) hy'.1, by simpa using neg_mem this.2⟩,
      (aux_sym_3653 aux_sym_1699 l (aux_sym_9218 l g1) hy'.1).symm⟩
  obtain ⟨H, hb, hH⟩ := aux_le_lem_1471 y
  have alg : ∀ x : k, IsAlgebraic ℚ (x : ℂ) := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  have aux_sym_7014 : aux_sym_7288.aux_sym_9820 M ^ (8 * M ^ 2) = 1 := aux_sym_9078.aux_sym_6091.R.aux_eq_lem_2796 M0
  have h_step_30105 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ i, aux_sym_7418 k (aux_sym_6736 y y' i) ((m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) := by
    rintro ⟨c₀, U, c₁⟩
    by_cases ex : ∃ O, aux_sym_6736 y y' (c₀, U, c₁) O
    swap
    · exact aux_lem_29647 (by positivity) (not_exists.1 ex)
    obtain ⟨O₁, v₁, tr, ne, -, un₁, -, σ₁, i₁, s₁⟩ := ex
    obtain ⟨u, hu₁⟩ : ∃ u : aux_sym_3063 g r M → k, ∀ x, y (x, none, c₀) = u x := ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu₂⟩ : ∃ u' : aux_sym_3063 g r M → k, ∀ x, y' (x, none, c₀) = u' x := ⟨_, fun _ => rfl⟩
    have aux_sym_538 : ∀ x, (u x : ℂ) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T x := fun x => hu₁ x ▸ hy.2.2 _
    have h_step_23204 : ∀ x, (u' x : ℂ) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T' x := fun x => hu₂ x ▸ hy'.2.2 _
    have bu : ∀ x, aux_sym_5258 H (u x) 1 := fun x => hu₁ x ▸ hb _
    replace s₁ : ∀ x, σ₁ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s₁ _
    have h_step_13529 : ∀ x, aux_sym_5258 H (u' x) 1 := fun x => ⟨(bu x).1, (of_ring_hom_complex_lem_42 h0 σ₁ (s₁ x)).trans_le (bu x).2⟩
    simp only [hu₁, hu₂] at ne un₁
    have h_step_26982 : ∀ x ∈ U, u' x ≠ 0 := fun x h z => by simpa [z] using un₁ x h
    have u0 : ∀ x ∈ U, u x ≠ 0 := fun x h z => h_step_26982 x h (by simpa [z] using (s₁ x).symm)
    obtain ⟨x₀, hx₀⟩ := tr.2 none
    have d : aux_sym_2832.co M T (none, c₀) ≠ 0 := fun z => u0 _ hx₀ (Subtype.ext ((aux_sym_538 _).trans (by rw [F.aux_sym_138, z, div_zero]; rfl)))
    have d' : aux_sym_2832.co M T' (none, c₀) ≠ 0 := fun z =>
      h_step_26982 _ hx₀ (Subtype.ext ((h_step_23204 _).trans (by rw [F.aux_sym_138, z, div_zero]; rfl)))
    have z0 : u c₁ - u' c₁ ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨ξ, yz, h_step_49825, h_step_46051, h_step_25030, aux_sym_7049, h_step_5015, h_step_37281, -, aux_sym_3246⟩ := hI k (u c₁ - u' c₁) ⟨_, hy.2.1⟩ (∏ x ∈ U, u x)⁻¹
      (∏ x ∈ U, u' x)⁻¹ u u' (fun x => (u x - u' x) / (u c₁ - u' c₁)) fun _ => 0
    have hat : aux_sym_6738 I c₀ T T' fun i => ξ i :=
      ⟨hy.1, hy'.1, d, d', by simp only [h_step_49825], fun x => ⟨by simp only [aux_sym_7049, aux_sym_538], by simp only [h_step_5015, h_step_23204]⟩⟩
    have his : Is I C P ξ (.inl (U, c₁)) := by
      refine ⟨tr, ?_, ?_, by rw [yz, aux_sym_7049, h_step_5015], fun x => by rw [yz, aux_sym_7049, h_step_5015, h_step_37281, mul_div_cancel₀ _ z0]⟩
      · simp only [h_step_46051, aux_sym_7049]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 u0)
      · simp only [h_step_25030, h_step_5015]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 h_step_26982)
    have h_step_53956 : Is I C P (fun i => (ξ i : ℂ)) (.inl (U, c₁)) :=
      ⟨tr, by simpa using congrArg (algebraMap k ℂ) his.2.1, by simpa using congrArg (algebraMap k ℂ) his.2.2.1,
        congrArg (algebraMap k ℂ) his.2.2.2.1, fun x => congrArg (algebraMap k ℂ) (his.2.2.2.2 x)⟩
    have h_step_5270 : O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) = 1 := by
      obtain ⟨j, hj⟩ : 8 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
      have le : ∀ x : ℕ, O₁.valuation (x : ℂ) ≤ 1 := fun x => (O₁.valuation_le_one_iff _).2 (natCast_mem O₁ x)
      refine le_antisymm (le _) ?_
      have : O₁.valuation ((M : ℂ) ^ 3) = O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) * O₁.valuation (j : ℂ) := by
        rw [← map_mul, pow_succ' _ 2]; congr 1; nth_rewrite 1 [hj]; push_cast; ring
      rw [map_pow, v₁, one_pow] at this
      exact this.trans_le (mul_le_of_le_one_right' (le j))
    obtain ⟨μ, mk, -⟩ := aux_sym_6922 g r M lw σ₁ c₀ T hy.1 T' hy'.1 d (aux_sym_9078.aux_sym_6091.aux_sym_5345.eq_of_ring_hom_complex_lem_91 i₁ h_step_5270 aux_sym_7014) fun x => by rw [← aux_sym_538, ← h_step_23204, s₁]
    have aux_sym_2186 : U.card ≤ q + 6 := (hq ▸ Finset.card_le_univ U).trans (Nat.le_add_right _ _)
    refine aux_lem_11278 ((hC I c₀ _ T T' 𝔲 k ξ hat his (by rwa [yz]) hu (aux_sym_1814 g r σ₁ T T' μ 𝔲 mk hu).1).resolve_left
      fun o => out ⟨_, o⟩) ?_ (add_le_add_left (div_le_div_of_nonneg_right (hH m (q + 6) ξ (aux_sym_3246 (aux_sym_5258 H · (q + 6))
        (((bu _).aux_sym_60 (h_step_13529 _)).mono (by omega)) ((bu c₁).aux_lem_95 (aux_sym_9078.aux_sym_6091.aux_sym_5345.eq_zero_of_number_field_lem_13 h_step_30105 (Subtype.ext aux_sym_7014)) _)
        (((bu c₁).aux_decl_100 U bu).aux_decl_130.mono aux_sym_2186) (((bu c₁).aux_decl_100 U h_step_13529).aux_decl_130.mono aux_sym_2186) (fun x => (bu x).mono (by omega))
        (fun x => (h_step_13529 x).mono (by omega)) (fun x => (((bu x).aux_sym_60 (h_step_13529 x)).aux_decl_448 ((bu _).aux_sym_60 (h_step_13529 _))).mono (by omega))
        fun _ => (bu c₁).aux_lem_95 Height.logHeight₁_zero _)) (Nat.cast_nonneg _)) _)
    rintro O ⟨h_step_51333, -, -, m', aux_sym_3782, aux_sym_4537, σ, aux_sym_8025, s⟩
    simp only [hu₁, hu₂] at m' aux_sym_3782 aux_sym_4537
    replace s : ∀ x, σ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s _
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => mem_of_ring_hom_complex_lem_10 aux_sym_8025 (alg _) (s x ▸ m' x)
    have lt : ∀ x, O.valuation ((u x : ℂ) - u' x) < 1 := fun x => by
      rw [Valuation.map_sub_swap, ← s]; exact aux_sym_8025 _ (alg _) (mem x)
    have un : ∀ x ∈ U, O.valuation (u x : ℂ) = 1 := fun x h => by
      rw [← sub_add_cancel (u x : ℂ) (u' x), Valuation.map_add_eq_of_lt_right _ (by rw [aux_sym_3782 x h]; exact lt x), aux_sym_3782 x h]
    have aux_sym_10634 : ∀ i, (ξ i : ℂ) ∈ O := by
      refine aux_sym_3246 (fun x => (x : ℂ) ∈ O) (sub_mem (mem _) (m' _))
        ((O.valuation_le_one_iff _).1 (aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_lem_18375 O h_step_30105 aux_sym_7014).le) ?_ ?_ mem m' (fun x => ?_) fun _ => zero_mem O
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one un]
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one aux_sym_3782]
      · rw [← O.valuation_le_one_iff]; simpa using div_le_one_of_le₀ (aux_sym_4537 x) zero_le
    refine ⟨aux_sym_10634, by rw [yz]; exact lt c₁, fun O' e p j pp aux_sym_8204 _ vp => ?_⟩
    obtain ⟨σ', h_step_38825, hσ'⟩ := aux_sym_5952 k O O' σ e.symm aux_sym_8025
    refine h1 g r M m lw I c₀ _ T T' _ C P 𝔲 (p ^ j) O' σ' hat h_step_53956 (fun i => alg _) hu
      (pp.odd_of_ne_two (by omega)).pow (by rw [map_mul, complex_eq_of_alg_hom_comap_lem e h_step_51333, Nat.cast_pow, map_pow, vp, one_pow, one_mul])
      (fun i => ?_) h_step_38825 fun x => ?_
    · have : ξ i ∈ O.comap (algebraMap k ℂ) := aux_sym_10634 i
      rwa [← e] at this
    · simp only [aux_sym_7049, h_step_5015]
      exact (hσ' _ (u x).2 (s x ▸ (u' x).2)).trans (s x)
  have main : aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧ complexDef_463 M T' O ∧ ¬ AuxNs104 M ⊥ T' O)
      (ht y / A + A ^ (2 * e)) := by
    refine aux_lem_11278 ((wt k).1 _ Finset.univ (fun o : Option _ => o.elim (fun O => O.valuation (M : ℂ) < 1) (aux_sym_6736 y y'))
      (fun o => o.elim (Real.log M) fun _ => (m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) _ ?_ fun O _ h => ?_)
      (fun _ h => h) ?_
    · rintro (_ | i) -
      exacts [(wt k).2.1 M M0, cls i]
    · rcases ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt with v | v
      · obtain ⟨i, hi⟩ := exists_of_complex_lem_46 M0 hy hy' ((aux_sym_9404.off T' hy'.1).2 none) eq v h.1 h.2.1 h.2.2
        exact ⟨some i, Finset.mem_univ _, hi⟩
      · exact ⟨none, Finset.mem_univ _, v⟩
    · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      have := aux_le_lem_7289 (n := n) (w := m * (q + 6)) (P := P) h_step_44196 A2 a1 (by omega)
      have := Real.log_le_self aux_sym_2416
      linarith
  exact ⟨.inl main, .inl (aux_lem_11278 main (fun _ h => ⟨h.1, h.2.1⟩) le_rfl)⟩
end aux_sym_2832.aux_sym_7288.aux_sym_2249
