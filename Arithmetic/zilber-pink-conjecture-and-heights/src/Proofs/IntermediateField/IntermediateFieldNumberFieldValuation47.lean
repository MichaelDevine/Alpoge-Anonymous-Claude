import Proofs.NumberField.NumberFieldMatrixSubmoduleLe3
import Proofs.NumberField.NumberFieldValuationMatrixMem
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixExists2
set_option autoImplicit false
noncomputable section

section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open NumberField
open aux_sym_9078.aux_sym_6091.aux_sym_5345 (aux_sym_5800)
set_option maxHeartbeats 600000 in
theorem aux_lem_15947 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) (h0 : auxDef_6) : numberFieldFinrankAlgHomDef → complexDef_368 → ringHomComplexDef_50 → finrankDef_41 → aux_sym_9078.aux_sym_6091.complexDef_83 → aux_sym_10314 → aux_sym_7922 → auxDef_5105 := by
  intro hC h1 aux_sym_6922 aux_sym_1814 aux_sym_5952 wt hM g M lw r R₀ hB₀ hg₀ hr₀ h_step_7816 h_step_8759
  have M0 := aux_lt_lem_882 lw
  classical
  obtain ⟨m, I, h_step_25453, hI⟩ := card_eq_lem_171 g r M
  have h_step_50038 := AuxNs893.R.card_le_lem_140 hB₀ hg₀ hr₀ h_step_7816
  have h_step_48391 := AuxNs893.R.card_le_lem_121 hB₀ hg₀ h_step_7816
  have h_step_13510 : m ≤ aux_sym_3620.E 2 R₀ := (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_25453]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
  clear h_step_25453
  obtain ⟨C, c, h_step_22297, h_step_12990, hC⟩ := hC g r M m lw _ (hB₀.E 2) (aux_sym_3620.aux_sym_8093 2 hg₀) (aux_sym_3620.aux_sym_8093 2 hr₀) (aux_sym_3620.aux_sym_8093 2 h_step_7816) h_step_13510
    (h_step_8759.mono (aux_sym_3620.aux_le_lem_6896 _ _))
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_22297 h_step_12990 hC
  obtain ⟨N₀, h_step_1281, diag⟩ := aux_le_lem_3864 aux_sym_1699 l g r
  obtain ⟨c', 𝒯, aux_sym_1573, -⟩ := lw.2.1 g (.inl rfl)
  have aux_sym_9404 := hM g r M c' 𝒯 aux_sym_1573
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (aux_sym_6119 g M × Finset (aux_sym_3063 g r M) × aux_sym_3063 g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_3063 g r M) = q := ⟨_, rfl⟩
  have h_step_31910 : n ≤ aux_sym_3620.E 2 R₀ := (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hB₀ ?_) (by norm_num); rw [← hn, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
  rw [hq] at h_step_50038
  obtain ⟨aux_sym_2418, h_step_6771, h_step_54643⟩ := ((((aux_sym_3620.aux_sym_1315.const 2).mul aux_sym_3620.aux_sym_1315.aux_decl_6).mul (aux_sym_3620.aux_sym_1315.const (n * (m * (q + 6))))).add (aux_sym_3620.aux_sym_1315.const 2)).ex
  have h_step_5029 : aux_sym_2418 ≤ aux_sym_3620.E 70 R₀ := (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 2) hB₀ ?_) (by norm_num); rw [h_step_6771]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
  obtain ⟨e, h_step_14631, he⟩ := aux_sym_3620.aux_sym_1315.ex <| (aux_sym_3620.aux_sym_1315.const (M + 1 + N₀)).add ((aux_sym_3620.aux_sym_1315.const (n + 1)).mul
    (((((aux_sym_3620.aux_sym_1315.const 2).mul aux_sym_3620.aux_sym_1315.aux_decl_6).mul (aux_sym_3620.aux_sym_1315.const (n * (m * (q + 6))))).add (aux_sym_3620.aux_sym_1315.const 2)).pow c))
  refine ⟨2 * e, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 68) hB₀ ?_) (by norm_num); rw [h_step_14631, h_step_1281]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun A A2 => ?_⟩
  clear h_step_14631 h_step_1281 h_step_6771 h_step_50038 h_step_48391 h_step_13510 h_step_22297 h_step_12990 h_step_31910
  obtain ⟨a, h_step_51706, a2, a1, top⟩ := aux_le_lem_4142 A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have aux_sym_6643 : (0 : ℝ) ≤ (P : ℝ) ^ c := pow_nonneg (Nat.cast_nonneg _) _
  have aux_sym_3055 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := mul_nonneg (Nat.cast_nonneg _) aux_sym_6643
  have aux_sym_2416 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have aux_sym_9490 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, h_step_20034, hC⟩ := hC P (by omega)
  refine ⟨B, h_step_51706 ▸ aux_sym_3620.up (AuxNs893.R.shift (hB₀.E 70) (aux_sym_3620.aux_le_lem_9176 (by norm_num) _) h_step_5029
    ((hP.symm.trans_le (h_step_54643 a a2)).trans Nat.lt_two_pow_self.le) h_step_20034), fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  clear h_step_20034 h_step_5029 h_step_54643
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
end
section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open NumberField
open aux_sym_9078.aux_sym_6091.aux_sym_5345 (aux_sym_5800)
set_option maxHeartbeats 600000 in
theorem aux_lem_10341 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) (hM : aux_sym_7922) : numberFieldFinrankAlgHomDef → numberFieldPrimeComplexDef_2 → aux_sym_10314 → aux_sym_10729 → numberFieldDef_92 := by
  intro hC h2 wt aux_sym_8407 g M lw r R₀ hB₀ hg₀ hr₀ h_step_7816 h_step_8759
  classical
  have M0 := aux_lt_lem_882 lw
  obtain ⟨m, I, h_step_25453, hI⟩ := card_eq_lem_171 g r M
  have h_step_50038 := AuxNs893.R.card_le_lem_140 hB₀ hg₀ hr₀ h_step_7816
  have h_step_48391 := AuxNs893.R.card_le_lem_121 hB₀ hg₀ h_step_7816
  have h_step_13510 : m ≤ aux_sym_3620.E 2 R₀ := (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 1) hB₀ ?_) (by norm_num); rw [h_step_25453]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
  clear h_step_25453
  obtain ⟨C, c, h_step_22297, h_step_12990, hC⟩ := hC g r M m lw _ (hB₀.E 2) (aux_sym_3620.aux_sym_8093 2 hg₀) (aux_sym_3620.aux_sym_8093 2 hr₀) (aux_sym_3620.aux_sym_8093 2 h_step_7816) h_step_13510
    (h_step_8759.mono (aux_sym_3620.aux_le_lem_6896 _ _))
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_22297 h_step_12990 hC
  obtain ⟨aux_sym_8261, n0, n1⟩ := aux_eq_zero_lem_2034 r
  obtain ⟨c', 𝒯, aux_sym_1573, hT⟩ := lw.2.1 g (.inl rfl)
  have aux_sym_9404 := hM g r M c' 𝒯 aux_sym_1573
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (aux_sym_6119 g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_3063 g r M) = q := ⟨_, rfl⟩
  have aux_sym_2443 := (aux_sym_3620.aux_sym_1315.const 2).mul aux_sym_3620.aux_sym_1315.aux_decl_6
  have aux_sym_1137 := (aux_sym_3620.aux_sym_1315.const (C + 1)).mul aux_sym_2443
  have pE := aux_sym_2443.add ((aux_sym_1137.mul aux_sym_2443).mul (aux_sym_3620.aux_sym_1315.const r))
  have aux_sym_2030 := (aux_sym_3620.aux_sym_1315.const q₀).mul ((aux_sym_3620.aux_sym_1315.const q₀).mul (pE.pow q))
  have aux_sym_5994 := (((aux_sym_3620.aux_sym_1315.const 2).mul pE).add (aux_sym_3620.aux_sym_1315.const 1)).mul ((aux_sym_3620.aux_sym_1315.const 1).add (aux_sym_1137.mul (aux_sym_3620.aux_sym_1315.const r)))
  have aux_sym_5409 := ((aux_sym_2443.mul (aux_sym_2030.mul ((aux_sym_3620.aux_sym_1315.const m).mul aux_sym_5994))).add pE).add (aux_sym_3620.aux_sym_1315.const 2)
  rw [hq] at h_step_50038
  rw [hq₀] at h_step_48391
  obtain ⟨e, h_step_14631, he⟩ := aux_sym_3620.aux_sym_1315.ex <| (aux_sym_3620.aux_sym_1315.const (M + 1)).add ((aux_sym_2030.add (aux_sym_3620.aux_sym_1315.const 1)).mul (aux_sym_5409.pow c))
  refine ⟨2 * e, (by refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 68) hB₀ ?_) (by norm_num); rw [h_step_14631]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)),
    fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  clear h_step_14631 aux_sym_2443 aux_sym_1137 pE aux_sym_2030 aux_sym_5994 aux_sym_5409 h_step_50038 h_step_48391 h_step_13510 h_step_22297 h_step_12990
  obtain ⟨a, a2, a1, top⟩ := aux_le_lem_8293 A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, aux_sym_8753⟩, aux_sym_10939⟩ := aux_sym_9404.off T hy.1
  have aux_sym_5928 := fun O p => exists_of_number_field_prime_lem (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 aux_sym_8753) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top aux_sym_5928
  generalize (C + 1) * (2 * a) = N₀ at top aux_sym_5928
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have aux_sym_6643 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have aux_sym_3055 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have aux_sym_2416 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, -, hC⟩ := hC P (by omega)
  have h_step_44196 := aux_sym_6339 y
  obtain ⟨H, hb, hH⟩ := aux_le_lem_1471 y
  have aux_sym_7014 : aux_sym_7288.aux_sym_9820 M ^ (8 * M ^ 2) = 1 := aux_sym_9078.aux_sym_6091.R.aux_eq_lem_2796 M0
  have h_step_30105 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : aux_sym_6119 g M) (o : aux_sym_3063 g r M → ℕ), (∀ x, o x ≤ E) →
      aux_sym_7418 k (aux_sym_7689 (fun x => y (x, none, c₀)) aux_sym_8261 C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o h_step_43641
    by_cases ex : ∃ O, aux_sym_7689 (fun x => y (x, none, c₀)) aux_sym_8261 C N₀ c₁ o O
    swap
    · exact aux_lem_29647 (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, aux_sym_543, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have aux_sym_10798 : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : aux_sym_2832.co M T (none, c₀) ≠ 0 := fun e => aux_sym_10798 (by rw [← hz, hy.2.2, aux_sym_638, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : aux_sym_3628 r) ∈ aux_sym_9204 ℂ (submoduleDef_146 r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := aux_eq_lem_13636 l aux_sym_8407 M aux_lem_11128 hy.1 hS
    have w₁ := (((l.fld_1691 g r).2.2 T hy.1).2.2.2.2.2 _ aux_lem_11128).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + aux_sym_161 g _ = T₁ at sh w₁
    replace sh : ∀ x, aux_sym_2832.co M T₁ x = aux_sym_2832.co M T x * z ^ (N₀ * aux_sym_8261 x.1) := fun x => by
      have e : aux_sym_5202 1 x.1 = aux_sym_8261 x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [aux_sym_5202, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, eq_of_complex_lem_713, e, aux_sym_9078.ex]
      nth_rewrite 2 [← exp_log aux_sym_10798]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : aux_sym_2832.co M T₁ (none, c₀) = aux_sym_2832.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : aux_sym_7939 M T₁ k fun i => y i * z ^ (N₀ * aux_sym_8261 i.1.1) / z ^ (N₀ * aux_sym_8261 i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [aux_sym_638, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, aux_sym_638]⟩
    obtain ⟨u, hu⟩ : ∃ u : aux_sym_3063 g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * aux_sym_8261 x.1) = u x := ⟨_, fun _ => rfl⟩
    have aux_sym_10895 : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have aux_sym_10152 : ∀ x, aux_sym_2832.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have aux_sym_538 : ∀ x, (u x : ℂ) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T₁ x := fun x => by
      rw [F.aux_sym_138, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, aux_sym_638]
    have bu : ∀ x, aux_sym_5258 H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : aux_sym_5258 H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have aux_sym_2422 : ∀ x, aux_sym_5258 H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have h_step_45353 : ∀ x, aux_sym_5258 H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).aux_decl_448 ((aux_sym_10895 ▸ bu _ : aux_sym_5258 H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := h_step_43641 x; have := h_step_43641 (none, c₁); omega))
    obtain ⟨ξ, yz, h_step_49825, -, -, aux_sym_7049, h_step_5015, h_step_37281, h_step_9530, aux_sym_3246⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : aux_sym_6738 I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [h_step_49825],
      fun x => ⟨by simp only [aux_sym_7049, aux_sym_538], by simp only [h_step_5015, aux_sym_538]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [aux_sym_10895] using z0, aux_sym_543, fun x => (h_step_43641 x).trans (by omega), by rw [yz, aux_sym_7049, aux_sym_10895], fun x => by rw [aux_sym_7049, h_step_5015],
        fun x h => by simpa [aux_sym_7049] using h, fun x h => ⟨by rw [aux_sym_7049, yz, h_step_37281, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, aux_sym_10152 _ (Finset.prod_ne_zero_iff.1 aux_sym_8753 x h)⟩⟩, fun o => (aux_sym_10939 o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, aux_sym_10152 _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [h_step_37281, h_step_9530]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have aux_sym_3389 := (aux_sym_2422 (none, c₁)).aux_lem_95 (y := 0) Height.logHeight₁_zero W
    refine aux_lem_11278 ((hC I c₀ _ T₁ T₁ (submoduleDef_146 r) k ξ hat his (by rwa [yz]) aux_lem_11128 rfl).resolve_left
      fun o => nd (aux_lem_13257 aux_sym_1699 l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (aux_sym_3246 (aux_sym_5258 H · W) (aux_sym_10895 ▸ aux_sym_2422 _) (aux_sym_3389.aux_lem_95 (aux_sym_9078.aux_sym_6091.aux_sym_5345.eq_zero_of_number_field_lem_13 h_step_30105 (Subtype.ext aux_sym_7014)) _) aux_sym_3389 aux_sym_3389 aux_sym_2422 aux_sym_2422 h_step_45353
          fun x => (h_step_45353 x).aux_decl_130)) (Nat.cast_nonneg _)) _)
    rintro O ⟨h_step_51333, -, -, -, -, π, h_step_47251, h_step_31248, aux_sym_4537, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have aux_sym_6713 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => h_step_47251 (Subtype.ext e)
    have aux_sym_5163 : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := aux_sym_10895 ▸ ord _ (aux_sym_10895 ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' h_step_31248.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow aux_sym_543.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, aux_sym_5163, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ aux_sym_6713)
    refine ⟨aux_sym_3246 (fun x => (x : ℂ) ∈ O) (aux_sym_10895 ▸ mem _) ((O.valuation_le_one_iff _).1 (aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_lem_18375 O h_step_30105 aux_sym_7014).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, aux_sym_5163]; exact pow_lt_one' h_step_31248 aux_sym_543.ne',
      fun O' e p j pp aux_sym_8204 _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := aux_sym_1626 e
    obtain ⟨N, s', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := h2 g r M lw c₀ T₁ k _ (submoduleDef_146 r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) aux_lem_11128 pp (by omega)
      (by rw [map_mul, complex_eq_of_alg_hom_comap_lem e h_step_51333, vp, one_mul]) π.2 (fun e => h_step_47251 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 h_step_31248)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (aux_sym_4537 ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using aux_sym_5163))
      fun h => by have := Nat.le_of_dvd aux_sym_543 h; have := h_step_43641 (none, c₁); omega
    rw [yz]
    exact ⟨N, s', aux_sym_5336, aux_sym_5555, aux_sym_3657, fun a η D i _ => aux_sym_9236 a η D i⟩
  have f1 := sum_exists_of_number_field_complex_lem wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases aux_sym_3129 : y i = 0
      · exact aux_lem_29647 (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 aux_sym_3129
      · exact aux_lem_11278 ((wt k).2.2.1 (y i) (2 * a) aux_sym_3129 (by omega)) (fun O h => h.2) le_rfl
  have f2 := sum_exists_of_number_field_complex_lem wt _ _ fun c₀ => sum_exists_of_number_field_complex_lem wt _ _ fun c₁ => sum_exists_of_number_field_complex_lem wt _ _ fun o : aux_sym_3063 g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine aux_lem_11278 (aux_lem_12440 wt ((wt k).2.1 M M0) (aux_lem_12440 wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact aux_sym_5928 O p pp vp v h fun i aux_sym_3129 π h_step_31248 => not_le.1 fun le => hn ⟨i, aux_sym_3129, π, h_step_31248, le⟩
  · have := aux_le_lem_7289 (n := n) (w := m * W) (P := P) h_step_44196 A2 a1 (by omega)
    have := Real.log_le_self aux_sym_2416
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left h_step_44196 (by positivity) (by push_cast; linarith)
    linarith
end aux_sym_2832.aux_sym_7288.aux_sym_2249
end
