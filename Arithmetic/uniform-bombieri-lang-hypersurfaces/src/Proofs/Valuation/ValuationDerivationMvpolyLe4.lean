import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixNeZero
import Proofs.Valuation.ValuationDerivationMatrixEq6

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093

theorem le_of_submodule_lem_15 (dual : AuxNs5957.intermediateFieldDerivationDef_9) (ext : AuxNs5957.intermediateFieldDerivationDef_13)
    (pole : AuxNs416.AuxNs4368.auxDef_9426) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) (aux_sym_9085 : auxDef_3752 G)
    (alg : AuxNs228.auxDef_4300 G) (model : AuxNs2660.subalgebraCardDef G) {g e : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) (hT : aux_sym_8946.auxDef_5423 P T) (he : e ≤ g) {f b : P.K}
    (hb : aux_sym_9536 g (P.x ∘ T) b) (aux_sym_6026 : b ≠ 0) (O : ValuationSubring P.K) (hO : ∀ q : ℚ, (q : P.K) ∈ O)
    (hfb : f * b ∈ Submodule.span ℚ {a | aux_sym_9536 g (P.x ∘ T) a ∧ a ∈ O}) (hf : f ≠ 0)
    (aux_sym_2075 : ∀ O₁, mvpolyAlgHomAevalDef_18 P.n O₁ → (∀ a ∈ O, aux_sym_9536 g (P.x ∘ T) a → a ∈ O₁) →
      ∃ u, O₁.valuation f ≤ O₁.valuation (P.aux_sym_10671 u) ^ e) :
    ∃ u, (∀ l, aux_sym_9536 (G (G (G^[4] g))) (P.x ∘ T) (u l)) ∧ O.valuation f ≤ O.valuation (P.aux_sym_10671 u) ^ e := by
  classical
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set aux_sym_6713 := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ aux_sym_6713 := fun i hi => aux_le_lem_5421 hG g hi
  have hgA : aux_sym_6713 ≤ G aux_sym_6713 := (hG.aux_sym_117 _).le
  obtain ⟨hn, hM⟩ := aux_le_lem_110 hP
  have hng : g ≤ aux_sym_6713 := lv 0 (by norm_num)
  set E₀ := auxDef_9255 P T hP.2.1
  have h_step_49716 : Fintype.card E₀.τ ≤ G (G aux_sym_6713) := by
    change Fintype.card (Fin P.n) ≤ _
    rw [Fintype.card_fin]
    exact hn.trans (hng.trans (hgA.trans (hG.aux_sym_117 _).le))
  obtain ⟨h_step_39743, -⟩ := aux_sym_9085 E₀ (G (G aux_sym_6713)) h_step_49716
  have h_step_40667 : ∀ c, aux_sym_9536 aux_sym_6713 (P.x ∘ T) (P.x (T c)) ∧ aux_sym_9536 aux_sym_6713 (P.x ∘ T) (P.x (T c))⁻¹ :=
    fun c => ⟨AuxNs2660.AuxNs3507.aux_sym_10705 (aux_lem_2546 aux_sym_8186 hP c).1 (lv 1 (by norm_num)),
      AuxNs2660.AuxNs3507.aux_sym_10705 (aux_lem_2546 aux_sym_8186 hP c).2 (lv 2 (by norm_num))⟩
  have h_step_24743 : ∀ c, P.x (T c) ∈ {a : P.K | aux_sym_9536 (G (G aux_sym_6713)) (P.x ∘ T) a} := fun c =>
    AuxNs2660.AuxNs3507.aux_sym_10705 (h_step_40667 c).1 (hgA.trans (hG.aux_sym_117 _).le)
  have h_step_41477 : P.aux_sym_10671 (P.x ∘ T) ≠ 0 := by
    rw [prod_eq_lem_104 hT]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  obtain ⟨u, h_step_35209, hu0, h_step_19715⟩ := aux_ne_zero_lem_288 P O h_step_39743 h_step_24743 h_step_41477
  refine ⟨u, h_step_35209, ?_⟩
  rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hu0))), ← map_div₀,
    O.valuation_le_one_iff]
  obtain ⟨O', h_step_27837⟩ := AuxNs2660.AuxNs3507.alg_hom_iff_lem_67 O
  rw [← h_step_27837]
  have h_step_39657 := AuxNs2660.AuxNs3507.alg_hom_lem_182 hP
  let E : AuxNs1828 := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, h_step_39657.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, h_step_27837]
    exact hO q
  choose D hD using fun l => AuxNs2660.AuxNs3507.derivation_alg_hom_eq_lem_2
    (AuxNs2660.AuxNs3507.derivationSumDef_12 P u l)
  have aux_sym_9857 : ∀ l z, aux_sym_9536 (G aux_sym_6713) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    mem_of_derivation_alg_hom_lem_3 alg h_step_39657 O O' h_step_27837 hO (hn.trans (hng.trans hgA))
      (hM.trans (hng.trans hgA))
      (fun m => AuxNs2660.AuxNs3507.aux_sym_10705 (hP.2.2.1 m) (hng.trans hgA)) _
      (fun a ha => h_step_19715 l a ha) (D l) (hD l) z hz
  obtain ⟨ι, hfin, ξ, R, hξ, h_step_56110, h_step_40488, h_step_16706, h_step_26250, h_step_34018⟩ :=
    model E O' aux_sym_6713 hQ' h_step_39657 (by change Fintype.card (Fin P.n) ≤ _; rw [Fintype.card_fin]; exact hn.trans hng)
  have := Fintype.ofFinite ι
  have h_step_10088 : Fintype.card ι = Fintype.card (Fin P.n) := aux_eq_lem_5867 hξ h_step_39657
  let eqv : Fin P.n ≃ ι := (Fintype.equivOfCardEq h_step_10088).symm
  obtain ⟨F, h_step_53335, h_step_40372⟩ := derivation_sum_eq_lem_2 dual ext ξ hξ
  have h_step_47733 : ∀ j, (∀ r ∈ R, IsIntegral R (F j r)) ∧
      ∀ z ∈ (Set.univ : Set E.K), aux_sym_9536 aux_sym_6713 E.y z → IsIntegral R (F j z / z) := fun j =>
    h_step_34018 (F j) fun k => ⟨if j = k then 1 else 0, by rw [h_step_53335]; split_ifs <;> simp⟩
  have h_step_19319 : ∀ (a : P.K) (m : ℕ), m ≤ aux_sym_6713 → aux_sym_9536 m (P.x ∘ T) a → α a ∈ O' → α a ∈ R :=
    fun a m hm ha hmem => h_step_26250 _ trivial
      ((AuxNs2660.AuxNs3507.alg_hom_iff_lem_59 _ _ _).2 (AuxNs2660.AuxNs3507.aux_sym_10705 ha hm)) hmem
  let h_step_11980 : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) := fun k => F (eqv k)
  let h_step_9960 : Fin P.n → AlgebraicClosure P.K := fun k => ξ (eqv k)
  have h_step_4946 : ∀ l z, D l z = ∑ k, D l (h_step_9960 k) / h_step_9960 k * h_step_11980 k z := fun l z => by
    rw [h_step_40372 (D l) z]
    exact (Equiv.sum_comp eqv fun j => D l (ξ j) / ξ j * F j z).symm
  set X := derivationMatrixAlgHomDef_4 (K := AlgebraicClosure P.K) D h_step_9960 with hX
  have h_step_7735 : X.det ∈ O' := det_lem_55 O' X fun k l => by
    simpa [hX, derivationMatrixAlgHomDef_4] using aux_sym_9857 l (h_step_9960 k) (h_step_56110 (eqv k))
  set aux_sym_5884 := (derivationMatrixAlgHomDef_4 h_step_11980 (P.x ∘ T)).det with h_step_23571
  have h_step_11710 : IsIntegral R aux_sym_5884 := det_of_matrix_lem_3 R _ fun c j =>
    (h_step_47733 (eqv j)).2 _ trivial ((AuxNs2660.AuxNs3507.alg_hom_iff_lem_59 _ _ _).2 (h_step_40667 c).1)
  have hrel : α (P.aux_sym_10671 (P.x ∘ T) / P.aux_sym_10671 u) = aux_sym_5884 * X.det := by
    rw [← det_alg_hom_eq_of_derivation_lem u hu0 D hD, eq_of_derivation_sum_lem_3 h_step_11980 D h_step_9960 h_step_4946, Matrix.det_mul]
  have hcR : α (f * b) ∈ R := by
    refine Submodule.span_induction (p := fun a _ => α a ∈ R) ?_ ?_ ?_ ?_ hfb
    · exact fun a ha => h_step_19319 a g hng ha.1 ((h_step_27837 _).2 ha.2)
    · simp
    · exact fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact R.add_mem h₁ h₂
    · exact fun q _ _ h => by rw [map_rat_smul]; exact R.smul_mem h q
  have h_step_39955 : α (P.aux_sym_10671 (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 h_step_41477
  have hb' : α b ≠ 0 := (map_ne_zero _).2 aux_sym_6026
  set ρ := α (f * b) * α (b * P.aux_sym_10671 (P.x ∘ T) ^ e)⁻¹ * aux_sym_5884 ^ e with hρ
  have h_step_49239 : ρ ∈ O' := by
    set aux_sym_10430 := b * P.aux_sym_10671 (P.x ∘ T) ^ e with h_step_6652
    have h_step_44427 : aux_sym_10430 ≠ 0 := mul_ne_zero aux_sym_6026 (pow_ne_zero _ h_step_41477)
    have h_step_22205 : aux_sym_5884 ∈ O' := AuxNs2660.AuxNs127.aux_sym_10156 O' R h_step_16706 h_step_11710
    by_cases hψ : aux_sym_10430⁻¹ ∈ O
    · exact O'.mul_mem _ _ (O'.mul_mem _ _ (h_step_16706 _ hcR) ((h_step_27837 _).2 hψ)) (O'.pow_mem h_step_22205 e)
    have h_step_28161 : aux_sym_10430 ∈ O := by
      simpa using (O.mem_or_inv_mem aux_sym_10430⁻¹).resolve_left hψ
    have h_step_48194 : aux_sym_9536 aux_sym_6713 (P.x ∘ T) aux_sym_10430 := by
      have h := prod_lem_18 hG aux_sym_8186 hP he hb
      rw [← prod_eq_lem_104 hT] at h
      exact AuxNs2660.AuxNs3507.aux_sym_10705 h (lv 3 (by norm_num))
    have h_step_51876 : α aux_sym_10430 ∈ R := h_step_19319 aux_sym_10430 aux_sym_6713 le_rfl h_step_48194 ((h_step_27837 _).2 h_step_28161)
    have h_step_15934 : aux_sym_9536 aux_sym_6713 E.y (α aux_sym_10430) := (AuxNs2660.AuxNs3507.alg_hom_iff_lem_59 _ _ _).2 h_step_48194
    by_cases hint : IsIntegral R ρ
    · exact AuxNs2660.AuxNs127.aux_sym_10156 O' R h_step_16706 hint
    exfalso
    have h_step_7812 : α aux_sym_10430 * ρ = α (f * b) * aux_sym_5884 ^ e := by
      have : α aux_sym_10430 ≠ 0 := (map_ne_zero _).2 h_step_44427
      rw [hρ, map_inv₀]
      field_simp
    have h_step_2392 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      of_subalgebra_lem_32 h_step_39657 R fun c => by
        show α (P.x (T c)) ∈ R ∨ (α (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (α (P.x (T c))) with h | h
        · exact Or.inl (h_step_19319 _ aux_sym_6713 le_rfl (h_step_40667 c).1 h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (h_step_19319 _ aux_sym_6713 le_rfl (h_step_40667 c).2 h)
    obtain ⟨O₁, h_step_9182, h_step_55786, h_step_5125, hF₁⟩ := pole P.K (AlgebraicClosure P.K) ι P.n (P.x ∘ T) R F
      (α aux_sym_10430) ρ (aux_lem_15004 hP) (intermediate_field_lem P) inferInstance h_step_2392 h_step_40488
      (fun j => (h_step_47733 j).1) h_step_51876 ((map_ne_zero _).2 h_step_44427) (fun j => (h_step_47733 j).2 _ trivial h_step_15934)
      (h_step_7812 ▸ (isIntegral_algebraMap (x := (⟨_, hcR⟩ : R))).mul (h_step_11710.pow e)) hint
    obtain ⟨u', hu'⟩ := aux_sym_2075 _ h_step_9182 fun a ha h => h_step_55786 _ (h_step_19319 a g hng h ((h_step_27837 _).2 ha))
    have h_step_35628 : P.aux_sym_10671 u' ^ e ≠ 0 := fun h0 => by
      rw [← map_pow, h0, map_zero, le_zero_iff, Valuation.zero_iff] at hu'
      exact hf hu'
    rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h_step_35628)), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap] at hu'
    have h_step_6304 : (derivationMatrixAlgHomDef_4 h_step_11980 u').det ∈ O₁ := det_lem_55 O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have h_step_30900 : ∏ c, α (P.x (T c)) = (α (P.aux_sym_10671 (P.x ∘ T)))⁻¹ := by
      rw [prod_eq_lem_104 hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀, inv_inv]
    have h_step_42711 : α (P.aux_sym_10671 u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 h_step_35628
    have key : ρ = α (f / P.aux_sym_10671 u' ^ e) * (derivationMatrixAlgHomDef_4 h_step_11980 u').det ^ e := by
      rw [det_alg_hom_eq_of_derivation_lem_2 ext hP hT h_step_11980 u', ← h_step_23571, hρ, h_step_6652, ← hα, h_step_30900]
      simp only [map_inv₀, map_mul, map_pow, map_div₀, mul_pow, inv_pow]
      field_simp
    exact h_step_5125 (key ▸ O₁.mul_mem _ _ hu' (O₁.pow_mem h_step_6304 e))
  have h_step_8379 : α (P.aux_sym_10671 u) ≠ 0 := (map_ne_zero _).2 hu0
  have key : α (f / P.aux_sym_10671 u ^ e) = ρ * X.det ^ e := by
    rw [hρ, mul_assoc, ← mul_pow, ← hrel]
    simp only [map_inv₀, map_mul, map_pow, map_div₀, div_pow]
    field_simp
  rw [key]
  exact O'.mul_mem _ _ h_step_49239 (O'.pow_mem h_step_7735 e)

theorem aux_lem_9947 : auxDef_6087 := by
  intro dual ext pole G G' hL aux_sym_8186 aux_sym_9085 alg model s d m N X e hy he hm f hfe aux_sym_5417 O hO
  have hG := hL.1
  have hs : s ≤ G (G s) := hG.aux_sym_582 2 s
  have h₀ : MvPolynomial.aeval (X.y ∘ Fin.succ) (1 : MvPolynomial (Fin (d + 1)) ℤ) ≠ 0 := by simp
  have hP := X.aux_lem_25910 (MvPolynomial.isHomogeneous_one _ _) h₀ (s := G (G s))
    ⟨hy.1.trans hs, fun a => AuxNs2660.AuxNs3507.aux_sym_10705 (hy.2 a) hs⟩
    ⟨by simp, by simpa [MvPolynomial.support_one] using Nat.one_le_two_pow⟩
  have hn : X.n ≤ G' s := hL.le (i := 2) (aux_le_lem_110 hP).1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨X.τ, ⟨hn, fun i => AuxNs2660.AuxNs3507.aux_sym_10705 (hy.2 _) (hL.le (i := 0) le_rfl (by norm_num))⟩,
      by simp [AuxNs6477.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have aux_sym_5070 : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : AuxNs1828 := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := le_of_submodule_lem_15 dual ext pole hG aux_sym_8186 aux_sym_9085 alg model hP (X.aux_decl_625 _ h₀) (hm.trans hs)
    (b := (e i)⁻¹) (by simpa only [X.aux_eq_lem_1793] using
      AuxNs2660.AuxNs3507.aux_sym_10705 (aux_lem_26811 aux_sym_8186 E (he.2 i)) (hG.aux_sym_117 _).le)
    (inv_ne_zero aux_sym_5070) O hO (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
      · simpa only [X.aux_eq_lem_1793] using aux_lem_29283 hG aux_sym_8186 E (he.2 j) (he.2 i)
      · rw [← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hi j) zero_le) hf
    (fun O₁ h _ => by simpa only [X.aux_lem_19218, AuxNs6477.Le] using aux_sym_5417 O₁ h)
  refine ⟨u, ⟨hn, fun l => ?_⟩, by simpa only [X.aux_lem_19218, AuxNs6477.Le] using hle⟩
  simpa only [X.aux_eq_lem_1793] using AuxNs2660.AuxNs3507.aux_sym_10705 (hu l) (hL.le (i := 8) le_rfl (by norm_num))

end aux_sym_5167.aux_sym_7962.AuxNs2938
