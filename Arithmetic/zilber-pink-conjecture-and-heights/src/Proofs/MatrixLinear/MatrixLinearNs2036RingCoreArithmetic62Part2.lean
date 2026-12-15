module
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2
@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
open Finsupp Submodule
section Ring
variable {R : Type} [CommRing R] {g g' : MatrixLinearDigitsNs R} {d : ℕ}
abbrev coreArithmeticDef_62 (R : Type) [CommRing R] (s : Finset ℕ) : Submodule R (ℕ →₀ R) :=
  supported R R (s : Set ℕ)
theorem supp_iff_lem_4 {s : Finset ℕ} {a : ℕ →₀ R} : a ∈ coreArithmeticDef_62 R s ↔ a.support ⊆ s :=
  mem_supported R a
theorem supp_mem_lem_20 {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : single l (1 : R) ∈ coreArithmeticDef_62 R s :=
  single_mem_supported R 1 h
theorem supp_mem_lem_50 (s : Finset ℕ) : coreArithmeticDef_62 R s = span R ((fun l => single l (1 : R)) '' s) :=
  supported_eq_span_single R (s : Set ℕ)
theorem matrix_linear_le_lem_780 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {a : ℕ →₀ R} (ha : a ∈ coreArithmeticDef_62 R (Finset.range d)) :
    g.1 a ∈ coreArithmeticDef_62 R (Finset.range d) := by
  rw [supp_mem_lem_50] at ha ⊢
  refine span_le.2 ?_ ((map_span g.val.toLinearMap _).le ⟨a, ha, rfl⟩)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact (supp_mem_lem_50 _).le (supp_iff_lem_4.2 (hg.2 l (by simpa using hl)))
theorem supp_eq_of_abs_lem (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {a : ℕ →₀ R} (ha : a ∈ supported R R {l | ¬l < d}) :
    g.1 a = a := by
  rw [supported_eq_span_single] at ha
  exact LinearMap.eqOn_span' (f := g.val.toLinearMap) (g := LinearMap.id)
    (by rintro _ ⟨l, hl, rfl⟩; exact hg.1 l (not_lt.1 hl)) ha
theorem supp_abs_exists_lem (d : ℕ) (a : ℕ →₀ R) :
    ∃ b ∈ coreArithmeticDef_62 R (Finset.range d), ∃ c ∈ supported R R {l | ¬l < d}, a = b + c :=
  ⟨a.filter (· < d), (mem_supported R _).2 fun l hl => by simp_all, a.filter (fun l => ¬l < d),
    (mem_supported R _).2 fun l hl => by simp_all, (filter_add_filter_not a (· < d)).symm⟩
theorem matrix_linear_eq_zero_of_supp_abs_lem {c : ℕ →₀ R} (h : c ∈ coreArithmeticDef_62 R (Finset.range d))
    (h' : c ∈ supported R R {l | ¬l < d}) : c = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun l hl => ?_)
  exact (mem_supported R c).1 h' hl (by simpa using (mem_supported R c).1 h hl)
theorem matrix_linear_le_lem_66 (d : ℕ) : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearDigitsNs R) d :=
  ⟨fun _ _ => rfl, fun _ hl => support_single_subset.trans (by simpa using hl)⟩
theorem abs_eq_lem_326 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {d' : ℕ} (h : d ≤ d') : MatrixLinearDigitsNs.ArtinGaloisNs846 g d' := by
  refine ⟨fun l hl => hg.1 l (h.trans hl), fun l hl => ?_⟩
  by_cases h0 : l < d
  · exact (hg.2 l h0).trans (Finset.range_subset_range.2 h)
  · rw [hg.1 l (not_lt.1 h0)]; exact support_single_subset.trans (by simpa using hl)
theorem matrix_linear_mem_lem_180 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hg' : MatrixLinearDigitsNs.ArtinGaloisNs846 g' d) : MatrixLinearDigitsNs.ArtinGaloisNs846 (g * g') d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [Subgroup.coe_mul, LinearEquiv.mul_apply]
  · rw [hg'.1 l hl, hg.1 l hl]
  · exact supp_iff_lem_4.1 (matrix_linear_le_lem_780 hg (matrix_linear_le_lem_780 hg' (supp_mem_lem_20 (Finset.mem_range.2 hl))))
theorem matrix_linear_mem_lem_984 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {a : ℕ →₀ R} (ha : g.1 a ∈ coreArithmeticDef_62 R (Finset.range d)) :
    a ∈ coreArithmeticDef_62 R (Finset.range d) := by
  obtain ⟨b, hb, c, hc, rfl⟩ := supp_abs_exists_lem d a
  rw [map_add, supp_eq_of_abs_lem hg hc] at ha
  rwa [matrix_linear_eq_zero_of_supp_abs_lem (by simpa using (coreArithmeticDef_62 R _).sub_mem ha (matrix_linear_le_lem_780 hg hb)) hc, add_zero]
theorem matrix_linear_eq_lem_6340 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : MatrixLinearDigitsNs.ArtinGaloisNs846 g⁻¹ d :=
  ⟨fun l hl => g.val.injective ((g.val.apply_symm_apply _).trans (hg.1 l hl).symm),
    fun l hl => supp_iff_lem_4.1 (matrix_linear_mem_lem_984 hg (a := g.val.symm _)
      (by rw [g.val.apply_symm_apply]; exact supp_mem_lem_20 (Finset.mem_range.2 hl)))⟩
theorem matrix_linear_eventually_lem_104 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    (coreArithmeticDef_62 R (Finset.range d)).map g.1.toLinearMap = coreArithmeticDef_62 R (Finset.range d) :=
  le_antisymm (fun _ ⟨_, ha, h⟩ => h ▸ matrix_linear_le_lem_780 hg ha) fun a ha => ⟨g.val.symm a,
    matrix_linear_mem_lem_984 hg (by rwa [g.val.apply_symm_apply]), g.val.apply_symm_apply a⟩
def matrixLinearDef_462 (ψ : Module.Dual R (ℕ →₀ R)) (w : ℕ →₀ R) (h : IsUnit (1 + ψ w))
    (hψ : ∀ᶠ n in atTop, ψ (single n 1) = 0) : MatrixLinearDigitsNs R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
theorem matrix_linear_eq_lem_7828 {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (x : ℕ →₀ R) :
    (matrixLinearDef_462 ψ w h hψ).1 x = x + ψ x • w := LinearEquiv.dilatransvection.apply
theorem matrix_linear_prop_lem_632 {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (h₁ : ∀ l, d ≤ l → ψ (single l 1) = 0) (h₂ : w ∈ coreArithmeticDef_62 R (Finset.range d)) :
    MatrixLinearDigitsNs.ArtinGaloisNs846 (matrixLinearDef_462 ψ w h hψ) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [matrix_linear_eq_lem_7828]
  · rw [h₁ l hl, zero_smul, add_zero]
  · exact supp_iff_lem_4.1 (add_mem (supp_mem_lem_20 (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))
theorem matrix_supp_eq_of_sum_lem {a : ℕ →₀ R} (ha : a ∈ coreArithmeticDef_62 R (Finset.range d)) :
    a = ∑ β : Fin d, a β • single (β : ℕ) (1 : R) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => a l • single l (1 : R)) d]
  conv_lhs => rw [← sum_single a]
  rw [sum_of_support_subset a (supp_iff_lem_4.1 ha) (fun l c => single l c) (by simp)]
  simp
theorem matrix_eq_lem_2788 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (π : Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β : Fin d => g.1 (single (π α) 1) β) := by
  let N : Matrix (Fin d) (Fin d) R := .of fun β γ => g⁻¹.val (single (β : ℕ) 1) (π γ)
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := N) ?_)
  ext α γ
  have key : g⁻¹.val (g.val (single (π α : ℕ) 1)) = single (π α : ℕ) 1 := by
    simp [← LinearEquiv.mul_apply, ← Subgroup.coe_mul]
  rw [matrix_supp_eq_of_sum_lem ((mem_supported _ _).2 (Finset.coe_subset.2 (hg.2 _ (π α).2))), map_sum] at key
  have key := congrArg (fun x : ℕ →₀ R => x (π γ : ℕ)) key
  simp only [map_smul, finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at key
  simp only [Matrix.mul_apply, N, Matrix.of_apply, key, Matrix.one_apply, single_apply,
    Fin.val_inj, Equiv.apply_eq_iff_eq]
end Ring
section Field
variable {F : Type} [Field F] {d : ℕ}
theorem finrank_card_supp_exists_lem (s : Finset ℕ) : Module.finrank F (coreArithmeticDef_62 F s) = s.card := by
  rw [(supportedEquivFinsupp (M := F) (R := F) (s : Set ℕ)).finrank_eq,
    Module.finrank_finsupp_self]; simp
theorem matrix_linear_lt_lem_172 {b : ℕ → ℕ →₀ F}
    (hb : LinearIndepOn F b (Finset.range d : Set ℕ))
    (hs : span F (b '' (Finset.range d : Set ℕ)) = coreArithmeticDef_62 F (Finset.range d)) :
    ∃ g : MatrixLinearDigitsNs F, MatrixLinearDigitsNs.ArtinGaloisNs846 g d ∧ ∀ l < d, g.1 (single l 1) = b l := by
  classical
  let w : ℕ → ℕ →₀ F := fun l => if l < d then b l else single l 1
  have hlo : ∀ l ∈ (Finset.range d : Set ℕ), w l = b l := fun l hl => by
    simp [w, by simpa using hl]
  have hhi : ∀ l ∈ {l | ¬l < d}, w l = single l 1 := fun l hl => by simp [w, hl.out]
  have h_nat_deg_hyp_74 : (Finset.range d : Set ℕ) ∪ {l | ¬l < d} = Set.univ := by ext; simp [lt_or_ge]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : span F (w '' (Finset.range d)) = coreArithmeticDef_62 F (Finset.range d) := by
    rw [← hs, Set.image_congr hlo]
  have h_step_hyp_34514 : span F (w '' {l | ¬l < d}) = supported F F {l | ¬l < d} := by
    rw [supported_eq_span_single, Set.image_congr hhi]
  have hli : LinearIndependent F w := by
    rw [← linearIndepOn_univ_iff, ← h_nat_deg_hyp_74]
    refine (hb.congr fun l hl => (hlo l hl).symm).union (((linearIndependent_single_one
      F ℕ).linearIndepOn _).congr fun l hl => (hhi l hl).symm) ?_
    rw [polynomial_rings_le_of_mvpoly_poly_lem_152, h_step_hyp_34514]
    exact disjoint_supported_supported (Set.disjoint_left.2 fun l hl h => h (by simpa using hl))
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ span F (Set.range w) := by
    rw [← supported_univ (M := F) (R := F), ← h_nat_deg_hyp_74, supported_union, ← coreArithmeticDef_62, ← polynomial_rings_le_of_mvpoly_poly_lem_152, ← h_step_hyp_34514]
    exact sup_le (span_mono (Set.image_subset_range _ _)) (span_mono (Set.image_subset_range _ _))
  let E := Finsupp.basisSingleOne.equiv (Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6) (Equiv.refl ℕ)
  have hE : ∀ l, E (single l 1) = w l := fun l =>
    (Finsupp.basisSingleOne.equiv_apply l _ _).trans (Module.Basis.mk_apply hli mvpoly_poly_submodule_exists_lem_6 l)
  refine ⟨⟨E, eventually_atTop.2 ⟨d, fun n hn => (hE n).trans (hhi n (not_lt.2 hn))⟩⟩,
    ⟨fun l hl => (hE l).trans (hhi l (not_lt.2 hl)), fun l hl => ?_⟩,
    fun l hl => (hE l).trans (hlo l (by simpa using hl))⟩
  change (E _).support ⊆ Finset.range d
  rw [hE, hlo l (by simpa using hl)]
  exact Finset.coe_subset.1 ((mem_supported _ _).1
    (hs ▸ subset_span (Set.mem_image_of_mem b (Finset.mem_range.2 hl))))
open Classical in
private theorem matrix_linear_mem_lem_2146 {b : ℕ → ℕ →₀ F} {g : MatrixLinearDigitsNs F}
    (hgb : ∀ l < d, g.1 (single l 1) = b l)
    {t : Set (ℕ →₀ F)} (ht : t ⊆ b '' (Finset.range d : Set ℕ)) :
    (coreArithmeticDef_62 F ((Finset.range d).filter (fun l => b l ∈ t))).map g.1.toLinearMap = span F t := by
  rw [supp_mem_lem_50, map_span, ← Set.image_comp]
  congr 1; ext x; constructor
  · rintro ⟨l, hl, rfl⟩
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hl
    simpa [hgb l hl.1] using hl.2
  · intro hx
    obtain ⟨l, hl, rfl⟩ := ht hx
    rw [Finset.mem_coe, Finset.mem_range] at hl
    exact ⟨l, by simp [hl, hx], by simp [hgb l hl]⟩
theorem matrix_linear_exists_of_submodule_lem_28 {S S' : Submodule F (ℕ →₀ F)} (h : S ≤ coreArithmeticDef_62 F (Finset.range d))
    (h' : S' ≤ coreArithmeticDef_62 F (Finset.range d)) : ∃ (g : MatrixLinearDigitsNs F) (s s' : Finset ℕ), MatrixLinearDigitsNs.ArtinGaloisNs846 g d ∧
      s ⊆ Finset.range d ∧ s' ⊆ Finset.range d ∧ S = (coreArithmeticDef_62 F s).map g.1.toLinearMap ∧
      S' = (coreArithmeticDef_62 F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t0, matrix_linear_exists_lem_1318, h_ideal_hyp_130, h_lin_indep_hyp_94⟩ :=
    exists_linearIndependent F ((S ⊓ S' : Submodule F _) : Set (ℕ →₀ F))
  rw [span_eq] at h_ideal_hyp_130
  have h_lin_indep_hyp_94 : LinearIndepOn F id t0 := h_lin_indep_hyp_94
  have schemes_curves_eq_lem_3492 : ∀ U : Submodule F (ℕ →₀ F), S ⊓ S' ≤ U →
      ∃ t, t0 ⊆ t ∧ LinearIndepOn F id t ∧ span F t = U := fun U hU => by
    obtain ⟨t, htU, h0t, hUt, hli⟩ := exists_linearIndepOn_extension h_lin_indep_hyp_94
      fun x hx => hU (matrix_linear_exists_lem_1318 hx)
    exact ⟨t, h0t, hli, le_antisymm (span_le.2 htU) (by simpa using hUt)⟩
  obtain ⟨t1, matrix_linear_le_lem_662, h_lin_indep_hyp_10, rfl⟩ := schemes_curves_eq_lem_3492 S inf_le_left
  obtain ⟨t2, h_ne_hyp_266, h_lin_indep_hyp_158, rfl⟩ := schemes_curves_eq_lem_3492 S' inf_le_right
  have h_step_hyp_16418 : LinearIndepOn F id (t1 ∪ t2 \ t0) := h_lin_indep_hyp_10.union (h_lin_indep_hyp_158.mono Set.sdiff_subset) <|
    disjoint_def.2 fun x hx1 hx2 => by
      have := ((linearIndepOn_union_iff Set.disjoint_sdiff_right).1
        (Set.union_sdiff_cancel h_ne_hyp_266 ▸ h_lin_indep_hyp_158)).2.2
      simp only [Set.image_id] at *
      exact disjoint_def.1 this x (h_ideal_hyp_130 ▸ ⟨hx1, span_mono Set.sdiff_subset hx2⟩) hx2
  obtain ⟨w, hwV, huw, h_step_hyp_13384, h_step_hyp_53402⟩ := exists_linearIndepOn_extension h_step_hyp_16418 (Set.union_subset
    (fun x hx => h (subset_span hx)) fun x hx => h' (subset_span hx.1))
  have h_step_hyp_52594 : span F w = coreArithmeticDef_62 F (Finset.range d) :=
    le_antisymm (span_le.2 hwV) (by simpa using h_step_hyp_13384)
  have : Fintype w := @Fintype.ofFinite _ <| LinearIndependent.finite_of_le_span_finite _
    h_step_hyp_53402.linearIndependent ((fun l => single l 1) '' (Finset.range d : Set ℕ))
    (by rintro _ ⟨x, rfl⟩; rw [← supported_eq_span_single]; exact hwV x.2)
  obtain ⟨b, hb⟩ := (Finset.range d).finite_toSet.exists_bijOn_of_encard_eq (t := w) (by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_eq_coe_toFinset_card,
      ← finrank_span_set_eq_card h_step_hyp_53402, h_step_hyp_52594, finrank_card_supp_exists_lem])
  obtain ⟨g, hg, hgb⟩ := matrix_linear_lt_lem_172
    ((linearIndepOn_iff_image hb.injOn).2 (hb.image_eq ▸ h_step_hyp_53402)) (hb.image_eq ▸ h_step_hyp_52594)
  have h2 : t2 ⊆ t1 ∪ t2 \ t0 := fun x hx =>
    (em (x ∈ t0)).elim (.inl ∘ (matrix_linear_le_lem_662 ·)) (.inr ⟨hx, ·⟩)
  exact ⟨g, _, _, hg, Finset.filter_subset _ _, Finset.filter_subset _ _,
    (matrix_linear_mem_lem_2146 hgb (hb.image_eq ▸ Set.subset_union_left.trans huw)).symm,
    (matrix_linear_mem_lem_2146 hgb (hb.image_eq ▸ h2.trans huw)).symm⟩
end Field
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
