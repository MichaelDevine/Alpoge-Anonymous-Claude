module
public import Proofs.Matrix.MatrixLinIndepLinearMap4
@[expose] public section
open Filter
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_7945
open Finsupp Submodule
section Ring
variable {R : Type} [CommRing R] {g g' : AuxNs4788 R} {d : ℕ}
abbrev aux_sym_251 (R : Type) [CommRing R] (s : Finset ℕ) : Submodule R (ℕ →₀ R) :=
  supported R R (s : Set ℕ)
theorem aux_sym_1381 {s : Finset ℕ} {a : ℕ →₀ R} : a ∈ aux_sym_251 R s ↔ a.support ⊆ s :=
  mem_supported R a
theorem mem_of_finset_lem_27 {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : single l (1 : R) ∈ aux_sym_251 R s :=
  single_mem_supported R 1 h
theorem eq_of_finset_lem_221 (s : Finset ℕ) : aux_sym_251 R s = span R ((fun l => single l (1 : R)) '' s) :=
  supported_eq_span_single R (s : Set ℕ)
theorem aux_lem_10691 (hg : AuxNs4788.AuxStruct101 g d) {a : ℕ →₀ R} (ha : a ∈ aux_sym_251 R (Finset.range d)) :
    g.1 a ∈ aux_sym_251 R (Finset.range d) := by
  rw [eq_of_finset_lem_221] at ha ⊢
  refine span_le.2 ?_ ((map_span g.val.toLinearMap _).le ⟨a, ha, rfl⟩)
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  exact (eq_of_finset_lem_221 _).le (aux_sym_1381.2 (hg.2 l (by simpa using hl)))
theorem aux_eq_lem_3323 (hg : AuxNs4788.AuxStruct101 g d) {a : ℕ →₀ R} (ha : a ∈ supported R R {l | ¬l < d}) :
    g.1 a = a := by
  rw [supported_eq_span_single] at ha
  exact LinearMap.eqOn_span' (f := g.val.toLinearMap) (g := LinearMap.id)
    (by rintro _ ⟨l, hl, rfl⟩; exact hg.1 l (not_lt.1 hl)) ha
theorem aux_lem_18055 (d : ℕ) (a : ℕ →₀ R) :
    ∃ b ∈ aux_sym_251 R (Finset.range d), ∃ c ∈ supported R R {l | ¬l < d}, a = b + c :=
  ⟨a.filter (· < d), (mem_supported R _).2 fun l hl => by simp_all, a.filter (fun l => ¬l < d),
    (mem_supported R _).2 fun l hl => by simp_all, (filter_add_filter_not a (· < d)).symm⟩
theorem eq_zero_of_finset_lem_25 {c : ℕ →₀ R} (h : c ∈ aux_sym_251 R (Finset.range d))
    (h' : c ∈ supported R R {l | ¬l < d}) : c = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun l hl => ?_)
  exact (mem_supported R c).1 h' hl (by simpa using (mem_supported R c).1 h hl)
theorem aux_lem_851 (d : ℕ) : AuxNs4788.AuxStruct101 (1 : AuxNs4788 R) d :=
  ⟨fun _ _ => rfl, fun _ hl => support_single_subset.trans (by simpa using hl)⟩
theorem aux_lem_6645 (hg : AuxNs4788.AuxStruct101 g d) {d' : ℕ} (h : d ≤ d') : AuxNs4788.AuxStruct101 g d' := by
  refine ⟨fun l hl => hg.1 l (h.trans hl), fun l hl => ?_⟩
  by_cases h0 : l < d
  · exact (hg.2 l h0).trans (Finset.range_subset_range.2 h)
  · rw [hg.1 l (not_lt.1 h0)]; exact support_single_subset.trans (by simpa using hl)
theorem aux_lem_2273 (hg : AuxNs4788.AuxStruct101 g d) (hg' : AuxNs4788.AuxStruct101 g' d) : AuxNs4788.AuxStruct101 (g * g') d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [Subgroup.coe_mul, LinearEquiv.mul_apply]
  · rw [hg'.1 l hl, hg.1 l hl]
  · exact aux_sym_1381.1 (aux_lem_10691 hg (aux_lem_10691 hg' (mem_of_finset_lem_27 (Finset.mem_range.2 hl))))
theorem finset_mem_lem_10 (hg : AuxNs4788.AuxStruct101 g d) {a : ℕ →₀ R} (ha : g.1 a ∈ aux_sym_251 R (Finset.range d)) :
    a ∈ aux_sym_251 R (Finset.range d) := by
  obtain ⟨b, hb, c, hc, rfl⟩ := aux_lem_18055 d a
  rw [map_add, aux_eq_lem_3323 hg hc] at ha
  rwa [eq_zero_of_finset_lem_25 (by simpa using (aux_sym_251 R _).sub_mem ha (aux_lem_10691 hg hb)) hc, add_zero]
theorem aux_lem_14983 (hg : AuxNs4788.AuxStruct101 g d) : AuxNs4788.AuxStruct101 g⁻¹ d :=
  ⟨fun l hl => g.val.injective ((g.val.apply_symm_apply _).trans (hg.1 l hl).symm),
    fun l hl => aux_sym_1381.1 (finset_mem_lem_10 hg (a := g.val.symm _)
      (by rw [g.val.apply_symm_apply]; exact mem_of_finset_lem_27 (Finset.mem_range.2 hl)))⟩
theorem finset_eq_lem_89 (hg : AuxNs4788.AuxStruct101 g d) :
    (aux_sym_251 R (Finset.range d)).map g.1.toLinearMap = aux_sym_251 R (Finset.range d) :=
  le_antisymm (fun _ ⟨_, ha, h⟩ => h ▸ aux_lem_10691 hg ha) fun a ha => ⟨g.val.symm a,
    finset_mem_lem_10 hg (by rwa [g.val.apply_symm_apply]), g.val.apply_symm_apply a⟩
def auxDef_4147 (ψ : Module.Dual R (ℕ →₀ R)) (w : ℕ →₀ R) (h : IsUnit (1 + ψ w))
    (hψ : ∀ᶠ n in atTop, ψ (single n 1) = 0) : AuxNs4788 R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
theorem aux_eq_lem_9168 {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (x : ℕ →₀ R) :
    (auxDef_4147 ψ w h hψ).1 x = x + ψ x • w := LinearEquiv.dilatransvection.apply
theorem of_finset_lem_100 {ψ : Module.Dual R (ℕ →₀ R)} {w : ℕ →₀ R} (h hψ)
    (h₁ : ∀ l, d ≤ l → ψ (single l 1) = 0) (h₂ : w ∈ aux_sym_251 R (Finset.range d)) :
    AuxNs4788.AuxStruct101 (auxDef_4147 ψ w h hψ) d := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> rw [aux_eq_lem_9168]
  · rw [h₁ l hl, zero_smul, add_zero]
  · exact aux_sym_1381.1 (add_mem (mem_of_finset_lem_27 (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))
theorem sum_eq_lem_396 {a : ℕ →₀ R} (ha : a ∈ aux_sym_251 R (Finset.range d)) :
    a = ∑ β : Fin d, a β • single (β : ℕ) (1 : R) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => a l • single l (1 : R)) d]
  conv_lhs => rw [← sum_single a]
  rw [sum_of_support_subset a (aux_sym_1381.1 ha) (fun l c => single l c) (by simp)]
  simp
theorem matrix_lem_136 (hg : AuxNs4788.AuxStruct101 g d) (π : Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β : Fin d => g.1 (single (π α) 1) β) := by
  let N : Matrix (Fin d) (Fin d) R := .of fun β γ => g⁻¹.val (single (β : ℕ) 1) (π γ)
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := N) ?_)
  ext α γ
  have key : g⁻¹.val (g.val (single (π α : ℕ) 1)) = single (π α : ℕ) 1 := by
    simp [← LinearEquiv.mul_apply, ← Subgroup.coe_mul]
  rw [sum_eq_lem_396 ((mem_supported _ _).2 (Finset.coe_subset.2 (hg.2 _ (π α).2))), map_sum] at key
  have key := congrArg (fun x : ℕ →₀ R => x (π γ : ℕ)) key
  simp only [map_smul, finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at key
  simp only [Matrix.mul_apply, N, Matrix.of_apply, key, Matrix.one_apply, single_apply,
    Fin.val_inj, Equiv.apply_eq_iff_eq]
end Ring
section Field
variable {F : Type} [Field F] {d : ℕ}
theorem finrank_eq_lem_46 (s : Finset ℕ) : Module.finrank F (aux_sym_251 F s) = s.card := by
  rw [(supportedEquivFinsupp (M := F) (R := F) (s : Set ℕ)).finrank_eq,
    Module.finrank_finsupp_self]; simp
theorem lt_of_finset_lem_7 {b : ℕ → ℕ →₀ F}
    (hb : LinearIndepOn F b (Finset.range d : Set ℕ))
    (hs : span F (b '' (Finset.range d : Set ℕ)) = aux_sym_251 F (Finset.range d)) :
    ∃ g : AuxNs4788 F, AuxNs4788.AuxStruct101 g d ∧ ∀ l < d, g.1 (single l 1) = b l := by
  classical
  let w : ℕ → ℕ →₀ F := fun l => if l < d then b l else single l 1
  have hlo : ∀ l ∈ (Finset.range d : Set ℕ), w l = b l := fun l hl => by
    simp [w, by simpa using hl]
  have hhi : ∀ l ∈ {l | ¬l < d}, w l = single l 1 := fun l hl => by simp [w, hl.out]
  have h_step_51652 : (Finset.range d : Set ℕ) ∪ {l | ¬l < d} = Set.univ := by ext; simp [lt_or_ge]
  have aux_sym_8976 : span F (w '' (Finset.range d)) = aux_sym_251 F (Finset.range d) := by
    rw [← hs, Set.image_congr hlo]
  have h_step_30432 : span F (w '' {l | ¬l < d}) = supported F F {l | ¬l < d} := by
    rw [supported_eq_span_single, Set.image_congr hhi]
  have hli : LinearIndependent F w := by
    rw [← linearIndepOn_univ_iff, ← h_step_51652]
    refine (hb.congr fun l hl => (hlo l hl).symm).union (((linearIndependent_single_one
      F ℕ).linearIndepOn _).congr fun l hl => (hhi l hl).symm) ?_
    rw [aux_sym_8976, h_step_30432]
    exact disjoint_supported_supported (Set.disjoint_left.2 fun l hl h => h (by simpa using hl))
  have aux_sym_2720 : ⊤ ≤ span F (Set.range w) := by
    rw [← supported_univ (M := F) (R := F), ← h_step_51652, supported_union, ← aux_sym_251, ← aux_sym_8976, ← h_step_30432]
    exact sup_le (span_mono (Set.image_subset_range _ _)) (span_mono (Set.image_subset_range _ _))
  let E := Finsupp.basisSingleOne.equiv (Module.Basis.mk hli aux_sym_2720) (Equiv.refl ℕ)
  have hE : ∀ l, E (single l 1) = w l := fun l =>
    (Finsupp.basisSingleOne.equiv_apply l _ _).trans (Module.Basis.mk_apply hli aux_sym_2720 l)
  refine ⟨⟨E, eventually_atTop.2 ⟨d, fun n hn => (hE n).trans (hhi n (not_lt.2 hn))⟩⟩,
    ⟨fun l hl => (hE l).trans (hhi l (not_lt.2 hl)), fun l hl => ?_⟩,
    fun l hl => (hE l).trans (hlo l (by simpa using hl))⟩
  change (E _).support ⊆ Finset.range d
  rw [hE, hlo l (by simpa using hl)]
  exact Finset.coe_subset.1 ((mem_supported _ _).1
    (hs ▸ subset_span (Set.mem_image_of_mem b (Finset.mem_range.2 hl))))
open Classical in
private theorem finset_eq_lem_131 {b : ℕ → ℕ →₀ F} {g : AuxNs4788 F}
    (hgb : ∀ l < d, g.1 (single l 1) = b l)
    {t : Set (ℕ →₀ F)} (ht : t ⊆ b '' (Finset.range d : Set ℕ)) :
    (aux_sym_251 F ((Finset.range d).filter (fun l => b l ∈ t))).map g.1.toLinearMap = span F t := by
  rw [eq_of_finset_lem_221, map_span, ← Set.image_comp]
  congr 1; ext x; constructor
  · rintro ⟨l, hl, rfl⟩
    rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hl
    simpa [hgb l hl.1] using hl.2
  · intro hx
    obtain ⟨l, hl, rfl⟩ := ht hx
    rw [Finset.mem_coe, Finset.mem_range] at hl
    exact ⟨l, by simp [hl, hx], by simp [hgb l hl]⟩
theorem finset_eq_of_submodule_lem {S S' : Submodule F (ℕ →₀ F)} (h : S ≤ aux_sym_251 F (Finset.range d))
    (h' : S' ≤ aux_sym_251 F (Finset.range d)) : ∃ (g : AuxNs4788 F) (s s' : Finset ℕ), AuxNs4788.AuxStruct101 g d ∧
      s ⊆ Finset.range d ∧ s' ⊆ Finset.range d ∧ S = (aux_sym_251 F s).map g.1.toLinearMap ∧
      S' = (aux_sym_251 F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t0, aux_sym_9449, h_step_49701, h_step_33524⟩ :=
    exists_linearIndependent F ((S ⊓ S' : Submodule F _) : Set (ℕ →₀ F))
  rw [span_eq] at h_step_49701
  have h_step_33524 : LinearIndepOn F id t0 := h_step_33524
  have aux_sym_9549 : ∀ U : Submodule F (ℕ →₀ F), S ⊓ S' ≤ U →
      ∃ t, t0 ⊆ t ∧ LinearIndepOn F id t ∧ span F t = U := fun U hU => by
    obtain ⟨t, htU, h0t, hUt, hli⟩ := exists_linearIndepOn_extension h_step_33524
      fun x hx => hU (aux_sym_9449 hx)
    exact ⟨t, h0t, hli, le_antisymm (span_le.2 htU) (by simpa using hUt)⟩
  obtain ⟨t1, aux_sym_3145, h_step_3260, rfl⟩ := aux_sym_9549 S inf_le_left
  obtain ⟨t2, h_step_32407, h_step_55727, rfl⟩ := aux_sym_9549 S' inf_le_right
  have h_step_14448 : LinearIndepOn F id (t1 ∪ t2 \ t0) := h_step_3260.union (h_step_55727.mono Set.sdiff_subset) <|
    disjoint_def.2 fun x hx1 hx2 => by
      have := ((linearIndepOn_union_iff Set.disjoint_sdiff_right).1
        (Set.union_sdiff_cancel h_step_32407 ▸ h_step_55727)).2.2
      simp only [Set.image_id] at *
      exact disjoint_def.1 this x (h_step_49701 ▸ ⟨hx1, span_mono Set.sdiff_subset hx2⟩) hx2
  obtain ⟨w, hwV, huw, h_step_11801, h_step_47287⟩ := exists_linearIndepOn_extension h_step_14448 (Set.union_subset
    (fun x hx => h (subset_span hx)) fun x hx => h' (subset_span hx.1))
  have h_step_46561 : span F w = aux_sym_251 F (Finset.range d) :=
    le_antisymm (span_le.2 hwV) (by simpa using h_step_11801)
  have : Fintype w := @Fintype.ofFinite _ <| LinearIndependent.finite_of_le_span_finite _
    h_step_47287.linearIndependent ((fun l => single l 1) '' (Finset.range d : Set ℕ))
    (by rintro _ ⟨x, rfl⟩; rw [← supported_eq_span_single]; exact hwV x.2)
  obtain ⟨b, hb⟩ := (Finset.range d).finite_toSet.exists_bijOn_of_encard_eq (t := w) (by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_eq_coe_toFinset_card,
      ← finrank_span_set_eq_card h_step_47287, h_step_46561, finrank_eq_lem_46])
  obtain ⟨g, hg, hgb⟩ := lt_of_finset_lem_7
    ((linearIndepOn_iff_image hb.injOn).2 (hb.image_eq ▸ h_step_47287)) (hb.image_eq ▸ h_step_46561)
  have h2 : t2 ⊆ t1 ∪ t2 \ t0 := fun x hx =>
    (em (x ∈ t0)).elim (.inl ∘ (aux_sym_3145 ·)) (.inr ⟨hx, ·⟩)
  exact ⟨g, _, _, hg, Finset.filter_subset _ _, Finset.filter_subset _ _,
    (finset_eq_lem_131 hgb (hb.image_eq ▸ Set.subset_union_left.trans huw)).symm,
    (finset_eq_lem_131 hgb (hb.image_eq ▸ h2.trans huw)).symm⟩
end Field
end aux_sym_4249.aux_sym_1256.aux_sym_7945
