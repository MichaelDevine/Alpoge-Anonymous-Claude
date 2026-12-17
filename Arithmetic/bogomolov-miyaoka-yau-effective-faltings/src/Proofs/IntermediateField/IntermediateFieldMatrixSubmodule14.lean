import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.Valuation.ValuationSubmoduleAlgHom2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

open AuxNs4727 in
theorem aux_sym_6344 : auxDef_6894 := by
  intro K _ _
  have h0 : AuxNs1695 (0 : AuxNs190 K) := ⟨{1}, fun V => by simp [aux_eq_lem_6879]⟩
  have h1 : ∀ D D' : AuxNs190 K, AuxNs1695 D → AuxNs1695 D' → AuxNs1695 (D + D') := fun D D' ⟨S, h⟩ ⟨S', h'⟩ =>
    ⟨(S ×ˢ S').image fun p => p.1 * p.2, fun V => by
      rw [aux_lem_32305, h, h', Finset.sup_image, Finset.sup_product_left, mul_comm, ← AuxStruct286.aux_lem_37]
      exact Finset.sup_congr rfl fun a _ => by simp [mul_comm (S'.sup _), ← AuxStruct286.aux_lem_37]⟩
  have h2 : ∀ (q : ℚ) (D : AuxNs190 K), 0 ≤ q → AuxNs1695 D → AuxNs1695 (q • D) := fun q D hq ⟨S, h⟩ => by
    choose f hf using fun s : K => IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.den_pos
    refine ⟨S.image f, fun V => aux_eq_lem_90 q.den_ne_zero ?_⟩
    obtain ⟨s, hs, e⟩ := S.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => aux_ne_zero_lem_924 D V (by
      simp [h, e, bot_eq_zero])) V.valuation
    have : (S.image f).sup V.valuation = V.valuation (f s) :=
      le_antisymm (Finset.sup_le fun a ha => by
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        rw [← aux_iff_lem_3 q.den_ne_zero, ← map_pow, ← map_pow, hf, hf, map_pow, map_pow]
        exact pow_le_pow_left₀ zero_le (e ▸ Finset.le_sup ha') _) (Finset.le_sup (Finset.mem_image_of_mem _ hs))
    rw [this, ← map_pow, hf, map_pow, ← e, ← h, ← aux_eq_lem_6359, ← aux_eq_lem_6359, smul_smul, Rat.den_mul_eq_num,
      ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  refine ⟨fun ι _ s => ?_, h1, h2, fun D => ?_⟩
  · rw [aux_sym_205]
    split_ifs
    · exact ⟨_, finsupp_eq_lem_6 _⟩
    · exact h0
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, h0, by simpa using h0⟩
  | add f g hf hg =>
    obtain ⟨⟨D, a, b⟩, D', a', b'⟩ := And.intro hf hg
    exact ⟨D + D', h1 _ _ a a', by convert h1 _ _ b b' using 1; abel⟩
  | single S q =>
    refine ⟨|q| • Finsupp.single S 1, h2 _ _ (abs_nonneg q) ⟨_, finsupp_eq_lem_6 S⟩, ?_⟩
    convert h2 _ _ (sub_nonneg.2 (le_abs_self q)) ⟨_, finsupp_eq_lem_6 S⟩ using 1
    simp [sub_smul]

theorem aux_eq_lem_9957 {K W : Type} [Field K] [AddCommGroup W] [Module K W] {V : ValuationSubring K} {S : Finset K} {a : K}
    (ha : a ≠ 0) (h : S.sup V.valuation = V.valuation a) (G : Set W) :
    Submodule.span V (Set.image2 (· • ·) (S : Set K) G) = aux_sym_251 V a G := by
  refine le_antisymm (Submodule.span_le.2 ?_) (aux_sym_2810 fun g hg => ?_)
  · rintro _ ⟨s, hs, g, hg, rfl⟩
    exact aux_mem_lem_2274 ha ((aux_lem_474 V ha).1 (h ▸ Finset.le_sup hs)) hg
  · exact aux_mem_lem_1601 (LinearMap.toSpanSingleton K W g) (fun s hs => Submodule.subset_span ⟨s, hs, g, hg, rfl⟩)
      ((iff_of_finset_lem_49 V S a).2 h.ge)

open AuxNs4727 in
theorem aux_sym_8867 : AuxNs4075 := by
  intro K W _ _ _ _ G₁ G₂ D D₁ D₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
  refine ⟨Finset.image₂ (· • ·) S₁ G₁ ∪ Finset.image₂ (· • ·) S₂ G₂, fun V u u₁ aux_sym_2424 g g₁ g₂ => ?_⟩
  rw [aux_sym_5846, Finset.coe_union, Submodule.span_union, Finset.coe_image₂, Finset.coe_image₂,
    aux_eq_lem_9957 (div_ne_zero (aux_ne_zero_lem_173 g) (aux_ne_zero_lem_173 g₁)) (by rw [← h₁, aux_eq_lem_4440, map_div₀, aux_iff_lem_112.1 g, aux_iff_lem_112.1 g₁]),
    aux_eq_lem_9957 (div_ne_zero (aux_ne_zero_lem_173 g) (aux_ne_zero_lem_173 g₂)) (by rw [← h₂, aux_eq_lem_4440, map_div₀, aux_iff_lem_112.1 g, aux_iff_lem_112.1 g₂])]

open AuxNs4727 in
theorem aux_sym_9306 : auxDef_8211 := by
  intro o L Ω K _ _ _ _ _ t x hb hK B hI
  have := hK.closed
  have aux_sym_1319 : ∀ (D : AuxNs190 K) (S : Finset K), (∀ V, Over L Ω V → aux_decl_53 D V = S.sup V.valuation) → linearMapDef_14 L Ω B D := by
    intro D S h N hN
    have hS : ∃ s ∈ S, s ≠ 0 := by
      by_contra! h0
      refine aux_ne_zero_lem_924 D ⊤ ?_
      rw [h ⊤ fun _ => trivial]
      exact le_zero_iff.1 (Finset.sup_le fun s hs => by simp [h0 s hs])
    rw [hI.symm, (aux_sym_7859.aux_sym_378 (D' := Finsupp.single ⟨S, hS⟩ 1) fun V hV =>
      (h V hV).trans (finsupp_eq_lem_6 ⟨S, hS⟩ V).symm).right hI, hI.symm]
    exact hI.aux_sym_3640 _ N hN
  refine ⟨fun D ⟨S, h⟩ => aux_sym_1319 D S fun V _ => h V, fun r G G' D D' ε e M hS he hM =>
    aux_sym_1319 _ (G'.image (e.coord (Fin.last r).castSucc)) fun V hV => ?_⟩
  have last : ∀ w, e.repr w (Fin.last _) = w.2 := fun w =>
    LinearMap.congr_fun (e.ext (f₁ := e.coord (Fin.last _)) (f₂ := LinearMap.snd K _ _) fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Basis.coord_apply, Basis.repr_self, he.2]
        simp
      · rw [Basis.coord_apply, Basis.repr_self, he.1]
        simp [up, (Fin.castSucc_lt_last i).ne]) w
  obtain ⟨y, hy⟩ := aux_lem_7490 (M (Fin.last r).castSucc) V
  obtain ⟨u, hu⟩ := aux_lem_7490 D V
  obtain ⟨u', hu'⟩ := aux_lem_7490 D' V
  have u0 := aux_ne_zero_lem_173 hu
  have h_step_26982 := aux_ne_zero_lem_173 hu'
  have aux_sym_3129 := aux_ne_zero_lem_173 hy
  rw [aux_lem_32305, aux_eq_lem_4440, ← aux_iff_lem_112.1 hy, ← aux_iff_lem_112.1 hu, ← aux_iff_lem_112.1 hu', ← map_div₀, ← map_mul]
  refine le_antisymm ((iff_of_finset_lem_49 V _ _).1 ?_) (Finset.sup_le fun a ha => ?_)
  · obtain ⟨w, hw, h1, h2⟩ := hM.1 V hV _ y hy
    have := aux_mem_lem_1601 (e.coord (Fin.last r).castSucc) (U := aux_sym_5846 (G'.image (e.coord (Fin.last r).castSucc)) V)
      (fun s hs => Submodule.subset_span (Finset.mem_image_of_mem _ hs)) ((hS V hV u u' hu hu' (u⁻¹ • w)).2
        ⟨by rw [Prod.smul_snd, ← last, h1 _ (Fin.castSucc_lt_last _), smul_zero], by rwa [smul_inv_smul₀ u0]⟩)
    convert this using 1
    simp only [map_smul, Basis.coord_apply, h2, smul_eq_mul]
    ring
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h1, h2⟩ := (hS V hV u u' hu hu' (u'⁻¹ • g)).1 (by rw [smul_inv_smul₀ h_step_26982]; exact Submodule.subset_span hg)
    have := hM.2 V hV _ y _ hy ⟨_, h2, fun j hj => by
      rw [show j = Fin.last _ from Fin.ext (by have := j.2; simp [Fin.lt_def] at hj ⊢; omega), last, Prod.smul_snd, h1,
        smul_zero], rfl⟩
    refine (aux_lem_474 V (mul_ne_zero (div_ne_zero aux_sym_3129 u0) h_step_26982)).2 ?_
    convert this using 1
    simp only [map_smul, Basis.coord_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
