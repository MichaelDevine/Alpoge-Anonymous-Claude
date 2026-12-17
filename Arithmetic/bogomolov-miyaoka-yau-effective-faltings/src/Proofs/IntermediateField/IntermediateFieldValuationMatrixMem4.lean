import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule3
import Proofs.Valuation.ValuationMatrixSubmoduleEq
import Proofs.Valuation.ValuationSubmoduleAlgHomNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem AuxNs3805.aux_sym_60 {Ω F W : Type} [Field Ω] [Field F] [Algebra Ω F] [AddCommGroup W] [Module F W] {ρ r N : ℕ} {t : Ω}
    {E : Ext Ω F ρ r} {b : Valuation Ω ℝ≥0} {d d' : Finset (AuxNs5020 Ω F ρ)} {V : ValuationSubring F}
    (hF : AuxNs3805 t E N b d d' V) (T : aux_sym_5458 F ρ →ₗ[F] W) {U : Submodule V W}
    (h : ∀ s, V.valuation s ≤ aux_sym_6786 d V → ∀ e : Fin ρ → Ω, s • T (up F e) ∈ U) {i : AuxNs5020 Ω F ρ} (hi : i ∈ d') :
    T i.g ∈ U := by
  obtain ⟨u, x, z, m, p, l, -, -, hu, -, -, -, hl⟩ := hF
  obtain ⟨y, hy, y', hy', e⟩ := Submodule.mem_sup.1 (hl.sub _ (Finset.mem_image_of_mem AuxNs5020.g hi))
  rw [← e, map_add]
  refine U.add_mem (mem_of_submodule_linear_map_lem_17 T ?_ hy) (mem_of_submodule_linear_map_lem_17 T ?_ hy')
  · rintro _ rfl
    exact h u hu.le p
  · rintro _ ⟨e, -, rfl⟩
    rw [mul_comm, mul_smul]
    exact aux_lem_24988 hl.aux_sym_6817 (h u hu.le e)

open AuxNs18.aux_sym_388 in
theorem aux_sym_8487 : auxDef_13717 := by
  intro o L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ b₁ n N d d' e e' hd he
  have hG := fun i (hi : i ∈ e') => o.aux_sym_3262.aux_sym_10485 Ω F (aux_sym_5458 F ρ) (aux_sym_7356 d') i.g fun V hV =>
    (he.aux_sym_3124 V fun a _ => hV a).aux_sym_60 LinearMap.id (fun s hs => hd.fill.2.le hd.adm hV
      (hs.trans_eq (aux_eq_lem_580 V ((he.adm.sec V hV).1.trans (hd.adm.sec V hV).1.symm)))) hi
  choose! A hA using hG
  refine ⟨e'.biUnion A, fun b c c' hc h_step_35289 hA' i hi V hV => ?_⟩
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h := hA i hi V _ (hV (c' / c) (by rwa [map_div₀, div_le_one₀ hbc])) fun a ha => by
    rw [← map_mul]
    refine hV _ ?_
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ hbc]
    exact hA' a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  rw [algebraMap_smul] at h
  have h2 := aux_mem_lem_170 c h
  rwa [smul_smul, mul_div_cancel₀ _ hc] at h2

open AuxNs18.AuxNs5089 in
theorem aux_sym_1336 : auxDef_9548 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n N d d' hN hF
  have aux_sym_6281 : GaloisFinrankAlgHomStruct L t := o.k.aux_sym_5298 hB
  have hd : d.Nonempty := hF.adm.base.1.imp fun _ h => h.1
  have aux_sym_3124 := fun V (hV : ∀ a, algebraMap Ω F a ∈ V) => hF.aux_sym_3124 V fun a _ => hV a
  have hA := mem_of_finset_lem_55 aux_sym_6281 d fun i hi => mem_of_finset_lem_55 aux_sym_6281 Finset.univ fun j _ =>
    mem_of_alg_hom_finset_lem_2 aux_sym_6281 o.aux_sym_3262.aux_sym_10485 _ _ fun V hV => hF.fill.1 V hV i hi (Pi.single j 1)
  have hM := mem_of_finset_lem_55 aux_sym_6281 d fun i hi => mem_of_finset_lem_55 aux_sym_6281 d fun i' hi' => mem_of_finset_lem_55 aux_sym_6281 Finset.univ fun j _ =>
    mem_of_alg_hom_finset_lem_2 aux_sym_6281 o.aux_sym_3262.aux_sym_10485 (aux_decl_144 d) (i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j) fun V hV => by
      rw [iff_of_finset_lem_49, eq_of_finset_lem_202 V hd, show i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j =
        i'.g.2 * (i.g.1 j - i.g.2 * E.aux_sym_260 V j) - i.g.2 * (i'.g.1 j - i'.g.2 * E.aux_sym_260 V j) by ring]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul] <;>
        exact mul_le_mul' (Finset.le_sup (f := fun i : AuxNs5020 Ω F ρ => V.valuation i.g.2) ‹_›)
          ((hF.adm.sec V hV).2.2 _ ‹_› j)
  have hL := mem_of_finset_lem_55 aux_sym_6281 d fun i hi => mem_of_alg_hom_finset_lem_2 aux_sym_6281 o.aux_sym_3262.aux_sym_10485 (aux_sym_3732 E d) (aux_sym_7793 E.κ i.g) fun V hV => by
    obtain ⟨u, x, z, m, p, l, hu0, -, hu, -, -, -, hl⟩ := aux_sym_3124 V hV
    obtain ⟨i₀, hi₀, e⟩ := aux_lem_187 hF.adm V
    have h0 : i₀.s ≠ 0 := fun h => hu0 (by simpa [e, h] using hu)
    refine aux_sym_2810 ?_ (hl.log _ (Finset.mem_image_of_mem AuxNs5020.g hi))
    rintro _ ⟨i', hi', rfl⟩
    refine mem_of_submodule_lem_78 h0 ?_ (Submodule.subset_span (by rw [eq_of_finset_lem_404]; exact ⟨i₀, hi₀, i', hi', rfl⟩))
    rw [mul_div_right_comm]
    exact V.mul_mem _ _ ((aux_lem_474 V h0).1 (hu.trans e).le) hl.aux_sym_6817
  have hS := mem_of_finset_lem_55 aux_sym_6281 d' fun i hi => mem_of_finset_lem_55 aux_sym_6281 Finset.univ fun j _ =>
    mem_of_alg_hom_finset_lem_2 aux_sym_6281 o.aux_sym_3262.aux_sym_10485 (d.image AuxNs5020.s) (i.g.1 j) fun V hV =>
      (aux_sym_3124 V hV).aux_sym_60 (LinearMap.proj j ∘ₗ LinearMap.fst F _ _) (fun s hs e => by
        rw [smul_eq_mul, mul_comm]
        exact aux_lem_24988 (hV (e j)) ((iff_of_finset_lem_49 V _ _).2 (by rwa [Finset.sup_image]))) hi
  have h0 : ∀ i ∈ d', i.g.2 = 0 := fun i hi =>
    (aux_sym_3124 ⊤ fun _ => trivial).aux_sym_60 (LinearMap.snd F _ _) (U := ⊥) (fun s _ e => by simp [up]) hi
  refine aux_lem_21580 (aux_sym_6281.both _ _ (o.fld_815 L Ω F t hB hg ρ r E η ξ hE n d hF.adm)
    (aux_sym_6281.both _ _ hA (aux_sym_6281.both _ _ hM (aux_sym_6281.both _ _ hL hS)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl, aux_sym_6589⟩
  have lE : ∃ c : L, ∀ v ∈ aux_decl_65 b.1 d, b.1 (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 :=
    ⟨0, fun v aux_sym_6589 => by simpa using hκ v aux_sym_6589⟩
  refine ⟨⟨hF.adm, hF.fill, fun V hV => ?_, lE⟩, hF.adm, fun V hV => aux_sym_10492 hV hd hball (hs V hV).1 (hs V hV).2.1
    (hs V hV).2.2 (fun i hi j => ha i hi j (by simp) V hV) fun i hi i' hi' j => hm i hi i' hi' j (by simp) V hV,
    fun V hV i hi => eq_of_finset_lem_404 E d ▸ hl i hi V hV, lE⟩
  obtain ⟨aux_sym_10045, hsg, hc⟩ := hs V hV
  obtain ⟨m, h_step_23904, hvu⟩ := aux_lem_187 hF.adm V
  obtain ⟨m', h_step_41197, h_step_9735⟩ : ∃ i ∈ d, aux_sym_178 d V = V.valuation i.g.2 := Finset.exists_mem_eq_sup d hd _
  have hu : m.s ≠ 0 := fun h => aux_sym_10045 (by simp [hvu, h])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by simp [h_step_9735, h])
  have one : ∀ v : Fin ρ → F, (∀ j, v j / m.s ∈ V) → ((v, 0) : aux_sym_5458 F ρ) ∈ aux_sym_251 V (m.s * 1) (up F '' aux_decl_65 b.1 d) :=
    aux_mem_lem_2232 (Ω := Ω) hu fun j => by
      rw [mul_one, hball]
      exact aux_sym_1381 _ (Set.mem_image_of_mem _ fun i => by by_cases h : i = j <;> simp [h])
  refine ⟨m.s, 1, 0, 1, 0, m'.g.2⁻¹ • m'.g, hu, one_ne_zero, hvu.symm, by rw [one_mul, ← hvu, hc], by simp [hball],
    ⟨0, m.e, Finset.mem_image_of_mem _ h_step_23904, by simp⟩, V.one_mem, by simp [hN.ne'], by simp, by simp [hσ],
    fun g hg => ?_, fun g hg => ?_, by simp [aux_lem_32589, ← aux_eq_lem_9958], fun g hg => ?_, by simp [aux_lem_32589]⟩ <;>
    obtain ⟨i, hi, rfl⟩ := AuxNs407.eq_of_finset_lem_207 hg
  · refine aux_lem_29261 (Set.subset_insert _ _) ?_
    convert one (fun j => (m'.g.2 * i.g.1 j - i.g.2 * m'.g.1 j) / m'.g.2) fun j => ?_ using 1
    · ext <;> simp [hσ]
      field_simp
    · have := (iff_of_finset_lem_49 V _ _).1 (hm i hi m' h_step_41197 j (by simp) V hV)
      rw [eq_of_finset_lem_202 V hd, hvu, h_step_9735, ← map_mul] at this
      rw [div_div]
      exact (aux_lem_474 V (mul_ne_zero hσ hu)).1 this
  · refine Submodule.span_le.2 ?_ (hl i hi V hV)
    rw [eq_of_finset_lem_404, mul_one]
    rintro _ ⟨i', hi', i'', hi'', rfl⟩
    exact aux_mem_lem_2274 hu ((aux_lem_474 V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi')) ⟨i'', hi'', rfl⟩
  · refine Submodule.mem_sup_right ?_
    convert one i.g.1 fun j => (aux_lem_474 V hu).1 ?_ using 1
    · exact Prod.ext rfl (h0 i hi)
    · have := (iff_of_finset_lem_49 V _ _).1 (aux_sym_6589 i hi j (by simp) V hV)
      rwa [Finset.sup_image, show d.sup (V.valuation ∘ AuxNs5020.s) = _ from hvu] at this

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
