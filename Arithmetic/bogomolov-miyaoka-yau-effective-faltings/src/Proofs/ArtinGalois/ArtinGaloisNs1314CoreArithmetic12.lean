import Proofs.ArtinGalois.ArtinGaloisNs1314ArtinGaloisEq
import Proofs.MatrixLinear.WittSubspaceSystemNsMatrixLinearLt
import Proofs.MatrixLinear.ArtinGaloisNs2AbsNeZero

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem ConvexMeasureNs1206.core_arithmetic_prop_lem_12 {Ω F W : Type} [Field Ω] [Field F] [Algebra Ω F] [AddCommGroup W] [Module F W] {ρ r N : ℕ} {t : Ω}
    {E : Ext Ω F ρ r} {b : Valuation Ω ℝ≥0} {d d' : Finset (MatrixLinearBaseNs Ω F ρ)} {V : ValuationSubring F}
    (hF : ConvexMeasureNs1206 t E N b d d' V) (T : IsMultiplicativeSpectrumPoint F ρ →ₗ[F] W) {U : Submodule V W}
    (h : ∀ s, V.valuation s ≤ mvpoly_poly_ideal_mem_lem_34 d V → ∀ e : Fin ρ → Ω, s • T (up F e) ∈ U) {i : MatrixLinearBaseNs Ω F ρ} (hi : i ∈ d') :
    T i.g ∈ U := by
  obtain ⟨u, x, z, m, p, l, -, -, hu, -, -, -, hl⟩ := hF
  obtain ⟨y, hy, y', hy', e⟩ := Submodule.mem_sup.1 (hl.sub _ (Finset.mem_image_of_mem MatrixLinearBaseNs.g hi))
  rw [← e, map_add]
  refine U.add_mem (artin_galois_mem_of_submodule_lem_20 T ?_ hy) (artin_galois_mem_of_submodule_lem_20 T ?_ hy')
  · rintro _ rfl
    exact h u hu.le p
  · rintro _ ⟨e, -, rfl⟩
    rw [mul_comm, mul_smul]
    exact matrix_linear_mem_lem_2108 hl.IsMvpolyPolyMvpolyLePred2 (h u hu.le e)

open ArtinGaloisNs2.Bounded2 in
theorem MatrixLinearNs2210 : IsWittSubspaceEqPred1540 := by
  intro o L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ b₁ n N d d' e e' hd he
  have hG := fun i (hi : i ∈ e') => o.abs_exists_lem_148.MatrixLinearNs2798 Ω F (IsMultiplicativeSpectrumPoint F ρ) (subsetLogPrice d') i.g fun V hV =>
    (he.coreArithmeticDef_826 V fun a _ => hV a).core_arithmetic_prop_lem_12 LinearMap.id (fun s hs => hd.fill.2.le hd.adm hV
      (hs.trans_eq (abs_exists_lem_16 V ((he.adm.sec V hV).1.trans (hd.adm.sec V hV).1.symm)))) hi
  choose! A hA using hG
  refine ⟨e'.biUnion A, fun b c c' hc h_step_hyp_39990 hA' i hi V hV => ?_⟩
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h := hA i hi V _ (hV (c' / c) (by rwa [map_div₀, div_le_one₀ hbc])) fun a ha => by
    rw [← map_mul]
    refine hV _ ?_
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ hbc]
    exact hA' a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  rw [algebraMap_smul] at h
  have h2 := matrix_linear_mem_lem_158 c h
  rwa [smul_smul, mul_div_cancel₀ _ hc] at h2

open ArtinGaloisNs2.WittSubspaceSystemNs in
theorem matrix_linear_eq_lem_1484 : IsWittSubspaceEqPred1080 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n N d d' hN hF
  have mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t := o.k.artin_galois_eq_lem_4804 hB
  have hd : d.Nonempty := hF.adm.base.1.imp fun _ h => h.1
  have coreArithmeticDef_826 := fun V (hV : ∀ a, algebraMap Ω F a ∈ V) => hF.coreArithmeticDef_826 V fun a _ => hV a
  have hA := matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 d fun i hi => matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 Finset.univ fun j _ =>
    matrix_linear_mem_lem_2302 mvpolyPolySumDef_62 o.abs_exists_lem_148.MatrixLinearNs2798 _ _ fun V hV => hF.fill.1 V hV i hi (Pi.single j 1)
  have hM := matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 d fun i hi => matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 d fun i' hi' => matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 Finset.univ fun j _ =>
    matrix_linear_mem_lem_2302 mvpolyPolySumDef_62 o.abs_exists_lem_148.MatrixLinearNs2798 (prods_2 d) (i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j) fun V hV => by
      rw [val_iff_lem_346, val_eq_lem_232 V hd, show i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j =
        i'.g.2 * (i.g.1 j - i.g.2 * E.complexAnalyticDef_2 V j) - i.g.2 * (i'.g.1 j - i'.g.2 * E.complexAnalyticDef_2 V j) by ring]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul] <;>
        exact mul_le_mul' (Finset.le_sup (f := fun i : MatrixLinearBaseNs Ω F ρ => V.valuation i.g.2) ‹_›)
          ((hF.adm.sec V hV).2.2 _ ‹_› j)
  have hL := matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 d fun i hi => matrix_linear_mem_lem_2302 mvpolyPolySumDef_62 o.abs_exists_lem_148.MatrixLinearNs2798 (sum_mem_of_val_lem E d) (rho E.κ i.g) fun V hV => by
    obtain ⟨u, x, z, m, p, l, hu0, -, hu, -, -, -, hl⟩ := coreArithmeticDef_826 V hV
    obtain ⟨i₀, hi₀, e⟩ := matrix_linear_exists_lem_8 hF.adm V
    have h0 : i₀.s ≠ 0 := fun h => hu0 (by simpa [e, h] using hu)
    refine matrix_linear_le_of_card_lem_2 ?_ (hl.log _ (Finset.mem_image_of_mem MatrixLinearBaseNs.g hi))
    rintro _ ⟨i', hi', rfl⟩
    refine artin_galois_mem_of_submodule_lem_14 h0 ?_ (Submodule.subset_span (by rw [abs_exists_lem_512]; exact ⟨i₀, hi₀, i', hi', rfl⟩))
    rw [mul_div_right_comm]
    exact V.mul_mem _ _ ((val_le_lem_4 V h0).1 (hu.trans e).le) hl.IsMvpolyPolyMvpolyLePred2
  have hS := matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 d' fun i hi => matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 Finset.univ fun j _ =>
    matrix_linear_mem_lem_2302 mvpolyPolySumDef_62 o.abs_exists_lem_148.MatrixLinearNs2798 (d.image MatrixLinearBaseNs.s) (i.g.1 j) fun V hV =>
      (coreArithmeticDef_826 V hV).core_arithmetic_prop_lem_12 (LinearMap.proj j ∘ₗ LinearMap.fst F _ _) (fun s hs e => by
        rw [smul_eq_mul, mul_comm]
        exact matrix_linear_mem_lem_2108 (hV (e j)) ((val_iff_lem_346 V _ _).2 (by rwa [Finset.sup_image]))) hi
  have h0 : ∀ i ∈ d', i.g.2 = 0 := fun i hi =>
    (coreArithmeticDef_826 ⊤ fun _ => trivial).core_arithmetic_prop_lem_12 (LinearMap.snd F _ _) (U := ⊥) (fun s _ e => by simp [up]) hi
  refine matrix_linear_eq_lem_9138 (mvpolyPolySumDef_62.both _ _ (o.val_fld_1836 L Ω F t hB hg ρ r E η ξ hE n d hF.adm)
    (mvpolyPolySumDef_62.both _ _ hA (mvpolyPolySumDef_62.both _ _ hM (mvpolyPolySumDef_62.both _ _ hL hS)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl, core_arithmetic_eq_lem_15176⟩
  have lE : ∃ c : L, ∀ v ∈ core_arithmetic_mem_lem_4 b.1 d, b.1 (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 :=
    ⟨0, fun v core_arithmetic_eq_lem_15176 => by simpa using hκ v core_arithmetic_eq_lem_15176⟩
  refine ⟨⟨hF.adm, hF.fill, fun V hV => ?_, lE⟩, hF.adm, fun V hV => matrix_linear_prop_of_val_abs_lem hV hd hball (hs V hV).1 (hs V hV).2.1
    (hs V hV).2.2 (fun i hi j => ha i hi j (by simp) V hV) fun i hi i' hi' j => hm i hi i' hi' j (by simp) V hV,
    fun V hV i hi => abs_exists_lem_512 E d ▸ hl i hi V hV, lE⟩
  obtain ⟨artin_galois_eq_lem_9628, hsg, hc⟩ := hs V hV
  obtain ⟨m, h_finrank_le_hyp_74, hvu⟩ := matrix_linear_exists_lem_8 hF.adm V
  obtain ⟨m', h_finrank_le_hyp_122, h_step_hyp_11082⟩ : ∃ i ∈ d, sumDef_8 d V = V.valuation i.g.2 := Finset.exists_mem_eq_sup d hd _
  have hu : m.s ≠ 0 := fun h => artin_galois_eq_lem_9628 (by simp [hvu, h])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by simp [h_step_hyp_11082, h])
  have one : ∀ v : Fin ρ → F, (∀ j, v j / m.s ∈ V) → ((v, 0) : IsMultiplicativeSpectrumPoint F ρ) ∈ coreArithmeticDef_62 V (m.s * 1) (up F '' core_arithmetic_mem_lem_4 b.1 d) :=
    artin_galois_mem_lem_1134 (Ω := Ω) hu fun j => by
      rw [mul_one, hball]
      exact supp_iff_lem_4 _ (Set.mem_image_of_mem _ fun i => by by_cases h : i = j <;> simp [h])
  refine ⟨m.s, 1, 0, 1, 0, m'.g.2⁻¹ • m'.g, hu, one_ne_zero, hvu.symm, by rw [one_mul, ← hvu, hc], by simp [hball],
    ⟨0, m.e, Finset.mem_image_of_mem _ h_finrank_le_hyp_74, by simp⟩, V.one_mem, by simp [hN.ne'], by simp, by simp [hσ],
    fun g hg => ?_, fun g hg => ?_, by simp [tensor_liouville_eq_lem_944, ← artin_galois_eq_lem_6238], fun g hg => ?_, by simp [tensor_liouville_eq_lem_944]⟩ <;>
    obtain ⟨i, hi, rfl⟩ := CoreArithmeticNs206.matrix_linear_exists_lem_728 hg
  · refine abelian_heights_le_lem_1046 (Set.subset_insert _ _) ?_
    convert one (fun j => (m'.g.2 * i.g.1 j - i.g.2 * m'.g.1 j) / m'.g.2) fun j => ?_ using 1
    · ext <;> simp [hσ]
      field_simp
    · have := (val_iff_lem_346 V _ _).1 (hm i hi m' h_finrank_le_hyp_122 j (by simp) V hV)
      rw [val_eq_lem_232 V hd, hvu, h_step_hyp_11082, ← map_mul] at this
      rw [div_div]
      exact (val_le_lem_4 V (mul_ne_zero hσ hu)).1 this
  · refine Submodule.span_le.2 ?_ (hl i hi V hV)
    rw [abs_exists_lem_512, mul_one]
    rintro _ ⟨i', hi', i'', hi'', rfl⟩
    exact submodule_le_lem_218 hu ((val_le_lem_4 V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi')) ⟨i'', hi'', rfl⟩
  · refine Submodule.mem_sup_right ?_
    convert one i.g.1 fun j => (val_le_lem_4 V hu).1 ?_ using 1
    · exact Prod.ext rfl (h0 i hi)
    · have := (val_iff_lem_346 V _ _).1 (core_arithmetic_eq_lem_15176 i hi j (by simp) V hV)
      rwa [Finset.sup_image, show d.sup (V.valuation ∘ MatrixLinearBaseNs.s) = _ from hvu] at this

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
