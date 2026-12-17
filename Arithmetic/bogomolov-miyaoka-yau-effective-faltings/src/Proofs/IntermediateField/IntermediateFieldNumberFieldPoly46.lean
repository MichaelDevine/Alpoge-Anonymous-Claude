import Proofs.NumberField.NumberFieldMod20
import Proofs.Polynomial.PolyIdealRingHom
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceMem5
import Proofs.Scheme.SchemeIntermediateFieldDerivation2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt5

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1309

open AuxNs2369 Polynomial IntermediateField NumberField AuxNs5946 AuxNs112
open AuxNs112.AuxNs2977 (AuxNs800 aux_sym_2710 aux_lem_4803 aux_lem_149 of_poly_coeff_lem_4)

theorem done (g : aux_sym_3661.AuxStruct184) (aux_sym_3501 : AuxNs6291.AuxNs6813.algHomDef_105) (hb : AuxStruct230) (hj : AuxNs409.derivationAevalDef_3)
    (hr : AuxNs409.AuxNs257) (hc : AuxNs409.AuxNs1834) (hs : AuxNs409.idealLocalizationDef) : auxDef_4635 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    AuxNs6335 hb (A.map AuxNs800.subtype) aux_lem_18865.squarefree (by rw [poly_lem_81.natDegree_map, poly_eq_lem_157])
  have aux_sym_1175 : IsCoprime A.reverse A.reverse.derivative := aux_eq_lem_12191 ▸ aux_lem_27784
  have h_step_19994 : IsUnit (A.coeff 8) := coeff_eq_lem_173 ▸ isUnit_one
  have sq := of_poly_coeff_lem_4 _ 8 h_step_19994 aux_lem_18865.squarefree
  have a1 : A.coeff 0 ∈ IsLocalRing.maximalIdeal AuxNs800 ^ 2 := by
    rw [coeff_eq_lem_81, show (25 : AuxNs800) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow aux_lem_4803 2
  have a0 : A.coeff 0 ≠ 0 := fun h => by
    have := congrArg AuxNs800.subtype (coeff_eq_lem_81 ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  obtain ⟨C, ⟨e⟩, hT⟩ := aux_decl_386 hb (aux_lem_22576 hr hc hs) hc two_pos hK hd.1
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x y A aux_sym_2710 hd sq ⟨8, h_step_19994⟩ aux_sym_6812)
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x⁻¹ (y / x ^ 4) A.reverse aux_sym_2710
      (eq_of_poly_ring_hom_lem_4 (f := AuxNs800.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree aux_sym_1175)
      ⟨0, by rw [aux_eq_lem_12191, coeff_eq_lem_196]; exact isUnit_one⟩ (poly_ideal_lem_2 _ aux_sym_1175)) aux_sym_1175
    (of_poly_ideal_lem hj AuxNs3851 aux_sym_2710 hd sq aux_sym_6812 aux_mem_lem_1690 a0 a1 coeff_eq_zero_lem_51) fun k _ _ =>
      Set.encard_le_one_iff.mpr fun c d h h' => (aux_decl_388 k c h.1 h.2).trans (aux_decl_388 k d h'.1 h'.2).symm
  obtain ⟨l, aux_sym_10256, hl⟩ := aux_sym_9380.aux_sym_9019 g.place
  replace aux_sym_10256 : l 25 < 1 := by
    rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow]
    exact pow_lt_one₀ (apply_nonneg l 5) aux_sym_10256 two_ne_zero
  have h3 := le_of_lin_indep_alg_hom_lem hb C K e hK _ hli hreg
  have h0 : ¬schemeDef_136 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := aux_sym_3661.AuxNs4290 g.aux_sym_6791 ℚ C
    obtain ⟨K', _, _, _, _, j, P, aux_sym_3262, gen, -, -, rat⟩ :=
      aux_sym_3661.AuxNs624 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.aux_sym_7349 g.aux_sym_8856 g.aux_sym_8097 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 25 * ι x ^ 6 - ι x ^ 2 + 25 := by
      rw [← map_pow, hd.2.2.1, aux_eq_lem_7535]
      simp [map_ofNat]
    have top : adjoin aux_sym_7787 {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (aux_sym_3262.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin aux_sym_7787 {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin aux_sym_7787 {ι _, ι y} (by simp)
        · exact subset_adjoin aux_sym_7787 {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.aux_sym_5632.aux_sym_4124 aux_sym_7787 K' (ι x) fun c hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 25 * c ^ 6 - c ^ 2 + 25) two_pos
      have h1 : ι y ^ 2 = algebraMap aux_sym_7787 K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp [map_ofNat]
      obtain ⟨w, hw, -⟩ := AuxNs6291.AuxNs699.aux_sym_1031 (k := aux_sym_7787) (F := K')
      have h2 : adjoin aux_sym_7787 {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ c
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have aux_sym_10513 : P.AuxNs243 ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact of_number_field_place_lem_3 g.aux_sym_5632 aux_sym_3501 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr fun h => hd.2.2.2 (h ▸ zero_mem _)) e2 aux_sym_10513 aux_sym_10256
      (aux_sym_3661.aux_lem_30692 g.aux_sym_5632 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_10633 g.fld_2601 ℚ K' C j aux_sym_3262 n P _ l 0 (by omega) rat aux_sym_10513 h)
  exact ⟨C, l.maximalIdeal, h3, hl ▸ hT, h0, fun h => h0 (g.aux_sym_7155 ℚ C _ (hl ▸ aux_lem_149) h)⟩

end aux_sym_5167.AuxNs6225.AuxNs1309
