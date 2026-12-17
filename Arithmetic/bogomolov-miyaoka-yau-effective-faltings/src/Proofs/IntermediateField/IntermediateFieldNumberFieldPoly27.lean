import Proofs.Scheme.SchemeIntermediateFieldDerivation4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceMem6

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402

open AuxNs2369 Polynomial IntermediateField NumberField AuxNs5946 AuxNs112 AuxNs1223 IsLocalRing
open AuxNs112.AuxNs2977 (AuxNs800 aux_sym_2710 alg_hom_lem_199 aux_lem_4803 of_poly_coeff_lem_4)

theorem aux_lem_32329 (g : aux_sym_3661.AuxStruct184) (aux_sym_3501 : AuxNs6291.AuxNs6813.algHomDef_105) (hb : AuxStruct230) (hj : AuxNs409.derivationAevalDef_3)
    (hr : AuxNs409.AuxNs257) (hc : AuxNs409.AuxNs1834) (hs : AuxNs409.idealLocalizationDef) : auxDef_12303 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨aux_sym_5270, aux_sym_5336, aux_sym_7587, aux_sym_1301⟩ := coeff_eq_zero_lem_58 (c : AuxNs800)
  have a1 : (c : AuxNs800) ∈ maximalIdeal AuxNs800 ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow aux_lem_4803 m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : AuxNs800) ^ 3) ^ 2) := .mul (by simpa using alg_hom_lem_199 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : AuxNs800.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : AuxNs800)).map AuxNs800.subtype) := by
    rw [aux_eq_lem_7535]
    exact (aux_lem_466 (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map AuxNs800.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := AuxNs6335 hb _ sep (by rw [aux_eq_lem_7535, poly_eq_lem_157])
  have : CharZero K := algebraRat.charZero K
  have aux_sym_3129 : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have aux_sym_1175 := aux_lem_27784 u
  have h_step_19994 : IsUnit ((A (c : AuxNs800)).coeff 8) := aux_sym_7587 ▸ isUnit_one
  have sq := of_poly_coeff_lem_4 _ 8 h_step_19994 sep
  rw [eq_of_poly_ring_hom_lem_4 (f := AuxNs800.subtype) Subtype.val_injective, aux_eq_lem_12191] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := AuxNs1402.aux_decl_386 hb (aux_lem_22576 hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero aux_sym_3129)
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x y _ aux_sym_2710 hd sq ⟨8, h_step_19994⟩ (aux_sym_6812 u))
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x⁻¹ (y / x ^ 4) _ aux_sym_2710 hdr (Separable.squarefree aux_sym_1175)
      ⟨0, aux_sym_1301 ▸ isUnit_one⟩ (poly_ideal_lem_2 _ aux_sym_1175)) aux_sym_1175
    (AuxNs1402.of_poly_ideal_lem (n := m) hj AuxNs3851 aux_sym_2710 hd sq (aux_sym_6812 u)
      (.inr ⟨aux_mem_lem_1690 u, fun h => q0 (by rw [← aux_sym_5270, h, map_zero]), by rwa [aux_sym_5270], aux_sym_5336⟩))
    (AuxNs1402.of_poly_ideal_lem hj AuxNs3851 aux_sym_2710 hdr (Separable.squarefree aux_sym_1175) (poly_ideal_lem_2 _ aux_sym_1175) (.inl rfl))
    (by rwa [aux_sym_5270]) aux_sym_5336 fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (aux_decl_388 u k a h.1 h.2).trans (aux_decl_388 u k d h'.1 h'.2).symm
  obtain ⟨l, aux_sym_10256, hl⟩ := aux_sym_9380.aux_sym_9019 g.place
  have h3 := le_of_lin_indep_alg_hom_lem hb C K e hK _ hli hreg
  have h0 : ¬schemeDef_136 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := aux_sym_3661.AuxNs4290 g.aux_sym_6791 ℚ C
    obtain ⟨K', _, _, _, _, j, P, aux_sym_3262, gen, -, -, rat⟩ :=
      aux_sym_3661.AuxNs624 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.aux_sym_7349 g.aux_sym_8856 g.aux_sym_8097 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, aux_eq_lem_7535, map_natCast]
      simp [A]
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
    obtain ⟨D, hD⟩ := g.aux_sym_5632.aux_sym_4124 aux_sym_7787 K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap aux_sym_7787 K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := AuxNs6291.AuxNs699.aux_sym_1031 (k := aux_sym_7787) (F := K')
      have h2 : adjoin aux_sym_7787 {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have aux_sym_10513 : P.AuxNs243 ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact of_number_field_place_lem_3 g.aux_sym_5632 aux_sym_3501 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr aux_sym_3129) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 aux_sym_10513 aux_sym_10256
      (aux_sym_3661.aux_lem_30692 g.aux_sym_5632 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_10633 g.fld_2601 ℚ K' C j aux_sym_3262 n P _ l 0 (by omega) rat aux_sym_10513 h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT m0, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

end aux_sym_5167.AuxNs6225.AuxNs1402
