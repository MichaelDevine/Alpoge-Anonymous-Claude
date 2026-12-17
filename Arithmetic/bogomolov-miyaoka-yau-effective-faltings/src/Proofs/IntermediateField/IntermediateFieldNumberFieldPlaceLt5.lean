import Proofs.NumberField.NumberFieldMod25
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe19
import Proofs.General.AuxModule79
import Proofs.General.AuxModule63

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_9380

open AuxNs2369 Polynomial IntermediateField NumberField AuxNs5946 AuxNs112 AuxNs112.AuxNs2977

theorem aux_sym_9019 (pl : AuxNs9.AuxNs1230) :
    ∃ l : FinitePlace ℚ, l 5 < 1 ∧ AuxNs800 = (l.maximalIdeal.valuation ℚ).valuationSubring := by
  obtain ⟨l, hl⟩ : ∃ l : FinitePlace ℚ, l ((5 : ℕ) : ℚ) ≠ 1 := by
    by_contra! h
    have := ((pl.plain ℚ).2.2.2.2 5 (by norm_num)).2
    simp only [h, Real.log_one, finsum_zero, Module.finrank_self, Nat.cast_one, one_mul] at this
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < (5 : ℕ))]
  have h1 : l ((5 : ℕ) : ℚ) < 1 := hl.lt_of_le (IsNonarchimedean.apply_natCast_le_one (f := fun x => l x) (by simp)
    (map_one l) fun a b => FinitePlace.add_le l a b)
  refine ⟨l, h1, ?_⟩
  rw [← l.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 ℚ) ℚ), FinitePlace.norm_lt_one_iff_mem,
    ← l.maximalIdeal.valuation_lt_one_iff_mem (K := ℚ)] at h1
  generalize l.maximalIdeal.valuation ℚ = w at h1
  replace h1 : w 5 < 1 := h1
  have int (n : ℤ) : w n ≤ 1 := intCast_mem w.valuationSubring n
  refine ValuationSubring.eq_of_le_of_ne_top _ (fun q hq => ?_) fun h => ?_
  · obtain ⟨⟨a, s, hs⟩, e⟩ := IsLocalization.surj aux_sym_3314.asIdeal.primeCompl (⟨q, hq⟩ : AuxNs800)
    replace e : q * s = a := by simpa using congrArg AuxNs800.subtype e
    obtain ⟨c, d, h⟩ : IsCoprime 5 s := (Int.prime_iff_natAbs_prime.mpr (by norm_num)).irreducible.coprime_iff_not_dvd.mpr
      (by simpa [Ideal.primeCompl, ideal_eq_lem_59, Ideal.mem_span_singleton] using hs)
    have h2 : w (1 - c * 5) = 1 :=
      w.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (int c)).trans_lt h1)
    have h3 : q * (1 - c * 5) = (d * a : ℤ) := by
      have : (c * 5 + d * s : ℚ) = 1 := by exact_mod_cast h
      push_cast
      linear_combination d * e - q * this
    have h4 := int (d * a)
    rwa [← h3, map_mul, h2, mul_one] at h4
  · have : w 5⁻¹ ≤ 1 := (h.ge (ValuationSubring.mem_top _) : (5⁻¹ : ℚ) ∈ w.valuationSubring)
    rw [map_inv₀, inv_le_one_iff₀] at this
    exact h1.not_ge (this.resolve_left (by simp))

theorem done (g : aux_sym_3661.AuxStruct184) (aux_sym_3501 : AuxNs6291.AuxNs6813.algHomDef_105) (hb : AuxStruct230) (hj : AuxNs409.derivationAevalDef_3)
    (hr : AuxNs409.AuxNs257) (hc : AuxNs409.AuxNs1834) (hs : AuxNs409.idealLocalizationDef) : auxDef_10072 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    AuxNs6335 hb (A.map AuxNs800.subtype) aux_lem_18865.squarefree (by rw [poly_lem_81.natDegree_map, poly_eq_lem_157])
  have aux_sym_1175 : IsCoprime A.reverse A.reverse.derivative := aux_eq_lem_12191 ▸ aux_lem_27784
  have h_step_19994 : IsUnit (A.coeff 8) := coeff_eq_lem_173 ▸ isUnit_one
  obtain ⟨C, 𝒳, h_step_15878, t, i, ⟨e⟩, hiff⟩ := AuxNs4023 hb (aux_lem_22576 hr hc hs) (AuxNs4878 hc) ℚ K AuxNs800 x A A.reverse hK hd.1
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x y A aux_sym_2710 hd (of_poly_coeff_lem_4 _ 8 h_step_19994 aux_lem_18865.squarefree)
      ⟨8, h_step_19994⟩ aux_sym_6812)
    (AuxNs3402 hj AuxNs3851 ℚ K AuxNs800 x⁻¹ (y / x ^ 4) A.reverse aux_sym_2710
      (eq_of_poly_ring_hom_lem_4 (f := AuxNs800.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree aux_sym_1175)
      ⟨0, by rw [aux_eq_lem_12191, coeff_eq_lem_196]; exact isUnit_one⟩ (poly_ideal_lem_2 _ aux_sym_1175)) aux_sym_1175
  obtain ⟨l, aux_sym_10256, hl⟩ := aux_sym_9019 g.place
  have h3 := le_of_lin_indep_alg_hom_lem hb C K e hK _ hli hreg
  have h0 : ¬schemeDef_136 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := aux_sym_3661.AuxNs4290 g.aux_sym_6791 ℚ C
    obtain ⟨K', _, _, _, _, j, P, aux_sym_3262, gen, -, -, rat⟩ :=
      aux_sym_3661.AuxNs624 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.aux_sym_7349 g.aux_sym_8856 g.aux_sym_8097 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 5 * ι x ^ 6 - ι x ^ 2 + 5 := by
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
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 5 * c ^ 6 - c ^ 2 + 5) two_pos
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
  refine ⟨C, l.maximalIdeal, h3, hl ▸ ⟨𝒳, h_step_15878, t, i, (hiff 1).mpr fun k _ _ => ?_⟩, h0,
    fun h => h0 (g.aux_sym_7155 ℚ C _ (hl ▸ aux_lem_149) h)⟩
  rw [Nat.cast_one, Set.encard_le_one_iff]
  rintro c d ⟨c1, c2⟩ ⟨d1, d2⟩
  rw [aux_decl_388 k c c1 c2, aux_decl_388 k d d1 d2]

end aux_sym_5167.AuxNs6225.aux_sym_9380
