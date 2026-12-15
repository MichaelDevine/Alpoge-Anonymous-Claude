import Proofs.CoreArithmetic.CoreArithmeticNs1138Iff18

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1138
open IsLocalRing Polynomial ArtinGaloisNs1868.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem core_arithmetic_exists_lem_106 {S : Set L} {U : ValuationSubring L} (h : (U : Set L) = S) : IsAbsExistsPred14 S = U := by
  have e : ∃ U : ValuationSubring L, (U : Set L) = S := ⟨U, h⟩
  rw [IsAbsExistsPred14, dif_pos e]; exact SetLike.coe_injective (e.choose_spec.trans h.symm)

theorem val_iff_lem_362 (b : MatrixLinearNs118 L W) : ∃ U : ValuationSubring L, b.ring = U ∧ ∀ x,
    (x ∈ U ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) ≤ 1) ∧
      (U.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) < 1) := by
  obtain ⟨V, P⟩ := b
  obtain ⟨U, hU⟩ := val_iff_lem_342 V.V (residue V.V) (fun a ha => by
      rw [← V.core_arithmetic_eq_zero_lem_1006, V.coeff_iff_lem_18 a.2, val_iff_lem_18]; exact ⟨a.2, .inr ha⟩) P.1
  have hm : ∀ x, (x ∈ U ↔ x ∈ V.V ∧ P.1 (V.zmodZmodDef x) ≤ 1) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.core_arithmetic_eq_zero_lem_240 h]⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [V.core_arithmetic_eq_zero_lem_240 h] at h'⟩⟩
  refine ⟨U, core_arithmetic_exists_lem_106 (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [V.core_arithmetic_eq_zero_lem_240 h]⟩,
    fun ⟨h, h'⟩ => ⟨h, by rwa [V.core_arithmetic_eq_zero_lem_240 h] at h'⟩⟩

theorem val_iff_lem_472 [IsAlgClosed (ResidueField W)] (b : MatrixLinearNs118 L W) [CoreArithmeticNs2252 (ResidueField W) b.1.PolynomialRingsStruct14] :
    WittSubspaceWeightNs2 W b.ring ∧ ∀ x, ¬ ConvexMeasureNs1152 K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) < 1) := by
  obtain ⟨U, hb, hU⟩ := val_iff_lem_362 b
  rw [hb]
  refine ⟨fun a => ⟨fun h => (b.1.above a).1 ((hU _).1.1 h).1, fun h => ?_⟩,
    fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · lift a to W using h
    refine (hU _).1.2 ⟨(b.1.above a).2 a.2, ?_⟩
    rw [b.1.val_iff_lem_208]; exact abs_le_lem_1042 b.2 _
  · obtain ⟨hxV, hxP⟩ := (hU x).1.1 hx
    obtain ⟨a, ha⟩ := residue_surjective (b.2.ev (b.1.zmodZmodDef x))
    have h_subset_hyp_164 := (b.1.above a).2 a.2
    have hlt : U.valuation (x - algebraMap K L a) < 1 := by
      refine (hU _).2.2 ⟨sub_mem hxV h_subset_hyp_164, ?_⟩
      rw [b.1.core_arithmetic_eq_lem_7778 hxV h_subset_hyp_164, b.1.val_iff_lem_208, ha]; exact b.2.schemes_curves_le_lem_178 hxP
    exact absurd (hm a) (not_le.2 hlt)

theorem val_iff_lem_22 [IsAlgClosed K] [CoreArithmeticNs2252 K L] (Q : CoreArithmeticNs226 K L) : ∃ U : ValuationSubring L, SchemesCurvesStruct118 W Q = U ∧ ∀ x,
    (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
      (U.valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨φ, hφ⟩ := Q.mvpoly_poly_submodule_exists_lem_20
  obtain ⟨U, hU⟩ := val_iff_lem_342 Q.1.valuationSubring φ (fun a ha => by
      rw [hφ, Q.artin_galois_iff_lem_356 ((Valuation.mem_valuationSubring_iff _ _).1 a.2)]
      have h1 : 1 < Q.1 (a : L)⁻¹ := not_le.1 fun h => ha ((Valuation.mem_valuationSubring_iff _ _).2 h)
      rw [map_inv₀] at h1
      rcases eq_or_ne (Q.1 a) 0 with h0 | h0
      · rw [h0]; exact zero_lt_one
      · exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h1) W.valuation
  have hm : ∀ x, (x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) := fun x => by
    rw [(hU x).1]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff] at h'⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [hφ, W.valuation_le_one_iff]⟩⟩
  refine ⟨U, core_arithmetic_exists_lem_106 (Set.ext fun x => hm x), fun x => ⟨hm x, ?_⟩⟩
  rw [(hU x).2]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [hφ] at h'⟩, fun ⟨h, h'⟩ => ⟨h, by rwa [hφ]⟩⟩

theorem val_iff_lem_458 [IsAlgClosed K] [CoreArithmeticNs2252 K L] (Q : CoreArithmeticNs226 K L) : WittSubspaceWeightNs2 W (SchemesCurvesStruct118 W Q) ∧ ∀ x, ¬ ConvexMeasureNs1152 K (SchemesCurvesStruct118 W Q) x ∧
    (x ∈ SchemesCurvesStruct118 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((SchemesCurvesStruct118 W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1) := by
  obtain ⟨U, hs, hU⟩ := val_iff_lem_22 (W := W) Q
  rw [hs]
  refine ⟨fun a => ?_, fun x => ⟨fun ⟨hx, hm⟩ => ?_, (hU x).1, (hU x).2⟩⟩
  · rw [(hU _).1, Q.mvpoly_poly_eq_lem_994 (f := algebraMap K L a) (a := a) (by simp)]
    exact ⟨fun h => h.2, fun h => ⟨abs_le_lem_1042 Q a, h⟩⟩
  · obtain ⟨hxQ, -⟩ := (hU x).1.1 hx
    have hlt : U.valuation (x - algebraMap K L (Q.ev x)) < 1 := by
      refine (hU _).2.2 ⟨(Q.schemes_curves_le_lem_178 hxQ).le, ?_⟩
      rw [(Q.artin_galois_iff_lem_356 (Q.schemes_curves_le_lem_178 hxQ).le).2 (Q.schemes_curves_le_lem_178 hxQ), map_zero]; exact zero_lt_one
    exact absurd (hm _) (not_le.2 hlt)

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1138
