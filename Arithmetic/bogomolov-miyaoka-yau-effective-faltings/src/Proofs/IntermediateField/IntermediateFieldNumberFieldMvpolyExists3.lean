import Proofs.Scheme.SchemeNumberFieldMvpolyDefs3
import Proofs.Galois.GaloisIntermediateFieldNumberField31
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation35
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq29
import Proofs.MvPolynomial.MvpolySubmoduleIdealEqZero5

namespace AuxNs4536.AuxNs1624.AuxNs5195

open AuxNs3019.AuxNs3294 MvPolynomial

theorem aux_exists_lem_78 (aux_sym_1024 : AuxNs2887) {K : aux_decl_563} [NumberField K] {r n : ℕ}
    {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} (hρ : AuxNs70 ρ) {ω : AuxNs3590 ρ} (H : ω.AuxNs4382)
    (span : ω.aux_decl_392) (closed : ω.aux_sym_223) (aux_sym_2075 : ∀ m : ℕ, m ≠ 0 → ∀ p : H.AuxStruct13 aux_sym_335, ∃ q, m • q = p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), ω.intermediateFieldMvpolyAevalDef o ζ := by
  classical
  have : IsAlgClosure K aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : AuxNs1802 := ⟨K, r, Fin n, ρ, hρ, ω, H, span, closed, aux_sym_335⟩
  obtain ⟨H₀, hc⟩ := aux_sym_1024 S ⊤ fun _ _ => trivial
  obtain ⟨N, hN, h_step_12174⟩ := AuxNs1802.AuxNs3413.aux_ne_zero_lem_470 S hc
  obtain ⟨-, -, -, K₀, _, _, _, _, Z, ⟨o, ξ, aux_sym_7472, aux_sym_5944, -⟩, hloc⟩ := hc
  have aux_sym_3246 : ∀ p : S.G.AuxStruct13 S.E, Z.AuxNs3351 S.E p := fun p => by
    obtain ⟨q, rfl⟩ := aux_sym_2075 N hN p
    change N • q ∈ S.aux_sym_2671 Z
    rw [hloc]
    exact h_step_12174 q trivial
  let L := IntermediateField.adjoin K (Set.range ξ)
  let ζ : Fin (r + 1) → L := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have aux_sym_1515 : ∀ q : MvPolynomial (Fin (r + 1)) K, aeval ξ q = L.val (aeval ζ q) := fun q =>
    AuxNs5671.aeval_eq_of_mvpoly_lem_4 L.val ζ q
  refine ⟨L, inferInstance, inferInstance, o, ζ, ⟨aux_sym_7472.1, Subtype.ext aux_sym_7472.2.1, fun i => ?_⟩, ?_, ?_⟩
  · exact L.val.injective (show L.val (aeval ζ (ρ i)) = L.val 0 by rw [map_zero, ← aux_sym_1515]; exact aux_sym_7472.2.2 i)
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  intro L' _ _ P q m hq h0
  have h_step_12266 : aeval ξ q = 0 := by rw [aux_sym_1515, h0, map_zero]
  have hE : ∀ p : S.G.AuxStruct13 S.E, aeval p.1.rep q = 0 := by
    intro p
    have h_step_49614 := aux_sym_3246 p (q.map (algebraMap K aux_sym_335)) m (hq.map _) (by
      obtain ⟨u, -, hu⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 aux_sym_5944 (AuxNs3590.AuxStruct13.aux_lem_21389 Z)
      rw [hu, AuxNs5671.aeval_eq_of_mvpoly_lem_114 (hq.map _), aeval_map_algebraMap, h_step_12266, mul_zero])
    rwa [aeval_map_algebraMap] at h_step_49614
  obtain ⟨o', x, hx, hPx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ P
  have hxq : aeval x q = 0 := by
    refine AuxNs5287.aeval_eq_zero_of_mvpoly_lem_39 (E := aux_sym_335) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      obtain ⟨p, hp⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ (fun i => hy _ (.inl ⟨i, rfl⟩))
        ⟨o', hx.1, by rw [hyo]; exact one_ne_zero⟩
      obtain ⟨u, hu0, hu⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hp (AuxNs3590.AuxStruct13.aux_lem_21389 p)
      have := hE p
      rw [hu, AuxNs5671.aeval_eq_of_mvpoly_lem_114 hq] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hu0)
  obtain ⟨u, -, hu⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hPx (AuxNs3590.AuxStruct13.aux_lem_21389 P)
  rw [hu, AuxNs5671.aeval_eq_of_mvpoly_lem_114 hq, hxq, mul_zero]

end AuxNs4536.AuxNs1624.AuxNs5195
