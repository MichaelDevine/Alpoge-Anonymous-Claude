import Proofs.MvPolynomial.MvpolyAlgHomAevalIff
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealEq5
import Proofs.MvPolynomial.MvpolySubmoduleIdealEqZero5
import Proofs.MvPolynomial.MvpolySubmoduleIdealEq12

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial AuxNs3019.AuxNs3294

namespace AuxNs5287

variable {K : aux_decl_563} {A : AuxNs6036 K} {r n : ℕ} {c : A.AuxNs6103 (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : AuxNs3590 ρ} {G : ω.AuxNs4382}
  {f : Additive (A.AuxStruct13 (algebraMap K aux_sym_335)) ≃+ G.AuxStruct13 aux_sym_335}

theorem aux_lem_33333 (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅) {aux_sym_9700 : Type} [Field aux_sym_9700] [Algebra K aux_sym_9700]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → aux_sym_9700} (h_step_52872 : ξ o = 1) (h_step_6532 : ∀ i, aeval ξ (ρ i) = 0)
    (hadj : IntermediateField.adjoin K (Set.range ξ) = ⊤)
    (h_step_12266 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → aux_sym_335, AuxNs434 ρ y → aeval y q = 0)) :
    ω.intermediateFieldMvpolyAevalDef o ξ := by
  refine ⟨⟨hΛ o, h_step_52872, h_step_6532⟩, hadj, fun L _ _ P q m hq h0 => ?_⟩
  obtain ⟨o', x, hx, hPx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ P
  have hxq : aeval x q = 0 := by
    refine aeval_eq_zero_of_mvpoly_lem_39 (E := aux_sym_335) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      refine (h_step_12266 q m hq).1 h0 y ⟨fun h => ?_, fun i => hy _ (.inl ⟨i, rfl⟩)⟩
      simp [h] at hyo
  obtain ⟨u, -, hu⟩ := hPx.aux_lem_11091 (AuxNs3590.AuxStruct13.aux_lem_21389 P)
  rw [hu, aeval_eq_of_mvpoly_lem_114 hq, hxq, mul_zero]

end AuxNs5287

open AuxNs5806 AuxNs5287 in
theorem aux_lem_31137 : AuxNs5287 := by
  intro aux_sym_3527 presentation aux_sym_7210 aux_sym_6606 aux_sym_8652 K _ A r c s e hs aux_sym_8036 h_step_23599 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvpoly_iff_lem_5 aux_sym_3527 presentation c
  have hirr := aux_lem_18445 aux_sym_7210 hρ hΛ hf
  obtain ⟨aux_sym_9700, _, _, o, ξ, h_step_52872, h_step_6532, hadj, hξ⟩ := aux_lem_9777 (E := aux_sym_335) hρ hirr
  have h_step_12266 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → aux_sym_335, AuxNs434 ρ y → aeval y q = 0) :=
    fun q m hq => aeval_iff_of_mvpoly_lem_18 hρ hirr h_step_52872 hξ hq
  have hgen := aux_lem_33333 (ω := ω) hρ hΛ h_step_52872 h_step_6532 hadj h_step_12266
  have aux_sym_8282 := aux_iff_lem_682 hρ hΛ hf
  have h_step_38157 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := aux_sym_8036
    exact fun h => hsy ((h_step_12266 s e hs).1 h y ((aux_sym_8282 y).1 ⟨P, hy⟩))
  have h_step_13343 : ω.AuxNs143 ξ s := fun b _ hb => mvpoly_ideal_lem hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := h_step_23599 g m hg (fun P y hy hsy => hgs y ((aux_sym_8282 y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy h_step_52459 => by obtain ⟨P, hP⟩ := (aux_sym_8282 y).2 hy; exact ht P y hP h_step_52459⟩
  have h_step_7133 := aux_sym_6606 K r (Fin n) ρ hρ ω G span closed aux_sym_9700 o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), h_step_38157⟩
  obtain ⟨q, m, A₀, B₀, hq, h_step_22643, h⟩ := aux_sym_8652 K r (Fin n) ρ hρ ω G span closed aux_sym_9700 o ξ hgen s e hs h_step_13343 h_step_7133 ε hε
  obtain ⟨Z, aux_sym_5944, h_step_51894⟩ := (aux_sym_7210 K A r c).1 q m hq
  refine ⟨Z, B₀, aux_sym_5944, fun h_step_18853 => h_step_22643 ((h_step_12266 q m hq).2 fun y hy => ?_), fun F _ h_step_19436 P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (aux_sym_8282 y).2 hy
    exact (h_step_51894 P y hP).1 (h_step_18853 ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion h_step_19436).toRingHom.toAlgebra
  haveI : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F aux_sym_335 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨aux_decl_258 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [aux_iff_lem_1904, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((aux_iff_lem_1904 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (h_step_51894 _ _ ((hf _ _).1 (AuxNs3590.AuxStruct13.aux_lem_21389 _))).2 (hPb ())
  · rw [eq_zero_of_number_field_lem_15 hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end AuxNs4536
