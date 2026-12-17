import Proofs.NumberField.NumberFieldMvpolyAlgHom18

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial AuxNs3019.AuxNs3294

namespace AuxNs5806

variable {K : aux_decl_563} {A : AuxNs6036 K}

theorem aux_sym_356 {m : ℕ} (c : A.AuxNs6103 m) : m ≠ 0 := by
  rintro rfl
  let x : Spec (.of aux_sym_335) := ⟨⊥, Ideal.isPrime_bot⟩
  have h : (1 : A.AuxStruct13 (algebraMap K aux_sym_335)).left.base x ∈ (⊤ : A.X.left.Opens) := trivial
  rw [← c.cover] at h
  obtain ⟨j, -⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  exact j.elim0

theorem mvpoly_iff_lem_5 (aux_sym_3527 : AuxNs2792) (presentation : AuxNs426) {r : ℕ} (c : A.AuxNs6103 (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : AuxNs3590 ρ) (G : ω.AuxNs4382)
      (f : Additive (A.AuxStruct13 (algebraMap K aux_sym_335)) ≃+ G.AuxStruct13 aux_sym_335), AuxNs70 ρ ∧ ω.aux_decl_392 ∧
      ω.aux_sym_223 ∧ (∀ b, ω.Λ b = ∅) ∧ ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x := by
  obtain ⟨n, ρ, T, e, hρ, aux_sym_7565, he⟩ := aux_sym_3527 K A r c
  obtain ⟨ω, G, span, closed, hΛ, hG⟩ := presentation K r (Fin n) ρ hρ T aux_sym_7565
  obtain ⟨e', aux_sym_7719⟩ := hG aux_sym_335
  exact ⟨n, ρ, ω, G, e.trans e', hρ, span, closed, hΛ, fun P x => (aux_sym_7719 _ x).trans (he P x)⟩

variable {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : AuxNs3590 ρ} {G : ω.AuxNs4382}

theorem aux_sym_7477 {c : A.AuxNs6103 (r + 1)} {f : Additive (A.AuxStruct13 (algebraMap K aux_sym_335)) ≃+ G.AuxStruct13 aux_sym_335}
    (hf : ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x) {X : Set A.X.left} {n' : ℕ}
    {σ : Fin n' → MvPolynomial (Fin (r + 1)) K}
    (hσ : ∀ P y, c.AuxNs5668 P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0))
    (P : A.AuxStruct13 (algebraMap K aux_sym_335)) : (f (.ofMul P)).aux_sym_7508 σ ↔ Set.range P.left ⊆ X :=
  (hσ P _ ((hf P _).1 ⟨(f (.ofMul P)).1.rep_nonzero, (f (.ofMul P)).1.mk_rep⟩)).symm

theorem eq_zero_of_number_field_lem_15 (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.aux_sym_2182 z = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro h
  obtain ⟨o, ho⟩ := Finite.exists_max fun j => v.valuation F (z j)
  obtain ⟨j, hj⟩ := h o (hΛ o)
  exact absurd (ho j) (not_le.2 hj)

def aux_decl_258 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N) : Subgroup M :=
  Subgroup.toAddSubgroup.symm (H.comap f.toAddMonoidHom)

theorem aux_iff_lem_1904 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N)
    (b : M) : b ∈ aux_decl_258 f H ↔ f (.ofMul b) ∈ H :=
  Iff.rfl

end AuxNs5806

open AuxNs5806 in
theorem aux_lem_13149 : AuxNs5806 := by
  intro aux_sym_3527 cut presentation aux_sym_5990 K _ A m c X hX
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (aux_sym_356 c)
  obtain ⟨n', σ, h_step_47735, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvpoly_iff_lem_5 aux_sym_3527 presentation c
  obtain ⟨A₀, B₀, h⟩ := aux_sym_5990 K r (Fin n) (Fin n') ρ hρ ω G span closed σ h_step_47735
  refine ⟨B₀, fun F _ h_step_19436 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion h_step_19436).toRingHom.toAlgebra
  haveI : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F aux_sym_335 z (f (.ofMul P)) ((hf P _).2 hz) ((aux_sym_7477 hf hσ P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨aux_decl_258 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [aux_iff_lem_1904, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← aux_sym_7477 hf hσ, ofMul_mul, map_add]
      exact hb _ ((aux_iff_lem_1904 f H b).1 hb')
  · exact .inr (by simpa [eq_zero_of_number_field_lem_15 hΛ] using hz')

end AuxNs4536
