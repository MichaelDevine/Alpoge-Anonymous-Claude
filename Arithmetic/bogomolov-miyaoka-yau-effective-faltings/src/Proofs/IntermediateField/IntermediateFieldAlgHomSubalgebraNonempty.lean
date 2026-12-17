import Proofs.IntermediateField.IntermediateFieldSubmoduleLinearMapIff

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2691
open IntermediateField TensorProduct AuxNs2369 aux_sym_6463.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Δ : aux_sym_2482 K L m} {Q : Fin m → aux_sym_360 K L}
  {k M : Type} [Field k] [Field M] [Algebra k M] {P : Set (ValuationSubring M)}

theorem nonempty_of_alg_hom_subring_lem {R : Subring K} {E N : Type} [Field E] [PerfectField E] [Field N] [Algebra E N] [Algebra E k]
    [Algebra N M] [Algebra E M] [IsScalarTower E N M] [IsScalarTower E k M] [ha : Algebra.IsAlgebraic E k]
    (hN : auxDef_3164 E N) (ht : adjoin k (Set.range (algebraMap N M)) = ⊤) (Φ : aux_sym_2892 Δ R Q k P)
    (hψ : ∀ a, Φ.ψ a ∈ (algebraMap E k).range) (hχ : ∀ b y, Φ.χ b y ∈ (algebraMap N M).range)
    (hx : Φ.x ∈ (algebraMap N M).range) {P' : Set (ValuationSubring N)} (hP : ∀ O O', Over E O → Over k O' →
      (∀ f, algebraMap N M f ∈ O' ↔ f ∈ O) → (O' ∈ P ↔ O ∈ P')) : Nonempty (aux_sym_2892 Δ R Q E P') := by
  obtain ⟨ψ, hψ⟩ := aux_lem_477 _ _ hψ
  choose χ hχ using fun b => aux_lem_477 _ _ (hχ b)
  obtain ⟨x, hx⟩ := hx
  have := (aux_lem_2201.aux_sym_8123 E N k M hN ha ht).1
  have tr : Transcendental E x := fun c => Φ.tr (hx ▸ (c.algebraMap (A := M)).tower_top k)
  have hi : ∀ b : Bool, algebraMap N M (if b then x⁻¹ else x) = if b then Φ.x⁻¹ else Φ.x := fun b => by
    cases b <;> simp [hx]
  have aux_sym_1141 : ∀ b : Bool, Transcendental E (if b then x⁻¹ else x) := fun b => by
    cases b
    · exact tr
    · exact fun c => tr (IsAlgebraic.inv_iff.1 c)
  have hc : ∀ b a, χ b (algebraMap R _ a) = algebraMap E N (ψ a) := fun b a => (algebraMap N M).injective (by
    rw [hχ, Φ.const, ← hψ, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
  refine ⟨ψ, χ, x, tr, hc, fun y y' n h => (algebraMap N M).injective ?_, fun b => ?_, fun b => ?_,
    fun b c hc h a O h1 h2 h3 h4 h5 => ?_⟩
  · rw [map_mul, map_pow, hχ, hχ, hx, Φ.overlap y y' n h]
  · have r := Φ.range b
    rw [aux_lem_30252, subring_eq_lem_5] at r ⊢
    refine congrArg _ (eq_of_alg_hom_subalgebra_lem_3 (k := k) (M := M) ?_)
    rw [alg_hom_eq_lem_313, ← AuxNs660 aux_lem_293 E N k M hN ha ht _ (aux_sym_1141 b), hi, ← Set.range_comp,
      ← Subalgebra.toSubring_injective r]
    exact congrArg _ (congrArg _ (funext (hχ b)))
  · let _ := ψ.toAlgebra
    let _ := Φ.ψ.toAlgebra
    have : IsScalarTower R E k := .of_algebraMap_eq fun a => (hψ a).symm
    exact injective_of_ring_hom_alg_hom_lem_3 (k := k) (M := M) (χ b) (hc b) fun Λ h => Φ.inj b Λ fun a y => by rw [h, hχ]
  · obtain ⟨O', hO⟩ := aux_lem_131 (algebraMap N M) O
    have o : Over k O' := aux_lem_31908 (E := E) fun a => by rw [IsScalarTower.algebraMap_apply E N M, hO]; exact h3 a
    rw [← hP O O' h3 o hO, ← aux_iff_lem_942 hO, hχ]
    exact Φ.marks b c hc h a O' h1 h2 o (hi b ▸ (hO _).2 h4) (hχ b h ▸ aux_eq_lem_6078 hO h5)

theorem aux_lem_16053 [CharZero K] [CharZero k] {n : ℕ} {ρ : Fin n → K} {j : Fin n} (Φ : aux_sym_2892 Δ (aux_sym_172 ρ j) Q k P)
    {T : Set M} (hT : adjoin k T = ⊤) : ∃ s : Set k, s.Finite ∧ ∀ (S₀ : Subfield k) (S : Subfield M), s ⊆ S₀ → T ⊆ S →
      (∀ a ∈ S₀, algebraMap k M a ∈ S) → (∀ a, Φ.ψ a ∈ S₀) ∧ (∀ b y, Φ.χ b y ∈ S) ∧ Φ.x ∈ S := by
  choose s hs hs' using fun z : M => alg_hom_subfield_mem_lem (k := k) (T := T) (z := z) (by rw [hT]; trivial)
  let c : Fin n → k := fun i => Φ.ψ ⟨ρ i / ρ j, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
  let z : Bool × Fin Δ.n → M := fun a => Φ.χ a.1 ⟨Δ.e a.2 / Δ.u a.1, aux_sym_6336 ⟨a.2, rfl⟩⟩
  refine ⟨Set.range c ∪ (s Φ.x ∪ ⋃ a, s (z a)), (Set.finite_range c).union ((hs _).union
    (Set.finite_iUnion fun a => hs _)), fun S₀ S h0 h1 h2 => ?_⟩
  have a : ∀ a, Φ.ψ a ∈ S₀ := aux_mem_lem_23 Φ.ψ S₀.toSubring (by
    rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · have := eq_ratCast (Φ.ψ.comp ((Rat.castHom K).codRestrict (aux_sym_172 ρ j)
        fun q => Subring.subset_closure (.inl ⟨q, rfl⟩))) q
      exact this.symm ▸ SubfieldClass.ratCast_mem S₀ q
    · exact h0 (.inl ⟨i, rfl⟩))
  refine ⟨a, fun b => aux_mem_lem_23 (Φ.χ b) S.toSubring ?_, hs' _ S h1 fun d hd => h2 d (h0 (.inr (.inl hd)))⟩
  rintro _ (⟨r, hr, rfl⟩ | ⟨i, rfl⟩)
  · exact (Φ.const b ⟨r, hr⟩).symm ▸ h2 _ (a _)
  · exact hs' (z (b, i)) S h1 fun d hd => h2 d (h0 (.inr (.inr (Set.mem_iUnion.2 ⟨_, hd⟩))))

end aux_sym_5167.AuxNs99.AuxNs2691
