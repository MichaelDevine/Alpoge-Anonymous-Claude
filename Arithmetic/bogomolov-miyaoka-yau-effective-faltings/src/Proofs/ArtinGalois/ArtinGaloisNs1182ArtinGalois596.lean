import Proofs.ArtinGalois.ArtinGaloisNs1182ConvexMeasureNonempty

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1182
open IntermediateField TensorProduct SmoothCurve ArtinGaloisNs1868.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Δ : SchemesCurvesNs262 K L m} {Q : Fin m → CoreArithmeticNs226 K L}
  {k M : Type} [Field k] [Field M] [Algebra k M] {P : Set (ValuationSubring M)}

theorem artin_galois_prop_lem_596 {R : Subring K} {E N : Type} [Field E] [PerfectField E] [Field N] [Algebra E N] [Algebra E k]
    [Algebra N M] [Algebra E M] [IsScalarTower E N M] [IsScalarTower E k M] [ha : Algebra.IsAlgebraic E k]
    (hN : IsFunctionField E N) (ht : adjoin k (Set.range (algebraMap N M)) = ⊤) (Φ : CoreArithmeticNs1128 Δ R Q k P)
    (hψ : ∀ a, Φ.ψ a ∈ (algebraMap E k).range) (hχ : ∀ b y, Φ.χ b y ∈ (algebraMap N M).range)
    (hx : Φ.x ∈ (algebraMap N M).range) {P' : Set (ValuationSubring N)} (hP : ∀ O O', Over E O → Over k O' →
      (∀ f, algebraMap N M f ∈ O' ↔ f ∈ O) → (O' ∈ P ↔ O ∈ P')) : Nonempty (CoreArithmeticNs1128 Δ R Q E P') := by
  obtain ⟨ψ, hψ⟩ := convex_measure_prop_lem_20 _ _ hψ
  choose χ hχ using fun b => convex_measure_prop_lem_20 _ _ (hχ b)
  obtain ⟨x, hx⟩ := hx
  have := (core_arithmetic_eq_lem_1570.val_fld_4960 E N k M hN ha ht).1
  have tr : Transcendental E x := fun c => Φ.tr (hx ▸ (c.algebraMap (A := M)).tower_top k)
  have hi : ∀ b : Bool, algebraMap N M (if b then x⁻¹ else x) = if b then Φ.x⁻¹ else Φ.x := fun b => by
    cases b <;> simp [hx]
  have core_arithmetic_eq_lem_2118 : ∀ b : Bool, Transcendental E (if b then x⁻¹ else x) := fun b => by
    cases b
    · exact tr
    · exact fun c => tr (IsAlgebraic.inv_iff.1 c)
  have hc : ∀ b a, χ b (algebraMap R _ a) = algebraMap E N (ψ a) := fun b a => (algebraMap N M).injective (by
    rw [hχ, Φ.const, ← hψ, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
  refine ⟨ψ, χ, x, tr, hc, fun y y' n h => (algebraMap N M).injective ?_, fun b => ?_, fun b => ?_,
    fun b c hc h a O h1 h2 h3 h4 h5 => ?_⟩
  · rw [map_mul, map_pow, hχ, hχ, hx, Φ.overlap y y' n h]
  · have r := Φ.range b
    rw [polynomial_rings_eq_lem_6746, artin_galois_eq_lem_6526] at r ⊢
    refine congrArg _ (artin_galois_eq_lem_9746 (k := k) (M := M) ?_)
    rw [artin_galois_eq_lem_7968, ← ArtinGaloisNs182 core_arithmetic_eq_lem_136 E N k M hN ha ht _ (core_arithmetic_eq_lem_2118 b), hi, ← Set.range_comp,
      ← Subalgebra.toSubring_injective r]
    exact congrArg _ (congrArg _ (funext (hχ b)))
  · let _ := ψ.toAlgebra
    let _ := Φ.ψ.toAlgebra
    have : IsScalarTower R E k := .of_algebraMap_eq fun a => (hψ a).symm
    exact inj_prop_lem_154 (k := k) (M := M) (χ b) (hc b) fun Λ h => Φ.inj b Λ fun a y => by rw [h, hχ]
  · obtain ⟨O', hO⟩ := convex_measure_nonempty_lem (algebraMap N M) O
    have o : Over k O' := artin_galois_prop_lem_2972 (E := E) fun a => by rw [IsScalarTower.algebraMap_apply E N M, hO]; exact h3 a
    rw [← hP O O' h3 o hO, ← val_iff_lem_230 hO, hχ]
    exact Φ.marks b c hc h a O' h1 h2 o (hi b ▸ (hO _).2 h4) (hχ b h ▸ matrix_linear_eq_lem_5110 hO h5)

theorem abs_eq_lem_744 [CharZero K] [CharZero k] {n : ℕ} {ρ : Fin n → K} {j : Fin n} (Φ : CoreArithmeticNs1128 Δ (mvpoly_poly_finrank_eq_zero_lem ρ j) Q k P)
    {T : Set M} (hT : adjoin k T = ⊤) : ∃ s : Set k, s.Finite ∧ ∀ (S₀ : Subfield k) (S : Subfield M), s ⊆ S₀ → T ⊆ S →
      (∀ a ∈ S₀, algebraMap k M a ∈ S) → (∀ a, Φ.ψ a ∈ S₀) ∧ (∀ b y, Φ.χ b y ∈ S) ∧ Φ.x ∈ S := by
  choose s hs hs' using fun z : M => artin_galois_mem_lem_336 (k := k) (T := T) (z := z) (by rw [hT]; trivial)
  let c : Fin n → k := fun i => Φ.ψ ⟨ρ i / ρ j, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
  let z : Bool × Fin Δ.n → M := fun a => Φ.χ a.1 ⟨Δ.e a.2 / Δ.u a.1, witt_subspace_mem_lem_370 ⟨a.2, rfl⟩⟩
  refine ⟨Set.range c ∪ (s Φ.x ∪ ⋃ a, s (z a)), (Set.finite_range c).union ((hs _).union
    (Set.finite_iUnion fun a => hs _)), fun S₀ S h0 h1 h2 => ?_⟩
  have a : ∀ a, Φ.ψ a ∈ S₀ := matrix_linear_mem_of_mvpoly_poly_lem Φ.ψ S₀.toSubring (by
    rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · have := eq_ratCast (Φ.ψ.comp ((Rat.castHom K).codRestrict (mvpoly_poly_finrank_eq_zero_lem ρ j)
        fun q => Subring.subset_closure (.inl ⟨q, rfl⟩))) q
      exact this.symm ▸ SubfieldClass.ratCast_mem S₀ q
    · exact h0 (.inl ⟨i, rfl⟩))
  refine ⟨a, fun b => matrix_linear_mem_of_mvpoly_poly_lem (Φ.χ b) S.toSubring ?_, hs' _ S h1 fun d hd => h2 d (h0 (.inr (.inl hd)))⟩
  rintro _ (⟨r, hr, rfl⟩ | ⟨i, rfl⟩)
  · exact (Φ.const b ⟨r, hr⟩).symm ▸ h2 _ (a _)
  · exact hs' (z (b, i)) S h1 fun d hd => h2 d (h0 (.inr (.inr (Set.mem_iUnion.2 ⟨_, hd⟩))))

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1182
