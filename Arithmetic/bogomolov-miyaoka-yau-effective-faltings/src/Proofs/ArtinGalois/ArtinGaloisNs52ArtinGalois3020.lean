import Proofs.MatrixLinear.ArtinGaloisNs52ConvexMeasureNs12
import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module
open scoped NNReal

namespace ArtinGaloisNs1324

theorem artin_galois_prop_lem_3020 {R S Ω : Type} [Field R] [Field S] [Field Ω] [Algebra R Ω] [Algebra S Ω]
    (h : ∀ c, algebraMap R Ω c ∈ Set.range (algebraMap S Ω)) {a : Ω} (ha : IsAlgebraic R a) : IsAlgebraic S a := by
  obtain ⟨p, p0, hp⟩ := ha
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap S Ω)
    (p.map (algebraMap R Ω))).2 fun n => by rw [Polynomial.coeff_map]; exact h _)
  refine ⟨q, fun c => Polynomial.map_ne_zero (f := algebraMap R Ω) p0 (by rw [← hq, c, Polynomial.map_zero]), ?_⟩
  rw [← Polynomial.eval_map_algebraMap, hq, Polynomial.eval_map_algebraMap, hp]

theorem combinatorics_graph_le_lem_2338 {Ω : Type} (p : Ω → Prop) [DecidablePred p] (u : Ω → ℝ≥0) {A : Finset Ω} (h : ∀ a ∈ A, p a) :
    size (fun a : Subtype p => u a.1) (A.subtype p) = size u A :=
  le_antisymm (matrix_linear_le_lem_2.2 ⟨polynomial_rings_le_lem_1932 _ _, fun _ ha => abelian_heights_le_lem_18 u (Finset.mem_subtype.1 ha)⟩)
    (matrix_linear_le_lem_2.2 ⟨polynomial_rings_le_lem_1932 _ _, fun a ha =>
      abelian_heights_le_lem_18 (fun a : Subtype p => u a.1) (i := ⟨a, h a ha⟩) (Finset.mem_subtype.2 ha)⟩)

theorem extend_2 {M Ω Ω' : Type} [Field M] [Field Ω] [Field Ω'] [Algebra M Ω] [Algebra.IsAlgebraic M Ω] [IsAlgClosed Ω']
    (i : M →+* Ω') : ∃ j : Ω →+* Ω', ∀ a, j (algebraMap M Ω a) = i a :=
  let _ := i.toAlgebra
  ⟨(IsAlgClosed.lift : Ω →ₐ[M] Ω').toRingHom, (IsAlgClosed.lift : Ω →ₐ[M] Ω').commutes⟩

end ArtinGaloisNs1324

open ArtinGaloisNs1324 in
theorem finrankDef_24 : IsArtinGaloisEqPred162 := by
  classical
  intro hA hI k Ω _ _ _ _ _ P N H Z ε hε hH h
  let F := algebraicClosure k Ω
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let M := adjoin F ((P ∪ N ∪ H ∪ Z : Finset Ω) : Set Ω)
  have matrix_linear_mem_lem_2048 : ∀ a ∈ P, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have core_arithmetic_mem_lem_184 : ∀ a ∈ N, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have coreArithmeticDef_2596 : ∀ a ∈ H, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have mZ : ∀ a ∈ Z, a ∈ M := fun a ha => subset_adjoin _ _ (by simp [ha])
  have alg : ∀ a : Ω, IsAlgebraic (adjoin F ((H.subtype (· ∈ M) : Finset M) : Set M)) a := fun a =>
    artin_galois_prop_lem_3020 (R := adjoin k (H : Set Ω)) (fun c => adjoin_le_subfield (K := RingHom.fieldRange _) k _
      (by rintro _ ⟨c, rfl⟩; exact ⟨algebraMap F _ (algebraMap k F c), rfl⟩)
      (fun a ha => ⟨⟨⟨a, coreArithmeticDef_2596 a ha⟩, subset_adjoin _ _ (Finset.mem_subtype.2 ha)⟩, rfl⟩) c.2) (hH.1 a)
  have : Algebra.IsAlgebraic M Ω := ⟨fun a => artin_galois_prop_lem_3020 (fun c => ⟨c.1, rfl⟩) (alg a)⟩
  have fg : (⊤ : IntermediateField F M).FG := by
    refine ⟨(P ∪ N ∪ H ∪ Z).subtype (· ∈ M), map_injective M.val ?_⟩
    rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    refine congrArg _ (Set.ext fun a => ⟨?_, fun ha => ⟨⟨a, subset_adjoin _ _ ha⟩, Finset.mem_subtype.2 ha, rfl⟩⟩)
    rintro ⟨b, hb, rfl⟩
    exact Finset.mem_subtype.1 hb
  obtain ⟨n, f, linear_recurrence_eq_lem_96, hf⟩ := hI F M fg (P.subtype _) (N.subtype _) (H.subtype _) (Z.subtype _) ε hε
    ⟨fun a => (isAlgebraic_algebraMap_iff (algebraMap M Ω).injective).1 (alg a.1)⟩ (by
      rintro _ ⟨L, Ω', _, _, _, t, i, hb, hi, rfl⟩
      have := hb.closed
      obtain ⟨j, hj⟩ := extend_2 (Ω := Ω) i
      have e : ∀ A : Finset Ω, (∀ a ∈ A, a ∈ M) → ht L t i (A.subtype (· ∈ M)) = ht L t j A := fun A hA =>
        congrArg integrable_integral_eq_of_tendsto_lem (funext fun b => by
          rw [← combinatorics_graph_le_lem_2338 (· ∈ M) _ hA]
          exact congrArg (fun u => Real.log (size u _)) (funext fun a => congrArg b.1 (hj a).symm))
      rw [e _ coreArithmeticDef_2596, e _ matrix_linear_mem_lem_2048, e _ core_arithmetic_mem_lem_184]
      exact h L Ω' t hb _ fun c => (hi (algebraMap k F c)).imp fun l e => (hj _).trans e)
  refine ⟨n, f.1, fun c => linear_recurrence_eq_lem_96 (Subtype.ext c), fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have := hf (v.comap (algebraMap M Ω)) fun c hc =>
    (hA k Ω v core_arithmetic_eq_lem_15176).2 c.1 (fun e => hc (Subtype.ext e)) (mem_algebraicClosure_iff.1 c.2)
  have e : ∀ A : Finset Ω, (∀ a ∈ A, a ∈ M) →
      Real.exp (core_arithmetic_eq_lem_154 id (A.subtype (· ∈ M)) (v.comap (algebraMap M Ω))) = size v A := fun A hA =>
    (exp_eq_lem_108 _ _ _).trans (congrArg _ (combinatorics_graph_le_lem_2338 (· ∈ M) v hA))
  rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Real.exp_sub, Real.exp_nsmul, Real.exp_sub, e _ matrix_linear_mem_lem_2048, e _ core_arithmetic_mem_lem_184, e _ mZ,
    div_pow, le_div_iff₀ (mvpoly_poly_le_lem_124 _ _), le_div_iff₀ (pow_pos (mvpoly_poly_le_lem_124 _ _) _), mul_right_comm] at this
  exact_mod_cast this

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
