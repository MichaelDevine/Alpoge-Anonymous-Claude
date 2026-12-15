import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct196

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisNs2890
open IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal

def ArtinGaloisNs2378 (σ : CoreArithmeticNs3364) (K : σ.I → WittSubspaceNs70) : Prop := ∀ C : ℕ, σ.convexMeasureDef_2 (fun i =>
  C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr (K i).F : ℝ)|)) = 0

theorem ArtinGaloisNs3144.artin_galois_mem_lem_976 {Ω B : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Fintype B] {n : ℕ} (hV : ArtinGaloisStruct196)
    (D : Fin n → Derivation ArtinGaloisStruct462 Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → Fin n → Ω) (hu : ∀ β, IsInfPlaceFinPlaceExistsPred4 D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin ArtinGaloisStruct462 (Set.range y)) (u β i))
    (ε : ℝ) (hε : 0 < ε) : ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (IsMatrixLinearExistsPred634 y u))) ∧
      ∀ (σ : CoreArithmeticNs3364) (z : Arithmetic2.V.CoreArithmeticNs62 Ω σ.Q) (K : σ.I → WittSubspaceNs70), ArtinGaloisNs2378 σ K → (∀ g ∈ G, g ∈ z.A) →
        (∀ᶠ i in σ.U, ∀ g ∈ G, σ.rep (z.val g) i ∈ (K i).F) →
        σ.IsArtinGaloisEventuallyPred4 (fun β => z.val (IsInfPlaceFinPlaceExistsPred4 D (u β))) (fun β i => z.val (u β i))
          (ENNReal.ofReal ε * σ.artinGaloisDef_1432 fun o => z.val (IsMatrixLinearExistsPred634 y u o)) := by
  classical
  obtain ⟨hj, G, hG, C, hC⟩ := hV Ω B n D y u hy hu alg ε hε
  let x : _ ⊕ B → Ω := Sum.elim (IsMatrixLinearExistsPred634 y u) fun β => IsInfPlaceFinPlaceExistsPred4 D (u β)
  have x0 : ∀ o, x o ≠ 0 := Sum.rec (abs_ne_zero_lem_262 hy hu) hu
  have wittSubspaceDef_836 : ∀ o, x o ∈ Subfield.closure (Set.range (IsMatrixLinearExistsPred634 y u)) := Sum.rec (fun o => Subfield.subset_closure ⟨o, rfl⟩) hj
  obtain ⟨G', h1, h2, h3⟩ : ∃ G' : Finset Ω, (∀ g ∈ G', g ∈ Subfield.closure (Set.range (IsMatrixLinearExistsPred634 y u))) ∧ G ⊆ G' ∧
      ∀ o, x o ∈ G' ∧ (x o)⁻¹ ∈ G' := by
    refine ⟨G ∪ (Finset.univ.image x ∪ Finset.univ.image fun o => (x o)⁻¹), fun g hg => ?_, Finset.subset_union_left,
      fun o => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_image] at hg
      obtain hg | ⟨o, -, rfl⟩ | ⟨o, -, rfl⟩ := hg
      exacts [hG g hg, wittSubspaceDef_836 o, inv_mem (wittSubspaceDef_836 o)]
    · simp only [Finset.mem_union, Finset.mem_image]
      exact ⟨.inr (.inl ⟨o, Finset.mem_univ _, rfl⟩), .inr (.inr ⟨o, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨G', h1, fun σ z K hT hz hK => ?_⟩
  refine ⟨fun i => ε * affineHeight (fun o => σ.rep (z.val (IsMatrixLinearExistsPred634 y u o)) i) + C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) *
    (1 + Real.log |(NumberField.discr (K i).F : ℝ)|), ?_, (σ.artin_galois_le_lem_1050 _ _).trans ?_⟩
  · obtain ⟨K', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ : ∃ K' : σ.I → WittSubspaceNs70, (∀ i, ∀ g ∈ G', σ.rep (z.val g) i ∈ (K' i).F) ∧ ∀ᶠ i in σ.U, K i = K' i := by
      refine ⟨fun i => if ∀ g ∈ G', σ.rep (z.val g) i ∈ (K i).F then K i else WittSubspaceNs70.gen fun g : G' => σ.rep (z.val g) i,
        fun i g hg => ?_, hK.mono fun i h => (if_pos h).symm⟩
      beta_reduce
      split_ifs with h
      exacts [h g hg, WittSubspaceNs70.witt_subspace_mem_lem_370 (fun g : G' => σ.rep (z.val g) i) ⟨g, hg⟩]
    filter_upwards [linear_recurrence_eq_lem_500, σ.matrix_linear_mem_lem_324 z G' hz K' linear_recurrence_eq_lem_486] with i e ⟨z', _, core_arithmetic_exists_lem_182⟩
    rw [e]
    generalize K' i = K at z' core_arithmetic_exists_lem_182 ⊢
    have nz : ∀ o, z'.val (x o) ≠ 0 := fun o => by
      rw [Arithmetic2.V.CoreArithmeticNs62.val, dif_pos (core_arithmetic_exists_lem_182 _ (h3 o).1).1]
      refine left_ne_zero_of_mul_eq_one (b := z'.φ ⟨_, (core_arithmetic_exists_lem_182 _ (h3 o).2).1⟩) ?_
      rw [← map_mul, ← map_one z'.φ]
      exact congrArg _ (Subtype.ext (mul_inv_cancel₀ (x0 o)))
    refine ⟨K, fun β => z'.val (IsInfPlaceFinPlaceExistsPred4 D (u β)), fun β k => z'.val (u β k), fun β => (core_arithmetic_exists_lem_182 _ (h3 (.inr β)).1).2.symm,
      fun β k => (core_arithmetic_exists_lem_182 _ (h3 (.inl (some (.inr (β, k))))).1).2.symm, fun β => ⟨nz (.inr β),
        fun k => nz (.inl (some (.inr (β, k))))⟩, fun a b => (hC K.F z' (fun g hg => (core_arithmetic_exists_lem_182 g (h2 hg)).1) a b).trans ?_⟩
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have h_eq_hyp_7516 : 0 ≤ Real.log |(NumberField.discr K.F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    rw [show (fun o => σ.rep (z.val (IsMatrixLinearExistsPred634 y u o)) i) = fun o => (z'.val (IsMatrixLinearExistsPred634 y u o) : ArtinGaloisStruct462) from
      funext fun o => (core_arithmetic_exists_lem_182 _ (h3 (.inl o)).1).2.symm, matrix_linear_exists_lem_724, add_mul, mul_assoc ε, div_mul_cancel₀ _ (by linarith)]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) d1)
  · have a1 := σ.artin_galois_le_lem_10 (C := 0) (g := fun i => affineHeight fun o => σ.rep (z.val (IsMatrixLinearExistsPred634 y u o)) i) zero_le_one hε.le
      (.of_forall fun i => ((one_mul _).trans (add_zero _).symm).le)
    rw [hT C, add_zero]
    rwa [ENNReal.ofReal_one, one_mul] at a1

end ArtinGaloisNs2890
