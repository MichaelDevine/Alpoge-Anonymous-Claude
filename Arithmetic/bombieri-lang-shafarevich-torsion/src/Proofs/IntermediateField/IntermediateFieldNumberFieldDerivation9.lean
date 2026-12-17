import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation5

set_option autoImplicit false

noncomputable section
namespace aux_sym_10004
open IntermediateField Filter aux_sym_10583 AuxNs ENNReal

def AuxNs5212 (σ : AuxStruct286) (K : σ.I → aux_sym_349) : Prop := ∀ C : ℕ, σ.aux_decl_25 (fun i =>
  C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr (K i).F : ℝ)|)) = 0

theorem aux_sym_10866.subfield_eventually_mem_of_derivation_lem {Ω B : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Fintype B] {n : ℕ} (hV : numberFieldDerivationFinrankDef)
    (D : Fin n → Derivation aux_sym_7787 Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → Fin n → Ω) (hu : ∀ β, auxDef_7729 D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin aux_sym_7787 (Set.range y)) (u β i))
    (ε : ℝ) (hε : 0 < ε) : ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (optionDef_146 y u))) ∧
      ∀ (σ : AuxStruct286) (z : aux_sym_5167.V.AuxStruct13 Ω σ.Q) (K : σ.I → aux_sym_349), AuxNs5212 σ K → (∀ g ∈ G, g ∈ z.A) →
        (∀ᶠ i in σ.U, ∀ g ∈ G, σ.rep (z.val g) i ∈ (K i).F) →
        σ.eventuallyEnnrealNnrealDef (fun β => z.val (auxDef_7729 D (u β))) (fun β i => z.val (u β i))
          (ENNReal.ofReal ε * σ.aux_sym_9676 fun o => z.val (optionDef_146 y u o)) := by
  classical
  obtain ⟨hj, G, hG, C, hC⟩ := hV Ω B n D y u hy hu alg ε hε
  let x : _ ⊕ B → Ω := Sum.elim (optionDef_146 y u) fun β => auxDef_7729 D (u β)
  have x0 : ∀ o, x o ≠ 0 := Sum.rec (ne_zero_of_derivation_lem_32 hy hu) hu
  have aux_sym_8863 : ∀ o, x o ∈ Subfield.closure (Set.range (optionDef_146 y u)) := Sum.rec (fun o => Subfield.subset_closure ⟨o, rfl⟩) hj
  obtain ⟨G', h1, h2, h3⟩ : ∃ G' : Finset Ω, (∀ g ∈ G', g ∈ Subfield.closure (Set.range (optionDef_146 y u))) ∧ G ⊆ G' ∧
      ∀ o, x o ∈ G' ∧ (x o)⁻¹ ∈ G' := by
    refine ⟨G ∪ (Finset.univ.image x ∪ Finset.univ.image fun o => (x o)⁻¹), fun g hg => ?_, Finset.subset_union_left,
      fun o => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_image] at hg
      obtain hg | ⟨o, -, rfl⟩ | ⟨o, -, rfl⟩ := hg
      exacts [hG g hg, aux_sym_8863 o, inv_mem (aux_sym_8863 o)]
    · simp only [Finset.mem_union, Finset.mem_image]
      exact ⟨.inr (.inl ⟨o, Finset.mem_univ _, rfl⟩), .inr (.inr ⟨o, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨G', h1, fun σ z K hT hz hK => ?_⟩
  refine ⟨fun i => ε * aux_decl_372 (fun o => σ.rep (z.val (optionDef_146 y u o)) i) + C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) *
    (1 + Real.log |(NumberField.discr (K i).F : ℝ)|), ?_, (σ.aux_le_lem_3051 _ _).trans ?_⟩
  · obtain ⟨K', aux_sym_5336, aux_sym_5555⟩ : ∃ K' : σ.I → aux_sym_349, (∀ i, ∀ g ∈ G', σ.rep (z.val g) i ∈ (K' i).F) ∧ ∀ᶠ i in σ.U, K i = K' i := by
      refine ⟨fun i => if ∀ g ∈ G', σ.rep (z.val g) i ∈ (K i).F then K i else aux_sym_349.gen fun g : G' => σ.rep (z.val g) i,
        fun i g hg => ?_, hK.mono fun i h => (if_pos h).symm⟩
      beta_reduce
      split_ifs with h
      exacts [h g hg, aux_sym_349.aux_sym_6336 (fun g : G' => σ.rep (z.val g) i) ⟨g, hg⟩]
    filter_upwards [aux_sym_5555, σ.eventually_eq_of_finset_lem_2 z G' hz K' aux_sym_5336] with i e ⟨z', _, aux_sym_1492⟩
    rw [e]
    generalize K' i = K at z' aux_sym_1492 ⊢
    have nz : ∀ o, z'.val (x o) ≠ 0 := fun o => by
      rw [aux_sym_5167.V.AuxStruct13.val, dif_pos (aux_sym_1492 _ (h3 o).1).1]
      refine left_ne_zero_of_mul_eq_one (b := z'.φ ⟨_, (aux_sym_1492 _ (h3 o).2).1⟩) ?_
      rw [← map_mul, ← map_one z'.φ]
      exact congrArg _ (Subtype.ext (mul_inv_cancel₀ (x0 o)))
    refine ⟨K, fun β => z'.val (auxDef_7729 D (u β)), fun β k => z'.val (u β k), fun β => (aux_sym_1492 _ (h3 (.inr β)).1).2.symm,
      fun β k => (aux_sym_1492 _ (h3 (.inl (some (.inr (β, k))))).1).2.symm, fun β => ⟨nz (.inr β),
        fun k => nz (.inl (some (.inr (β, k))))⟩, fun a b => (hC K.F z' (fun g hg => (aux_sym_1492 g (h2 hg)).1) a b).trans ?_⟩
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have h_step_43083 : 0 ≤ Real.log |(NumberField.discr K.F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    rw [show (fun o => σ.rep (z.val (optionDef_146 y u o)) i) = fun o => (z'.val (optionDef_146 y u o) : aux_sym_7787) from
      funext fun o => (aux_sym_1492 _ (h3 (.inl o)).1).2.symm, aux_eq_lem_7967, add_mul, mul_assoc ε, div_mul_cancel₀ _ (by linarith)]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) d1)
  · have a1 := σ.le_of_eventually_lem (C := 0) (g := fun i => aux_decl_372 fun o => σ.rep (z.val (optionDef_146 y u o)) i) zero_le_one hε.le
      (.of_forall fun i => ((one_mul _).trans (add_zero _).symm).le)
    rw [hT C, add_zero]
    rwa [ENNReal.ofReal_one, one_mul] at a1

end aux_sym_10004
