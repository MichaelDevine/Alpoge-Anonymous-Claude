import Proofs.IntermediateField.IntermediateFieldMvpolyPoly143

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem aux_lem_32560 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) : aux_sym_8091 := fun g => AuxNs1460.mono (AuxNs1460.aux_decl_400 (b.fld_134 g) (b.fld_2453 g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ aux_sym_10858 g r, ∀ p' ∈ aux_sym_10858 g r, aux_sym_5591 (D.θ p) (D.θ p') → D.aux_sym_251 p' ⊆ D.aux_sym_251 p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, aux_lem_14402 (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.aux_sym_9596 g r M c 𝒯 hg).fin
  have sp : ∀ γ, AuxNs3229 γ → ∀ p ∈ aux_sym_10858 g r, D.aux_sym_251 (aux_sym_47 γ.1 p) = aux_sym_47 γ.1 '' D.aux_sym_251 p := fun γ hγ p hp => by
    rw [AuxNs462.aux_sym_251, ← ((aux_lem_4573 G l hγ (aux_lem_30314 G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (aux_lem_7420 l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← aux_sym_10662 G l (aux_sym_9218 l h3) hγ h2.1, ← aux_sym_10662 G l hγ (aux_sym_9218 l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← aux_sym_10662 G l (aux_sym_9218 l h1) hγ h2.1, ← aux_sym_10662 G l hγ (aux_sym_9218 l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ => ⟨W, a1, aux_lem_14402 a1.1 a2 hp (aux_lem_7253 e),
    a3, aux_sym_6438, e' ▸ aux_sym_6135⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (aux_lem_7253 e))), fun γ hγ =>
      ⟨(eq_of_finset_lem_261 G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ => ?_⟩⟩
  have hi := aux_lem_7420 l hγ
  obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := eq_of_finset_lem_261 G b hg D hi a1.1
  refine ⟨_, aux_sym_8407 a1, ⟨_, a2, aux_sym_3653 G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    aux_sym_6438.trans aux_sym_6691.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, aux_sym_3653 G l hγ (aux_sym_4359 hV h.1)]
    exact h.1
  · have h := aux_sym_4359 a1.1 hT
    have := aux_sym_6135 T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((eq_of_finset_lem_261 G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (eq_of_finset_lem_261 G b hg D hγ (cl p hp)).2.2 aux_sym_6691.symm)

theorem aux_lem_11945 (G : AuxStruct184) (l : aux_sym_3875) (nb : finsetCardDef_18) : auxDef_13518 := fun g => AuxNs1460.mono (nb g) fun M _ nb r 𝔲 D V hV ε hε => by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : aux_sym_3628 (g + r) → aux_sym_3628 (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ h_step_36266 : Lie (g' + r'),
        (∀ T, aux_sym_7570 h_step_36266 (β T) ↔ aux_sym_7570 𝔥 T) ∧ ∀ N, aux_sym_1601 𝔥 N → aux_sym_1601 h_step_36266 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = aux_sym_6586 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [aux_sym_6586]
  refine (nb r 𝔲 D 0 0 V ε hV hε).imp fun C h k N S h1 h2 => h 0 ⟨isSymm_zero, Subsingleton.elim (α := aux_sym_3628 0) _ _,
    (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ k N S h1 fun p hp => ?_
  obtain ⟨a1, a2, n, a3, 𝔥, T₀, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := h2 p hp
  obtain ⟨γ, aux_sym_8407, T, aux_sym_6691, rfl⟩ := aux_sym_1912.le (aux_mem_lem_2483 _ (aux_mem_lem_1481 _ (aux_sym_4359 hV a1)))
  obtain ⟨𝔨, aux_sym_5404⟩ := aux_exists_lem_379 G γ 𝔥
  obtain ⟨aux_sym_9087, -, aux_sym_7089⟩ := aux_lem_4573 G l (aux_sym_9218 l aux_sym_8407) aux_sym_5404
  obtain ⟨-, aux_sym_4226, aux_sym_3940, -⟩ := aux_sym_7089 T aux_sym_6691.1
  obtain ⟨h_step_36266, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (aux_sym_2836 0) (fun T i j => by simp [e, aux_sym_2836]) 𝔨
  replace aux_sym_4226 := aux_sym_4226 (aux_sym_6438.aux_lem_26489.1 aux_sym_6691)
  refine ⟨a1, a2, h_step_36266, (c1 _).2 aux_sym_4226, c2 _ (aux_lem_21235 (aux_sym_9087 _ aux_sym_6135) a3), fun T' _ h => ?_⟩
  obtain ⟨T', aux_sym_10146, rfl⟩ := aux_sym_3940.ge (aux_sym_4226.aux_lem_26489.2 ((c1 _).1 h))
  exact aux_sym_1912.ge ⟨γ, aux_sym_8407, T', aux_sym_6438.aux_eq_lem_15017 (aux_sym_6438.aux_lem_26489.1 aux_sym_6691) ▸ aux_sym_10146, rfl⟩
end aux_sym_2832
