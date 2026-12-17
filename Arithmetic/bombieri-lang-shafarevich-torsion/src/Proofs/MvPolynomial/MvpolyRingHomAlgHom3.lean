import Proofs.Convex.ConvexGaloisIntermediateField
import Proofs.Galois.GaloisIntermediateFieldPolyEq2
set_option autoImplicit false

namespace aux_sym_4033
open MvPolynomial GaloisIntermediateFieldNs3

theorem aux_lem_11694 : derivationMvpolyMatrixDef_4 → aux_sym_6479 → mvpolyDef_136 → mvpolyAlgHomDef_15 := by
  intro aux_sym_6682 sh aux_sym_10778 n d K Ω _ _ _ _ _ T 𝓕 d3 aux_sym_10448 aux_sym_3610 h1 h2
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨F₀, m₀⟩
  · exact ⟨∅, subset_rfl, Set.finite_empty, fun _ m => m.elim⟩
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have aux_sym_2765 := fun F => (aux_sym_6682 n Ω F).2.1
  have aux_sym_1573 : ∀ F ∈ 𝓕, ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → AuxNs6688 O (map (algebraMap K Ω) F) := fun F m O o => by
    obtain ⟨G, e, s⟩ := (h1 F m).2 (O.comap (algebraMap K Ω)) o
    refine ⟨_, ?_, ((aux_sym_6682 n _ G).2.2.2.2.2.1 O (((algebraMap K Ω).comp (O.comap (algebraMap K Ω)).subtype).codRestrict O fun x => x.2)).2.2.2.2 s⟩
    rw [← e, map_map, map_map]
    rfl
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have hm : E.IsHomogeneous d := hE ▸ (h1 F₀ m₀).1.map _
  have aux_sym_1850 : ∀ g h : GL (Fin n) Ω, subst g.val E = subst h.val E → subst (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← aux_sym_2765, e, aux_sym_2765, Units.mul_inv, (aux_sym_6682 n Ω E).1]
  let A : Subgroup (GL (Fin n) Ω) := .ofDiv {g | subst g.val E = E} ⟨1, (aux_sym_6682 n Ω E).1⟩ fun g a h b => aux_sym_1850 g h (Eq.trans a (Eq.symm b))
  have : Finite A := by
    obtain ⟨G, e, s⟩ := aux_sym_1573 F₀ m₀ ⊤ fun _ _ => trivial
    exact aux_sym_10778 n d Ω E d3 hm (by rw [hE, ← e]; exact ((aux_sym_6682 n _ G).2.2.2.2.2.1 Ω _).2.2.2.2 s)
  choose! g hg using h2 F₀ m₀
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : MvPolynomial (Fin n) K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ 𝓕, ∀ σ : Ω ≃ₐ[K] Ω, aux_decl_78 σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => aux_sym_1850 _ _ (by
    have := ((aux_sym_6682 n Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := aux_sym_10448 Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (aux_sym_3610.insert _)
  obtain ⟨s, l, f, q⟩ := fin 𝓕 g c M fun F m i j => hM _ (aux_sym_377 (c F m) i j) fun O o σ t => by
    have o' := fun t u => o t (Set.mem_insert_of_mem _ u)
    have u := o _ (Set.mem_insert _ _)
    rw [map_inv₀, map_natCast] at u
    exact aux_sym_4978 O (c F m σ) u (sh n d Ω O _ (g F) d3 ((h1 F₀ m₀).1.map _) (aux_sym_1573 F₀ m₀ O o') (hg F m ▸ aux_sym_1573 F m O o')) t i j
  refine ⟨s, l, f, fun F m => (q F m).imp fun F₁ r => ⟨r.1, r.2.imp fun γ e => map_injective _ (algebraMap K Ω).injective ?_⟩⟩
  rw [((aux_sym_6682 n K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)).1, hg F m, hg F₁ (l r.1), aux_sym_2765, e]
end aux_sym_4033
