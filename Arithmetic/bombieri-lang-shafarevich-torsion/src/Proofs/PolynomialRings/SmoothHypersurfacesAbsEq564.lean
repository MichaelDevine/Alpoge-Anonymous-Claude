import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
import Proofs.ArtinGalois.ArtinGaloisNs412ThreeSiteGhz
set_option autoImplicit false

namespace SmoothHypersurfaces
open MvPolynomial ArtinGaloisNs412

theorem abs_eq_lem_564 : IsMvpolyPolyEqPred100 → MatrixLinearNs1664 → IsMvpolyPolyAbsLePred2 → IsMvpolyPolyExistsPred132 := by
  intro artin_galois_le_lem_2234 sh artinGaloisDef_1592 n d K Ω _ _ _ _ _ T 𝓕 d3 matrix_linear_le_lem_2338 artinGaloisDef_540 h1 h2
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨F₀, m₀⟩
  · exact ⟨∅, subset_rfl, Set.finite_empty, fun _ m => m.elim⟩
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have artin_galois_le_lem_818 := fun F => (artin_galois_le_lem_2234 n Ω F).2.1
  have tac_step_4 : ∀ F ∈ 𝓕, ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → ArtinGaloisNs3078 O (map (algebraMap K Ω) F) := fun F m O o => by
    obtain ⟨G, e, s⟩ := (h1 F m).2 (O.comap (algebraMap K Ω)) o
    refine ⟨_, ?_, ((artin_galois_le_lem_2234 n _ G).2.2.2.2.2.1 O (((algebraMap K Ω).comp (O.comap (algebraMap K Ω)).subtype).codRestrict O fun x => x.2)).2.2.2.2 s⟩
    rw [← e, map_map, map_map]
    rfl
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have hm : E.IsHomogeneous d := hE ▸ (h1 F₀ m₀).1.map _
  have core_arithmetic_iff_lem_206 : ∀ g h : GL (Fin n) Ω, subst g.val E = subst h.val E → subst (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← artin_galois_le_lem_818, e, artin_galois_le_lem_818, Units.mul_inv, (artin_galois_le_lem_2234 n Ω E).1]
  let A : Subgroup (GL (Fin n) Ω) := .ofDiv {g | subst g.val E = E} ⟨1, (artin_galois_le_lem_2234 n Ω E).1⟩ fun g a h b => core_arithmetic_iff_lem_206 g h (Eq.trans a (Eq.symm b))
  have : Finite A := by
    obtain ⟨G, e, s⟩ := tac_step_4 F₀ m₀ ⊤ fun _ _ => trivial
    exact artinGaloisDef_1592 n d Ω E d3 hm (by rw [hE, ← e]; exact ((artin_galois_le_lem_2234 n _ G).2.2.2.2.2.1 Ω _).2.2.2.2 s)
  choose! g hg using h2 F₀ m₀
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : MvPolynomial (Fin n) K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ 𝓕, ∀ σ : Ω ≃ₐ[K] Ω, witt_subspace_eq_lem_6 σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => core_arithmetic_iff_lem_206 _ _ (by
    have := ((artin_galois_le_lem_2234 n Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := matrix_linear_le_lem_2338 Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (artinGaloisDef_540.insert _)
  obtain ⟨s, l, f, q⟩ := fin 𝓕 g c M fun F m i j => hM _ (deg_ne_lem (c F m) i j) fun O o σ t => by
    have o' := fun t u => o t (Set.mem_insert_of_mem _ u)
    have u := o _ (Set.mem_insert _ _)
    rw [map_inv₀, map_natCast] at u
    exact polynomial_rings_eq_zero_of_inj_lem_4 O (c F m σ) u (sh n d Ω O _ (g F) d3 ((h1 F₀ m₀).1.map _) (tac_step_4 F₀ m₀ O o') (hg F m ▸ tac_step_4 F m O o')) t i j
  refine ⟨s, l, f, fun F m => (q F m).imp fun F₁ r => ⟨r.1, r.2.imp fun γ e => map_injective _ (algebraMap K Ω).injective ?_⟩⟩
  rw [((artin_galois_le_lem_2234 n K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)).1, hg F m, hg F₁ (l r.1), artin_galois_le_lem_818, e]
end SmoothHypersurfaces
