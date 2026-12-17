import Proofs.MvPolynomial.MvpolyPolyMatrix244

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open IntermediateField

theorem aux_lem_10096 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ K, σ a = a := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun σ h a ha => ?_⟩
  exact DFunLike.congr_fun (algHom_ext_of_eq_adjoin ℚ hz.symm (φ₁ := (σ.toRingHom.toRatAlgHom.comp K.val).comp (val ⊤))
    (φ₂ := K.val.comp (val ⊤)) fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h) ⟨⟨a, ha⟩, mem_top⟩
theorem Loc.aux_sym_117 {p : ℕ} (e : Loc p) {x : ℂ} : e.w.V.valuation x < 1 ↔ e.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (e.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.aux_sym_3482]
theorem aux_lem_8255 (S : aux_sym_10109) (mod : AuxNs6498.intermediateFieldPrimeComplexDef S) (all : AuxNs6498.auxDef_8567 S) (aux_sym_7269 : AuxNs6498.auxDef_10264) (aux_sym_7314 : auxDef_6781) (aux_sym_8571 : auxDef_13442) : primeComplexDef S := fun D aux_sym_10991 => by
  obtain ⟨𝔱, b⟩ := aux_sym_7269 D aux_sym_10991
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, h1, h2, h3, h4, aux_sym_1252, h5, aux_sym_10106, h7, N₂, aux_sym_6544, h_step_21241⟩ := mod D _ 𝔱 b 1 one_pos
  obtain ⟨N₁, h_step_256, h_step_42554⟩ := all D D
  haveI := h7.fin.2.1
  obtain ⟨-, l₀, H₀, P₀, aux_sym_5355⟩ := aux_sym_8571 D 𝔱 aux_sym_10991 b
  haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (aux_sym_5355.2.2.1 _ _).isIntegral)
  obtain ⟨ζ, aux_sym_7014, aux_sym_2634⟩ := aux_lem_10096 (K ⊔ adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2))
  have aux_sym_619 := fun σ h a (ha : a ∈ K) => aux_sym_2634 σ h a ((le_sup_left : K ≤ _) ha)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, aux_sym_10106, h7⟩, l₀, H₀, P₀, aux_sym_5355⟩, N₀ + N₁ + N₂, ζ, aux_sym_7014, fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', h_step_23813, w, aux_sym_3482, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := aux_sym_7314.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', h_step_23813, w, aux_sym_3482, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (h_step_21241 p (fun e => (Nat.le_of_dvd aux_sym_6544 e).not_gt (by omega)) w).2 fun a ha aux_sym_6589 => e.aux_sym_117.2 (by
    have := (v'.fr a).2 ((aux_sym_3482 a).1 aux_sym_6589)
    rwa [aux_sym_619 _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(aux_sym_7314.2 p e).2.2.1.2, v', h_step_23813, aux_sym_3482⟩
  have a := (h_step_42554 p hp.out (fun e => (Nat.le_of_dvd h_step_256 e).not_gt (by omega)) w).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, aux_sym_10106, h7⟩, l₀, H₀, P₀, aux_sym_5355, δ, 𝒜, Φ, ⟨n0, aux_sym_619 _ hz, fun i j =>
    aux_sym_2634 _ hz _ ((le_sup_right : _ ≤ K ⊔ _) (subset_adjoin _ _ ⟨(i, j), rfl⟩))⟩, sp, cr, a.1, a.2, aux_sym_1252⟩, rfl, rfl⟩

end aux_sym_6671.aux_sym_4504
