import Proofs.NumberField.NumberFieldMvpolyIdeal3
import Proofs.MvPolynomial.MvpolySubmoduleIdealMem2
set_option autoImplicit false

namespace aux_sym_7646.F
open MvPolynomial aux_sym_4033 aux_sym_7646.SmoothCaseInternal

theorem aux_lem_9161 : AuxStruct136 → auxDef_107 → AuxNs228 → auxDef_50 → AuxNs5742 := by
  intro o cn tr aux_sym_4537 N n d K _ _ S I aux_sym_10448 cut go v aux_sym_6589
  suffices h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∃ g, FieldCaseInternal.auxDef_101 n ((move g I).comap (map O.subtype))) → mvpolyIdealComapDef n O I from
    h _ inferInstance (go v aux_sym_6589)
  rintro O aux_sym_3308 ⟨g₀, s₀⟩
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : I = aux_decl_279 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext cut
  have a : ∀ g, aux_decl_873 n (move g I) ∧ aux_decl_279 (move g I) = move g I ∧ Hom (move g I) := fun g => ⟨((o.aux_sym_8186 N n K I).2 aux_sym_10448).1 g,
    (o.move N K I g).2.2.2.1.trans (congrArg _ ((congrArg aux_decl_279 e).trans ((o.sat N K _).2.1.trans e.symm))), AuxNs6235.aux_sym_4717 o.subst o.move (W.aux_sym_5737.hom cut) g⟩
  obtain ⟨a1, a2, a3⟩ := a g₀
  have p₀ := cn N n K O π _ aux_sym_3308 ir a1 a2 a3 s₀ _ (IsLocalRing.residue O)
  obtain ⟨g, aux_sym_4494, sp⟩ := aux_sym_4537 N n K O π _ aux_sym_3308 ir a1 a2 a3 s₀ (by rw [← AuxNs6235.aux_sym_27 ir.maximalIdeal_eq]; exact Ideal.comap_isPrime _ _)
  have s₁ := tr N n K O π _ aux_sym_3308 ir a1 a2 a3 s₀ g aux_sym_4494
  rw [(o.move N K I g₀).2.2.1] at sp s₁
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := a (g₀ * g)
  refine ⟨g₀ * g, fun k _ φ => ⟨_, cn N n K O π _ aux_sym_3308 ir aux_sym_8407 aux_sym_6691 aux_sym_5404 s₁ k φ, fun _ => Iff.rfl, fun f hf h1 => ?_⟩, s₁⟩
  by_cases z : φ π = 0
  · exact AuxNs6235.aux_sym_378 ir.maximalIdeal_eq _ o.field sp φ z f hf h1
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x h => by_contra fun x0 => by
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 ir
    rw [map_mul, map_pow] at h
    exact mul_ne_zero (u.isUnit.map φ).ne_zero (pow_ne_zero m z) h
  have q : φ = (IsFractionRing.lift inj : K →+* k).comp O.subtype := RingHom.ext fun x => (IsFractionRing.lift_algebraMap inj x).symm
  generalize (IsFractionRing.lift inj : K →+* k) = ψ at q
  rw [q, ← W.aux_sym_5737.aux_decl_370, (o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1] at hf
  obtain ⟨P, -, h2, h3⟩ := aux_sym_8407.integral k ψ
  exact h3 f ((h2 f).2 hf) h1

end aux_sym_7646.F
