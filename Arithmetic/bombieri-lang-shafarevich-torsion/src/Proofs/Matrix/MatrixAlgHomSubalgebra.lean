import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Derivation.DerivationMvpolyPoly7
import Proofs.IntermediateField.IntermediateFieldPolyIdealMem

set_option autoImplicit false
namespace aux_sym_7646.B
open AuxNs6806
theorem aux_lem_13662 : AlgHomStruct → AuxNs60 → AuxNs227 := by
  intro o sec K Ω _ _ _ _ _ _ p τ E fg ind hE σ _ _ A _ z D D' B ι _ s aux_sym_5055 aux_sym_10569 aux_sym_4243 aux_sym_5822 aux_sym_1682 aux_sym_10768
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := aux_sym_205 _ E hE
  obtain ⟨φ₀⟩ := aux_sym_7325 B aux_sym_10569
  have := (Subalgebra.fg_iff_finiteType A).1 aux_sym_5055
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  have : Module.Finite A (integralClosure A K) := o.fld_1748 ℚ K A aux_sym_5055
  have := IsNoetherianRing.of_finite A (integralClosure A K)
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsIntegrallyClosed (integralClosure A K) := integralClosure.isIntegrallyClosedOfFiniteExtension K
  obtain ⟨T, f, hT⟩ : ∃ T : (B →ₐ[E] E) → Set Ω, (∀ φ, (T φ).Finite) ∧ ∀ φ (O : ValuationSubring Ω), T φ ⊆ O ↔ ∀ a, (φ (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ (s a) : Ω) ∈ O :=
    ⟨fun φ => Set.range (fun a => (φ (s a) : Ω)) ∪ Set.range fun q : ι × σ => D' q.2 (φ (s q.1) : Ω), fun _ => (Set.finite_range _).union (Set.finite_range _), fun φ O => by
      simp only [Set.union_subset_iff, Set.range_subset_iff, Prod.forall, forall_and, SetLike.mem_coe]⟩
  obtain ⟨F, aux_sym_5389, hF⟩ := aux_sym_8626 (R := integralClosure A K) (K := K) φ₀ T (f φ₀) (fun q h => o.aux_sym_871 _ K q fun O a b => h O ⟨a, b⟩) (fun S => o.fld_2861 Ω _ S T f) fun O l => by
    have aux_sym_4428 := fun b => (DerivationMvpolyNs28.aux_decl_367 A (D b) (o.fld_2946 ℚ K A aux_sym_5055 _ (aux_sym_5822 b)) _ l.2).2
    refine (o.aux_sym_9242 ℚ K fg σ z D aux_sym_4243 _ ⟨l.1, (DerivationMvpolyNs28.aux_decl_367 A 0 (fun _ _ => isIntegral_zero) _ l.2).1⟩).imp (fun h a => ?_) fun ⟨u, i, d, _⟩ => ?_
    · obtain ⟨u, h1, h2⟩ := h a
      have j : AuxNs5267.aux_sym_2504.J.aux_sym_7980 D u ∈ O.comap (algebraMap K Ω) := by
        rw [AuxNs5267.aux_sym_2504.J.aux_sym_7980, Matrix.det_apply']
        exact sum_mem fun t _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => aux_sym_4428 (t i) _ (h1 i))
      rw [one_mul, pow_one] at h2
      exact (ValuationSubring.valuation_le_one_iff (O.comap (algebraMap K Ω)) a).1 (h2.trans ((ValuationSubring.valuation_le_one_iff _ _).2 j))
    · obtain ⟨φ, h⟩ := sec K Ω p τ E fg ind hE σ O u i B ι s aux_sym_10569 d fun a => by
        obtain ⟨x, m, e⟩ := aux_sym_10768 a
        rw [← e]
        exact ⟨l.aux_sym_60 (algebraMap A _ ⟨x, m⟩), x, rfl⟩
      refine ⟨φ, (hT φ O).2 fun a => ⟨(h a).1, fun b => (h a).2 _ ?_⟩⟩
      rintro _ ⟨x, rfl⟩ m
      rw [aux_sym_1682]
      exact aux_sym_4428 b x m
  obtain ⟨q, φ, -, rfl⟩ := aux_sym_5389.fin_param
  refine ⟨q, φ, fun c h O u => aux_sym_208 (R := integralClosure A K) O (fun r => aux_sym_208 (R := A) (O.comap (algebraMap K Ω)) (fun a => u ⟨a, a.2, rfl⟩) r.2) (hF c ?_)⟩
  rintro V _ ⟨j, rfl⟩ a b
  exact h V j (Set.image_subset_iff.2 fun x m => a (algebraMap A _ ⟨x, m⟩)) ((hT _ V).1 b)
end aux_sym_7646.B
