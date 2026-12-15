module
public import Proofs.TensorLiouville.PlaquetteModelsModuleUnit

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
noncomputable section

def CoreArithmeticNs638.core_arithmetic_prop_lem_12 [V : Val] (f : CoreArithmeticNs638) (φ : ArtinGaloisNs1916 → F → F) : CoreArithmeticNs638 :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma CoreArithmeticNs638.core_arithmetic_eq_lem_15990 [V : Val] (f : CoreArithmeticNs638) (φ : ArtinGaloisNs1916 → F → F) (v : ArtinGaloisNs1916 → F) :
    (f.core_arithmetic_prop_lem_12 φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma CoreArithmeticNs638.convex_measure_prop_lem_20 {V V' : Val} (h : V.Le V') (f : @CoreArithmeticNs638 V) :
    ∃ (f' : @CoreArithmeticNs638 V') (r : @ArtinGaloisNs1916 V' → @ArtinGaloisNs1916 V), ∀ v, @CoreArithmeticNs638.ev V' f' (fun t => v (r t)) = @CoreArithmeticNs638.ev V f v := by
  rcases f with s | ⟨t, g, l⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, core_arithmetic_eq_lem_15176, hφ⟩ := h t
    refine ⟨.inr (t', g, Function.extend e l fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [CoreArithmeticNs638.ev, Sum.elim_inr, Sum.elim_inl, core_arithmetic_eq_lem_15176, hφ, e.injective.extend_apply]

lemma Val.core_arithmetic_eq_lem_6808 (V : Val) : Val.witt_subspace_exists_lem_2.Le V := by
  exact fun t => t.elim

end
end PlacedTensorLiouville.PlaquetteModels
