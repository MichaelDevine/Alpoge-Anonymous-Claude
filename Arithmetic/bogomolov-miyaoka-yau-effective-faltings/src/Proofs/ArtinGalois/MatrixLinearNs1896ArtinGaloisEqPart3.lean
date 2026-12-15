import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_1698 : IsArtinGaloisEqPred286 := by
  intro hO hL hI L Ω K _ _ _ _ _ t x ht hx W _ _ ρ G e hG
  obtain ⟨o, ho⟩ := (hO ρ).1
  have : Module.Finite K W := Module.Finite.of_basis e
  have hC : ∃ M, Chain2 L Ω o G e M := by
    have h : ∀ i, ∃ N, CoreArithmeticNs24 L Ω G (.span K (e '' {j | ArtinGaloisNormNs2 o j i})) (e i) N := fun i =>
      ((hL L Ω K t x ht hx W G _ (e i)).1 hG
        (e.linearIndependent.notMem_span_image (fun hi => (lt_irrefl i) ((ho i i).1 hi))))
    exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  obtain ⟨M, hM⟩ := hC
  exact ⟨M, ((hI L Ω K t x ht hx W ρ G e o M ho).1).2 hM⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
