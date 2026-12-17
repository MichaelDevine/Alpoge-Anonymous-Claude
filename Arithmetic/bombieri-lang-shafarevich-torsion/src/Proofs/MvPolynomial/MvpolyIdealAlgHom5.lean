import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq12
set_option autoImplicit false

noncomputable section
namespace aux_sym_7646.C
open MvPolynomial aux_sym_4033 aux_sym_7646.E aux_sym_7646.B Set

theorem aux_lem_6644 : AuxStruct259 → aevalDef_16 := by
  intro o N n d k R J _ _ _ _ _ _ G x y D aux_sym_425 aux_sym_6690 _ M e s σ he h l
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 aux_sym_6690.1.1
  have aux_sym_5889 : ∀ (f : aux_sym_123 N k) m, homogeneousComponent m f ∈ aux_decl_279 (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => aux_sym_6690.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : aux_sym_123 N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ aux_decl_279 (gen G) := fun f => (aux_sym_8878.aux_sym_256 f).trans
    ⟨fun q => (congrArg (· ∈ aux_decl_279 (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (aux_sym_5889 f m).2 (q m)),
      fun q m => (aux_sym_5889 f m).1 (((o.gen N k J G).2.1 (fun _ => d) aux_sym_425.1).2.1 f q m)⟩
  have c := o.conductor N n d 0 0 k J G aux_sym_425.1 M (RatFunc R) (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) (algebraMap R (RatFunc R) σ * RatFunc.X ^ s)
    (aux_sym_8878.top aux_sym_6690.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z (aux_sym_8878.int x0 h)
  refine aux_sym_8878.aux_decl_44 (H := aux_sym_10420 (N - (n + 1)) G) (he l) (Sum.forall.2 ⟨fun a => ?_, fun a => c a.1 a.2⟩)
  rw [(z (aux_sym_10420 (N - (n + 1)) G (Sum.inl a))).2 ((o.sat N k _).1 (Ideal.subset_span ⟨a, rfl⟩)), zero_mul]
  exact zero_mem _
end aux_sym_7646.C
