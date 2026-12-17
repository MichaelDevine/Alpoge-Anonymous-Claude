import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace26
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3

set_option autoImplicit false
noncomputable section
namespace aux_sym_3197
open IntermediateField AuxNs aux_sym_9017 GT Set
def auxDef_2796 : Prop := auxDef_959 fun k Ω _ _ _ => ∀ q (t : Fin q → Ω) C, AlgebraicIndependent k t → ∀ c ∈ adjoin k (range t),
  (∀ i, ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (s : Ω →+* E), Transcendental F (s (t i)) ∧ FiniteDimensional F⟮s (t i)⟯ E ∧
    (∀ a ∈ adjoin k (t '' {i}ᶜ), s a ∈ range (algebraMap F E)) ∧ aux_sym_377 F (s c) ≤ C) →
  ∃ A B : MvPolynomial (Fin q) k, A.totalDegree ≤ q * C ∧ B.totalDegree ≤ q * C ∧ c = MvPolynomial.aeval t A / MvPolynomial.aeval t B
def AuxNs243 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (U : Submodule k Ω) (w : Ω) : Prop := ∃ a ∈ U, ∃ b ∈ U, w = a / b
def auxDef_9806 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => AuxNs15 k Ω → auxDef_13048 Ω R → ∀ Y : Finset R, ∃ (G : Finset R) (U : Submodule k Ω), U.FG ∧
  ∀ p : R → Ω, aux_sym_3628 Ω G p → ∀ y ∈ Y, AuxNs243 U (p y)
def auxDef_1853 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (Y : Finset R) (U : Submodule k Ω) (p : Finset R → R → Ω), adjoin Ω (Y : Set R) = ⊤ → U.FG →
  (∀ G, aux_sym_3628 Ω G (p G) ∧ ∀ y ∈ Y, AuxNs243 U (p G y)) → ∃ (T L : Type) (_ : Field T) (_ : Field L) (_ : Algebra k T) (_ : Algebra Ω L) (_ : Algebra k L) (_ : IsScalarTower k Ω L)
    (j : T →ₐ[k] L) (α : R →ₐ[Ω] L), AuxNs15 k T ∧ aux_sym_311 Ω j ∧ ∀ a, α a ∈ range j → ∃ G, p G a ∈ range (algebraMap k Ω)
def auxDef_2013 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → AuxNs15 k Ω → auxDef_13048 Ω R → ∀ K K' : IntermediateField k R, K.FG → K'.FG →
  aux_sym_311 Ω K.val → aux_sym_311 Ω K'.val → K = K'
def auxDef_9856 : Prop := auxDef_5391 → auxDef_6731 → AuxNs5791 → auxDef_12274 → auxDef_9806 → auxDef_1853 → auxDef_2013 → auxDef_8873
theorem aux_lem_28449 (aux_sym_7649 : auxDef_12162) (sub : auxDef_6731) (aux_sym_4751 : auxDef_5391) (aux_sym_9054 : AuxNs5791) (aux_sym_425 : algHomDef_39) (aux_sym_6944 : auxDef_12274) (aux_sym_8993 : sumDef_91) (vj : sumDef_11) (hy : auxDef_10897) (h_step_12845 : auxDef_6207) (gen : aux_sym_8992) (aux_sym_4440 : auxDef_9806) (aux_sym_8004 : auxDef_1853) (aux_sym_6015 : auxDef_2013)
    (a : auxDef_12445) (u : auxDef_6783) (c : auxDef_13510) (b : auxDef_9856) : AuxNs305 :=
  ⟨(a aux_sym_8993).1 vj, (a aux_sym_8993).2 hy, u sub aux_sym_425 h_step_12845 hy, c aux_sym_7649 ((a aux_sym_8993).1 vj), b aux_sym_4751 sub aux_sym_9054 aux_sym_6944 aux_sym_4440 aux_sym_8004 aux_sym_6015, gen, fun Ω R ι _ _ _ _ _ _ x => h_step_12845 Ω R ι x⟩
end aux_sym_3197
