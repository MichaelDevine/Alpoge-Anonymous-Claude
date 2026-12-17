import Proofs.Complex.ComplexFinsetCard3
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 Matrix MvPolynomial
open AuxNs6498 (aux_sym_10430 aux_sym_3395 aux_decl_38 aux_sym_79)
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def subgroupListProdDef_2 : Prop := auxDef_2177 fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E ∧ aux_sym_4881 m R m g) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ j, ∀ f ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0
def detCoprimeFinsetDef : Prop := ∀ (D : AuxStruct54) c R, aux_sym_2788 D R → c ∈ D.X → auxDef_6426 ℝ R c → ∃ s : Finset (aux_sym_5527 D.n), s.card ≤ F R ∧ (∀ a ∈ s, a ∈ D.aux_sym_5807 3 ∧ aux_sym_4990 (F R) a) ∧
  aux_sym_10112 (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → aux_sym_10430 D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * aux_decl_38 g⁻¹ * aux_decl_38 (aux_sym_3395 a.1) * D.pm c +
    (1 - D.pm c) * aux_decl_38 g⁻¹ * aux_decl_38 (aux_sym_3395 a.1) * (1 - D.pm c)).det = 1
def mvpolyPolyAlgHomDef_27 : Prop := auxDef_2177 fun T m R => ∀ (x : Fin (T.n + 1) → T.R) f, (∀ b, AuxNs367 m R (x b)) → AlgebraicIndependent aux_sym_4014 x →
  (∀ i, IsIntegral (Algebra.adjoin aux_sym_4014 (Set.range x)) (m.z i)) → AuxNs367 m R f → ∃ q : Polynomial (MvPolynomial (Fin (T.n + 1)) aux_sym_4014),
    q.Monic ∧ Irreducible q ∧ q.natDegree ≤ F R ∧ (∀ i, AuxNs30 (F R) (q.coeff i)) ∧ q.eval₂ (aeval x : _ →ₐ[aux_sym_4014] T.R) f = 0
def auxDef_7560 : Prop := auxDef_2177 fun T m R => ∀ f, AuxNs367 m R f → (T.aux_sym_9676 f).natDegree ≤ R ∧ (∀ j, AuxNs367 m (F R) ((T.aux_sym_9676 f).coeff j)) ∧
  (f ∈ T.aux_sym_35 m.Γ → ∃ P : MvPolynomial m.κ aux_sym_4014, AuxNs30 (F R) P ∧ f = aeval m.z P ∧ ∀ j, T.aux_sym_235 j f → P.IsHomogeneous j)
def complexCardDef : Prop := auxDef_2177 fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R) (ξ : T.X), ∀ j ≤ R, Fintype.card ι ≤ R → AuxStruct27 ξ →
  (∀ i, u i ∈ T.aux_sym_35 m.Γ ∧ T.aux_sym_235 j (u i) ∧ ∀ l, aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (T.ev ξ (u i) / T.ev ξ (u l))) → (∀ x, ∃ i, T.ev x (u i) ≠ 0) →
    ∃ c : aux_sym_4014, c ≠ 0 ∧ ∀ i, aux_sym_5458 m (F R) (c • u i)
def auxDef_12263 : Prop := ∀ (D : AuxStruct54) M R y, aux_sym_2788 D R → AuxNs34 M R → D.aux_sym_3590 y → auxDef_6426 ℝ R y → ∀ i j, aux_sym_1701 (F R) ((S.C D).θ M y i / (S.C D).θ M y j)

end aux_sym_4729.M
