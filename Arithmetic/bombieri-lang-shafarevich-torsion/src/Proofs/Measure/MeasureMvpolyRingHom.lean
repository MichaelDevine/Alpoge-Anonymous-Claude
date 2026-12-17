import Proofs.Measure.MeasurableMeasureIntegralDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open AuxNs5946
def aux_sym_5531 {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → aux_sym_10149 d) (z : ∀ i, (C i).κ → Ω) : Set (aux_sym_360 (Σ i, (C i).κ)) :=
  {P | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
def aux_sym_6047 {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → aux_sym_10149 d) (n : ℕ) (z : ∀ i, (C i).κ → Ω) (i : I) : (C i).κ → Ω := (fun w k => aeval w ((C i).F k))^[n] (z i)
def aux_sym_7561 : Prop := ∀ (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → aux_sym_10149 d) (o : ∀ i, (C i).κ) (g : aux_sym_360 (Σ i, (C i).κ)), ∃ (g' : aux_sym_360 (Σ i, (C i).κ)) (m : I → ℕ),
  g'.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m ∧ ∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i (o i) ≠ 0) →
    aeval (fun k : Σ i, (C i).κ => z k.1 k.2) g' = aeval (fun k : Σ i, (C i).κ => z k.1 k.2 / z k.1 (o k.1)) g * ∏ i, z i (o i) ^ m i
def algHomComplexDef_3 : Prop := auxDef_1665 fun A I Ω _ _ _ _ C y => (∀ (I' : Type) [Fintype I'] (f : I' → I), aux_sym_270 A C y → aux_sym_270 A (C ∘ f) fun i => y (f i)) ∧
  (∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i ≠ 0) → aux_sym_5531 C z = aux_sym_5531 C y → aux_sym_270 A C y → aux_sym_270 A C z) ∧ (∀ i, aux_sym_270 A C y ↔ aux_sym_270 A C (Function.update y i (aux_sym_6047 C 1 y i))) ∧
  ∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (aux_sym_270 A C y ↔ ∀ i, (C i).AuxStruct28 (x i))
def complexIUnionDef : Prop := auxDef_1665 fun A I _ _ _ _ _ C y => let aux_sym_10453 := fun S : Set I => aux_sym_270 A (fun i : S => C i) fun i => y i; let R := fun S : Set I => ⋃ i ∈ S, aux_sym_10583.aux_sym_138 (y i)
  ∀ S T, aux_sym_10453 S → aux_sym_10453 T → (aux_sym_9507 (R (S ∩ T)) (R S) ∨ aux_sym_10583.aux_sym_79 ℂ (R (S ∪ T)) = aux_sym_10583.aux_sym_79 ℂ (R S) + aux_sym_10583.aux_sym_79 ℂ (R T)) → aux_sym_10453 (S ∪ T)
def auxDef_8417 : Prop := auxDef_1665 fun A _ _ _ _ _ _ C y => ∀ n > 0, aux_sym_5531 C (aux_sym_6047 C n y) = aux_sym_5531 C y → aux_sym_270 A C y
def iUnionIInterDef : Prop := auxDef_1665 fun A I Ω _ _ _ _ C y => ∀ (S : Set I) (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, aux_sym_5531 C (aux_sym_6047 C (a + n) y) = aux_sym_5531 C z) →
  aux_sym_9507 (⋃ i ∈ S, aux_sym_10583.aux_sym_138 (z i)) (⋃ i, aux_sym_10583.aux_sym_138 (z i)) → (aux_sym_270 A (fun i : S => C i) fun i => y i) → aux_sym_270 A C y
theorem aux_lem_25489 (a : algHomComplexDef_3) (b : complexIUnionDef) (c : auxDef_8417) (e : iUnionIInterDef) : algHomComplexAevalDef := fun A I Ω _ _ _ d C y h k =>
  have a := a A I Ω d C y h k
  ⟨a.1, a.2.1, a.2.2.1, fun S T s t u => b A I Ω d C y h k S T s t (.inl u), fun S T s t u => b A I Ω d C y h k S T s t (.inr u), a.2.2.2,
    c A I Ω d C y h k, e A I Ω d C y h k⟩
def auxDef_6276 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (j : k →+* ℂ) N d (f : AuxNs1847 k N d) Y, AuxNs4790 Y → ∃ (f' : AuxNs1847 ℂ N d) (Y' : Set (Fin (N + 1) → ℂ)),
  (∀ x, f'.aux_sym_387 (j ∘ x) = j ∘ f.aux_sym_387 x) ∧ AuxNs4790 Y' ∧ (∀ P, auxDef_7163 P Y → auxDef_7163 ((j ∘ ·) '' P) Y') ∧ (auxDef_7163 f'.aux_decl_996 Y' → auxDef_7163 f.aux_decl_996 Y)
def auxDef_3709 : Prop := auxDef_6276 → auxDef_6280
end aux_sym_10601.A
