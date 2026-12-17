import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule15
import Proofs.IntermediateField.IntermediateFieldAlgHomFinset
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly19

set_option autoImplicit false
noncomputable section
namespace aux_sym_3197
open IntermediateField AuxNs aux_sym_10583 aux_sym_9017 GT Set
open Classical in
def aux_sym_255 (Ω : Type) {R ι : Type} [Field Ω] [Field R] [Algebra Ω R] (J : Set ι) (x : ι → R) : aux_sym_2916 Ω R := fun _ _ _ _ e O => if ∀ i, aux_sym_10349 J O.valuation (e i ∘ x) then 1 else 0
def auxDef_10322 (q : ∀ (Ω R ι : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι], Set ι → (ι → R) → Prop) : Prop :=
  auxDef_959 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → derivationDef_12 Ω J x → q Ω R ι J x
def auxDef_6510 : Prop := auxDef_4789 fun Ω R _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), ∀ m > 0, ∀ g, AuxNs376 D J x m ![1] g ↔ aux_sym_1905 D (aux_sym_255 Ω J x).aux_sym_62 m (fun _ => 1) g
def derivationDef_17 : Prop := auxDef_10322 fun Ω R _ _ _ _ _ J x => ∀ n y (D : Fin n → Derivation Ω R R), AuxNs985 y D → aux_sym_3305 D (aux_sym_255 Ω J x).aux_sym_62
def algHomFinsetDef_6 : Prop := auxDef_4789 fun Ω R _ _ _ n _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → ∀ m > 0, ∀ g, aux_sym_1905 D (aux_sym_255 Ω J x).aux_sym_62 m (fun _ => 1) g → derivationDef_50 D m g →
  ∃ (U : Finset (Fin n → R)) (T : Finset Ω), ∀ O : ValuationSubring R, ∃ u ∈ U, O.valuation g ≤ aux_sym_9017.ht (fun c : T => algebraMap Ω R c) O * O.valuation (auxDef_7729 D u) ^ m ∧
    ((∀ c ∈ T, algebraMap Ω R c ∈ O) → aux_sym_10349 J O.valuation x → ∀ j, O.valuation (u j) = 1)
def auxDef_11178 : Prop := auxDef_10322 fun Ω R _ _ _ _ _ J x => ∀ [Algebra AuxNs5946.aux_sym_7787 Ω] [Algebra AuxNs5946.aux_sym_7787 R] [IsScalarTower AuxNs5946.aux_sym_7787 Ω R] q (t : Fin q → Ω) n y (D : Fin n → Derivation Ω R R),
  AuxNs15 AuxNs5946.aux_sym_7787 Ω → IsTranscendenceBasis AuxNs5946.aux_sym_7787 t → AuxNs985 y D → AuxNs360 Ω R → aux_sym_10109 AuxNs5946.aux_sym_7787 (aux_sym_255 Ω J x) t y D
def algHomFinsetDef_16 : Prop := auxDef_10322 fun Ω R ι _ _ _ _ J x => ∀ [Algebra AuxNs5946.aux_sym_7787 Ω], AuxNs360 Ω R → ∀ S : Finset Ω, ∃ (Ω₀ R₀ : Type) (_ : Field Ω₀) (_ : Field R₀) (_ : Algebra AuxNs5946.aux_sym_7787 Ω₀)
  (_ : Algebra Ω₀ Ω) (_ : Algebra Ω₀ R₀) (_ : Algebra Ω₀ R) (_ : IsScalarTower AuxNs5946.aux_sym_7787 Ω₀ Ω) (_ : IsScalarTower Ω₀ Ω R) (j : R₀ →ₐ[Ω₀] R) (x₀ : ι → R₀),
    AuxNs15 AuxNs5946.aux_sym_7787 Ω₀ ∧ (S : Set Ω) ⊆ range (algebraMap Ω₀ Ω) ∧ aux_sym_311 Ω j ∧ AuxNs360 Ω₀ R₀ ∧ j ∘ x₀ = x ∧ derivationDef_12 Ω₀ J x₀
def ringHomAlgHomFinsetDef_2 : Prop := auxDef_10322 fun Ω R _ _ _ _ _ J x => Nonempty (AuxNs5946.aux_sym_7787 →+* Ω) → AuxNs360 Ω R → ∀ S : Finset Ω, ∃ (r : ℕ) (ψ : Fin r → R) (m c : ℕ) (T : Finset Ω), auxDef_6619 Ω ψ ∧
  ∀ (Λ L : Type) [Fintype Λ] [Field L] [Algebra Ω L] (e : Λ × Fin r → R →ₐ[Ω] L), AuxNs216 e → auxDef_9058 fun F M _ _ _ => ∀ α : L →+* M, (∃ s ∈ S, Transcendental F (α (algebraMap Ω L s))) →
    (∀ v : aux_sym_9762 F M, (∀ s ∈ S, v.aux_sym_10637 (α (algebraMap Ω L s)) 0) → ∀ i, aux_sym_10349 J v.val (α ∘ e i ∘ x)) → ∃ g ≠ (0 : M), ∀ (π : Equiv.Perm (Λ × Fin r)) (v : aux_sym_9762 F M),
      v.aux_sym_10637 (g * α (aux_sym_1028 ψ (e ∘ π))) (m * v.derivation_aux (aux_sym_1508 F M) + c * ∑ t ∈ T, min (v.aux_sym_61 (α (algebraMap Ω L t))) 0)
def ringHomAlgHomDef_55 : Prop := auxDef_9058 fun k E _ _ _ => auxDef_9058 fun F M _ _ _ => ∀ j : E →+* M, (∀ c, j (algebraMap k E c) ∈ range (algebraMap F M)) → adjoin F (range j) = ⊤ →
  aux_sym_2928 F M ≤ aux_sym_2928 k E ∧ ∀ a, aux_sym_377 F (j a) ≤ aux_sym_377 k a
def auxDef_4593 : Prop := auxDef_959 fun k Ω _ _ _ => IsAlgClosed k → AuxNs15 k Ω → ∃ (q : ℕ) (t : Fin q → Ω) (N : Fin q → Set Ω), (⋂ i, N i) ⊆ range (algebraMap k Ω) ∧ ∀ i,
  ∃ (F E : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field E) (_ : Algebra F E) (_ : AuxNs699 F E) (_ : Algebra Ω E),
    Transcendental F (algebraMap Ω E (t i)) ∧ range (algebraMap k Ω) ⊆ N i ∧ N i = algebraMap Ω E ⁻¹' range (algebraMap F E)
def AuxNs306 {k E ι : Type} [Field k] [Field E] [Algebra k E] [Fintype ι] (U : Submodule k E) (J : Set ι) (y : ι → E) : Prop :=
  ∀ i, ∃ a : ι → E, (∀ j, a j ∈ U ∧ (j ∉ J → a j = 0)) ∧ y i = ∑ j, a j * y j
def auxDef_12123 : Prop := auxDef_9058 fun k E _ _ _ => ∀ (Y : Finset E) (C : ℕ), (∃ t ∈ Y, Transcendental k t) → ∃ U : Submodule k E, U.FG ∧ (∀ a ∈ U, IsIntegral (Algebra.adjoin k (Y : Set E)) a) ∧
  (∀ w, aux_sym_377 k w ≤ C → AuxNs243 U w) ∧ ∀ (ι : Type) [Fintype ι] (J : Set ι) (y : ι → E), AuxNs.ht k y ≤ C → (∃ j ∈ J, y j ≠ 0) →
    (∀ v : aux_sym_9762 k E, (∀ t ∈ Y, v.aux_sym_10637 t 0) → aux_sym_10349 J v.val y) → AuxNs306 U J y
def submoduleRingHomAlgHomDef : Prop := auxDef_9058 fun k E _ _ _ => ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] [Algebra Ω E] (Y : Finset L) (U : Submodule k E) (p : Finset L → L → E),
  adjoin Ω (Y : Set L) = ⊤ → U.FG → (∀ G, aux_sym_3628 Ω G (p G) ∧ ∀ y ∈ Y, AuxNs243 U (p G y)) → ∃ (F M : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field M) (_ : Algebra F M)
    (_ : AuxNs699 F M) (j : E →+* M) (α : L →+* M), j ⁻¹' range (algebraMap F M) = range (algebraMap k E) ∧ adjoin F (range j) = ⊤ ∧ (∀ c, α (algebraMap Ω L c) = j (algebraMap Ω E c)) ∧
      (∀ a, α a ∈ range (algebraMap F M) → ∃ G, p G a ∈ range (algebraMap k E)) ∧
      ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → L), (∀ G, AuxNs306 U J (p G ∘ x)) → AuxNs306 (Submodule.span F (j '' U)) J (α ∘ x)
def AuxNs534 (Ω : Type) {R κ : Type} [Field Ω] [Field R] [Algebra Ω R] (y : κ → R) (Q : (κ → Ω) → Prop) : Prop := ∀ G : Finset R, ∃ p : R → Ω, aux_sym_3628 Ω G p ∧ Q (p ∘ y)
def auxDef_13684 : Prop := auxDef_5044 fun Ω R L I _ _ _ _ _ _ _ e => ∀ (κ : Type) [Fintype κ] (y : κ → R) Q, AuxNs534 Ω y Q → ∀ (G' : Finset L) (z : I), ∃ (q : I → R → Ω) (G : Finset R),
  (∀ i, Q (q i ∘ y)) ∧ ∀ p, aux_sym_3628 Ω G p → ∃ p' : L → Ω, aux_sym_3628 Ω G' p' ∧ ∀ i n, p' (e i (y n)) = Function.update q z p i (y n)
def aux_sym_9040 (k Ω : Type) {R ι : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (x : ι → R) (Q : (ι → Ω) → Prop) : Prop :=
  ∃ (r : ℕ) (ψ : Fin r → R), auxDef_6619 Ω ψ ∧ auxDef_3532 k Ω R (Fin 4 × Fin r) fun L _ _ _ _ e => ∀ π : Equiv.Perm (Fin 4 × Fin r), ∃ G : Finset L,
    ∀ p : L → Ω, aux_sym_3628 Ω G p → (∀ i, Q (p ∘ e i ∘ x)) → p (aux_sym_1028 ψ (e ∘ π) / aux_sym_1028 ψ e) ∈ range (algebraMap k Ω)
def aux_sym_10361 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → AuxNs15 k Ω → AuxNs360 Ω R → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
  (∃ j ∈ J, x j ≠ 0) → derivationDef_12 Ω J x → aux_sym_9040 k Ω x (Integral k b J)
def auxDef_5086 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => AuxNs15 Ω R → ∀ (ι : Type) [Fintype ι] (x : ι → R) Q, AuxNs534 Ω x Q → AuxNs360 Ω R ∧ (aux_sym_9040 k Ω x Q → ∃ K : IntermediateField k R,
  K.FG ∧ aux_sym_311 Ω K.val ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, aux_sym_3628 Ω G p → Q (p ∘ x) → p a ∈ range (algebraMap k Ω))
theorem aux_lem_14515 (aux_sym_9032 : aux_sym_10361) (aux_sym_2745 : auxDef_5086) : AuxNs4750 := fun k Ω R _ _ _ _ _ _ _ _ c f ι β _ _ J x b h l d => by
  obtain ⟨g, H⟩ := aux_sym_2745 k Ω R (let ⟨_, _, _, _, _, a, _⟩ := l; a.1) ι x _ d
  obtain ⟨K, a, e, q⟩ := H (aux_sym_9032 k Ω R c f g ι β J x b h l)
  exact ⟨K, a, by simpa using e.1, e.2, q⟩
end aux_sym_3197
