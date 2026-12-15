import Proofs.ArtinGalois.ArtinGaloisNs928MvpolyPolyTot
import Proofs.ArtinGalois.ArtinGaloisNs928Integral
import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs928
open IntermediateField PolynomialRingsNs ArtinGaloisNs3042 UniformBounds GT Set
open Classical in
def core_arithmetic_le_lem_90 (Ω : Type) {R ι : Type} [Field Ω] [Field R] [Algebra Ω R] (J : Set ι) (x : ι → R) : PolynomialRingsNs654 Ω R := fun _ _ _ _ e O => if ∀ i, MatrixLinearNs2764 J O.valuation (e i ∘ x) then 1 else 0
def IsPolynomialRingsEqPred1216 (q : ∀ (Ω R ι : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι], Set ι → (ι → R) → Prop) : Prop :=
  MatrixLinearStruct36 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → IsPolynomialRingsExistsPred52 Ω J x → q Ω R ι J x
def IsArtinGaloisIffPred60 : Prop := IsArtinGaloisLePred52 fun Ω R _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), ∀ m > 0, ∀ g, Log2 D J x m ![1] g ↔ MatrixLinearNs556 D (core_arithmetic_le_lem_90 Ω J x).mvpoly_poly_eq_lem m (fun _ => 1) g
def IsArtinGaloisEqPred230 : Prop := IsPolynomialRingsEqPred1216 fun Ω R _ _ _ _ _ J x => ∀ n y (D : Fin n → Derivation Ω R R), ConvexMeasureNs240 y D → CoreArithmeticNs1276 D (core_arithmetic_le_lem_90 Ω J x).mvpoly_poly_eq_lem
def IsValExistsPred42 : Prop := IsArtinGaloisLePred52 fun Ω R _ _ _ n _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → ∀ m > 0, ∀ g, MatrixLinearNs556 D (core_arithmetic_le_lem_90 Ω J x).mvpoly_poly_eq_lem m (fun _ => 1) g → IsPolynomialRingsEqPred564 D m g →
  ∃ (U : Finset (Fin n → R)) (T : Finset Ω), ∀ O : ValuationSubring R, ∃ u ∈ U, O.valuation g ≤ UniformBounds.ht (fun c : T => algebraMap Ω R c) O * O.valuation (IsInfPlaceFinPlaceExistsPred4 D u) ^ m ∧
    ((∀ c ∈ T, algebraMap Ω R c ∈ O) → MatrixLinearNs2764 J O.valuation x → ∀ j, O.valuation (u j) = 1)
def IsCoreArithmeticLtPred76 : Prop := IsPolynomialRingsEqPred1216 fun Ω R _ _ _ _ _ J x => ∀ [Algebra DynamicalSetting.ArtinGaloisStruct462 Ω] [Algebra DynamicalSetting.ArtinGaloisStruct462 R] [IsScalarTower DynamicalSetting.ArtinGaloisStruct462 Ω R] q (t : Fin q → Ω) n y (D : Fin n → Derivation Ω R R),
  ArtinGaloisNs DynamicalSetting.ArtinGaloisStruct462 Ω → IsTranscendenceBasis DynamicalSetting.ArtinGaloisStruct462 t → ConvexMeasureNs240 y D → CoreArithmeticNs184 Ω R → WittSubspaceNs1120 DynamicalSetting.ArtinGaloisStruct462 (core_arithmetic_le_lem_90 Ω J x) t y D
def IsArtinGaloisExistsPred442 : Prop := IsPolynomialRingsEqPred1216 fun Ω R ι _ _ _ _ J x => ∀ [Algebra DynamicalSetting.ArtinGaloisStruct462 Ω], CoreArithmeticNs184 Ω R → ∀ S : Finset Ω, ∃ (Ω₀ R₀ : Type) (_ : Field Ω₀) (_ : Field R₀) (_ : Algebra DynamicalSetting.ArtinGaloisStruct462 Ω₀)
  (_ : Algebra Ω₀ Ω) (_ : Algebra Ω₀ R₀) (_ : Algebra Ω₀ R) (_ : IsScalarTower DynamicalSetting.ArtinGaloisStruct462 Ω₀ Ω) (_ : IsScalarTower Ω₀ Ω R) (j : R₀ →ₐ[Ω₀] R) (x₀ : ι → R₀),
    ArtinGaloisNs DynamicalSetting.ArtinGaloisStruct462 Ω₀ ∧ (S : Set Ω) ⊆ range (algebraMap Ω₀ Ω) ∧ WittSubspaceNs64 Ω j ∧ CoreArithmeticNs184 Ω₀ R₀ ∧ j ∘ x₀ = x ∧ IsPolynomialRingsExistsPred52 Ω₀ J x₀
def IsArtinGaloisExistsPred302 : Prop := IsPolynomialRingsEqPred1216 fun Ω R _ _ _ _ _ J x => Nonempty (DynamicalSetting.ArtinGaloisStruct462 →+* Ω) → CoreArithmeticNs184 Ω R → ∀ S : Finset Ω, ∃ (r : ℕ) (ψ : Fin r → R) (m c : ℕ) (T : Finset Ω), IsArtinGaloisExistsPred242 Ω ψ ∧
  ∀ (Λ L : Type) [Fintype Λ] [Field L] [Algebra Ω L] (e : Λ × Fin r → R →ₐ[Ω] L), MatrixLinearDefsNs2 e → IsPolynomialRingsEqPred1054 fun F M _ _ _ => ∀ α : L →+* M, (∃ s ∈ S, Transcendental F (α (algebraMap Ω L s))) →
    (∀ v : Place F M, (∀ s ∈ S, v.ArtinGaloisNs3068 (α (algebraMap Ω L s)) 0) → ∀ i, MatrixLinearNs2764 J v.val (α ∘ e i ∘ x)) → ∃ g ≠ (0 : M), ∀ (π : Equiv.Perm (Λ × Fin r)) (v : Place F M),
      v.ArtinGaloisNs3068 (g * α (matrix_linear_le_of_matrix_lem_2 ψ (e ∘ π))) (m * v.artin_galois_ne_zero_lem_402 (deriv_sum_eq_of_coeff_lem F M) + c * ∑ t ∈ T, min (v.nat_deg_exists_lem (α (algebraMap Ω L t))) 0)
def IsArtinGaloisLePred130 : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => IsPolynomialRingsEqPred1054 fun F M _ _ _ => ∀ j : E →+* M, (∀ c, j (algebraMap k E c) ∈ range (algebraMap F M)) → adjoin F (range j) = ⊤ →
  genus F M ≤ genus k E ∧ ∀ a, deg_ne_lem F (j a) ≤ deg_ne_lem k a
def ArtinGaloisStruct224 : Prop := MatrixLinearStruct36 fun k Ω _ _ _ => IsAlgClosed k → ArtinGaloisNs k Ω → ∃ (q : ℕ) (t : Fin q → Ω) (N : Fin q → Set Ω), (⋂ i, N i) ⊆ range (algebraMap k Ω) ∧ ∀ i,
  ∃ (F E : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field E) (_ : Algebra F E) (_ : MatrixLinearNs232 F E) (_ : Algebra Ω E),
    Transcendental F (algebraMap Ω E (t i)) ∧ range (algebraMap k Ω) ⊆ N i ∧ N i = algebraMap Ω E ⁻¹' range (algebraMap F E)
def CoreArithmeticNs156 {k E ι : Type} [Field k] [Field E] [Algebra k E] [Fintype ι] (U : Submodule k E) (J : Set ι) (y : ι → E) : Prop :=
  ∀ i, ∃ a : ι → E, (∀ j, a j ∈ U ∧ (j ∉ J → a j = 0)) ∧ y i = ∑ j, a j * y j
def IsSubmoduleExistsPred104 : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => ∀ (Y : Finset E) (C : ℕ), (∃ t ∈ Y, Transcendental k t) → ∃ U : Submodule k E, U.FG ∧ (∀ a ∈ U, IsIntegral (Algebra.adjoin k (Y : Set E)) a) ∧
  (∀ w, deg_ne_lem k w ≤ C → WittSubspaceNs42 U w) ∧ ∀ (ι : Type) [Fintype ι] (J : Set ι) (y : ι → E), PolynomialRingsNs.ht k y ≤ C → (∃ j ∈ J, y j ≠ 0) →
    (∀ v : Place k E, (∀ t ∈ Y, v.ArtinGaloisNs3068 t 0) → MatrixLinearNs2764 J v.val y) → CoreArithmeticNs156 U J y
def IsSubmoduleExistsPred26 : Prop := IsPolynomialRingsEqPred1054 fun k E _ _ _ => ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] [Algebra Ω E] (Y : Finset L) (U : Submodule k E) (p : Finset L → L → E),
  adjoin Ω (Y : Set L) = ⊤ → U.FG → (∀ G, ArtinGaloisNs1088 Ω G (p G) ∧ ∀ y ∈ Y, WittSubspaceNs42 U (p G y)) → ∃ (F M : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field M) (_ : Algebra F M)
    (_ : MatrixLinearNs232 F M) (j : E →+* M) (α : L →+* M), j ⁻¹' range (algebraMap F M) = range (algebraMap k E) ∧ adjoin F (range j) = ⊤ ∧ (∀ c, α (algebraMap Ω L c) = j (algebraMap Ω E c)) ∧
      (∀ a, α a ∈ range (algebraMap F M) → ∃ G, p G a ∈ range (algebraMap k E)) ∧
      ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → L), (∀ G, CoreArithmeticNs156 U J (p G ∘ x)) → CoreArithmeticNs156 (Submodule.span F (j '' U)) J (α ∘ x)
def LinearRecurrenceNs12 (Ω : Type) {R κ : Type} [Field Ω] [Field R] [Algebra Ω R] (y : κ → R) (Q : (κ → Ω) → Prop) : Prop := ∀ G : Finset R, ∃ p : R → Ω, ArtinGaloisNs1088 Ω G p ∧ Q (p ∘ y)
def IsArtinGaloisExistsPred568 : Prop := IsMatrixLinearEqPred658 fun Ω R L I _ _ _ _ _ _ _ e => ∀ (κ : Type) [Fintype κ] (y : κ → R) Q, LinearRecurrenceNs12 Ω y Q → ∀ (G' : Finset L) (z : I), ∃ (q : I → R → Ω) (G : Finset R),
  (∀ i, Q (q i ∘ y)) ∧ ∀ p, ArtinGaloisNs1088 Ω G p → ∃ p' : L → Ω, ArtinGaloisNs1088 Ω G' p' ∧ ∀ i n, p' (e i (y n)) = Function.update q z p i (y n)
def IsArtinGaloisExistsPred466 (k Ω : Type) {R ι : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (x : ι → R) (Q : (ι → Ω) → Prop) : Prop :=
  ∃ (r : ℕ) (ψ : Fin r → R), IsArtinGaloisExistsPred242 Ω ψ ∧ IsMatrixLinearPropPred30 k Ω R (Fin 4 × Fin r) fun L _ _ _ _ e => ∀ π : Equiv.Perm (Fin 4 × Fin r), ∃ G : Finset L,
    ∀ p : L → Ω, ArtinGaloisNs1088 Ω G p → (∀ i, Q (p ∘ e i ∘ x)) → p (matrix_linear_le_of_matrix_lem_2 ψ (e ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ e) ∈ range (algebraMap k Ω)
def IsArtinGaloisExistsPred550 : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ArtinGaloisNs k Ω → CoreArithmeticNs184 Ω R → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
  (∃ j ∈ J, x j ≠ 0) → IsPolynomialRingsExistsPred52 Ω J x → IsArtinGaloisExistsPred466 k Ω x (Integral k b J)
def IsCardEqZeroPred2 : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => ArtinGaloisNs Ω R → ∀ (ι : Type) [Fintype ι] (x : ι → R) Q, LinearRecurrenceNs12 Ω x Q → CoreArithmeticNs184 Ω R ∧ (IsArtinGaloisExistsPred466 k Ω x Q → ∃ K : IntermediateField k R,
  K.FG ∧ WittSubspaceNs64 Ω K.val ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, ArtinGaloisNs1088 Ω G p → Q (p ∘ x) → p a ∈ range (algebraMap k Ω))
theorem artin_galois_eq_lem_4482 (matrixLinearDef_1328 : IsArtinGaloisExistsPred550) (IsAbelianHeightsLePred24 : IsCardEqZeroPred2) : IntegralPoints := fun k Ω R _ _ _ _ _ _ _ _ c f ι β _ _ J x b h l d => by
  obtain ⟨g, H⟩ := IsAbelianHeightsLePred24 k Ω R (let ⟨_, _, _, _, _, a, _⟩ := l; a.1) ι x _ d
  obtain ⟨K, a, e, q⟩ := H (matrixLinearDef_1328 k Ω R c f g ι β J x b h l)
  exact ⟨K, a, by simpa using e.1, e.2, q⟩
end ArtinGaloisNs928
