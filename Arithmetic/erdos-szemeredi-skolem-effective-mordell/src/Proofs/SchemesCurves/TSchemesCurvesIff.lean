import Proofs.ArtinGalois.TArtinGaloisEq
import Proofs.WittSubspace.TAbelianHeightsNs22
import Proofs.ComplexAnalytic.KAbsNeZero

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
namespace SchemesCurvesNs546

open CoreArithmeticNs1168.K.PolynomialRingsNs1402
variable {τ : RingAut ℂ} {a a' a'' b b' : V (Fin g)} {n : ℕ}

theorem schemes_curves_iff_lem_202 : a ∈ CoreArithmeticNs1946 g ↔ ∃ l, polynomial_rings_ne_zero_of_matrix_abs_lem l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' polynomial_rings_ne_zero_of_matrix_abs_lem fun _ _ => matrix_linear_lt_lem_124 _ _).range.closure_eq a :)

noncomputable def IsIdealAbsExistsPred (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem abs_le_lem_1890 (i) : IsIdealAbsExistsPred g i ∈ CoreArithmeticNs1946 g := by
  rcases i with i | i
  · exact schemes_curves_iff_lem_202.2 ⟨(Pi.single i 1, 0), by rw [complex_analytic_eq_lem_60]; ext j <;> simp [IsIdealAbsExistsPred]⟩
  · exact schemes_curves_iff_lem_202.2 ⟨(0, Pi.single i 1), by rw [complex_analytic_eq_zero_lem_50]; ext j <;> simp [IsIdealAbsExistsPred]⟩

theorem prime_le_lem_8 {G : AddSubgroup (V (Fin g))} (h : ∀ i, IsIdealAbsExistsPred g i ∈ G) : CoreArithmeticNs1946 g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := schemes_curves_iff_lem_202.1 ha
  rw [← (IsIdealAbsExistsPred g).sum_repr (polynomial_rings_ne_zero_of_matrix_abs_lem l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [IsIdealAbsExistsPred, polynomial_rings_ne_zero_of_matrix_abs_lem, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [IsIdealAbsExistsPred, polynomial_rings_ne_zero_of_matrix_abs_lem, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem schemes_curves_iff_lem_194 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    MatrixLinearNs2886 j σ a a' ↔ SchemesCurvesNs36.ArtinGaloisNs1088.map B _ (artin_galois_eq_lem_5448 hσ) (j a) = j a' :=
  ⟨fun k => SchemesCurvesNs36.ArtinGaloisNs1088.ext k, fun k => congrArg SchemesCurvesNs36.ArtinGaloisNs1088.artinGaloisDef_16 k⟩

variable (j) in
def Int (A : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n

noncomputable def artin_galois_le_lem_2234 (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * sym a b) (fun _ _ _ => by rw [matrix_linear_eq_lem_10454, mul_add])
    (fun _ _ _ => by rw [matrix_linear_eq_lem_5380, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [matrix_linear_eq_lem_9632, mul_add])
    fun _ _ _ => by rw [matrix_linear_eq_lem_7888, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem schemes_curves_eq_lem_3852 {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • IsIdealAbsExistsPred g i) (m • IsIdealAbsExistsPred g i') = A' (m • IsIdealAbsExistsPred g i) (m • IsIdealAbsExistsPred g i')) : A = A' :=
  LinearMap.ext_basis (IsIdealAbsExistsPred g) (IsIdealAbsExistsPred g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end SchemesCurvesNs546

end SchemesCurvesNs286.T
