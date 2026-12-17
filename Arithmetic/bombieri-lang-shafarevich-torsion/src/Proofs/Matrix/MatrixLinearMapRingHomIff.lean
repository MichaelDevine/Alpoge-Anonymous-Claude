import Proofs.Galois.GaloisMatrixRingHomEq2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule26
import Proofs.Matrix.MatrixLinearMapComplexNeZero

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}
namespace MatrixLinearMapNs2

open AuxNs2092.K.aux_sym_6445
variable {τ : RingAut ℂ} {a a' a'' b b' : V (Fin g)} {n : ℕ}

theorem aux_sym_9014 : a ∈ aux_sym_5109 g ↔ ∃ l, aux_sym_5846 l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' aux_sym_5846 fun _ _ => aux_lem_8507 _ _).range.closure_eq a :)

noncomputable def aux_sym_151 (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem aux_mem_lem_2119 (i) : aux_sym_151 g i ∈ aux_sym_5109 g := by
  rcases i with i | i
  · exact aux_sym_9014.2 ⟨(Pi.single i 1, 0), by rw [aux_eq_lem_1092]; ext j <;> simp [aux_sym_151]⟩
  · exact aux_sym_9014.2 ⟨(0, Pi.single i 1), by rw [aux_eq_lem_9316]; ext j <;> simp [aux_sym_151]⟩

theorem aux_le_lem_1743 {G : AddSubgroup (V (Fin g))} (h : ∀ i, aux_sym_151 g i ∈ G) : aux_sym_5109 g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := aux_sym_9014.1 ha
  rw [← (aux_sym_151 g).sum_repr (aux_sym_5846 l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [aux_sym_151, aux_sym_5846, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [aux_sym_151, aux_sym_5846, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem aux_iff_lem_1647 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    aux_sym_10920 j σ a a' ↔ AuxNs372.aux_sym_3628.map B _ (ring_hom_alg_hom_eq_lem_28 hσ) (j a) = j a' :=
  ⟨fun k => AuxNs372.aux_sym_3628.ext k, fun k => congrArg AuxNs372.aux_sym_3628.aux_decl_92 k⟩

variable (j) in
def Int (A : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n

noncomputable def aux_sym_6682 (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * sym a b) (fun _ _ _ => by rw [aux_eq_lem_12285, mul_add])
    (fun _ _ _ => by rw [aux_eq_lem_6377, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [aux_eq_lem_11325, mul_add])
    fun _ _ _ => by rw [aux_eq_lem_9227, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem aux_eq_lem_15675 {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • aux_sym_151 g i) (m • aux_sym_151 g i') = A' (m • aux_sym_151 g i) (m • aux_sym_151 g i')) : A = A' :=
  LinearMap.ext_basis (aux_sym_151 g) (aux_sym_151 g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end MatrixLinearMapNs2

end aux_sym_2950.T
