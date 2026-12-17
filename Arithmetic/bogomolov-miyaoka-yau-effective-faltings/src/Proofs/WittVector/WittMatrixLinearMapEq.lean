import Proofs.Matrix.MatrixZmodPrime10

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058

namespace AuxNs921

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem coeff_eq_lem_90 [DecidableEq ι] (a l : G.AuxStruct196 dep) :
    ((Pi.single a (1 : AuxNs265 p) : G.AuxStruct196 dep → AuxNs265 p) l).coeff 0 = (Pi.single a (1 : aux_sym_1256.aux_sym_7932 p) : G.AuxStruct196 dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]

def aux_sym_4519 (c : ι → aux_sym_1256.aux_sym_7932 p) : (G.AuxStruct196 dep → aux_sym_1256.aux_sym_7932 p) →ₗ[aux_sym_1256.aux_sym_7932 p] (G.AuxStruct196 dep → aux_sym_1256.aux_sym_7932 p) where
  toFun x α := x α + if α.2 then c α.1.aux_sym_73 * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring

theorem linear_map_eq_lem_21 (c : ι → aux_sym_1256.aux_sym_7932 p) : LinearMap.ker (aux_sym_4519 (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [aux_sym_4519] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [aux_sym_4519, hf] using congrFun h (β, true)

end AuxNs921

open AuxNs921 in
theorem aux_lem_2090 : AuxNs921 := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.aux_sym_53 dep y fun α : G.AuxStruct196 dep => Pi.single α (1 : AuxNs265 p)) α l).coeff 0) =
      aux_sym_4519 (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (aux_sym_1256.aux_sym_7932 p) (G.AuxStruct196 dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.aux_sym_53, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, coeff_eq_lem_90] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [aux_sym_4519, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (aux_sym_1256.aux_sym_7932 p) (G.AuxStruct196 dep)).linearIndependent.map'
    (aux_sym_4519 (dep := dep) fun i => (y i).coeff 0) (linear_map_eq_lem_21 _)
  rw [← key] at h
  exact h

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
