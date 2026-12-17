import Proofs.IntermediateField.IntermediateFieldPolyMatrix27
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix aux_sym_6671.L LieModule LieAlgebra
section aux_sym_956
variable {n : ℕ} (L : MatrixSumStruct n)
end aux_sym_956
section Decomp
variable {n : ℕ} (L : MatrixSumStruct n)
variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Decomp
section Roots
open LieAlgebra.IsKilling
variable {n : ℕ} {L : MatrixSumStruct n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Roots
section finrankSubmoduleLinIndepDef_2
open Polynomial
variable {n : ℕ}
end finrankSubmoduleLinIndepDef_2
section Delta
open Polynomial
variable {n : ℕ} (δ : aux_sym_5046 n ℚ)
end Delta
section AuxStruct232
variable {n : ℕ}
end AuxStruct232
section Setup
open Polynomial
variable {n : ℕ} (L : MatrixSumStruct n) (δ : aux_sym_5046 n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))
variable {L δ 𝔱}
end Setup
section auxDef_12235
open Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end auxDef_12235
section AuxNs998
open Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end AuxNs998
section Pos
open Complex
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pos
section Pair
open aux_sym_6671
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pair
section AuxNs5669
open aux_sym_6671
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end AuxNs5669
section Maps
open aux_sym_6671 Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Maps
section AuxNs4657
open aux_sym_6671 Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end AuxNs4657
section h_step_13190
open aux_sym_6671 Polynomial
variable {n : ℕ} {δ : aux_sym_5046 n ℚ} {N : ℕ} {A : aux_sym_5046 n ℤ}
end h_step_13190
section Res
open aux_sym_6671 Polynomial
variable {n : ℕ} {δ : aux_sym_5046 n ℚ} {N : ℕ} {A : aux_sym_5046 n ℤ}
end Res
section h_step_55933
open aux_sym_6671 Polynomial
variable {n : ℕ} {δ : aux_sym_5046 n ℚ} {N : ℕ} {A : aux_sym_5046 n ℤ}
end h_step_55933
section AuxStruct114
open aux_sym_6671
variable {n : ℕ} {L : MatrixSumStruct n} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end AuxStruct114
section aux_sym_3590
open aux_sym_6671 Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end aux_sym_3590
section Main
open aux_sym_6671 Polynomial
theorem aux_lem_7131 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] [aux_sym_1382] : aux_sym_6671.aux_sym_6929.T.polyComplexDef_4 := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, aux_sym_4296, h_step_48150⟩, ⟨hhom, ⟨N, h_step_55487, h_step_30864⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (aux_sym_9261 D.L ℚ).det ≠ 0 := det_ne_zero_lem_7 D.mem
  have aux_sym_7198 : (aux_sym_9261 D.L ℂ).det ≠ 0 := det_ne_zero_lem_7 D.mem
  obtain ⟨aux_sym_6804, aux_sym_6395, A, -, hA, -⟩ := h_step_30864
  have hs : aux_sym_9784.AuxStruct23 D.L δ 𝔱 := ⟨hk, hhom.1, aux_sym_6395, h_step_48150, aux_sym_4296, hsep, hreg, hn⟩
  have hxp : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := aux_sym_9784.aux_sym_35 h_step_48150 hadm.2.2
  have hu : ∀ l ∈ aux_sym_9784.aux_sym_251 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := aux_sym_9784.aux_ne_zero_lem_742 δ hl
    exact aux_sym_9784.aux_lem_548 hs x hxp hfix aux_sym_10642 aux_sym_6589
  have hy : aux_sym_9784.aux_sym_10496 D.L δ 𝔱 := ⟨hs, aux_sym_7198, hu⟩
  obtain ⟨r, hr0, h_step_48368, h_step_1802⟩ := aux_sym_9784.aux_sym_81 hA aux_sym_6804 hsep hn hu
  have aux_sym_8921 : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ aux_sym_9784.aux_sym_251 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => aux_sym_9784.intermediate_field_complex_mem_lem_5 μ h
  have hst : ∀ i, (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map star =
      aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i)) := by
    intro i
    rw [show (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map star =
      (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, aux_sym_9784.eq_of_ring_hom_complex_lem_3 hs _ (aux_sym_9784.mem_of_card_lem i),
      aux_sym_9784.eq_of_card_lem_2 hy]
    rfl
  refine ⟨aux_sym_9784.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos aux_sym_6804 hr0, aux_sym_9784.aux_decl_411 hy D.mem⟩, fun i => ?_, ?_⟩, aux_sym_8921, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((aux_sym_9784.aux_sym_251 δ).card * (aux_sym_9784.aux_sym_251 δ).card) := by exact_mod_cast h_step_48368
    have hd : (aux_sym_9784.aux_sym_251 δ).card ≤ D.n := by rw [aux_sym_9784.poly_card_eq_lem_6 δ hsep]; exact     aux_sym_8921
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((aux_sym_9784.aux_sym_251 δ).card * (aux_sym_9784.aux_sym_251 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨aux_sym_9784.complex_mem_lem_12 _, fun p j => ?_, fun p j => aux_sym_9784.mem_of_subfield_complex_lem_13 _ hK (aux_sym_9784.mem_of_card_lem i) p j, fun j => aux_sym_9784.mem_of_subfield_complex_lem_6 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_step_25440 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_step_25440.mul (h_step_1802 _ (aux_sym_9784.mem_of_card_lem i) p j)
    · have hσ : σ (aux_sym_9784.lam δ i) ∈ aux_sym_9784.AuxNs238 δ := by
        refine Finset.mem_erase.2 ⟨fun h => aux_sym_9784.ne_of_card_lem_7 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact aux_sym_9784.mem_of_ring_hom_lem_34 σ.toRingHom (aux_sym_9784.mem_of_card_lem i)
      obtain ⟨j, hj⟩ := aux_sym_9784.eq_of_complex_lem_783 hσ
      refine ⟨j, ?_⟩
      show (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map σ = aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ j)
      rw [aux_sym_9784.eq_of_ring_hom_complex_lem_3 hs σ (aux_sym_9784.mem_of_card_lem i), ← hj]
  · intro c a ha hz
    exact aux_sym_9784.aux_sym_8744 (aux_sym_9784.R hy) D.mem (fun i => aux_sym_9784.eq_of_card_lem_28 hy i) hst _ (fun i p j => aux_sym_9784.mem_of_subfield_complex_lem_13 _ hK (aux_sym_9784.mem_of_card_lem i) p j) c a ha hz
  · intro χ hχ
    rw [aux_sym_9784.complex_eq_lem_582, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (aux_sym_9784.aux_lem_24421 hA hχ)
end Main
end aux_sym_6671.aux_sym_6929
