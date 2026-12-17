import Proofs.MvPolynomial.MvpolyPolyMatrixLe3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.T
open aux_sym_10004.K
open AuxNs (aux_sym_7787)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (auxDef_270 K N)}

theorem mvpoly_eq_of_ring_hom_lem_11 {σ : K →+* aux_sym_7787} (C : aux_sym_5591 σ m) {G : Fin 3 → AuxNs223 aux_sym_7787 1} (h : ∀ i, (G i).IsHomogeneous m)
    (c : ∀ i j, map σ (C.ι i) * G j = map σ (C.ι j) * G i) : ∃ t : aux_sym_7787, ∀ i, G i = MvPolynomial.C t * map σ (C.ι i) := by
  obtain ⟨n, q, aux_sym_1323, aux_sym_1492⟩ := AuxNs.aux_lem_346 _ m (fun i => (C.hom.1 i).map σ) fun y a => C.aux_sym_5360 y fun i =>
    (eval_map _ _ _).symm.trans (a i)
  have a : ∀ i j, MvPolynomial.X i ^ (n + m) * G j = (∑ l, q i l * G l) * map σ (C.ι j) := fun i j => by
    rw [← aux_sym_1492, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ := aux_lem_24133 C 0 0
  obtain ⟨t, ht⟩ := (aux_sym_328.aux_sym_9569 aux_sym_7787 1 (n + m)).aux_lem_538 (G := fun i => ∑ l, q i l * G l)
    (fun i => IsHomogeneous.sum _ _ _ fun l _ => (aux_sym_1323 i l).mul (h l)) fun i l => mul_right_cancel₀
      (show map σ (C.ι j) ≠ 0 by simpa using hj) (by rw [mul_assoc, mul_assoc, ← a, ← a]; exact mul_left_comm _ _ _)
  exact ⟨t, fun i => mul_left_cancel₀ (pow_ne_zero (n + m) (X_ne_zero 0)) (by
    rw [a, ht, ← mul_assoc, mul_comm _ (MvPolynomial.C t)]; rfl)⟩
theorem eq_of_ring_hom_lem_301 (s : K →+* L) (μ) : map s (aux_sym_6281 K N m μ) = aux_sym_6281 L N m μ := by unfold aux_sym_6281; split_ifs <;> simp
abbrev aux_sym_6119 (m : ℕ) : Type := Fin 3 × (Fin 2 → Fin (m + 1))
def aux_sym_8190 (c : aux_sym_6119 m → L) (i : Fin 3) : AuxNs223 L 1 := ∑ μ, c (i, μ) • aux_sym_6281 L 1 m μ
theorem aux_lem_9085 (c : aux_sym_6119 m → L) (i) : (aux_sym_8190 c i).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun μ _ => (homogeneousSubmodule _ L m).smul_mem _ (aux_lem_21225 μ)
theorem eq_of_ring_hom_lem_231 (s : K →+* L) (c : aux_sym_6119 m → K) (i) : map s (aux_sym_8190 c i) = aux_sym_8190 (s ∘ c) i := by
  simp [aux_sym_8190, smul_eq_C_mul, eq_of_ring_hom_lem_301]

end aux_sym_10004.T
