module

public import Proofs.CombinatoricsGraph.CorollariesZmod406

@[expose] public section

namespace Corollaries

open scoped LinearAlgebra.Projectivization
open Matrix

section Field

variable {K : Type*} [Field K]

private lemma matrix_linear_eq_of_lin_indep_matrix_lem_4 {M N : Matrix (Fin 2) (Fin 2) K} {u w : Fin 2 → K}
    (hli : LinearIndependent K ![u, w]) (hu : M *ᵥ u = N *ᵥ u) (hw : M *ᵥ w = N *ᵥ w) :
    M = N := by
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  refine Matrix.toLin'.injective (bas.ext fun i => ?_)
  fin_cases i
  · simpa [bas, coe_basisOfLinearIndependentOfCardEqFinrank] using hu
  · simpa [bas, coe_basisOfLinearIndependentOfCardEqFinrank] using hw

private lemma det_eq_zero_of_matrix_lem_6 {A : Matrix (Fin 2) (Fin 2) K} {v : Fin 2 → K} {e : K} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (h : A *ᵥ v = e • v) : e ^ 2 - A.trace * e + A.det = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.isValue, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  by_contra coeff_ne_zero_of_val_lem
  apply core_arithmetic_eq_lem_15176
  ext i
  fin_cases i
  · have : (e ^ 2 - (A 0 0 + A 1 1) * e + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * v 0 = 0 := by
      linear_combination (A 1 1 - e) * h0 - A 0 1 * h1
    simpa using (mul_eq_zero.mp this).resolve_left coeff_ne_zero_of_val_lem
  · have : (e ^ 2 - (A 0 0 + A 1 1) * e + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * v 1 = 0 := by
      linear_combination (A 0 0 - e) * h1 - A 1 0 * h0
    simpa using (mul_eq_zero.mp this).resolve_left coeff_ne_zero_of_val_lem

private lemma matrix_linear_eq_of_matrix_lem_850 {A : Matrix (Fin 2) (Fin 2) K} {v : Fin 2 → K} {e : K}
    (h : A *ᵥ v = e • v) : (2 • A - A.trace • 1) *ᵥ v = (2 * e - A.trace) • v := by
  rw [Matrix.sub_mulVec, two_nsmul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h,
    sub_smul, two_mul, add_smul]

private lemma matrix_linear_eq_of_lin_indep_matrix_lem {A B : Matrix (Fin 2) (Fin 2) K} {u w : Fin 2 → K}
    (hli : LinearIndependent K ![u, w]) {a b : K} (hu : A *ᵥ u = a • u) (hw : A *ᵥ w = b • w)
    (hB : (∃ α β : K, B *ᵥ u = α • u ∧ B *ᵥ w = β • w) ∨
      (∃ α β : K, B *ᵥ u = α • w ∧ B *ᵥ w = β • u)) :
    B * (2 • A - A.trace • 1) = (2 • A - A.trace • 1) * B ∨
      B * (2 • A - A.trace • 1) = -((2 • A - A.trace • 1) * B) := by
  have hu0 : u ≠ 0 := by simpa using hli.ne_zero 0
  have hw0 : w ≠ 0 := by simpa using hli.ne_zero 1
  have h_supp_ne_hyp := matrix_linear_eq_of_matrix_lem_850 hu
  have h_lt_hyp_1398 := matrix_linear_eq_of_matrix_lem_850 hw
  rcases hB with ⟨α, β, h_ne_zero_hyp_2002, h_mem_hyp_2510⟩ | ⟨α, β, h_ne_zero_hyp_2002, h_mem_hyp_2510⟩
  · left
    refine matrix_linear_eq_of_lin_indep_matrix_lem_4 hli ?_ ?_ <;>
      simp only [← Matrix.mulVec_mulVec, h_supp_ne_hyp, h_lt_hyp_1398, h_ne_zero_hyp_2002, h_mem_hyp_2510, Matrix.mulVec_smul, smul_smul,
        mul_comm]
  have key : (a - b) * (a + b - A.trace) = 0 := by
    linear_combination det_eq_zero_of_matrix_lem_6 hu0 hu - det_eq_zero_of_matrix_lem_6 hw0 hw
  rcases mul_eq_zero.mp key with hab | hab
  · left
    obtain rfl : a = b := sub_eq_zero.mp hab
    refine matrix_linear_eq_of_lin_indep_matrix_lem_4 hli ?_ ?_ <;>
      simp only [← Matrix.mulVec_mulVec, h_supp_ne_hyp, h_lt_hyp_1398, h_ne_zero_hyp_2002, h_mem_hyp_2510, Matrix.mulVec_smul, smul_smul,
        mul_comm]
  · right
    refine matrix_linear_eq_of_lin_indep_matrix_lem_4 hli ?_ ?_ <;>
      simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h_supp_ne_hyp, h_lt_hyp_1398, h_ne_zero_hyp_2002, h_mem_hyp_2510, Matrix.mulVec_smul,
        smul_smul, ← neg_smul] <;>
      congr 1
    · linear_combination 2 * α * hab
    · linear_combination 2 * β * hab

end Field

private lemma matrix_linear_eq_of_matrix_lem_286 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (2 • M - M.trace • 1).map φ = 2 • M.map φ - (M.map φ).trace • 1 := by
  rw [two_nsmul, two_nsmul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]

variable {p : ℕ} [Fact p.Prime]

private lemma matrix_zmod_eq_lem_64 {g : GL (Fin 2) (ZMod p)}
    {x y : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2)} (h : zmodDef_406 p g x = y) :
    ∃ a : GaloisField p 2,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).map (algebraMap (ZMod p) (GaloisField p 2)) *ᵥ x.rep =
        a • y.rep := by
  have e : zmodDef_406 p g (Projectivization.mk _ x.rep x.rep_nonzero) =
      Projectivization.mk _ y.rep y.rep_nonzero := by
    rw [Projectivization.mk_rep, Projectivization.mk_rep, h]
  simp only [zmodDef_406, MonoidHom.comp_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    Projectivization.smul_mk] at e
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp e
  refine ⟨a, ?_⟩
  rw [ha]
  rfl

theorem matrix_zmod_eq_lem_8 {g g' : GL (Fin 2) (ZMod p)}
    {x y : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2)}
    (hxy : x ≠ y) (hgx : zmodDef_406 p g x = x) (hgy : zmodDef_406 p g y = y)
    (hg' : zmodDef_406 p g' x = x ∧ zmodDef_406 p g' y = y ∨
      zmodDef_406 p g' x = y ∧ zmodDef_406 p g' y = x) :
    (g' : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) =
      (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) * g' ∨
    (g' : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) =
      -((2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) * g') := by
  have hli := Projectivization.linearIndependent_pair_iff_ne.mpr hxy
  obtain ⟨a, ha⟩ := matrix_zmod_eq_lem_64 hgx
  obtain ⟨b, hb⟩ := matrix_zmod_eq_lem_64 hgy
  have key := matrix_linear_eq_of_lin_indep_matrix_lem hli ha hb (by
    rcases hg' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, _, (matrix_zmod_eq_lem_64 h1).choose_spec,
        (matrix_zmod_eq_lem_64 h2).choose_spec⟩
    · exact Or.inr ⟨_, _, (matrix_zmod_eq_lem_64 h1).choose_spec,
        (matrix_zmod_eq_lem_64 h2).choose_spec⟩)
  have hinj := Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
    (m := Fin 2) (n := Fin 2)
  refine key.imp (fun h => hinj ?_) (fun h => hinj ?_)
  · dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, matrix_linear_eq_of_matrix_lem_286]
    exact h
  · dsimp only
    rw [Matrix.map_mul, Matrix.map_neg _ (map_neg _), Matrix.map_mul, matrix_linear_eq_of_matrix_lem_286]
    exact h

end Corollaries
