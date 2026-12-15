import Proofs.WittSubspace.WittSubspaceNs130WittSubspaceEqPart2
import Proofs.WittSubspace.CoreArithmeticNs1322Prime100

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private theorem witt_subspace_eq_lem_2046 (F : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) : D.wittSubspaceDef_156 (pull p (AlgClosureLoc6 p) D.n .inl F) = D.mvpolyPolyDef_1170 F := by
  have h1 : pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (AlgClosureLoc6 p) _ (fun s => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => D.n) (AlgClosureLoc6 p) (Sum.inl s)) F := rfl
  rw [wittSubspaceDef_156, mvpolyPolyDef_1170, h1, Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_eq_lem_22]
  simp only [Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_lem_182]
  rfl

private theorem witt_eq_lem_94 (l : β) :
    WittVector.map (pull p (AlgClosureLoc6 p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (AlgClosureLoc6 p) D.n D.den D.num l) = D.mvpoly_poly_exists_lem_6 (some (.inl l)) := by
  simp only [rel, mvpoly_poly_exists_lem_6, IsMvpolyPolyPropPred212, wittMvpolyPolyDef_6, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_of_mvpoly_lem, Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_lem_182, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (h_le_hyp_774 : 2 * b ≤ D.k') (he : e * D.N ≤ b) {A : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)}
    {Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α} (hA : A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b) (hQ : Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b)
    (h : algebraMap _ D.Field D.coeffDef_80 ^ e * D.submoduleDef_28 A = algebraMap _ D.Field Q) :
    D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (e + D.n * (2 * b - 1)) * D.wittSubspaceDef_156 (D.T A) -
      D.mvpolyPolyDef_1170 D.coeffDef_80 ^ (D.n * (2 * b)) * D.mvpolyPolyDef_1170 Q ∈
        D.submoduleDef_74 * IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨h_le_hyp_2858, hpd⟩ : ∃ h_le_hyp_2858, pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) D.coeffDef_80 = h_le_hyp_2858 := ⟨_, rfl⟩
  have h_step_hyp_38314 : coeffDef_64 p (AlgClosureLoc6 p) D.n (β := β) D.den = h_le_hyp_2858 := D.witt_subspace_eq_lem_3476.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = h_le_hyp_2858 ^ e * A - pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have h_step_hyp_15664 : ev (AlgClosureLoc6 p) _ D.core_arithmetic_nonempty_lem A' = 0 := by
    change D.submoduleDef_28 A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.inj_eq_lem_528, D.inj_eq_lem_528, h, sub_self]
  have h_mem_hyp_1406 : IsMvpolyPolyNeZeroPred8 p (AlgClosureLoc6 p) D.n D.den D.num A' :=
    D.generic p (AlgClosureLoc6 p) α β D.Field D.n D.den D.num D.core_arithmetic_nonempty_lem A' D.core_arithmetic_le_lem_538 D.submodule_inj_exists_lem D.witt_prime_coeff_ne_zero_lem
      D.witt_subspace_eq_lem_2304 h_step_hyp_15664
  have h_step_hyp_52744 := D.prime_prop_lem_34 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have h_step_hyp_24666 : pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b :=
    h_step_hyp_52744.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have deriv_coeff_nat_deg_le_lem_6 : h_le_hyp_2858 ^ e ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (e * D.N : ℕ) := by
    have := abs_mem_lem_232 (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.artin_galois_prop_of_witt_mvpoly_lem_20 (β := β) D.core_arithmetic_le_lem_538 D.tot_deg_le_fld_6) e
    rw [h_step_hyp_38314] at this
    simpa [Nat.cast_mul] using this
  have h_mem_hyp_316 : A' ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 deriv_coeff_nat_deg_le_lem_6 hA) ?_)
      (Arithmetic2.V.WittSubspaceNs60.ArtinGaloisNs1204.witt_subspace_mem_lem_182 h_step_hyp_24666 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.prop_fld_1994 (2 * b) A' (by omega) h_mem_hyp_316 h_mem_hyp_1406
  rw [h_step_hyp_38314] at hT
  have h_step_hyp_40358 : D.T A' = h_le_hyp_2858 ^ e * D.T A - pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q * h_le_hyp_2858 ^ D.n := by
    have h_step_hyp_9322 : D.T (pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q) = pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q * h_le_hyp_2858 ^ D.n := by
      rw [← mul_one (pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q), D.matrix_le_lem_58, D.T_one, mul_one, h_step_hyp_38314]
    rw [hA', map_sub, h_step_hyp_9322, ← hpd, ← map_pow, D.matrix_le_lem_58]
  have h_eq_hyp_322 : h_le_hyp_2858 ^ (e + D.n * (2 * b - 1)) * D.T A - h_le_hyp_2858 ^ (D.n * (2 * b)) * pull p (AlgClosureLoc6 p) D.n (Sum.inl : α → α ⊕ β) Q =
      h_le_hyp_2858 ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [h_step_hyp_40358, h2]
    ring
  have h_step_hyp_34084 : (submoduleAbsDef_20 p (AlgClosureLoc6 p) D.n (2 * b) (rel p (AlgClosureLoc6 p) D.n D.den D.num)).map D.wittSubspaceDef_156.toLinearMap ≤ D.submoduleDef_74 :=
    ((D.prime_prop_lem_34 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2 (some ∘ Sum.inl) _ D.mvpoly_poly_exists_lem_6 (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.witt_eq_lem_94 l]).trans (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.artin_galois_le_of_prime_lem_20 h_le_hyp_774 _)
  have IsPolyCoeffNatDegLePred6 : ∀ c : ℝ, (IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c).map D.wittSubspaceDef_156.toLinearMap ≤ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.prime_prop_lem_34 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.wittSubspaceDef_156.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← h_eq_hyp_322] at h1
  have h2 := mul_le_mul' h_step_hyp_34084 (IsPolyCoeffNatDegLePred6 _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.witt_subspace_eq_lem_2046,
    D.witt_subspace_eq_lem_2046] at h2
  exact h2

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130
