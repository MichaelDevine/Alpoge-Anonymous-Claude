module
public import Proofs.WittSubspace.ArtinGaloisNs2402WittMvpoly6

public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60

namespace ArtinGaloisNs1768

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def wittCoeffDef_4 (ι : Type) : WittVector p (MatrixLinearNs166 K n ι) →+* MatrixLinearNs166 K n ι :=
  (iterateFrobenius (MatrixLinearNs166 K n ι) p (n - 1)).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_56 {ι : Type} (x : WittVector p (MatrixLinearNs166 K n ι)) :
    wittCoeffDef_4 p K n ι x = x.coeff 0 ^ p ^ (n - 1) := by
  simp [wittCoeffDef_4, iterateFrobenius_def, WittVector.constantCoeff_apply]

theorem artin_galois_eq_lem_8662 {ι : Type} (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K (X l) = wittCoeffDef_4 p K n ι (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) := by
  simp [IsPolynomialRingsExistsPred102, coeff_eq_of_witt_lem_56]

theorem witt_eq_lem_162 {σ ι : Type} (v : σ → ι) (s : σ →₀ ℕ) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K (rename v (monomial s (1 : K))) =
      wittCoeffDef_4 p K n ι (eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => n) K (v l)) (monomial s 1)) := by
  rw [eval₂_monomial, monomial_eq]
  simp [map_finsuppProd, artin_galois_eq_lem_8662]

omit [CharP K p] in
theorem witt_eq_lem_182 {σ ι : Type} (e : σ → ι) (s : σ) :
    WittVector.map (pull p K n e).toRingHom (threeSiteGhzOrWittVar p (fun _ : σ => n) K s) = threeSiteGhzOrWittVar p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [threeSiteGhzOrWittVar, pull, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [threeSiteGhzOrWittVar, h]

omit [CharP K p] in
theorem witt_eq_of_mvpoly_lem_20 {σ ι α : Type} (e : σ → ι) (x : α → WittVector p (MatrixLinearNs166 K n σ))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom (wittMvpolyPolyDef_6 p K x P) =
      eval₂ (WittVector.map C) (fun l => WittVector.map (pull p K n e).toRingHom (x l)) P := by
  rw [wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  ext y j
  simp [WittVector.map_coeff, algebraMap_eq]

omit [Fact p.Prime] [CharP K p] in
theorem artin_galois_le_of_prime_lem_20 {ι κ : Type} {k₀ k : ℕ} (h : k₀ ≤ k) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) :
    submoduleAbsDef_20 p K n k₀ r ≤ submoduleAbsDef_20 p K n k r :=
  Submodule.map_mono (inf_le_inf_left _ (restrictSupport_mono K
    (Set.ofPred_subset_ofPred.2 fun _ ha => ha.trans (by exact_mod_cast h))))

end ArtinGaloisNs1768

open ArtinGaloisNs1768 in
theorem artin_galois_eq_lem_4698 : IsWittSubspaceEqPred64 := by
  intro core_arithmetic_eq_lem_14920 h_step_hyp_44604 p _ K α β σ μ _ _ _ _ _ n d k a E den num e u mon hn hk i
  have hb := fun q => h_step_hyp_44604 p K n k (wittMvpolyDef_6 p K n den num e u a E mon) q hn hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hb (.inr (.inl false), i)
    rw [← coeff_eq_of_witt_lem_56] at h
    simp only [wittMvpolyDef_6, mvpolyPolyAbsDef_8, eval₂_sub, eval₂_mul, eval₂_X, eval₂_rename, map_sub, map_mul] at h
    simp only [wittMvpolyPolyDef_44, wittMvpolyPolyDef_86, artin_galois_eq_lem_8662, ← coeff_eq_of_witt_lem_56]
    convert h using 3
    rfl
  · have h := hb (.inr (.inl true), i)
    rw [← coeff_eq_of_witt_lem_56] at h
    simp only [wittMvpolyDef_6, mvpolyPolyAbsDef_8, eval₂_sub, eval₂_mul, eval₂_X, eval₂_pow, map_sub, map_mul, map_pow] at h
    simp only [wittMvpolyPolyDef_44, artin_galois_eq_lem_8662]
    exact h
  · intro b j
    have h := hb (.inr (.inr (b, j)), i)
    rw [← coeff_eq_of_witt_lem_56] at h
    simp only [wittMvpolyDef_6, mvpolyPolyAbsDef_8, eval₂_sub, eval₂_mul, eval₂_add, eval₂_X, eval₂_rename, map_sub, map_mul,
      map_add] at h
    simp only [wittMvpolyPolyDef_44, wittMvpolyPolyDef_72, artin_galois_eq_lem_8662, witt_eq_lem_162]
    convert h using 4
    rfl
  · intro k₀ hk₀
    have hinj : Function.Injective fun l : α ⊕ β => ((.inl l : MvpolyPolyAbsStruct α β μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    have h_inj_hyp_128 : Function.Injective fun l : β => ((.inl l : β ⊕ Bool ⊕ μ × μ), i) :=
      fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).1
    refine le_trans (((core_arithmetic_eq_lem_14920 p K n).2.2.2.1 _ hinj).2.2.2.2 _ (rel p K n (den i) (num i))
      (wittMvpolyDef_6 p K n den num e u a E mon) k₀ h_inj_hyp_128 fun l j _ => ?_) (artin_galois_le_of_prime_lem_20 p K n hk₀ _)
    congr 1
    simp only [rel, map_sub, map_mul, witt_eq_of_mvpoly_lem_20, witt_eq_lem_182, wittMvpolyDef_6, mvpolyPolyAbsDef_8, eval₂_sub, eval₂_mul,
      eval₂_X, eval₂_rename]
    rfl

end Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
