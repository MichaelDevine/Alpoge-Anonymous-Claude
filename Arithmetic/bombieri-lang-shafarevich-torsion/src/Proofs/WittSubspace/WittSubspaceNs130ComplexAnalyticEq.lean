import Proofs.PolynomialRings.WittSubspaceNs130TotDegLe

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private abbrev complex_analytic_eq_lem_98 : Option α → WittVector p D.Field := fun o => o.elim D.wittDef_94 D.wittDef_108

private theorem witt_subspace_le_lem_2 (b : ℝ) : D.submodule_abs_le_of_matrix_lem b = wittSubmoduleWittDef_2 p (AlgClosureLoc6 p) D.n (complex_analytic_eq_lem_98 D) b := rfl

theorem matrix_linear_le_lem_10 {a b : ℝ} (h : a ≤ b) : D.submodule_abs_le_of_matrix_lem a ≤ D.submodule_abs_le_of_matrix_lem b :=
  (D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n (Option α) D.Field (complex_analytic_eq_lem_98 D)).1 h

theorem witt_subspace_le_lem_1236 : (1 : D.Field) ∈ D.submodule_abs_le_of_matrix_lem 0 :=
  (D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n (Option α) D.Field (complex_analytic_eq_lem_98 D)).2.1

theorem witt_submodule_le_lem (a b : ℝ) : D.submodule_abs_le_of_matrix_lem a * D.submodule_abs_le_of_matrix_lem b ≤ D.submodule_abs_le_of_matrix_lem (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n (Option α) D.Field (complex_analytic_eq_lem_98 D)).2.2.1 a b y z hy hz

section ArtinGaloisNs544
open Arithmetic2.V.CombinatoricsGraphNs30 (ArtinGaloisNs544)
variable {η S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] {x : η → WittVector p S}

private theorem witt_subspace_prop_of_witt_lem_30 {c c' : ℝ} {a : WittVector p S} (h : ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n x c a) (hc : c ≤ c') :
    ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n x c' a := fun j hj =>
  (D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n η S x).1 (by gcongr) (h j hj)

private theorem witt_prop_lem_32 (w : WittVector p (AlgClosureLoc6 p)) :
    ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n x 0 (WittVector.map (algebraMap (AlgClosureLoc6 p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n η S x).2.1

private theorem sum_prod_mem_of_witt_lem_4 {σ : Type} (y : σ → WittVector p S) (hy : ∀ a, ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem witt_subspace_prop_of_witt_mvpoly_lem_4 {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (WittSubspaceNs46 p)) (hP : P.totalDegree ≤ M) :
    ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n x M (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) y P) := by
  have L := D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n η S x
  rw [wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n x M) (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (witt_subspace_prop_of_witt_lem_30 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast witt_prop_lem_32 D (P.coeff d)) (sum_prod_mem_of_witt_lem_4 D y hy d Finset.univ)
  exact witt_subspace_prop_of_witt_lem_30 D this (by exact_mod_cast (zero_add _).le.trans IsPolyCoeffNatDegLePred6)

end ArtinGaloisNs544

open Arithmetic2.V.CombinatoricsGraphNs30 (ArtinGaloisNs544) in
theorem witt_subspace_mem_lem_466 {b : ℕ} {A : MatrixLinearNs166 (AlgClosureLoc6 p) D.n (α ⊕ β)} (hA : A ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 b) :
    D.submoduleDef_28 A ∈ D.submodule_abs_le_of_matrix_lem ((D.N + 1) * b : ℕ) := by
  have L := D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n (Option α) D.Field (complex_analytic_eq_lem_98 D)
  have h_supp_mem_hyp_54 : ∀ a, ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n (complex_analytic_eq_lem_98 D) 1 (D.wittDef_108 a) := fun a => L.2.2.2.1 (some a)
  have matrix_linear_exists_lem_288 : ∀ l, ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n (complex_analytic_eq_lem_98 D) (D.N + 1 : ℕ) (D.core_arithmetic_nonempty_lem l) := by
    rintro (a | l)
    · exact witt_subspace_prop_of_witt_lem_30 D (h_supp_mem_hyp_54 a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (witt_subspace_prop_of_witt_mvpoly_lem_4 D D.wittDef_108 h_supp_mem_hyp_54 (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.core_arithmetic_nonempty_lem (D.N + 1) b matrix_linear_exists_lem_288 (Submodule.mem_map_of_mem hA)
  rw [witt_subspace_le_lem_2, Nat.cast_mul]
  exact h

open Arithmetic2.V.CombinatoricsGraphNs30 (ArtinGaloisNs544) in
theorem witt_subspace_le_lem_104 : D.primePrimeDef ≤ D.submodule_abs_le_of_matrix_lem (D.N * D.k : ℕ) := by
  have L := D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n (Option α) D.Field (complex_analytic_eq_lem_98 D)
  have hr : ∀ i, ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n (complex_analytic_eq_lem_98 D) D.N (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 (D.ρ i)) := fun i =>
    witt_subspace_prop_of_witt_mvpoly_lem_4 D D.wittDef_108 (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.tot_deg_le_fld i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [witt_subspace_le_lem_2]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem witt_eq_lem_238 {ι S S' : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CommRing S'] [Algebra (AlgClosureLoc6 p) S']
    (f : S →ₐ[AlgClosureLoc6 p] S') (z : ArtinGaloisNs1088 p ι S) (Q : MatrixLinearNs166 (AlgClosureLoc6 p) D.n ι) :
    f (ev (AlgClosureLoc6 p) _ z Q) = ev (AlgClosureLoc6 p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem witt_eq_of_mvpoly_lem_50 {σ S S' : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S] [CommRing S'] [Algebra (AlgClosureLoc6 p) S']
    (f : S →ₐ[AlgClosureLoc6 p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (WittSubspaceNs46 p)) :
    WittVector.map f.toRingHom (wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) z P) =
      wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold wittMvpolyPolyDef_6
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open Arithmetic2.V.CombinatoricsGraphNs30 (ArtinGaloisNs544) in
theorem mvpoly_poly_sum_exists_lem_16 {y : D.Field} (hy : y ∈ D.primePrimeDef) (hk : D.k ≤ D.k') :
    ∃ Z : MatrixLinearNs166 (AlgClosureLoc6 p) D.n α, Z ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.mvpolyPolyDef_1170 Z ∈ D.submoduleDef_74 := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) := fun i => wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) (threeSiteGhzOrWittVar p _ (AlgClosureLoc6 p)) (D.ρ i) with hr
  refine ⟨ev (AlgClosureLoc6 p) _ r G, ?_, ?_, ?_⟩
  · have L := D.abs_eq_lem_1488 p (AlgClosureLoc6 p) D.n α (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) (threeSiteGhzOrWittVar p _ (AlgClosureLoc6 p))
    have core_arithmetic_prop_lem_2620 : ∀ i, ArtinGaloisNs544 p (AlgClosureLoc6 p) D.n (threeSiteGhzOrWittVar p _ (AlgClosureLoc6 p)) D.N (r i) := fun i =>
      witt_subspace_prop_of_witt_mvpoly_lem_4 D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.tot_deg_le_fld i)
    obtain ⟨Z, IsConvexMeasureExistsPred82, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k core_arithmetic_prop_lem_2620 (Submodule.mem_map_of_mem hG.2)
    have matrix_linear_eq_zero_lem_1192 : ev (AlgClosureLoc6 p) _ r G = Z := by simpa [witt_subspace_eq_lem_1172] using he.symm
    rw [matrix_linear_eq_zero_lem_1192, Nat.cast_mul]
    exact IsConvexMeasureExistsPred82
  · have h := witt_eq_lem_238 D (IsScalarTower.toAlgHom (AlgClosureLoc6 p) (MatrixLinearNs166 (AlgClosureLoc6 p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (AlgClosureLoc6 p) _ _ G = ev (AlgClosureLoc6 p) _ (fun i => wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) D.wittDef_108 (D.ρ i)) G
    congr 2
    funext i
    exact witt_eq_of_mvpoly_lem_50 _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) := fun a b h => by
      simpa using h
    have h_inj_hyp_128 : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) := fun a b h => by
      simpa using h
    have h_zmod_eq_hyp_14 : ∀ i, Arithmetic2.WittSubspaceWeightNs10.Core.PolynomialRingsNs1582 D.n (WittVector.map (pull p (AlgClosureLoc6 p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.mvpoly_poly_exists_lem_6 (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, mvpoly_poly_exists_lem_6, IsMvpolyPolyPropPred212, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_rename, MvPolynomial.algebraMap_eq]
      exact Arithmetic2.V.WittSubspaceNs60.ArtinGaloisFrobeniusNs4.witt_eq_of_mvpoly_lem D.n _ id (D.ρ i)
    have h := (D.prime_prop_lem_34 _ hinj).2.2.2.2 _ r D.mvpoly_poly_exists_lem_6 D.k h_inj_hyp_128 h_zmod_eq_hyp_14
    exact Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.artin_galois_le_of_prime_lem_20 hk _ (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end Data2
end Arithmetic2.FixedDegree.WittSubspaceNs130
