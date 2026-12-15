import Proofs.WittSubspace.WittSubspaceNs392DefsWittSubspace748
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Foundations.WittJets.WittJetPolynomialsIdealEq354

open MvPolynomial
noncomputable section
namespace Arithmetic2.WittSubspaceNs392
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_exists_of_coeff_lem_6 [CharP S p] {N : WittVector p S} (hN : N.coeff 0 = 0)
    (k : ℕ) : ∃ y, N ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hV : N = WittVector.verschiebung^[1] (N.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hN
    have h := WittVector.iterate_verschiebung_mul y (N.shift 1) k 1
    rw [← hV, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem witt_eq_zero_lem_4 [CharP S p] (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 := by
  rw [WittVector.iterate_verschiebung_mul_left, ← map_zero (WittVector.truncate n)]
  exact WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => by
    rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hj, WittVector.zero_coeff]

private theorem witt_teichmuller_coeff_exists_lem [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hN : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := witt_exists_of_coeff_lem_6 hN (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, witt_eq_zero_lem_4, add_zero, mul_comm c]

private theorem witt_eq_lem_46 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S}
    (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_iff_lem_8.1 h j hj]

end Witt

section CoreArithmeticNs3364
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem witt_teichmuller_eq_lem_6 {ι : Type} {dep : ι → ℕ} (a : S) (J : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * threeSiteGhzOrWittVar p dep S l) (monomial J 1) =
      monomial J (a ^ J.sum fun v k => p ^ v.1.2 * k) := by
  have h : ∀ v : ConvexMeasureNs106 dep, (WittVector.teichmuller p (C a) * threeSiteGhzOrWittVar p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, WittSubspaceNs882.witt_coeff_le_lem_6]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

private theorem witt_subspace_eq_of_witt_matrix_lem_20 {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K)) (t : WittVector p S)
    (z : Fin n → WittVector p S) : WittJetPolynomials.arithmeticAction B (fun i => t * z i) = fun i => t * WittJetPolynomials.arithmeticAction B z i := by
  funext i
  simp only [WittJetPolynomials.arithmeticAction, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end CoreArithmeticNs3364

private theorem witt_subspace_eq_lem_1208 (p m : ℕ) (J : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    (J.sum fun v k => p ^ v.1.2 * k) = absDef_436 p J 0 + absDef_436 p J 1 := by
  rw [absDef_436, absDef_436, Finsupp.weight_apply, Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [mul_comm]

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private theorem witt_subspace_eq_of_witt_matrix_lem_8 (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1)),
      φ (X (submoduleDef_8 m)) = C (X (submoduleDef_8 m)) ∧ ∀ Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)),
        φ (ev K _ (WittJetPolynomials.arithmeticAction B' (abelianHeightsDef_224 p K m e)) Q) =
          ev K _ (ArtinGaloisNs1088.map (IsScalarTower.toAlgHom K (CoreArithmeticNs16 K (primeDef_54 3 (m + 1)))
              (CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) : _ →+* _) (WittJetPolynomials.arithmeticAction B' (abelianHeightsDef_224 p K m e)) +
            fun l => WittVector.teichmuller p
                (C (X (submoduleDef_8 m) ^ (e + m)) : CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) *
              threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) l) Q := by
  obtain ⟨c, hc⟩ := witt_teichmuller_coeff_exists_lem (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1) e m
  have hu : (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff 0 = X (submoduleDef_8 m) := WittSubspaceNs882.witt_coeff_le_lem_6 (submoduleDef_8 m)
  rw [hu] at hc
  set coreArithmeticDef_2748 := IsScalarTower.toAlgHom K (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1)))
    with h_step_hyp_61688
  set ε := threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) with hε
  set t := WittVector.teichmuller p (C (X (submoduleDef_8 m) ^ (e + m)) : CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1)))
    with ht
  have htc : WittVector.truncate (m + 1) t =
      WittVector.truncate (m + 1) (WittVector.map (coreArithmeticDef_2748 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) (threeSiteGhzOrWittVar p _ K 1) ^ e *
        WittVector.map (coreArithmeticDef_2748 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) c) := by
    have h := witt_eq_lem_46 (coreArithmeticDef_2748 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [h_step_hyp_61688, algebraMap_eq]
  set z : ArtinGaloisNs1088 p (Fin 3) (CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) :=
    ![WittVector.map (coreArithmeticDef_2748 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) (threeSiteGhzOrWittVar p _ K 0) + t * WittJetPolynomials.arithmeticAction B ε 1,
      WittVector.map (coreArithmeticDef_2748 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) (threeSiteGhzOrWittVar p _ K 1),
      WittVector.map (coreArithmeticDef_2748 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) (threeSiteGhzOrWittVar p _ K 2) + WittVector.map (coreArithmeticDef_2748 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* CoreArithmeticNs16 (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) (primeDef_54 2 (m + 1))) c * WittJetPolynomials.arithmeticAction B ε 0]
    with hz
  have hzu : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (primeDef_54 3 (m + 1)) z : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →+* _) (threeSiteGhzOrWittVar p _ K l)) =
        WittVector.truncate (m + 1) (z l) := witt_eq_lem_228 z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [ideal_eq_lem_354]
    show (z 1).coeff 0 = _
    rw [hz]
    simp [WittVector.map_coeff, hu, h_step_hyp_61688]
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  show WittVector.truncate (m + 1) (WittVector.map _ (WittJetPolynomials.arithmeticAction B' (abelianHeightsDef_224 p K m e) l)) =
    WittVector.truncate (m + 1) (WittVector.map _ (WittJetPolynomials.arithmeticAction B' (abelianHeightsDef_224 p K m e) l) + t * ε l)
  have hη : t * ε l = WittJetPolynomials.arithmeticAction B' (fun i => t * WittJetPolynomials.arithmeticAction B ε i) l := by
    rw [witt_subspace_eq_of_witt_matrix_lem_20, WittJetPolynomials.core_arithmetic_eq_lem_6568, hB, WittJetPolynomials.core_arithmetic_eq_lem_248]
  rw [WittJetPolynomials.matrix_linear_eq_lem_50, WittJetPolynomials.matrix_linear_eq_lem_50, hη, ← congrFun (WittJetPolynomials.matrix_eq_zero_lem_80 B' _ _) l]
  refine WittJetPolynomials.witt_eq_of_matrix_lem B' (fun i => ?_) l
  fin_cases i
  · show WittVector.truncate (m + 1) (WittVector.map _ (threeSiteGhzOrWittVar p _ K 1 ^ e * threeSiteGhzOrWittVar p _ K 2)) =
      WittVector.truncate (m + 1) (WittVector.map _ (threeSiteGhzOrWittVar p _ K 1 ^ e * threeSiteGhzOrWittVar p _ K 2) + t * WittJetPolynomials.arithmeticAction B ε 0)
    simp only [map_mul, map_pow, map_add, hzu, htc]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero,
      map_add, map_mul]
    ring
  · show WittVector.truncate (m + 1) (WittVector.map _ (threeSiteGhzOrWittVar p _ K 0)) =
      WittVector.truncate (m + 1) (WittVector.map _ (threeSiteGhzOrWittVar p _ K 0) + t * WittJetPolynomials.arithmeticAction B ε 1)
    rw [hzu, hz]
    rfl

end Subst

theorem witt_subspace_eq_lem_1132 : IsWittMatrixPrimeDvdPred := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, h_step_hyp_15812, hφ⟩ := witt_subspace_eq_of_witt_matrix_lem_8 (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, h_step_hyp_15812, hφ P, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← witt_eq_lem_238, witt_teichmuller_eq_lem_6, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [witt_subspace_eq_lem_1208, ← pow_mul, mul_comm] at h
  · rw [coeff_eq_lem_280, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end Arithmetic2.WittSubspaceNs392
