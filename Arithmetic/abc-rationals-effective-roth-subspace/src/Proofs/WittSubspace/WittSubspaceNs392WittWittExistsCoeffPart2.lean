import Proofs.WittSubspace.WittSubspaceNs392WittSubspaceEqPart4
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

open MvPolynomial
namespace Arithmetic2.WittSubspaceNs392
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_exists_of_coeff_lem_6 [CharP S p] {w : WittVector p S}
    (hw : w.coeff 0 = 0) (k : ℕ) : ∃ y, w ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have h_step_hyp_18950 : w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← h_step_hyp_18950, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem witt_eq_zero_lem_4 (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]

private theorem witt_teichmuller_coeff_exists_lem [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hw : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := witt_exists_of_coeff_lem_6 hw (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, witt_eq_zero_lem_4, add_zero, mul_comm c]

private theorem witt_eq_lem_46 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ}
    {a b : WittVector p S} (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, WittSubspaceNs882.witt_coeff_iff_lem_8.1 h j hj]

end Witt

section CoreArithmeticNs3364
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem witt_teichmuller_eq_lem_6 {ι : Type} {dep : ι → ℕ} (a : S) (J : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * threeSiteGhzOrWittVar p dep S l) (monomial J 1) =
      monomial J (a ^ WittSubspaceNs404.wt p J) := by
  have h : ∀ v : ConvexMeasureNs106 dep, (WittVector.teichmuller p (C a) * threeSiteGhzOrWittVar p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, WittSubspaceNs882.witt_coeff_le_lem_6]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, WittSubspaceNs404.wt, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]

private theorem witt_subspace_eq_of_witt_matrix_lem_34 {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K))
    (t : WittVector p S) (z : Fin n → WittVector p S) :
    WittJetPolynomials.arithmeticAction B (fun i => t * z i) = fun i => t * WittJetPolynomials.arithmeticAction B z i :=
  Matrix.mulVec_smul _ t z

end CoreArithmeticNs3364

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private abbrev PolynomialRingsFintypeNs (K : Type) [Field K] (m : ℕ) : Type := CoreArithmeticNs16 K (primeDef_54 3 (m + 1))

private abbrev WittMatrixStruct (K : Type) [Field K] (m : ℕ) : Type :=
  CoreArithmeticNs16 (PolynomialRingsFintypeNs K m) (primeDef_54 2 (m + 1))

private theorem witt_teichmuller_eq_of_matrix_lem (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : PolynomialRingsFintypeNs K m →ₐ[K] WittMatrixStruct K m,
      φ (X (submoduleDef_8 m)) = C (X (submoduleDef_8 m)) ∧ ∀ Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)),
        φ (ev K _ (WittJetPolynomials.arithmeticAction B' (abelianHeightsDef_224 p K m e)) Q) =
          ev K _ (ArtinGaloisNs1088.map (IsScalarTower.toAlgHom K (PolynomialRingsFintypeNs K m) (WittMatrixStruct K m) : _ →+* _)
                (WittJetPolynomials.arithmeticAction B' (abelianHeightsDef_224 p K m e)) +
            fun l => WittVector.teichmuller p (C (X (submoduleDef_8 m) ^ (e + m)) : WittMatrixStruct K m) *
              threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) (PolynomialRingsFintypeNs K m) l) Q := by
  obtain ⟨c, hc⟩ := witt_teichmuller_coeff_exists_lem (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1) e m
  have hu : (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1).coeff 0 = X (submoduleDef_8 m) := WittSubspaceNs882.witt_coeff_le_lem_6 (submoduleDef_8 m)
  rw [hu] at hc
  set incl : PolynomialRingsFintypeNs K m →+* WittMatrixStruct K m :=
    ↑(IsScalarTower.toAlgHom K (PolynomialRingsFintypeNs K m) (WittMatrixStruct K m)) with hincl
  set ε := threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) (PolynomialRingsFintypeNs K m)
  set t := WittVector.teichmuller p (C (X (submoduleDef_8 m) ^ (e + m)) : WittMatrixStruct K m) with ht
  have h_step_hyp_56414 : WittVector.truncate (m + 1) t = WittVector.truncate (m + 1)
      (WittVector.map incl (threeSiteGhzOrWittVar p _ K 1) ^ e * WittVector.map incl c) := by
    have h := witt_eq_lem_46 incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  set z : ArtinGaloisNs1088 p (Fin 3) (WittMatrixStruct K m) :=
    ![WittVector.map incl (threeSiteGhzOrWittVar p _ K 0) + t * WittJetPolynomials.arithmeticAction B ε 1,
      WittVector.map incl (threeSiteGhzOrWittVar p _ K 1),
      WittVector.map incl (threeSiteGhzOrWittVar p _ K 2) + WittVector.map incl c * WittJetPolynomials.arithmeticAction B ε 0] with hz
  have h_witt_hyp_2 : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (primeDef_54 3 (m + 1)) z : PolynomialRingsFintypeNs K m →+* _) (threeSiteGhzOrWittVar p _ K l)) =
        WittVector.truncate (m + 1) (z l) := witt_eq_lem_228 z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [ideal_eq_lem_354]
    simp [submoduleDef_8, hz, WittVector.map_coeff, hu, hincl]
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) Q
  simp only [ArtinGaloisNs1088.map, Pi.add_apply, primeDef_54]
  have hshift : t * ε l = WittJetPolynomials.arithmeticAction B' (fun i => t * WittJetPolynomials.arithmeticAction B ε i) l := by
    rw [witt_subspace_eq_of_witt_matrix_lem_34, WittJetPolynomials.core_arithmetic_eq_lem_6568, hB, WittJetPolynomials.core_arithmetic_eq_lem_248]
  rw [WittJetPolynomials.matrix_linear_eq_lem_50, WittJetPolynomials.matrix_linear_eq_lem_50, hshift, ← congrFun (WittJetPolynomials.matrix_eq_zero_lem_80 B' _ _) l]
  refine WittJetPolynomials.witt_eq_of_matrix_lem B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, abelianHeightsDef_224, Matrix.cons_val_zero, map_mul, map_pow, map_add, h_witt_hyp_2,
      h_step_hyp_56414]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, abelianHeightsDef_224, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h_witt_hyp_2, hz]
    rfl

end Subst

theorem witt_subspace_eq_lem_1132 : IsWittMatrixPrimeDvdPred := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, h_step_hyp_15812, hφ⟩ := witt_teichmuller_eq_of_matrix_lem (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, h_step_hyp_15812, hφ P, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← witt_eq_lem_238, witt_teichmuller_eq_lem_6, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← witt_subspace_eq_lem_2200, ← pow_mul, mul_comm] at h
  · rw [coeff_eq_lem_280, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end Arithmetic2.WittSubspaceNs392
