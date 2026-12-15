import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6
import Proofs.WittSubspace.CoreArithmeticNs1322UniversalWittSubspaceMem

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V

section h_step_hyp_60312
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S] [Algebra K S]

omit [CharP K p] in
variable (p K) in
private def IsWittSubmoduleWittLePred (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (submoduleAbsDef_16 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

omit [CharP K p] in
private theorem witt_subspace_le_of_witt_lem_2 (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    IsWittSubmoduleWittLePred p K n r w * IsWittSubmoduleWittLePred p K n r w' ≤ IsWittSubmoduleWittLePred p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, witt_subspace_mem_lem_150 hP hQ, by simp⟩

private theorem witt_subspace_mem_of_witt_lem_6 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S) :
    (1 : S) ∈ IsWittSubmoduleWittLePred p K n r 0 * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_mem_lem_154 1 1

private theorem witt_subspace_mem_of_witt_lem_12 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ IsWittSubmoduleWittLePred p K n r w * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) w)
    (ht : t ∈ IsWittSubmoduleWittLePred p K n r w' * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) w') :
    s * t ∈ IsWittSubmoduleWittLePred p K n r (w + w') * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (witt_subspace_le_of_witt_lem_2 n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz

private theorem witt_subspace_mem_of_witt_lem_20 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (n : ℕ) (r : κ → WittVector p S) (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ IsWittSubmoduleWittLePred p K n r w * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) w) (e : ℕ) :
    s ^ e ∈ IsWittSubmoduleWittLePred p K n r (e * w) * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using witt_subspace_mem_of_witt_lem_6 hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := witt_subspace_mem_of_witt_lem_12 hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h

omit [CharP K p] in
private theorem witt_mvpoly_poly_eq_lem_28 (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ} (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) (WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2) (⟨(i, k), hk'⟩ : ConvexMeasureNs106 fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : ConvexMeasureNs106 (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : ConvexMeasureNs106 fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine WittJetPolynomials.witt_coeff_iff_lem_8.1 ?_ j hj
  rw [map_mul, map_mul, WittJetPolynomials.witt_coeff_iff_lem_8.2 hY, WittJetPolynomials.witt_coeff_iff_lem_8.2 hU]

omit [CharP K p] in
private theorem coeff_mem_lem_92 {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ} (hj : j < n) :
    (r i * u).coeff j ∈ IsWittSubmoduleWittLePred p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have IsConvexMeasureExistsPred82 : ∀ k < m + 1, (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) K ()).coeff k ∈
      IsSubmoduleAbsLePred p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine supp_iff_lem_50.2 fun a ha => le_of_eq ?_
    rw [supp_iff_lem_32.1 (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.mvpoly_poly_supp_mem_lem_18 (p := p) (K := K) _) a ha]
    simp only [val_iff_lem_160]
    ring
  have h1 := (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_eq_lem_2854 (p := p) (K := K) (dep := fun _ : Unit => m + 1) (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_mvpoly_eq_of_coeff_lem_2 m (ConvexMeasureNs106 fun _ : κ => m + 1) 1 1 _ IsConvexMeasureExistsPred82) j hj'
  have h2 := (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_eq_lem_3262 (p := p) (K := WittSubspaceWeightNs10.WittSubspaceNs42.MatrixLinearNs166 K (m + 1) Unit) (m + 1) m i).mul
    (Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_prop_lem_48 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.witt_subspace_iff_lem_52, e2] at h2
  have h_eq_hyp_8490 := Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.coeff_iff_of_mvpoly_poly_lem_2.1 h1
  rw [e1] at h_eq_hyp_8490
  rw [witt_mvpoly_poly_eq_lem_28 (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, supp_iff_lem_32.2 fun b hb => ?_, ?_⟩ ⟨_, h_eq_hyp_8490 a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact supp_iff_lem_32.1 h2 a ha
  · change MvPolynomial.aeval (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem matrix_linear_mem_of_coeff_lem_12 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S)
    (a : CombinatoricsGraphNs4 fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      IsWittSubmoduleWittLePred p K n r (deg_ne_lem p 1 a) * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) (deg_ne_lem p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [deg_ne_lem] using witt_subspace_mem_of_witt_lem_6 hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have core_arithmetic_eq_lem_15176 : ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : ConvexMeasureNs106 (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2) (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := witt_subspace_mem_of_witt_lem_12 hL n r u (witt_subspace_mem_of_witt_lem_20 hL n r u (coeff_mem_lem_92 r u v.1.1 v.2) e) ih
    rw [core_arithmetic_eq_lem_15176]
    have hd : deg_ne_lem p 1 (Finsupp.single v e + f) = e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + deg_ne_lem p 1 f := by
      simp [deg_ne_lem, Finsupp.weight_single, val_iff_lem_160]
    rwa [hd]

end h_step_hyp_60312

theorem witt_subspace_le_lem_36 (hL : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S) (u : WittVector p S)
    {c : ℕ} (hu : CombinatoricsGraphNs30.ArtinGaloisNs544 p K n x c u) (k : ℕ) :
    submodulePrimeDef_6 p K n k (fun i => r i * u) ≤ submodulePrimeDef_6 p K n k r * CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n (fun _ : Unit => u) d ≤ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → IsWittSubmoduleWittLePred p K n r d ≤ submodulePrimeDef_6 p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨supp_iff_lem_72.2 fun a ha => ?_, supp_iff_lem_50.2 fun a ha => ?_⟩
    · rw [supp_iff_lem_32.1 hP a ha]; exact h1
    · rw [supp_iff_lem_32.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have polynomial_rings_lt_lem_106 := supp_iff_lem_72.1 hP.1 a ha
  have matrix_linear_eq_lem_2406 := supp_iff_lem_50.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406) (hB _ matrix_linear_eq_lem_2406) (matrix_linear_mem_of_coeff_lem_12 hL r u a))


end Arithmetic2.FixedDegree
