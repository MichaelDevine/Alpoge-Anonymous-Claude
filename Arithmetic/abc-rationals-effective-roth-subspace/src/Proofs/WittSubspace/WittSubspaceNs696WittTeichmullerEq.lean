import Proofs.WittSubspace.WittSubspaceNs696Prime104
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_teichmuller_eq_lem_18 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing
    S] [Algebra K S]
    (x : S) (z : ArtinGaloisNs1088 p ι S) (a : CombinatoricsGraphNs4 dep) :
    ev K dep (fun l => WittVector.teichmuller p x * z l) (monomial a 1) =
      x ^ Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) a * ev K dep z (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem witt_subspace_eq_lem_160 {ι : Type} {m : ℕ} (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => p ^ v.1.2) a : ℝ) = deg_ne_lem p 1 a * (p :
        ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb =>
    have h1 : Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => p ^ v.1.2) (a + b) =
        Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => p ^ v.1.2) a +
          Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => p ^ v.1.2) b := map_add _ _ _
    have h2 : deg_ne_lem p 1 (a + b) = deg_ne_lem p 1 a + deg_ne_lem p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [deg_ne_lem, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, val_iff_lem_160, Pi.one_apply, one_mul]
    push_cast
    field_simp
    ring

private theorem witt_eq_lem_156 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (w :
    ArtinGaloisNs1088 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep w : CoreArithmeticNs16 K dep →+* S) (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext n
  simp only [WittVector.map_coeff]
  exact (ev K dep w).commutes (c.coeff n)

theorem witt_subspace_eq_of_witt_matrix_lem_10 {m N : ℕ} (A : Matrix (Fin N) (Fin N) (WittVector p K)) {S :
    Type} [CommRing S]
    [Algebra K S] (w z : ArtinGaloisNs1088 p (Fin N) S)
    (hw : ∀ l, ∑ j, WittVector.map (algebraMap K S) (A l j) * w j = z l) (P : CoreArithmeticNs16 K fun _ : Fin N =>
        m + 1) :
    ev K (fun _ : Fin N => m + 1) w (ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N A) P) =
      ev K (fun _ : Fin N => m + 1) z P := by
  rw [witt_eq_lem_238 (ev K (fun _ : Fin N => m + 1) w)]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => ?_) P
  show WittVector.truncate (m + 1) (WittVector.map (ev K (fun _ : Fin N => m + 1) w : CoreArithmeticNs16 K _ →+* S)
      (∑ j, WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : Fin N => m + 1) (A l j) * threeSiteGhzOrWittVar p (fun _ : Fin N
          => m + 1) K j)) =
    WittVector.truncate (m + 1) (z l)
  rw [← hw l, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, witt_eq_lem_156]
  congr 1
  exact witt_eq_lem_228 (K := K) (dep := fun _ : Fin N => m + 1) w j

private theorem witt_sum_eq_of_matrix_lem_4 {N : ℕ} {A B : Matrix (Fin N) (Fin N) (WittVector p K)} (hAB :
    A * B = 1)
    {S : Type} [CommRing S] [Algebra K S] (z : ArtinGaloisNs1088 p (Fin N) S) (l : Fin N) :
    ∑ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j
        k) * z k = z l := by
  have h1 : ∀ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B
      j k) * z k =
      ∑ k, WittVector.map (algebraMap K S) (A l j * B j k) * z k := by
    intro j
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ k, ∑ j, WittVector.map (algebraMap K S) (A l j * B j k) * z k =
      WittVector.map (algebraMap K S) ((A * B) l k) * z k := by
    intro k
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => h2 k, hAB]
  simp [Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S)), ite_mul]
end

theorem supp_mem_lem_82 : IsWittTeichmullerPrimeExistsPred := by
  intro p _ K _ N m P γ hP
  have key : ∀ a ∈ P.support,
      (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : Fin N => m + 1) => p ^ v.1.2) a : ℝ) = γ * (p :
          ℝ) ^ m := by
    intro a ha
    have hd : deg_ne_lem p 1 a = γ := by
      rw [submoduleAbsDef_16, mem_restrictSupport_iff] at hP
      exact hP (Finset.mem_coe.2 ha)
    rw [witt_subspace_eq_lem_160, hd]
  refine ⟨⌊γ * (p : ℝ) ^ m⌋₊, fun hP0 => ?_, fun S _ _ z x => ?_⟩
  · obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1
      hP0)
    rw [← key a ha, Nat.floor_natCast]
  · have hW : ∀ a ∈ P.support,
        Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : Fin N => m + 1) => p ^ v.1.2) a = ⌊γ * (p :
            ℝ) ^ m⌋₊ := by
      intro a ha
      rw [← key a ha, Nat.floor_natCast]
    have hz : ∀ a ∈ P.support,
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) (monomial a
            (P.coeff a)) =
          x ^ ⌊γ * (p : ℝ) ^ m⌋₊ * ev K (fun _ : Fin N => m + 1) z (monomial a (P.coeff a)) := by
      intro a ha
      have hm : (monomial a (P.coeff a) : CoreArithmeticNs16 K fun _ : Fin N => m +
          1) = P.coeff a • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, witt_teichmuller_eq_lem_18, hW a ha, mul_smul_comm]
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hz

theorem det_eq_lem_68 : IsWittMatrixDetNeZeroPred4 := by
  intro p _ K _ _ m N MatrixLinearNs540 diff_det_eq_of_matrix_lem_6 S _ _ z P
  have hu : IsUnit MatrixLinearNs540.det := WittVector.isUnit_of_coeff_zero_ne_zero _ diff_det_eq_of_matrix_lem_6
  exact witt_subspace_eq_of_witt_matrix_lem_10 MatrixLinearNs540⁻¹ _ z (witt_sum_eq_of_matrix_lem_4 (Matrix.nonsing_inv_mul MatrixLinearNs540 hu) z) P

end ExplicitBounds.WittSubspaceNs696
