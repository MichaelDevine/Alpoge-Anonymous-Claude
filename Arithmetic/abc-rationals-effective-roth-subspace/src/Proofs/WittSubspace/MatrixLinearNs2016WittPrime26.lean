import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

section

noncomputable section

namespace ExplicitBounds.MatrixLinearNs2016

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def wittPrimeDef_26 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    CoreArithmeticNs16 K (fun _ : ι × Fin d => n) →ₐ[K] CoreArithmeticNs16 K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* CoreArithmeticNs16 K (fun _ : ι × Fin d => n)) (c q.2 a) *
      threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K (q.1, a))

section h_step_hyp_25820

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {σ : Type} {dep : σ → ℕ}

private def wittSubspaceDef_226 (ω : σ → ℝ) (s : ℝ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep) where
  F γ := (submoduleAbsDef_16 p dep K ω (s * γ)).toAddSubgroup
  one := by simpa using supp_abs_exists_lem_4 (zero_mem (submoduleAbsDef_16 p dep K ω 0)) 0
  mul ha hb := by simpa [mul_add] using witt_subspace_mem_lem_150 ha hb

variable {p}

private theorem mvpoly_poly_supp_mem_lem_18 (ω : σ → ℝ) (v : ConvexMeasureNs106 dep) :
    (X v : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (ω v.1.1 * val_iff_lem_160 p v) := by
  simp [supp_iff_lem_32, support_X, deg_ne_lem, Finsupp.weight_single]

private theorem supp_mem_lem_42 (ω : σ → ℝ) (x : K) : (C x : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω 0 := by
  rw [supp_iff_lem_32]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, map_zero]

private theorem witt_subspace_iff_lem_50 {ω : σ → ℝ} {s : ℝ} {γ : ℤ} {x : CoreArithmeticNs16 K dep} :
    x ∈ (wittSubspaceDef_226 p ω s).F γ ↔ x ∈ submoduleAbsDef_16 p dep K ω (s * γ) := Iff.rfl

end h_step_hyp_25820

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {d n : ℕ}

private theorem witt_subspace_mem_of_witt_lem_8 (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (v : ConvexMeasureNs106 fun _ : ι × Fin d => n) :
    wittPrimeDef_26 p K ι d n c (X v) ∈
      submoduleAbsDef_16 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (ω v.1.1.1 * val_iff_lem_160 p v) := by
  let Φ := wittSubspaceDef_226 p (dep := fun _ : ι × Fin d => n) (K := K) (fun q => ω q.1)
    (ω v.1.1.1 * (p / p ^ n))
  have IsPolyCoeffNatDegLePred6 (j : ℕ) : ω v.1.1.1 * (p / p ^ n) * ((1 * (p : ℤ) ^ j : ℤ) : ℝ) =
      ω v.1.1.1 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    push_cast
    ring
  have huni (a : Fin d) : WittJetPolynomials.LinearRecurrenceNs54 Φ 1 v.1.2 (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K (v.1.1.1, a)) := by
    intro j _
    rw [witt_subspace_iff_lem_50, IsPolyCoeffNatDegLePred6]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    split_ifs with h
    · exact mvpoly_poly_supp_mem_lem_18 (dep := fun _ : ι × Fin d => n) _ ⟨((v.1.1.1, a), j), h⟩
    · exact zero_mem _
  have hC (x : K) : algebraMap K (CoreArithmeticNs16 K fun _ : ι × Fin d => n) x ∈ Φ.F 0 := by
    rw [witt_subspace_iff_lem_50, Int.cast_zero, mul_zero, algebraMap_eq]
    exact supp_mem_lem_42 _ x
  have artin_galois_le_lem_3434 := WittJetPolynomials.LinearRecurrenceNs54.arithmeticAction hC c huni v.1.1.2 v.1.2 le_rfl
  rw [witt_subspace_iff_lem_50, IsPolyCoeffNatDegLePred6] at artin_galois_le_lem_3434
  rw [wittPrimeDef_26, ideal_eq_lem_354]
  exact artin_galois_le_lem_3434

theorem witt_subspace_mem_of_witt_prime_lem_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (a : CombinatoricsGraphNs4 (fun _ : ι × Fin d => n)) :
    wittPrimeDef_26 p K ι d n c (monomial a 1) ∈
      submoduleAbsDef_16 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (deg_ne_lem p (fun q => ω q.1) a) := by
  induction a using Finsupp.induction with
  | zero => simpa [deg_ne_lem] using supp_mem_lem_42 (p := p) (dep := fun _ : ι × Fin d => n) _ (1 : K)
  | single_add v k a _ _ ih =>
    rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow, witt_subspace_le_lem_1044]
    convert witt_subspace_mem_lem_150 (supp_abs_exists_lem_4 (witt_subspace_mem_of_witt_lem_8 c ω v) k) ih using 2
    simp [deg_ne_lem, Finsupp.weight_single]

theorem witt_sum_eq_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (S : Type) [CommRing S] [Algebra K S]
    (z : ArtinGaloisNs1088 p (ι × Fin d) S) :
    (ev K (fun _ : ι × Fin d => n) z).comp (wittPrimeDef_26 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n)
        (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) := by
  rw [wittPrimeDef_26]
  have mvpoly_poly_coeff_eq_lem_106 (Q : CoreArithmeticNs16 K (fun _ : ι × Fin d => n)) := witt_eq_lem_238 (ev K (fun _ : ι × Fin d => n) z)
    (fun q => ∑ a : Fin d, WittVector.map (C : K →+* CoreArithmeticNs16 K (fun _ : ι × Fin d => n)) (c q.2 a) *
      threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K (q.1, a)) Q
  refine (AlgHom.ext mvpoly_poly_coeff_eq_lem_106).trans (combinatorics_graph_eq_of_supp_zmod_lem_2 fun q => ?_)
  simp only [ArtinGaloisNs1088.map, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => congr_arg₂ (· * ·) ?_
    (witt_eq_lem_228 (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a))
  congr 1
  ext i
  simp [WittVector.map_coeff]

theorem coeff_sum_eq_of_witt_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d) :
    wittPrimeDef_26 p K ι d n c (IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) K (X q)) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => n) K
        (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a)) := by
  have witt_subspace_eq_zero_lem_174 : wittPrimeDef_26 p K ι d n c ((threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K q).coeff 0) =
      ∑ a : Fin d, C ((c q.2 a).coeff 0) * (threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) K (q.1, a)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [threeSiteGhzOrWittVar]
    · rw [WittSubspaceNs882.witt_coeff_eq_lem_34 hn, wittPrimeDef_26, ideal_eq_lem_354]
      dsimp only [WittSubspaceNs882.wittSubspaceDef_22]
      rw [← WittVector.constantCoeff_apply, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, WittVector.map_coeff]
  simp only [IsPolynomialRingsExistsPred102, aeval_X, map_pow, witt_subspace_eq_zero_lem_174, sum_pow_char_pow, map_sum, map_mul, mul_pow, aeval_C,
    algebraMap_eq]

end ExplicitBounds.MatrixLinearNs2016
