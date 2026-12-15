import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart3

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section mvpolyPolyMvpolyDef_44
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def mvpolyPolyMvpolyDef_44 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem coeff_eq_of_mvpoly_poly_lem_316 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (mvpolyPolyMvpolyDef_44 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [mvpolyPolyMvpolyDef_44, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_70 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    mvpolyPolyMvpolyDef_44 ℓ (F + G) = mvpolyPolyMvpolyDef_44 ℓ F + mvpolyPolyMvpolyDef_44 ℓ G := by
  ext b
  simp [coeff_eq_of_mvpoly_poly_lem_316]

private theorem witt_subspace_eq_lem_2470 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    mvpolyPolyMvpolyDef_44 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [coeff_eq_of_mvpoly_poly_lem_316, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem witt_subspace_eq_of_mvpoly_poly_lem_178 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    mvpolyPolyMvpolyDef_44 ℓ (map (algebraMap K L) F * G) = F * mvpolyPolyMvpolyDef_44 ℓ G := by
  classical
  ext b
  rw [coeff_eq_of_mvpoly_poly_lem_316, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_eq_of_mvpoly_poly_lem_316, ← Algebra.smul_def, map_smul, smul_eq_mul]

end mvpolyPolyMvpolyDef_44

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]

omit [Fact p.Prime] in
private theorem prime_coeff_eq_lem_2 (R : Type) [Field R] (c : R) : IsPolynomialRingsExistsPred102 p dep R (C c) = C c := by
  rw [IsPolynomialRingsExistsPred102, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem coeff_eq_lem_534 (l : ι) :
    map (algebraMap K L) ((threeSiteGhzOrWittVar p dep K l).coeff 0) = (threeSiteGhzOrWittVar p dep L l).coeff 0 := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem witt_subspace_eq_of_mvpoly_poly_lem_36 (g : MvPolynomial ι K) :
    map (algebraMap K L) (IsPolynomialRingsExistsPred102 p dep K g) = IsPolynomialRingsExistsPred102 p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [IsPolynomialRingsExistsPred102, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [IsPolynomialRingsExistsPred102, aeval_X, map_pow, coeff_eq_lem_534]

omit [Fact p.Prime] in
private theorem witt_subspace_eq_of_mvpoly_poly_lem_316 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    mvpolyPolyMvpolyDef_44 ℓ (IsPolynomialRingsExistsPred102 p dep L h) = IsPolynomialRingsExistsPred102 p dep K (mvpolyPolyMvpolyDef_44 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) = C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [witt_subspace_eq_lem_2470, e L c, e K (ℓ c), map_mul, map_mul, prime_coeff_eq_lem_2, prime_coeff_eq_lem_2]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← witt_subspace_eq_of_mvpoly_poly_lem_36, mul_comm, witt_subspace_eq_of_mvpoly_poly_lem_178, ← monomial_zero', witt_subspace_eq_lem_2470, monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, witt_subspace_eq_of_mvpoly_poly_lem_70, hf, hg, witt_subspace_eq_of_mvpoly_poly_lem_70, map_add]

private theorem witt_subspace_mem_lem_578 (ℓ : L →ₗ[K] K) {c : ℝ} {Q : CoreArithmeticNs16 K dep} {x : CoreArithmeticNs16 L dep}
    (hx : x ∈ IsIdealSuppAbsExistsPred p c (map (algebraMap K L) Q)) : mvpolyPolyMvpolyDef_44 ℓ x ∈ IsIdealSuppAbsExistsPred p c Q := by
  suffices h : ∀ G : CoreArithmeticNs16 L dep, mvpolyPolyMvpolyDef_44 ℓ (G * x) ∈ IsIdealSuppAbsExistsPred p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [mvpoly_poly_eq_lem_860, mul_comm, witt_subspace_eq_of_mvpoly_poly_lem_178]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show mvpolyPolyMvpolyDef_44 ℓ (0 : CoreArithmeticNs16 L dep) = 0 by ext b; simp [coeff_eq_of_mvpoly_poly_lem_316]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, witt_subspace_eq_of_mvpoly_poly_lem_70]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem witt_subspace_eq_lem_3472 : IsPolynomialRingsEqPred1396 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ h_le_hyp_838
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ submoduleAbsDef_16 p _ L 1 γ := by
    rw [submoduleAbsDef_16, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' h_le_hyp_838
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨mvpolyPolyMvpolyDef_44 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_eq_of_mvpoly_poly_lem_316, e]
    rfl
  · rw [coeff_eq_of_mvpoly_poly_lem_316, e, map_zero]
  · rw [← witt_subspace_eq_of_mvpoly_poly_lem_316]
    exact witt_subspace_mem_lem_578 ℓ hmem

end Arithmetic2.PolynomialRingsNs1992
