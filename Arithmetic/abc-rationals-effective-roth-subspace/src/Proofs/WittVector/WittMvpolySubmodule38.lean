import Proofs.MvPolynomial.MvpolyDetLinearMap3

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

section aux_sym_1286
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]

private def aux_sym_1286 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))

private theorem coeff_eq_lem_146 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (aux_sym_1286 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [aux_sym_1286, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

private theorem aux_sym_1744 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    aux_sym_1286 ℓ (F + G) = aux_sym_1286 ℓ F + aux_sym_1286 ℓ G := by
  ext b
  simp [coeff_eq_lem_146]

private theorem eq_of_linear_map_lem_53 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    aux_sym_1286 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [coeff_eq_lem_146, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ

private theorem alg_hom_eq_of_mvpoly_linear_map_lem_3 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    aux_sym_1286 ℓ (map (algebraMap K L) F * G) = F * aux_sym_1286 ℓ G := by
  classical
  ext b
  rw [coeff_eq_lem_146, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_eq_lem_146, ← Algebra.smul_def, map_smul, smul_eq_mul]

end aux_sym_1286

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]

omit [Fact p.Prime] in
private theorem aux_lem_7092 (R : Type) [Field R] (c : R) : aux_sym_2528 p dep R (C c) = C c := by
  rw [aux_sym_2528, aeval_C, algebraMap_eq]

omit [Fact p.Prime] in
private theorem alg_hom_coeff_eq_lem_5 (l : ι) :
    map (algebraMap K L) ((aux_sym_3790 p dep K l).coeff 0) = (aux_sym_3790 p dep L l).coeff 0 := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

omit [Fact p.Prime] in
private theorem alg_hom_eq_of_mvpoly_lem_2 (g : MvPolynomial ι K) :
    map (algebraMap K L) (aux_sym_2528 p dep K g) = aux_sym_2528 p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [aux_sym_2528, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [aux_sym_2528, aeval_X, map_pow, alg_hom_coeff_eq_lem_5]

omit [Fact p.Prime] in
private theorem eq_of_mvpoly_linear_map_lem_4 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    aux_sym_1286 ℓ (aux_sym_2528 p dep L h) = aux_sym_2528 p dep K (aux_sym_1286 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) = C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [eq_of_linear_map_lem_53, e L c, e K (ℓ c), map_mul, map_mul, aux_lem_7092, aux_lem_7092]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← alg_hom_eq_of_mvpoly_lem_2, mul_comm, alg_hom_eq_of_mvpoly_linear_map_lem_3, ← monomial_zero', eq_of_linear_map_lem_53, monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, aux_sym_1744, hf, hg, aux_sym_1744, map_add]

private theorem mem_of_linear_map_alg_hom_lem (ℓ : L →ₗ[K] K) {c : ℝ} {Q : AuxStruct4 K dep} {x : AuxStruct4 L dep}
    (hx : x ∈ aux_sym_7393 p c (map (algebraMap K L) Q)) : aux_sym_1286 ℓ x ∈ aux_sym_7393 p c Q := by
  suffices h : ∀ G : AuxStruct4 L dep, aux_sym_1286 ℓ (G * x) ∈ aux_sym_7393 p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [aux_lem_10795, mul_comm, alg_hom_eq_of_mvpoly_linear_map_lem_3]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show aux_sym_1286 ℓ (0 : AuxStruct4 L dep) = 0 by ext b; simp [coeff_eq_lem_146]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, aux_sym_1744]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _

theorem aux_lem_32418 : auxDef_11722 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ h_step_3007
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ submoduleDef_85 p _ L 1 γ := by
    rw [submoduleDef_85, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' h_step_3007
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨aux_sym_1286 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← coeff_eq_lem_146, e]
    rfl
  · rw [coeff_eq_lem_146, e, map_zero]
  · rw [← eq_of_mvpoly_linear_map_lem_4]
    exact mem_of_linear_map_alg_hom_lem ℓ hmem

end aux_sym_5167.aux_sym_9444
