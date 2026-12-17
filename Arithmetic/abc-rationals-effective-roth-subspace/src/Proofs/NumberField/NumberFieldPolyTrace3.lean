import Proofs.NumberField.NumberFieldPolyFinrankExists
import Proofs.NumberField.NumberFieldPolyMatrixEq13

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open NumberField Module Polynomial

variable {F : Type} [Field F] [NumberField F]

def polyCoeffSumDef_3 (f : ℤ[X]) (θ : 𝓞 F) (a : ℕ) : 𝓞 F :=
  ∑ i ∈ Finset.range (f.natDegree - a), f.coeff (a + 1 + i) • θ ^ i

omit [NumberField F] in
private theorem coeff_eq_of_poly_lem_8 (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : a < f.natDegree) :
    polyCoeffSumDef_3 f θ a = polyCoeffSumDef_3 f θ (a + 1) * θ + (f.coeff (a + 1) : 𝓞 F) := by
  unfold polyCoeffSumDef_3
  rw [show f.natDegree - a = f.natDegree - (a + 1) + 1 by omega, Finset.sum_range_succ',
    Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a + 1 + (i + 1) = a + 1 + 1 + i by ring, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    ring
  · simp [zsmul_eq_mul]

omit [NumberField F] in
private theorem eq_zero_of_poly_lem_43 (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : f.natDegree ≤ a) :
    polyCoeffSumDef_3 f θ a = 0 := by
  simp [polyCoeffSumDef_3, Nat.sub_eq_zero_of_le ha]

private theorem alg_hom_coeff_eq_lem_2 {θ : 𝓞 F} {f : ℤ[X]}
    (hf : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ)) (a : ℕ) :
    (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (polyCoeffSumDef_3 f θ a) := by
  have aux_sym_8921 : (minpolyDiv ℚ (θ : F)).natDegree + 1 = f.natDegree := by
    rw [natDegree_minpolyDiv_succ (IsIntegral.of_finite ℚ _), hf,
      natDegree_map_eq_of_injective (RingHom.injective_int _)]
  induction h : f.natDegree - a generalizing a with
  | zero =>
    rw [eq_zero_of_poly_lem_43 f θ (by omega), coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  | succ k ih =>
    rw [coeff_minpolyDiv, ih (a + 1) (by omega), coeff_eq_of_poly_lem_8 f θ (a := a) (by omega), hf,
      coeff_map]
    simp only [map_add, map_mul, map_intCast, eq_intCast, RingOfIntegers.coe_eq_algebraMap]
    ring

theorem sum_ne_zero_of_poly_lem_2 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : AuxNs4956.NumberFieldPolyFinrankStruct F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (l
        : μ × Fin d → ℤ)
    (h : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0) :
    ∑ i, (∑ a : Fin d, l (i, a) • polyCoeffSumDef_3 f θ a) * y i = 0 ∧
      (l ≠ 0 → (fun i => ∑ a : Fin d, l (i, a) • polyCoeffSumDef_3 f θ a) ≠ 0) := by
  classical
  have hind := AuxNs6657.lin_indep_lem_3 d θ hT.linearIndependent
  have aux_sym_2099 : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ) := by
    refine AuxNs6657.eq_of_poly_lem_143 d _ hind f hT.monic hT.natDegree_eq ?_
    rw [← AuxNs6657.aeval_eq_lem_38, hT.aeval_eq_zero]
    rfl
  have hd : 0 < d := hT.finrank_eq ▸ Module.finrank_pos
  set pb := AuxNs6657.finrankLinIndepDef d (θ : F) hind hT.finrank_eq hd
  set b : Basis (Fin d) ℚ F := pb.basis
  have hb : ∀ a, b a = algebraMap (𝓞 F) F θ ^ (a : ℕ) :=
    AuxNs6657.eq_of_finrank_lin_indep_lem_2 d (θ : F) hind hT.finrank_eq hd
  set δ : F := aeval (θ : F) (derivative (minpoly ℚ (θ : F)))
  have hδ : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ (θ : F)).aeval_derivative_ne_zero (minpoly.aeval ℚ _)
  have h_step_35907 : ∀ a : Fin d, algebraMap (𝓞 F) F (polyCoeffSumDef_3 f θ a) = δ * b.traceDual a := by
    intro a
    have e : b.traceDual a = (minpolyDiv ℚ (θ : F)).coeff a / δ :=
      Basis.traceDual_powerBasis_eq pb a
    rw [← alg_hom_coeff_eq_lem_2 aux_sym_2099, e, mul_div_cancel₀ _ hδ]
  have aux_sym_8282 : ∀ (x : 𝓞 F) a,
      (Δ : ℚ) * Algebra.trace ℚ F (algebraMap (𝓞 F) F x * b.traceDual a) = co x a := by
    intro x a
    have e : (Δ : ℚ) • algebraMap (𝓞 F) F x = ∑ a, (co x a : ℚ) • b a := by
      simpa [hb, map_sum, zsmul_eq_mul, Rat.smul_def] using
        congrArg (algebraMap (𝓞 F) F) (hT.aux_sym_684 x)
    rw [← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply, Basis.traceDual_traceDual,
      ← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, e, b.repr_sum_self]
  set c : μ → F := fun i => ∑ a, (l (i, a) : ℚ) • b.traceDual a
  have hc : ∀ i, algebraMap (𝓞 F) F (∑ a, l (i, a) • polyCoeffSumDef_3 f θ a) = δ * c i := by
    intro i
    simp only [c, map_sum, map_zsmul, h_step_35907, Finset.mul_sum, mul_smul_comm, Int.cast_smul_eq_zsmul]
  have hz : ∑ i, c i * algebraMap (𝓞 F) F (y i) = 0 := by
    refine b.traceDual.forall_coord_eq_zero_iff.mp fun j => ?_
    rw [Basis.coord_apply, Basis.traceDual_repr_apply, Algebra.traceForm_apply]
    refine (mul_eq_zero.mp ?_).resolve_left (Int.cast_ne_zero.mpr hT.ne_zero : (Δ : ℚ) ≠ 0)
    rw [← Int.cast_zero, ← h j, Fintype.sum_prod_type]
    simp only [c, Int.cast_sum, Int.cast_mul, ← aux_sym_8282, Finset.sum_mul, Finset.mul_sum, map_sum,
      hb, smul_mul_assoc, map_smul, smul_eq_mul, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring_nf
  refine ⟨RingOfIntegers.coe_injective ?_, fun hl hc0 => hl ?_⟩
  · simp only [map_sum, map_mul, hc, map_zero, mul_assoc, ← Finset.mul_sum, hz, mul_zero]
  · ext ⟨i, a⟩
    have hci : c i = 0 := by
      simpa [hδ] using (hc i).symm.trans (congrArg (algebraMap (𝓞 F) F) (congrFun hc0 i))
    exact_mod_cast Fintype.linearIndependent_iff.mp b.traceDual.linearIndependent _ hci a

end aux_sym_4781.aux_sym_5681.aux_sym_309
