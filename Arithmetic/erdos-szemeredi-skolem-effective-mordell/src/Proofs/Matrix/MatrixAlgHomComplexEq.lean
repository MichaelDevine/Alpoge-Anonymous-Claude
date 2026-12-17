import Proofs.General.AuxLemmas259
import Proofs.Matrix.MatrixLinearMapComplexIff2
import Proofs.Measure.MeasureMatrixComplexEq2
import Proofs.MvPolynomial.MvpolyPolyFinrank11

namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs5336

open AuxNs4304 AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem aux_eq_lem_12245 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (a : V (Fin g))
    (b : aux_sym_6119 (Fin g) M) :
    aux_sym_3667 M Ω (AuxNs2092.K.aux_sym_5201 Ω a) b = ex (-(aux_sym_822 a.1 ⬝ᵥ AuxNs2092.K.aux_sym_5201 Ω a)) * complexDef_561 b * aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) a := by
  have e := congrFun (aux_eq_lem_3299 (P := (Ω, AuxNs2092.K.aux_sym_5201 Ω a)) h b) (.inl (.inl true))
  simp only [complexDerivDef_40, complexDef_294, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixComplexSumDef_10,
    aux_sym_5662, one_mul] at e
  rw [e, sum_lem_80 h.1, mul_mul_mul_comm, ← eq_of_complex_lem_376, neg_add_cancel, aux_eq_lem_5886, one_mul]

theorem complex_eq_of_matrix_lem_58 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (w : Fin g → ℂ) (b : aux_sym_6119 (Fin g) M) :
    aux_sym_3667 M Ω ((M : ℂ) • w) b = complexDef_561 b * aux_sym_7047 M Ω w b := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨a, rfl⟩ := P.surjective w
  rw [hP]
  have e₁ : (M : ℂ) • AuxNs2092.K.aux_sym_5201 Ω a = AuxNs2092.K.aux_sym_5201 Ω ((M : ℝ) • a) := by
    rw [complex_eq_lem_304, Complex.ofReal_natCast]
  have e₂ : aux_sym_79 1 (aux_sym_283 b) (aux_sym_4578 Ω) ((M : ℝ) • a) = aux_sym_317 M Ω a b := rfl
  rw [e₁, aux_eq_lem_12245 h, e₂, aux_sym_4990.aux_eq_lem_3278 h, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, complex_eq_lem_32,
    complex_eq_lem_304, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_natCast]
  have e₃ : ex (-((M : ℂ) * ((M : ℂ) * (aux_sym_822 a.1 ⬝ᵥ AuxNs2092.K.aux_sym_5201 Ω a)))) * ex ((M : ℂ) ^ 2 * (aux_sym_822 a.1 ⬝ᵥ AuxNs2092.K.aux_sym_5201 Ω a)) = 1 := by
    rw [← eq_of_complex_lem_376, show -((M : ℂ) * ((M : ℂ) * (aux_sym_822 a.1 ⬝ᵥ AuxNs2092.K.aux_sym_5201 Ω a))) + (M : ℂ) ^ 2 * (aux_sym_822 a.1 ⬝ᵥ AuxNs2092.K.aux_sym_5201 Ω a) = 0 by ring,
      aux_eq_lem_5886]
  linear_combination (complexDef_561 b * aux_sym_7047 M Ω (AuxNs2092.K.aux_sym_5201 Ω a) b) * e₃

private theorem of_complex_lem_729 (h : AuxNs1173 f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : AuxNs1173 (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.complex_fld_17 z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem complex_iff_lem_57 {c : ℂ} (hc : c ≠ 0) (z : Fin g → ℂ) :
    z ∈ Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c) ↔ c⁻¹ • z ∈ Λ := by
  simp only [AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · exact fun hz => ⟨_, hz, smul_inv_smul₀ hc z⟩

private theorem complex_lem_32 (h : AuxNs1173 f Λ) {c : ℂ} (hc : c ≠ 0) :
    AuxNs1173 (fun z => f (c⁻¹ • z)) (Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c)) := by
  refine ⟨h.differentiable.comp (by fun_prop), fun z => h.ne_zero _, fun z t a k => ?_,
    fun z w => ?_, ?_⟩
  · have d : fderiv ℂ (fun z => f (c⁻¹ • z)) z t = fderiv ℂ f (c⁻¹ • z) (c⁻¹ • t) := by
      have hd : HasFDerivAt (fun z => f (c⁻¹ • z))
          ((fderiv ℂ f (c⁻¹ • z)).comp (c⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
        (h.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c⁻¹)
      rw [hd.fderiv]
      rfl
    have := h.complex_fld_17 _ _ a (d.symm.trans k)
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hc)
  · rw [h.fibre, complex_iff_lem_57 hc, smul_sub]
  · obtain ⟨K, hK, hK'⟩ := h.compact
    refine ⟨(c • ·) '' K, hK.image (continuous_const_smul c), fun z => ?_⟩
    obtain ⟨w, hw, hzw⟩ := hK' (c⁻¹ • z)
    exact ⟨c • w, ⟨w, hw, rfl⟩, (complex_iff_lem_57 hc _).2 (by rwa [smul_sub, inv_smul_smul₀ hc])⟩

def complexDef_210 (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) : AddSubgroup (Fin g → ℂ) :=
  (auxDef_170 τ).map (DistribSMul.toAddMonoidHom (Fin g → ℂ) (M : ℂ))

theorem iff_of_matrix_complex_lem_3 {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) :
    z ∈ complexDef_210 τ M ↔ AuxNs5872 τ M z := by
  simp only [complexDef_210, AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply, auxDef_170,
    AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply, AuxNs5872, Dual.aux_sym_5201]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp

variable [Algebra aux_sym_7787 ℂ]

theorem tor {τ : Matrix (Fin g) (Fin g) ℂ} (hM : 0 < M) (hE : Even M) (hτ : AuxNs1904 τ) :
    aux_sym_1701.AuxNs104 (algebraMap aux_sym_7787 ℂ) (complexDef_210 τ M) (aux_sym_3667 M τ) := by
  have s : aux_sym_4990 τ := hτ.1
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let L : (aux_sym_6119 (Fin g) M → ℂ) ≃L[ℂ] (aux_sym_6119 (Fin g) M → ℂ) :=
    .piCongrRight fun b => .unitsEquivAut ℂ (Units.mk0 (complexDef_561 b) (ne_zero_of_complex_lem_37 _))
  have hf : (fun z => (L ∘ aux_sym_7047 M τ) ((M : ℂ)⁻¹ • z)) = aux_sym_3667 M τ := by
    funext z b
    conv_rhs => rw [← smul_inv_smul₀ M₀ z]
    rw [complex_eq_of_matrix_lem_58 s]
    exact mul_comm _ _
  have E : AuxNs1173 (aux_sym_3667 M τ) (complexDef_210 τ M) := by
    rw [← hf]
    exact complex_lem_32 (of_complex_lem_729 (aux_lem_1779 s hE hM.ne') L) M₀
  refine ⟨E.differentiable, E.ne_zero, E.fibre, E.complex_fld_17, E.compact, fun z n n₀ hz => ?_⟩
  obtain ⟨m, hm⟩ := (iff_of_matrix_complex_lem_3 _).1 hz
  obtain ⟨y, κ, hκ⟩ := hτ.2 M (fun j => (M * m j : ℚ) / n) hM
  refine ⟨κ, y, ?_⟩
  have hz' : z = Dual.aux_sym_5201 τ (fun j => (M * m j : ℚ) / n) := by
    have n₀' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [← inv_smul_smul₀ n₀' z, Nat.cast_smul_eq_nsmul ℂ, hm]
    simp only [Dual.aux_sym_5201, ← mulVec_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hz']
  exact hκ

end aux_sym_5167.aux_sym_6953.Dual.AuxNs5336
