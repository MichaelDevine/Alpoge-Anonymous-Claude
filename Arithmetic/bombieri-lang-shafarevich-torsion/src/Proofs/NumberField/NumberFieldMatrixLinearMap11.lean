import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.Submodule.SubmoduleLinearMapSubgroup
import Proofs.NumberField.NumberFieldMatrixSubmoduleEqZero2
import Proofs.MvPolynomial.MvpolyMatrixRingHom14

namespace AuxNs4304.AuxNs98.AuxNs6242

open AuxNs2092.K aux_sym_1701 SchemeGaloisNs CategoryTheory AlgebraicGeometry Matrix

open private of_complex_continuous_lem_14 from Proofs.NumberField.NumberFieldMatrixSubmoduleEqZero2

variable {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {m k : ℕ} {c : AuxNs6103 A.X (Fin m)}
  {U : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))}

omit [NumberField K] in
theorem aux_lem_28427 (hu : RingHomComplexDerivStruct (U := U) t u) (Z : AuxNs6204 c u k) : aux_sym_4240.aux_sym_7528.aux_sym_1065 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) Z.Ω Z.cover :=
  ⟨rfl, Z.aux_sym_5808, ⟨fun a z => aux_sym_2950.T.aux_iff_lem_303.2 (Z.kernel a z), k, Z.ne_zero, fun _ hl =>
    (aux_sym_2950.T.aux_iff_lem_303.1 hl).elim fun l' h => h ▸ Z.exponent l'⟩, U, t, u, Z.linear, ⟨hu.1, hu.2, hu.3, hu.4⟩,
    Z.det_ne_zero, Z.aux_sym_7629⟩

omit [NumberField K] in
theorem aux_sym_114 (Z : AuxNs6204 c u k)
    {φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014)))} (ga : aux_sym_9917.J.aux_sym_10526 Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).aux_decl_92 = schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92) (σ : AuxNs1944.aux_sym_34 (e '' K)) :
    ∃ F, aux_sym_8435 Z.Ω 1 F ∧ (∀ l, Z.cover l = 0 → aux_sym_79 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A))) (d : ℂ), ∀ a, Z.cover (n • a) = 0 →
        φ σ (Z.cover a) = Z.cover (U a) ∧ σ.1 (aux_sym_4578 Z.Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, Z.cover (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have aux_sym_4243 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨B, F, int, aux_sym_5811, law⟩ := aux_sym_9917.J.aux_sym_7615.conj ga aux_sym_4243
  have pr := aux_sym_9917.J.aux_sym_7615.of_linear_map_lem_2 aux_sym_4243 int fun n n₀ => (law n n₀).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩
  obtain ⟨w, hw, period, conj⟩ := aux_lem_2351 Z ga mor aux_sym_4243
  have pair := of_complex_continuous_lem_14 ga aux_sym_4243 hw period conj
  obtain rfl := aux_sym_9917.J.aux_sym_7615.aux_eq_lem_10810 ga aux_sym_4243 pr pair
  have eq (a b) : aux_sym_2950.T.MatrixLinearMapNs2.aux_sym_6682 (dim A) a b = 16 * sym a b := rfl
  refine ⟨F, (aux_sym_5811 eq).1, (aux_sym_5811 eq).2, fun n n₀ => (law n n₀).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem aux_lem_19667 (hu : RingHomComplexDerivStruct (U := U) t u) (Z : AuxNs6204 c u k) :
    ∃ X : aux_sym_280 (dim A) k (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) (aux_sym_34 (e '' K)), X.Ω = Z.Ω ∧ X.map = Z.cover ∧
      ∀ σ P, (X.action σ P).aux_decl_92 = schemeRingHomDef_27 (σ.1 : ℂ →+* ℂ) ≫ P.aux_decl_92 := by
  obtain ⟨φ, ga, mor, -⟩ := complex_eq_lem_703 (aux_lem_28427 hu Z)
  have aux_sym_1626 : SchemeGaloisNs.aux_sym_34 (e '' K) = AuxNs1944.aux_sym_34 (e '' K) := by ext; rfl
  let f := (MulEquiv.subgroupCongr aux_sym_1626).toMonoidHom
  let X : aux_sym_280 (dim A) k (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) (SchemeGaloisNs.aux_sym_34 (e '' K)) :=
    { Ω := Z.Ω
      map := Z.cover
      action := φ.comp f
      aux_sym_5808 := Z.aux_sym_5808
      ne_zero := Z.ne_zero
      surjective := (aux_lem_28427 hu Z).aux_sym_1139
      integral := Z.kernel
      exponent := Z.exponent
      conjugate := fun σ => aux_sym_114 Z ga mor (f σ) }
  exact ⟨X, rfl, rfl, fun σ P => mor (f σ) P⟩

end AuxNs4304.AuxNs98.AuxNs6242
