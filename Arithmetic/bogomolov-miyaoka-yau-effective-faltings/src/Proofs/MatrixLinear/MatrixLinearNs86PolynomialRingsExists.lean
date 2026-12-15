import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart8

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem MatrixLinearNs2006.polynomial_rings_exists_lem_6 (cl : LinearRecurrenceNs64) (co : IsMatrixLinearIffPred34) (la : IsMatrixLinearExistsPred214) (lo : IsMatrixLinearExistsPred52) {k F : Type} [Field k] [Field F]
    [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F) (d : Derivation ℤ k k) {D : Finset (Place k F)} (hD : D.Nonempty)
    {z : Place k F → F} (hz : ∀ P ∈ D, P.nat_deg_exists_lem (z P) = 1) (N₀ : ℕ) : ∃ a, ∃ N ≥ N₀, ConvexMeasureNs256 d a ∧ CoreArithmeticNs524 a D z N := by
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la k F X).1 d 0
  obtain ⟨D₁, N₁, hp⟩ := (lo k F X d a₀ ha₀).1
  obtain ⟨Q, hQ⟩ := hD
  obtain ⟨f, h1, h2⟩ := cl.val_fld_5480 k F ((D₁ ∪ X.K.support).erase Q) Q
    (fun P => -(a₀ P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18)) X.K (by simp)
  refine ⟨a₀ + mvpoly_poly_val_exists_lem X f, N₀ + 1 + ∑ x ∈ D, (x.nat_deg_exists_lem ((a₀ + mvpoly_poly_val_exists_lem X f) (z x))).natAbs, by omega, core_arithmetic_prop_lem_3708 ha₀ f,
    fun P hP => ⟨hz P hP, Or.inr ?_⟩, fun P hP => ?_⟩
  · have := Finset.single_le_sum (f := fun x : Place k F => (x.nat_deg_exists_lem ((a₀ + mvpoly_poly_val_exists_lem X f) (z x))).natAbs)
      (fun _ _ => Nat.zero_le _) hP
    omega
  · have hp1 := P.matrix_linear_exists_lem_1188 cl.val_fld_3306
    have coeff_ne_zero_of_val_lem : P ≠ Q := fun h => hP (h ▸ hQ)
    by_cases hS : P ∈ (D₁ ∪ X.K.support).erase Q
    · have h0 := X.matrix_linear_ne_zero_lem_434 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 P hp1
      convert (core_arithmetic_iff_lem_416 (X := X) co hp1 0 _).1 (by simpa using h1 P hS) using 1
      simp only [Derivation.add_apply, core_arithmetic_eq_lem_21132]
      field_simp
      ring
    · have h3 : P ∉ D₁ ∧ X.K P = 0 := by simpa [coeff_ne_zero_of_val_lem] using hS
      exact cl.artinGaloisDef_482 k F P _ _ _ (hp.2 P h3.1) ((core_arithmetic_iff_lem_416 co hp1 0 f).1 (by simpa [h3.2] using h2 P hS coeff_ne_zero_of_val_lem))

theorem matrix_linear_eq_lem_498 : IsMatrixLinearEqPred1668 := by
  intro cl co la lo matrix_linear_iff_lem_120 rc norm_le_lem_972 be fl L Ω F _ _ _ _ _ _ t ht hg X b S M hM d D hd hD
  obtain ⟨N₀, hN₀⟩ := fl L Ω F t ht hg X b S M hM D hD
  have hz : ∀ x ∈ D, x.nat_deg_exists_lem (cen M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  obtain ⟨i₁⟩ := S.pos
  obtain ⟨x₁, hx₁, -⟩ := hD.2.2 i₁
  obtain ⟨a₁, N, hN, ha₁, hp₁⟩ := MatrixLinearNs2006.polynomial_rings_exists_lem_6 cl co la lo X d ⟨x₁, hx₁⟩ hz N₀
  obtain ⟨w₀, hw₀, matrix_linear_mem_of_val_lem_10⟩ := be L Ω F t ht hg X b S M hM (X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)))
    (fun i => a₁ (M.z i)) (fun i => X.D (M.z i)) (cl.val_fld_3990 _ _ _)
  have hp : CoreArithmeticNs524 (a₁ + mvpoly_poly_val_exists_lem X (-w₀)) D (cen M) N := hp₁.add cl ((sum_iff_lem_6 cl co hz _).2 (neg_mem hw₀))
  have ha := core_arithmetic_prop_lem_3708 (X := X) ha₁ (-w₀)
  have ev : ∀ i, (a₁ + mvpoly_poly_val_exists_lem X (-w₀)) (M.z i) = a₁ (M.z i) - w₀ * X.D (M.z i) := fun i => by
    simp [sub_eq_add_neg]
  refine ⟨_, N, hd, ha, hD, hp, ?_⟩
  generalize a₁ + mvpoly_poly_val_exists_lem X (-w₀) = a at *
  simp only [← ev] at matrix_linear_mem_of_val_lem_10
  by_contra! h_eq_hyp_6070
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => M.v i (a (M.z i))
  obtain ⟨c, hc⟩ := hM.group i₀ (a (M.z i₀))
  have le : ∀ i, M.v i (a (M.z i)) ≤ b.1 c := fun i => by
    rw [← hc, ← hi₀]
    exact Finset.le_sup (f := fun i => M.v i (a (M.z i))) (Finset.mem_univ i)
  have c1 : 1 < b.1 c := h_eq_hyp_6070.elim fun i hi => hi.trans_le (le i)
  have cp : 0 < b.1 c := zero_lt_one.trans c1
  have c0 : c ≠ 0 := by simpa using cp.ne'
  have matrix_linear_le_lem_2338 : ∀ e, b.1 e ≤ 1 → b.1 (c⁻¹ * e) < 1 := fun e he => by
    rw [map_mul, map_inv₀, inv_mul_lt_iff₀ cp, mul_one]
    exact he.trans_lt c1
  have hI : Integral M b.1 (c⁻¹ • d) (algebraMap Ω F c⁻¹ • a) D N := by
    refine ⟨fun e => ?_, matrix_linear_prop_lem_6 ha _, hD, hp.smul cl _, fun i => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ cp]
      exact (hd e).trans (le_mul_of_one_le_left' c1.le)
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, hM.ext, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact le i
  obtain ⟨hs, -, hn⟩ := norm_le_lem_972 L Ω F t ht hg X b S M hM _ _ D N hI fun l => matrix_linear_le_lem_2338 _ ((hd _).trans (b.artin_galois_exists_lem_4 l))
  obtain ⟨w, hw, core_arithmetic_eq_lem_15176, hr⟩ := hN₀ N hN _ hs fun β hβ => by
    obtain ⟨e, e0, -, he⟩ := (hM.par β).2.2 hβ
    refine (matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM).2.1 _ _ _ (hn β hβ e he) ?_
    rw [MatrixLinearExpansionNs, map_zero, sub_zero, Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    refine matrix_linear_le_lem_2338 _ ?_
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using e0))]
    exact hd e
  refine absurd (matrix_linear_mem_of_val_lem_10 (w₀ + c • w) (add_mem hw₀ (Submodule.smul_mem _ _ ((sum_iff_lem_6 cl co hz _).1 hw)))) ?_
  rw [not_le, hi₀, hc, Finset.sup_lt_iff cp]
  intro i _
  have h1 := (hM.toCoreArithmeticNs1792.zmod_iff_lem_40 (hI.size i) (core_arithmetic_eq_lem_15176 i)).1 (congrFun hr i).symm
  have h2 : a₁ (M.z i) - (w₀ + c • w) * X.D (M.z i) =
      c • ((algebraMap Ω F c⁻¹ • a) (M.z i) - mvpoly_poly_val_exists_lem X w (M.z i)) := by
    have : algebraMap Ω F c ≠ 0 := by simpa using c0
    simp only [Derivation.smul_apply, ev, core_arithmetic_eq_lem_21132, Algebra.smul_def, map_inv₀, Algebra.algebraMap_self,
      RingHom.id_apply]
    field_simp
    ring
  rw [h2, hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_834]
  exact mul_lt_of_lt_one_right cp h1

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
