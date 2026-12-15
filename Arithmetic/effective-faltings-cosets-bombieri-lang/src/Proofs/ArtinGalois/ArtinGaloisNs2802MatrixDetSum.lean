module
public import Proofs.ArtinGalois.ArtinGaloisNs2802MatrixLinearMem
public import Proofs.MatrixLinear.MatrixLinearNs1810MatrixLinearEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open NumberField Height Module MvPolynomial AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

private theorem matrix_det_sum_eq_lem_18 {K : Type} [Field K] [CharZero K] {p m d : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K)
    (b b' : Basis (Fin d) K (Derivation ℚ K K)) (J : Fin d → Fin p) :
    (Matrix.of fun i t => ∑ l, V (J i) l * b' t (z l)).det =
      (Matrix.of fun i t => ∑ l, V (J i) l * b t (z l)).det * (b.toMatrix b').det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i t
  have h : ∀ x, b' t x = ∑ u, b.toMatrix b' u t * b u x := by
    intro x
    conv_lhs => rw [← b.sum_toMatrix_smul_self b' t]
    rw [MatrixLinearNs1810.sum_mem_lem_2000]
    simp [smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => by ring

private theorem matrix_det_ne_zero_lem_36 {K M : Type} [Field K] [AddCommGroup M] [Module K M] {d : ℕ}
    (b b' : Basis (Fin d) K M) : (b.toMatrix b').det ≠ 0 := by
  have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem artin_galois_prop_of_sum_lem_16 (S : MatrixLinearNs708) (g : ℕ) (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ)
    (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_2 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (h_scheme_eq_hyp_10 : ∀ D, MatrixLinearNs836 w D → D = 0)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (coeff_ne_zero_of_val_lem : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => mvpolyPolyAbsDef θ lam y t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => mvpolyPolyAbsDef θ lam y t))
      (mvpolyPolyAbsDef θ lam y i)) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (j₀ : Fin N) :
    ∃ J : Fin (d + 1) → Fin d → Fin p, mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J 0) ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin d =>
        mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J s.succ) / mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J 0) := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let V : Fin p → Fin (S.r + 1) → gen (mvpolyPolyAbsDef θ lam y) := coeff S θ lam y hθ n o j₀
  let z : Fin (S.r + 1) → gen (mvpolyPolyAbsDef θ lam y) := core_arithmetic_nonempty_lem S θ lam y j₀
  have core_arithmetic_le_lem_1142 : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have h_le_hyp_4532 : ∀ D : Derivation S.E C C, w D = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    have h := (hy j₀).2.2.2 D i
    rw [nsmul_eq_mul] at h
    have h2 : w D i = (n j₀ : C)⁻¹ * ∑ b, lam (i, b) • S.ω.value_2 b (o j₀) (fun l => y (j₀, l)) D := by
      rw [h, inv_mul_cancel_left₀ core_arithmetic_le_lem_1142]
    rw [h2]
    simp only [PolynomialRingsNs1216.value_2, Algebra.smul_def, Finset.mul_sum, V, z, coeff, sumDef_240, core_arithmetic_nonempty_lem, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have polynomial_rings_eq_lem_148 : ∀ (D D' : Derivation S.E C C) i, D (w D' i) - D' (w D i) = w ⁅D, D'⁆ i := by
    intro D D' i
    have core_arithmetic_eq_lem_15176 : ∀ X : Derivation S.E C C,
        (n j₀ : C) * w X i = ∑ b, lam (i, b) • S.ω.value_2 b (o j₀) (fun l => y (j₀, l)) X := fun X => by
      rw [← nsmul_eq_mul]; exact ((hy j₀).2.2.2 X i).symm
    have hc : ∀ b, D (S.ω.value_2 b (o j₀) (fun l => y (j₀, l)) D') - D' (S.ω.value_2 b (o j₀) (fun l => y (j₀, l)) D) =
        S.ω.value_2 b (o j₀) (fun l => y (j₀, l)) (⁅D, D'⁆ : Derivation S.E C C) := by
      intro b
      have h_eq_hyp_9734 : (⇑(⁅D.restrictScalars S.k, D'.restrictScalars S.k⁆ : Derivation S.k C C) : C → C) = ⇑(⁅D, D'⁆ : Derivation S.E C C) :=
        funext fun a => by simp [Derivation.commutator_apply]
      have h := S.closed C (o j₀) (fun l => y (j₀, l)) (hy j₀).2.2.1 b (D.restrictScalars S.k)
        (D'.restrictScalars S.k)
      rw [h_eq_hyp_9734] at h
      exact h
    have hmul : ∀ (X : Derivation S.E C C) (c : C), X ((n j₀ : C) * c) = (n j₀ : C) * X c := fun X c => by
      simp [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul]
    refine mul_left_cancel₀ core_arithmetic_le_lem_1142 ?_
    rw [mul_sub, ← hmul, ← hmul, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.map_smul, Derivation.map_smul, ← smul_sub, hc]
  have h_eq_hyp_506 : ∀ D, w D = 0 → MatrixLinearNs836 w D := fun D hD u => ⟨⁅D, u⁆, funext fun i => by
    have h := polynomial_rings_eq_lem_148 D u i
    rw [hD] at h
    simpa using h⟩
  have hinj : ∀ D : Derivation S.E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0 :=
    fun D h => h_scheme_eq_hyp_10 D (h_eq_hyp_506 D (by rw [h_le_hyp_4532]; exact h))
  have h_step_hyp_50806 : ∀ D, MatrixLinearNs836 (fun (D : Derivation S.E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0 :=
    fun D h => h_scheme_eq_hyp_10 D (by rw [funext h_le_hyp_4532]; exact h)
  have h_exists_hyp_186 : ∃ D : Derivation S.E C C, D ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := coeff_ne_zero_of_val_lem
    let x : gen (mvpolyPolyAbsDef θ lam y) := ⟨mvpolyPolyAbsDef θ lam y t₀, IntermediateField.subset_adjoin _ _ ⟨t₀, rfl⟩⟩
    have matrix_linear_mem_lem_1702 : Transcendental ℚ (mvpolyPolyAbsDef θ lam y t₀) := hind.transcendental ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y)), δ x ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : IsAlgebraic (⊥ : IntermediateField ℚ (gen (mvpolyPolyAbsDef θ lam y))) x :=
        GeneratedCotangent.polynomial_rings_prop_lem_1072 ⊥ fun D _ => h D
      haveI : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ (gen (mvpolyPolyAbsDef θ lam y))) :=
        Algebra.IsAlgebraic.of_finite ℚ _
      exact matrix_linear_mem_lem_1702 ((h1.restrictScalars ℚ).algHom (gen (mvpolyPolyAbsDef θ lam y)).val)
    obtain ⟨Δ, hΔ⟩ := MatrixLinearNs1810.core_arithmetic_eq_lem_266 (gen (mvpolyPolyAbsDef θ lam y)) hE δ
    refine ⟨Δ, fun h0 => hδ (Subtype.ext ?_)⟩
    have h := hΔ x
    rw [h0] at h
    simpa using h.symm
  have hfg : ∃ (m : ℕ) (ξ : Fin m → gen (mvpolyPolyAbsDef θ lam y)), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, matrix_linear_eq_lem_1924 (mvpolyPolyAbsDef θ lam y)⟩
  obtain ⟨h_nonempty_hyp_30, h_step_hyp_3516, h_step_hyp_42880⟩ :=
    MatrixLinearNs1810.polynomial_rings_prop_of_sum_lem_22 (gen (mvpolyPolyAbsDef θ lam y)) hfg hE V z h_exists_hyp_186 hinj h_step_hyp_50806
  have hK : (⊤ : IntermediateField ℚ (gen (mvpolyPolyAbsDef θ lam y))).FG :=
    ⟨Finset.univ.image (combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y)), by simpa using matrix_linear_eq_lem_1924 (mvpolyPolyAbsDef θ lam y)⟩
  obtain ⟨d', val_lt_lem_122, J, -, h_lt_hyp_1466, h_lin_indep_hyp_66⟩ := MatrixLinearNs1810.matrix_linear_exists_of_sum_lem_6 hK V z h_nonempty_hyp_30 h_step_hyp_3516 h_step_hyp_42880
  have hd : d' = d := by
    have h1 := Module.finrank_eq_card_basis deriv_sum_eq_of_coeff_lem
    have h2 := Module.finrank_eq_card_basis val_lt_lem_122
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hd
  have hP := matrix_det_ne_zero_lem_36 deriv_sum_eq_of_coeff_lem val_lt_lem_122
  have hm : ∀ s, (Matrix.of fun i t => ∑ l, V (J s i) l * val_lt_lem_122 t (z l)).det =
      mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J s) * (deriv_sum_eq_of_coeff_lem.toMatrix val_lt_lem_122).det :=
    fun s => matrix_det_sum_eq_lem_18 V z deriv_sum_eq_of_coeff_lem val_lt_lem_122 (J s)
  refine ⟨J, fun h => h_lt_hyp_1466 (by rw [hm, h, zero_mul]), ?_⟩
  have h_eq_hyp_9734 : (fun s : Fin _ => mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J s.succ) / mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem (J 0)) =
      fun s => (Matrix.of fun i t => ∑ l, V (J s.succ i) l * val_lt_lem_122 t (z l)).det /
        (Matrix.of fun i t => ∑ l, V (J 0 i) l * val_lt_lem_122 t (z l)).det := by
    funext s
    rw [hm, hm, mul_div_mul_right _ _ hP]
  rw [h_eq_hyp_9734]
  exact h_lin_indep_hyp_66

end Corollaries.LogCotangent.ArtinGaloisNs2802
