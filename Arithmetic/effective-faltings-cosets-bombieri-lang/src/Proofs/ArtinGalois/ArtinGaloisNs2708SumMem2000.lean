module
public import Proofs.ArtinGalois.ArtinGaloisNs2708SumEq372
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2708
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem sum_mem_lem_2000 {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 :=
  ⟨X none, X_ne_zero _, mvpoly_poly_inj_le_lem_8 _, by simp⟩

private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 1 := by
  have hX : mvpolyPolySuppDef_48 (X none : MvPolynomial (Option τ) ℤ) = 1 := mvpoly_poly_supp_eq_zero_lem_6 _ _
  have h1 : mvpolyPolySuppDef_48 (1 : MvPolynomial (Option τ) ℤ) = 1 := by
    simpa using mvpoly_poly_supp_eq_zero_lem_6 (0 : Option τ →₀ ℕ) (1 : ℤ)
  refine ⟨X none - 1, fun h => ?_, (tot_deg_iff_of_mvpoly_poly_lem_2).2 ⟨(totalDegree_sub _ _).trans ?_, ?_⟩, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · simp
  · rw [sub_eq_add_neg]
    refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    rw [mvpoly_poly_supp_le_lem_90, hX, h1]
    norm_num

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1024 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (σ : Fin n → Fin S.ω.g) (zmodDef_48 : ∀ i j, S.artinGaloisDef_1510 (D i) P (σ j) = if i = j then 1 else 0)
    (h_step_hyp_36800 : ∀ i j, D i (algebraMap C Ω (Γ.u j)) = 0)
    (h_mem_hyp_2074 : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      D' = ∑ s, S.artinGaloisDef_1510 D' P (σ s) • D s) (i : Fin n) (l : Fin (S.r + 1)) :
    AlgOfSize (G^[3] g) (Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t) (D i (ξ l)) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨-, h_step_hyp_56674, -, -, -, -, -, h_step_hyp_12012, -⟩ := hT.1
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun j => algebraMap C Ω (Γ.u j)) fun t : Γ.T => ξ t
  let E : ArtinGaloisNs758 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := y, indep := Γ.basis.1 }
  have h_le_hyp_13138 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have h_step_hyp_53530 : S.r + 1 ≤ g := hD.2.2.2.1
  have h_le_hyp_5486 : Fintype.card Γ.T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using Finset.card_le_univ Γ.T
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ g := by
    have h1 := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hg1 : 1 ≤ g := by omega
  have hθ : AlgOfSize g y (algebraMap S.k Ω θ) := by
    obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, h_step_hyp_38966.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k Ω).toIntAlgHom μ
      rw [h_step_hyp_47262, map_zero] at h
      exact h.symm
  have : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have h_step_hyp_63364 : ∀ f : S.E, IsAlgebraic ℚ (algebraMap S.E Ω f) := fun f =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
  have hb : ∀ t : Γ.T, ∃ v : Derivation S.E Ω Ω,
      ∀ s, v (y s) = Sum.elim (fun _ => (0 : Ω)) (fun t' : Γ.T => if t' = t then 1 else 0) s := by
    intro t
    obtain ⟨D₀, h_eq_hyp_3386⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_168 (E := ℚ) (C := Ω) (K := Ω) Γ.basis.1
      (Sum.elim (fun _ => (0 : Ω)) fun t' : Γ.T => if t' = t then 1 else 0)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := S.E) (K := Ω) D₀ fun f =>
      MatrixLinearNs1930.schemes_curves_eq_zero_lem_154 D₀ (h_step_hyp_63364 f)
    exact ⟨v, fun s => (core_arithmetic_eq_lem_15176 _).trans (h_eq_hyp_3386 s)⟩
  choose b hb using hb
  have hbu : ∀ t j, b t (algebraMap C Ω (Γ.u j)) = 0 := fun t j => hb t (Sum.inl j)
  have h_eq_hyp_9744 : ∀ t t' : Γ.T, b t (ξ t') = if t' = t then 1 else 0 := fun t t' => hb t (Sum.inr t')
  have h_step_hyp_42754 : ∀ (t : Γ.T) (l : Fin (S.r + 1)), AlgOfSize (G g) y (b t (ξ l)) := by
    intro t l
    refine h_step_hyp_12012 E g ((b t).restrictScalars ℚ) (ξ l) ⟨hcard, hcard, fun s => ?_⟩ (Γ.size l)
    change AlgOfSize g y (b t (y s))
    rw [hb t s]
    rcases s with j | t'
    · exact (matrix_linear_le_lem_1434 y).mono hg1
    · simp only [Sum.elim_inr]
      split_ifs
      · exact (polynomial_rings_prop_lem_778 y).mono hg1
      · exact (matrix_linear_le_lem_1434 y).mono hg1
  have matrix_linear_eq_lem_5150 : ∀ D' : Derivation S.E Ω Ω, (∀ j, D' (algebraMap C Ω (Γ.u j)) = 0) →
      ∀ x, D' x = ∑ t : Γ.T, D' (ξ t) * b t x := by
    intro D' hD' x
    let D'' : Derivation S.E Ω Ω := D' - ∑ t : Γ.T, D' (ξ t) • b t
    have h_step_hyp_27502 : ∀ z, D'' z = D' z - ∑ t : Γ.T, D' (ξ t) * b t z := fun z => by
      simp only [D'', Derivation.sub_apply, sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul]
    have h0 : D'' x = 0 := by
      refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 (D''.restrictScalars ℚ) (S := Set.range y) ?_
        (Γ.basis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j | t', rfl⟩
      · change D'' (algebraMap C Ω (Γ.u j)) = 0
        rw [h_step_hyp_27502, hD' j, Finset.sum_eq_zero fun t _ => by rw [hbu t j, mul_zero], sub_zero]
      · change D'' (ξ t') = 0
        rw [h_step_hyp_27502, Finset.sum_eq_single t' (fun t _ ht => by rw [h_eq_hyp_9744 t t', if_neg (Ne.symm ht), mul_zero])
          (by simp), h_eq_hyp_9744, if_pos rfl, mul_one, sub_self]
    rw [h_step_hyp_27502] at h0
    exact sub_eq_zero.1 h0
  have h_step_hyp_54974 : ∀ (D' : Derivation S.E Ω Ω) a, S.artinGaloisDef_1510 D' P a = ∑ l, aeval ξ (S.ω.c a o l) * D' (ξ l) :=
    fun D' a => sum_eq_lem_372 S Γ.mvpolyPolyCardDef_18 Γ.convex_measure_prop_lem_1812 D' a
  let M : Matrix (Fin n) Γ.T Ω := fun s t => S.artinGaloisDef_1510 (b t) P (σ s)
  let N : Matrix Γ.T (Fin n) Ω := fun t i => D i (ξ t)
  have hNM : N * M = 1 := by
    ext t' t
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := DFunLike.congr_fun (h_mem_hyp_2074 (b t) (hbu t)) (ξ t')
    rw [sum_mem_lem_2000, h_eq_hyp_9744] at h
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    simp only [N, M]
    rw [h]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hMN : M * N = 1 := by
    ext s i'
    have h1 : (if s = i' then (1 : Ω) else 0) = S.artinGaloisDef_1510 (D i') P (σ s) := by
      rw [zmodDef_48 i' s]
      by_cases h : s = i'
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [Matrix.mul_apply, Matrix.one_apply, h1]
    simp only [M, N, h_step_hyp_54974, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [matrix_linear_eq_lem_5150 (D i') (h_step_hyp_36800 i') (ξ l), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h_finrank_hyp_70 : Fintype.card Γ.T = n := by
    let f : (Γ.T → Ω) ≃ₗ[Ω] (Fin n → Ω) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  have hn : n ≤ g := by omega
  let e : Fin n ≃ Γ.T := (Fintype.equivFinOfCardEq h_finrank_hyp_70).symm
  let M' : Matrix (Fin n) (Fin n) Ω := M.submatrix id e
  have h_le_hyp_7792 : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have diff_det_eq_of_matrix_lem_6 : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse h_le_hyp_7792
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv h_le_hyp_7792, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  choose q hq hqc using fun s l => hD.2.2.2.2.2.2.2 (σ s) o l
  let h_step_hyp_12174 : Option (Fin (S.r + 1)) → Ω := fun o' => o'.elim (algebraMap S.k Ω θ) ξ
  have hc : ∀ s l, aeval ξ (S.ω.c (σ s) o l) = aeval h_step_hyp_12174 (q s l) := fun s l => by
    rw [GeneratedCotangent.polynomial_rings_eq_of_mvpoly_poly_lem_426 θ (q s l) h_step_hyp_12174 rfl, hqc s l]
    rfl
  let w : Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1)) → Ω := Sum.elim h_step_hyp_12174 fun p => b p.1 (ξ p.2)
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ) :=
    fun s s' => ∑ l, rename Sum.inl (q s l) * X (Sum.inr (e s', l))
  have hA : A.map (aeval w) = M' := by
    ext s s'
    change aeval w (A s s') = S.artinGaloisDef_1510 (b (e s')) P (σ s)
    rw [h_step_hyp_54974]
    simp only [A, map_sum, map_mul, aeval_rename, aeval_X]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hc s l]
    rfl
  have h_log_hyp_526 : ∀ s s', Bounded2 (2 * g + 1) (A s s') := by
    intro s s'
    have h := Bounded2.core_arithmetic_prop_lem_8 Finset.univ (fun l => rename Sum.inl (q s l) *
      (X (Sum.inr (e s', l)) : MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ))
      (fun l _ => ((hq s l).rename Sum.inl).mul (mvpoly_poly_inj_le_lem_8 _))
    refine h.mono ?_
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have h_det_abs_le_hyp : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      (∀ s s', Bounded2 (2 * g + 1) (B s s')) → Bounded2 (G g) B.det := by
    intro B hB
    refine (Bounded2.det B hB).mono ?_
    rw [Fintype.card_fin]
    calc n * (2 * g + 1 + n) ≤ (g + 2) * (3 * (g + 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) * (g + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have mvpoly_poly_coeff_eq_lem_106 : ∀ B : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin (S.r + 1)) ⊕ (Γ.T × Fin (S.r + 1))) ℤ),
      aeval w B.det = (B.map (aeval w)).det := fun B => RingHom.map_det (aeval w).toRingHom B
  have h_dvd_hyp_224 : ∀ t, QuotOfSize (G g) w (N t i) := by
    intro t
    let B := A.updateRow i (Pi.single (e.symm t) 1)
    have hB : B.map (aeval w) = M'.updateRow i (Pi.single (e.symm t) 1) := by
      ext s s'
      simp only [B, Matrix.map_apply, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      · exact congrFun (congrFun hA s) s'
    have h_step_hyp_18248 : ∀ s s', Bounded2 (2 * g + 1) (B s s') := by
      intro s s'
      simp only [B, Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact mvpoly_poly_eq_lem_34 _
        · exact mvpoly_poly_le_lem_90 _
      · exact h_log_hyp_526 s s'
    refine ⟨B.det, A.det, h_det_abs_le_hyp B h_step_hyp_18248, h_det_abs_le_hyp A h_log_hyp_526, ?_, ?_⟩
    · rw [mvpoly_poly_coeff_eq_lem_106, hA]
      exact diff_det_eq_of_matrix_lem_6
    · rw [mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, hA, hB, hN t, mul_inv_cancel_left₀ diff_det_eq_of_matrix_lem_6]
  have hw : ∀ v, AlgOfSize (G g) y (w v) := by
    rintro ((_ | l) | ⟨t, l⟩)
    · exact hθ.mono (h_le_hyp_13138 g)
    · exact (Γ.size l).mono (h_le_hyp_13138 g)
    · exact h_step_hyp_42754 t l
  have h_supp_mem_hyp_60 : ∀ t, AlgOfSize (G (G g)) y (N t i) := fun t => (h_step_hyp_56674 E (G g) _).1 w (N t i) hw (h_dvd_hyp_224 t)
  have h_le_hyp_8196 : g ≤ G (G g) := (h_le_hyp_13138 g).trans (h_le_hyp_13138 (G g))
  show AlgOfSize (G (G (G g))) y (D i (ξ l))
  refine h_step_hyp_12012 E (G (G g)) ((D i).restrictScalars ℚ) (ξ l) ⟨hcard.trans h_le_hyp_8196, hcard.trans h_le_hyp_8196, fun v => ?_⟩
    ((Γ.size l).mono h_le_hyp_8196)
  rcases v with j | t
  · change AlgOfSize (G (G g)) y (D i (algebraMap C Ω (Γ.u j)))
    rw [h_step_hyp_36800 i j]
    exact (matrix_linear_le_lem_1434 y).mono (hg1.trans h_le_hyp_8196)
  · exact h_supp_mem_hyp_60 t

end Corollaries.LogCotangent.ArtinGaloisNs2708
