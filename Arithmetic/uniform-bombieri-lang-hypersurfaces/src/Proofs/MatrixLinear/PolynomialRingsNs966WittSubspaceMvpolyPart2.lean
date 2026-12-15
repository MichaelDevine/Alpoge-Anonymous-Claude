import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.AbelianHeights.PolynomialRingsNs966LogHeightDiscr

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm MatrixLinearNs110
open NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm MatrixLinearNs110

namespace MatrixLinearNs1574
open MvPolynomial

section
variable {σ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem deriv_prop_of_mvpoly_poly_lem_30 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 (i : σ) (p : MvPolynomial σ ℤ) (k : ℕ)
    (hp : p.totalDegree ≤ k + 1) : (pderiv i p).totalDegree ≤ k := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; exact hm (by rw [h, zero_mul])
  have h2 := (le_totalDegree h1).trans hp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem deriv_ne_zero_of_mvpoly_poly_lem_20 {i : σ} {p : MvPolynomial σ ℤ} (hi : i ∈ p.vars) : pderiv i p ≠ 0 := by
  classical
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  intro h
  have hc := congrArg (fun q : MvPolynomial σ ℤ => q.coeff (m - Finsupp.single i 1)) h
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    have := Finsupp.mem_support_iff.mp hmi
    omega
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hc0 : p.coeff m * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) + 1) = 0 := hc.trans (by simp)
  rcases mul_eq_zero.mp hc0 with h' | h'
  · exact (MvPolynomial.mem_support_iff.mp hm) h'
  · have : (0 : ℤ) ≤ ((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) := Int.natCast_nonneg _
    omega

theorem matrix_linear_ne_zero_of_mvpoly_poly_lem_22 {F : Type} [Field F] [CharZero F] (z : σ → F)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) (h : P.totalDegree = 0) : aeval z P ≠ 0 := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp h
  intro hz
  rw [hC, aeval_C, eq_intCast, Int.cast_eq_zero] at hz
  exact hP (by rw [hC, hz, C_0])

theorem mvpoly_poly_deriv_ne_zero_lem_2 {F : Type} [Field F] [CharZero F] (z : σ → F) :
    ∀ (k c : ℕ) (P : MvPolynomial σ ℤ), P ≠ 0 → P.totalDegree ≤ k → Bounded2 c P →
      aeval z P = 0 → ∃ Q : MvPolynomial σ ℤ, Bounded2 (2 ^ k * c) Q ∧ aeval z Q = 0 ∧
        ∃ j, aeval z (pderiv j Q) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro c P hP IsPolyCoeffNatDegLePred6 _ hz
    exact absurd hz (matrix_linear_ne_zero_of_mvpoly_poly_lem_22 z hP (Nat.le_zero.mp IsPolyCoeffNatDegLePred6))
  | succ k ih =>
    intro c P hP IsPolyCoeffNatDegLePred6 hb hz
    by_cases h : ∃ j, aeval z (pderiv j P) ≠ 0
    · exact ⟨P, witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_mul_of_pos_left c (by positivity)) hb, hz, h⟩
    · push Not at h
      by_cases h0 : P.totalDegree = 0
      · exact absurd hz (matrix_linear_ne_zero_of_mvpoly_poly_lem_22 z hP h0)
      · have h_deriv_hyp_28 := (totalDegree_eq_zero_iff σ P).not.mp h0
        push Not at h_deriv_hyp_28
        obtain ⟨m, hm, i, hmi⟩ := h_deriv_hyp_28
        have hi : i ∈ P.vars :=
          (mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmi⟩
        obtain ⟨Q, hQ, hQz, h_step_hyp_55480⟩ := ih (2 * c) (pderiv i P) (deriv_ne_zero_of_mvpoly_poly_lem_20 hi)
          (deriv_tot_deg_le_of_mvpoly_poly_lem_30 i P k IsPolyCoeffNatDegLePred6) (deriv_prop_of_mvpoly_poly_lem_30 hb i) (h i)
        refine ⟨Q, ?_, hQz, h_step_hyp_55480⟩
        rw [pow_succ, mul_assoc]
        exact hQ
end

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_44 {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hz : aeval x H = 0) : H = 0 := by
  have h1 : aeval x (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact hz
  have h2 : map (algebraMap ℤ ℚ) H = 0 := hx (h1.trans (map_zero _).symm)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

theorem matrix_linear_iff_lem_602 {ι κ K : Type} [CommRing K] {g : ℕ} (e : κ ≃ ι) {y : ι → K} {x : K}
    (h : AlgOfSize g y x) : AlgOfSize g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hi : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hi (by rw [h0, map_zero])),
    polynomial_rings_prop_of_mvpoly_poly_lem_1020 hb _, ?_⟩
  have hc : ((fun o => o.elim x (y ∘ e)) ∘ Option.map e.symm) = fun o => o.elim x y := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc]
  exact hz


theorem matrix_linear_prop_of_mvpoly_poly_lem_122 (lift : ArtinGaloisMainNs4) (h_step_hyp_18062 : PolynomialRingsNs2248) (dual : MatrixLinearNs2526.PolynomialRingsStruct130)
    (ext : MatrixLinearNs2526.PolynomialRingsStruct226) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (h_lt_hyp_894 : ρ 0 = X 0) (h_le_hyp_10326 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, Bounded2 b (ρ i)) (het : IsMvpolyPolyPropPred238 T ρ y)
    (hdb : d + 2 ≤ b) :
    ∃ X : ConvexMeasureNs2086 d, X.ConvexMeasureNs1988 (G b) X.y ∧ Specialises X.y y ∧ (∀ j, X.T j ∈ T) ∧
      Function.Injective X.T := by
  obtain ⟨K, _, _, w, htop, hspec, witt_subspace_eq_zero_lem_174, hind⟩ := lift (Fin (d + 2)) F T ρ y het
  have h_eq_hyp_70 := h_step_hyp_18062 (Fin (d + 2)) K F T ρ w y hspec witt_subspace_eq_zero_lem_174 het
  have log_height_finrank_log_le_lem_8 := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.2.1 b (Fin (d + 2)) K T ρ w (by simpa using hdb) hb h_eq_hyp_70
  obtain ⟨e⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  let MatrixLinearNs948 : Fin T.card → Fin (d + 2) := fun j => (e j : Fin (d + 2))
  have h_supp_finite_hyp_2 : Function.Injective MatrixLinearNs948 := fun a b h => e.injective (Subtype.ext h)
  have h_lin_indep_hyp_28 : AlgebraicIndependent ℚ ((fun t : T => w t) ∘ e) := hind.comp e e.injective
  have h_inj_hyp_40 : AlgebraicIndependent ℚ (w ∘ MatrixLinearNs948) := h_lin_indep_hyp_28
  have h_step_hyp_51544 : ∀ l, AlgOfSize (G b) ((fun t : T => w t) ∘ e) (w l) :=
    fun l => matrix_linear_iff_lem_602 (y := fun t : T => w t) e (log_height_finrank_log_le_lem_8 l)
  have hsz' : ∀ l, AlgOfSize (G b) (w ∘ MatrixLinearNs948) (w l) := h_step_hyp_51544
  have hinj : Function.Injective w := by
    intro a c hac
    apply hy
    have := hspec (X a - X c) (by simp [hac])
    simpa [sub_eq_zero] using this
  have hw0 : w 0 = 0 := by simpa [h_lt_hyp_894] using witt_subspace_eq_zero_lem_174 0 h0
  have hw1 : w 1 = 1 := by
    have := witt_subspace_eq_zero_lem_174 1 h1
    rw [h_le_hyp_10326] at this
    simpa [sub_eq_zero] using this
  have halg : ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range (w ∘ MatrixLinearNs948))) (w l) := by
    intro l
    obtain ⟨H, hH, _, hz⟩ := hsz' l
    by_contra hna
    have hI : AlgebraicIndependent ℚ (fun o : Option (Fin T.card) => o.elim (w l) (w ∘ MatrixLinearNs948)) :=
      AlgebraicIndependent.option_iff.mpr ⟨h_inj_hyp_40, hna⟩
    exact hH (matrix_linear_eq_zero_of_mvpoly_poly_lem_44 hI hz)
  have hbasis : IsTranscendenceBasis ℚ (w ∘ MatrixLinearNs948) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨h_inj_hyp_40, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    set L := IntermediateField.adjoin ℚ (Set.range (w ∘ MatrixLinearNs948))
    have hL : ∀ l, IsAlgebraic L (w l) := fun l =>
      IntermediateField.isAlgebraic_adjoin_iff.mpr (halg l)
    have hA : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
      (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L K).mpr
        (by rintro _ ⟨l, rfl⟩; exact hL l)
    have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin L _ hz
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin L (Set.range w) := by
      have : x ∈ gen w := by rw [htop]; trivial
      exact hle this
    exact IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : IntermediateField.adjoin L (Set.range w)))
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (w ∘ MatrixLinearNs948) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hbasis
  obtain ⟨D, _, h_step_hyp_52514⟩ := dual K ⊥ (Fin T.card) (w ∘ MatrixLinearNs948) hbot
  have h_step_hyp_4878 : ∀ i j, D i (w (MatrixLinearNs948 j)) = if i = j then 1 else 0 := h_step_hyp_52514
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun δ : Derivation ℚ K K => δ ((w ∘ MatrixLinearNs948) j)) hc
    simpa [h_step_hyp_4878] using this
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro δ _
    have hδ : δ = ∑ i, δ ((w ∘ MatrixLinearNs948) i) • D i := by
      refine sub_eq_zero.mp (ext K ⊥ K (Fin T.card) (w ∘ MatrixLinearNs948) hbot _ ?_ ?_)
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
        exact Derivation.map_algebraMap _ q
      · intro j
        simp [h_step_hyp_4878]
    rw [hδ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_hyp_23076 : IsPolynomialRingsEqPred858 (Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6) (w ∘ MatrixLinearNs948) := by
    intro i j
    rw [Module.Basis.mk_apply]
    exact h_step_hyp_52514 i j
  let X : ConvexMeasureNs2086 d := ConvexMeasureNs2086.mk K T.card w MatrixLinearNs948 (Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6) hinj hw0 hw1 htop hbasis h_step_hyp_23076
  refine ⟨X, ?_, hspec, fun j => (e j).2, h_supp_finite_hyp_2⟩
  show d + 2 ≤ G b ∧ ∀ i, AlgOfSize (G b) (w ∘ MatrixLinearNs948) (w i)
  exact ⟨hdb.trans (hG.core_arithmetic_le_lem_36 b).le, hsz'⟩


theorem matrix_linear_prop_of_mvpoly_poly_lem_8 (lift : ArtinGaloisMainNs4) (h_step_hyp_18062 : PolynomialRingsNs2248) (dual : MatrixLinearNs2526.PolynomialRingsStruct130)
    (ext : MatrixLinearNs2526.PolynomialRingsStruct226) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (matrix_linear_eq_lem_5466 : d + 2 ≤ g) {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (h_lt_hyp_894 : ρ 0 = X 0) (h_le_hyp_10326 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, Bounded2 b (ρ i)) (het : IsMvpolyPolyPropPred238 T ρ y)
    (hgb : g ≤ b) :
    (∃ (s : ℕ) (X : ConvexMeasureNs2086 d), g ≤ s ∧ G^[9] s ≤ G^[10] b ∧ X.ConvexMeasureNs1988 s X.y ∧ Specialises X.y y ∧
      ¬ Exceptional (G^[9] s) (y ∘ X.T)) ∨
    ∃ (t : Fin (d + 2)) (ρ' : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), t ∈ T ∧
      ρ' 0 = X 0 ∧ ρ' 1 = X 1 - 1 ∧ (∀ i ∉ T.erase t, Bounded2 (G^[12] b) (ρ' i)) ∧
        IsMvpolyPolyPropPred238 (T.erase t) ρ' y := by
  obtain ⟨X, sumDef_588, hspec, hT, hTi⟩ :=
    matrix_linear_prop_of_mvpoly_poly_lem_122 lift h_step_hyp_18062 dual ext hG witt_subspace_eq_of_mvpoly_poly_lem_350 hy h_lt_hyp_894 h_le_hyp_10326 h0 h1 hb het (matrix_linear_eq_lem_5466.trans hgb)
  have h_eq_hyp_32 : G^[9] (G b) = G^[10] b := (Function.iterate_succ_apply G 9 b).symm
  by_cases hex : Exceptional (G^[10] b) (y ∘ X.T)
  · right
    obtain ⟨H, hH, h_step_hyp_60686, h_step_hyp_24646⟩ := hex
    obtain ⟨Q, hQb, hQz, j, hj⟩ :=
      mvpoly_poly_deriv_ne_zero_lem_2 (y ∘ X.T) (G^[10] b) (G^[10] b) H hH h_step_hyp_60686.1 h_step_hyp_60686 h_step_hyp_24646
    have h_eq_hyp_6070 : 2 ^ G^[10] b * G^[10] b ≤ G^[12] b :=
      hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_770 le_rfl) (hG.up le_rfl (by norm_num))
    have h_step_hyp_11710 : (0 : Fin (d + 2)) ≠ X.T j := fun h => h0 (h ▸ hT j)
    have hne1 : (1 : Fin (d + 2)) ≠ X.T j := fun h => h1 (h ▸ hT j)
    refine ⟨X.T j, Function.update ρ (X.T j) (rename X.T Q), hT j, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne h_step_hyp_11710, h_lt_hyp_894]
    · rw [Function.update_of_ne hne1, h_le_hyp_10326]
    · intro i hi
      by_cases core_arithmetic_le_of_exp_norm_lem : i = X.T j
      · subst core_arithmetic_le_of_exp_norm_lem
        rw [Function.update_self]
        exact witt_subspace_prop_of_mvpoly_poly_lem_190 h_eq_hyp_6070 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hQb _)
      · rw [Function.update_of_ne core_arithmetic_le_of_exp_norm_lem]
        exact witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.core_arithmetic_le_lem_262 12 b)
          (hb i fun h_mem_hyp_4128 => hi (Finset.mem_erase.mpr ⟨core_arithmetic_le_of_exp_norm_lem, h_mem_hyp_4128⟩))
    · constructor
      · intro i hi
        by_cases core_arithmetic_le_of_exp_norm_lem : i = X.T j
        · subst core_arithmetic_le_of_exp_norm_lem
          rw [Function.update_self, aeval_rename]
          exact hQz
        · rw [Function.update_of_ne core_arithmetic_le_of_exp_norm_lem]
          exact het.1 i fun h_mem_hyp_4128 => hi (Finset.mem_erase.mpr ⟨core_arithmetic_le_of_exp_norm_lem, h_mem_hyp_4128⟩)
      · intro v core_arithmetic_eq_lem_15176 hsum
        have h_sum_hyp_270 := hsum (X.T j) (Finset.notMem_erase _ _)
        rw [Function.update_self] at h_sum_hyp_270
        have h_abs_hyp_36 : ∀ l, l ≠ X.T j → v l * aeval y (pderiv l (rename X.T Q)) = 0 := by
          intro l hl
          by_cases h_norm_hyp_30 : l ∈ T
          · rw [core_arithmetic_eq_lem_15176 l (Finset.mem_erase.mpr ⟨hl, h_norm_hyp_30⟩), zero_mul]
          · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
            intro hlv
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (vars_rename X.T Q hlv)
            exact h_norm_hyp_30 (hT j')
        rw [Finset.sum_eq_single (X.T j) (fun l _ hl => h_abs_hyp_36 l hl)
          (fun h => absurd (Finset.mem_univ _) h), pderiv_rename hTi, aeval_rename] at h_sum_hyp_270
        have hvt : v (X.T j) = 0 := by
          rcases mul_eq_zero.mp h_sum_hyp_270 with h | h
          · exact h
          · exact absurd h hj
        have h_step_hyp_43026 : ∀ l ∈ T, v l = 0 := by
          intro l hl
          by_cases hlt : l = X.T j
          · rw [hlt]
            exact hvt
          · exact core_arithmetic_eq_lem_15176 l (Finset.mem_erase.mpr ⟨hlt, hl⟩)
        refine het.2 v h_step_hyp_43026 fun i hi => ?_
        have core_arithmetic_le_of_exp_norm_lem : i ≠ X.T j := fun h => hi (h ▸ hT j)
        have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
        rwa [Function.update_of_ne core_arithmetic_le_of_exp_norm_lem] at this
  · left
    refine ⟨G b, X, hgb.trans (hG.core_arithmetic_le_lem_36 b).le, h_eq_hyp_32.le, sumDef_588, hspec, ?_⟩
    rwa [h_eq_hyp_32]

theorem card_le_lem_1152 (lift : ArtinGaloisMainNs4) (h_step_hyp_18062 : PolynomialRingsNs2248) (dual : MatrixLinearNs2526.PolynomialRingsStruct130)
    (ext : MatrixLinearNs2526.PolynomialRingsStruct226) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g d : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (matrix_linear_eq_lem_5466 : d + 2 ≤ g) : ∀ (m b : ℕ) (T : Finset (Fin (d + 2)))
      (ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), T.card ≤ m → ρ 0 = X 0 →
      ρ 1 = X 1 - 1 → (0 : Fin (d + 2)) ∉ T → (1 : Fin (d + 2)) ∉ T →
      (∀ i ∉ T, Bounded2 b (ρ i)) → IsMvpolyPolyPropPred238 T ρ y → g ≤ b →
      ∃ (s : ℕ) (X : ConvexMeasureNs2086 d), g ≤ s ∧ G^[9] s ≤ G^[12 * m + 10] b ∧ X.ConvexMeasureNs1988 s X.y ∧
        Specialises X.y y ∧ ¬ Exceptional (G^[9] s) (y ∘ X.T) := by
  intro m
  induction m with
  | zero =>
    intro b T ρ hm h_lt_hyp_894 h_le_hyp_10326 h0 h1 hb het hgb
    rcases matrix_linear_prop_of_mvpoly_poly_lem_8 lift h_step_hyp_18062 dual ext hG witt_subspace_eq_of_mvpoly_poly_lem_350 hy matrix_linear_eq_lem_5466 h_lt_hyp_894 h_le_hyp_10326 h0 h1 hb het hgb with
      ⟨s, X, h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048, h_step_hyp_6076⟩ | ⟨t, _, ht, _⟩
    · exact ⟨s, X, h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048, h_step_hyp_6076⟩
    · have := Finset.card_pos.mpr ⟨t, ht⟩
      omega
  | succ m ih =>
    intro b T ρ hm h_lt_hyp_894 h_le_hyp_10326 h0 h1 hb het hgb
    rcases matrix_linear_prop_of_mvpoly_poly_lem_8 lift h_step_hyp_18062 dual ext hG witt_subspace_eq_of_mvpoly_poly_lem_350 hy matrix_linear_eq_lem_5466 h_lt_hyp_894 h_le_hyp_10326 h0 h1 hb het hgb with
      ⟨s, X, h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048, h_step_hyp_6076⟩ | ⟨t, ρ', ht, h_lt_hyp_1078, h_le_hyp_2562, hb', h_step_hyp_53846⟩
    · exact ⟨s, X, h_eq_hyp_8490, h2'.trans (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl), h_eq_hyp_9622, h_eq_hyp_1048, h_step_hyp_6076⟩
    · have hcard : (T.erase t).card ≤ m := by
        rw [Finset.card_erase_of_mem ht]
        omega
      obtain ⟨s, X, h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048, h_step_hyp_6076⟩ := ih (G^[12] b) (T.erase t) ρ' hcard h_lt_hyp_1078 h_le_hyp_2562
        (fun h => h0 (Finset.mem_of_mem_erase h)) (fun h => h1 (Finset.mem_of_mem_erase h)) hb'
        h_step_hyp_53846 (hgb.trans (hG.core_arithmetic_le_lem_262 12 b))
      refine ⟨s, X, h_eq_hyp_8490, h2'.trans ?_, h_eq_hyp_9622, h_eq_hyp_1048, h_step_hyp_6076⟩
      rw [← Function.iterate_add_apply]
      exact hG.core_arithmetic_le_lem_2330 (by omega) le_rfl

end MatrixLinearNs1574

theorem MatrixLinearNs1574 : AbelianHeightsNs386 := by
  intro lift h_step_hyp_18062 dual ext G hG witt_subspace_eq_of_mvpoly_poly_lem_350 g d F _ _ y matrix_linear_eq_lem_5466 hy hy0 hy1
  have matrix_linear_le_lem_662 : (0 : Fin (d + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let MatrixLinearNs2180 : Finset (Fin (d + 2)) := Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ 1
  let IsCoreArithmeticExistsPred468 : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 - 1
  have val_fld_2864 : ∀ i, i ∉ MatrixLinearNs2180 ↔ i = 0 ∨ i = 1 := by
    intro i
    simp only [MatrixLinearNs2180, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h_ne_zero_hyp_2048 : IsCoreArithmeticExistsPred468 0 = MvPolynomial.X 0 := by simp [IsCoreArithmeticExistsPred468]
  have h_le_hyp_13988 : IsCoreArithmeticExistsPred468 1 = MvPolynomial.X 1 - 1 := by simp [IsCoreArithmeticExistsPred468, matrix_linear_le_lem_662.symm]
  have hX1 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin (d + 2)) ℤ) =
      MvPolynomial.X 1 + MvPolynomial.C (-1) := by
    rw [map_neg, MvPolynomial.C_1, sub_eq_add_neg]
  have polynomial_rings_eq_lem_496 : ∀ i ∉ MatrixLinearNs2180, Bounded2 g (IsCoreArithmeticExistsPred468 i) := by
    intro i hi
    have L := combinatorics_graph_eq_lem_6106 (Fin (d + 2)) (Fin (d + 2)) 1 1 0 0
    rcases (val_fld_2864 i).mp hi with rfl | rfl
    · rw [h_ne_zero_hyp_2048]
      exact MatrixLinearNs1574.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (L.2.2.1 0)
    · rw [h_le_hyp_13988, hX1]
      have L2 := combinatorics_graph_eq_lem_6106 (Fin (d + 2)) (Fin (d + 2)) 1 1 (MvPolynomial.X 1)
        (MvPolynomial.C (-1))
      exact MatrixLinearNs1574.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega)
        (L2.2.2.2.2.2.1 (L.2.2.1 1) (L.2.2.2.1 (-1) (by norm_num)))
  have h_step_hyp_55594 : IsMvpolyPolyPropPred238 MatrixLinearNs2180 IsCoreArithmeticExistsPred468 y := by
    constructor
    · intro i hi
      rcases (val_fld_2864 i).mp hi with rfl | rfl
      · rw [h_ne_zero_hyp_2048, MvPolynomial.aeval_X]
        exact hy0
      · rw [h_le_hyp_13988]
        simp [hy1]
    · intro v core_arithmetic_eq_lem_15176 hsum
      have e0 := hsum 0 ((val_fld_2864 0).mpr (Or.inl rfl))
      have e1 := hsum 1 ((val_fld_2864 1).mpr (Or.inr rfl))
      rw [h_ne_zero_hyp_2048] at e0
      rw [h_le_hyp_13988] at e1
      simp [MvPolynomial.pderiv_X, Pi.single_apply] at e0 e1
      funext l
      by_cases h_ne_zero_hyp_608 : l = 0
      · rw [h_ne_zero_hyp_608]
        exact e0
      · by_cases val_fld_1682 : l = 1
        · rw [val_fld_1682]
          exact e1
        · exact core_arithmetic_eq_lem_15176 l ((Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_ne_zero_hyp_608, val_fld_1682⟩))
  have hcard : MatrixLinearNs2180.card ≤ d + 2 := by
    simpa using Finset.card_le_univ MatrixLinearNs2180
  obtain ⟨s, X, h1, h2, h3, h4, h5⟩ := MatrixLinearNs1574.card_le_lem_1152 lift h_step_hyp_18062 dual ext hG witt_subspace_eq_of_mvpoly_poly_lem_350 hy matrix_linear_eq_lem_5466
    (d + 2) g MatrixLinearNs2180 IsCoreArithmeticExistsPred468 hcard h_ne_zero_hyp_2048 h_le_hyp_13988 (fun h => ((val_fld_2864 0).mpr (Or.inl rfl)) h)
    (fun h => ((val_fld_2864 1).mpr (Or.inr rfl)) h) polynomial_rings_eq_lem_496 h_step_hyp_55594 le_rfl
  refine ⟨s, X, h1, h2.trans (hG.core_arithmetic_le_lem_3712 ?_), h3, h4, h5⟩
  have a : d + 2 ≤ G^[3] g := matrix_linear_eq_lem_5466.trans (hG.core_arithmetic_le_lem_262 3 g)
  have c : 12 ≤ G^[3] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_134 g)
  have p : 12 * (d + 2) ≤ G^[4] g := hG.tensor_liouville_le_lem_8 c a
  have q : 12 * (d + 2) + 10 ≤ G^[5] g :=
    hG.log_le_lem_14 p (hG.up c (by norm_num) |>.trans' (by norm_num))
  exact hG.up q (by norm_num)

end Arithmetic2.MilnorWood.PolynomialRingsNs966
