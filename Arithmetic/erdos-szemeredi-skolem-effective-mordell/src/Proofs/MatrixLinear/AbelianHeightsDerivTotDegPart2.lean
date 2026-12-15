module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTotPart2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart31
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceWitt
public import Proofs.MatrixLinear.AbelianHeightsCoeffAbsSum

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2 MatrixLinearNs2460

namespace MatrixLinearNs2658

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ : Type} (f : MvPolynomial σ ℤ) (j : σ) :
    (pderiv j f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have hc : f.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h
    rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
    exact hm rfl
  have h1 := le_totalDegree (mem_support_iff.mpr hc)
  have e : (m + Finsupp.single j 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  simp only [e] at h1
  omega

private theorem det_card_le_of_mvpoly_poly_lem_14 {σ n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) (D : ℕ) (h : ∀ a b, (M a b).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ a, (M (σ' a) a).totalDegree ≤ ∑ _a : n, D := Finset.sum_le_sum fun a _ => h _ _
    _ = Fintype.card n * D := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι)

omit [Fintype ι] in
private theorem mvpoly_poly_matrix_le_lem_22 :
    ∃ q : MvPolynomial ι ℤ,
      V.Δ = (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det * q ∧
        q.totalDegree ≤ V.Δ.totalDegree := by
  obtain ⟨q, hq⟩ := V.matrix_det_dvd_fld
  by_cases hM : (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det = 0
  · exact ⟨0, by rw [hq, hM, zero_mul, mul_zero], by simp⟩
  by_cases polynomial_rings_eq_lem_1442 : q = 0
  · exact ⟨0, by rw [hq, polynomial_rings_eq_lem_1442], by simp⟩
  refine ⟨q, hq, ?_⟩
  rw [hq, totalDegree_mul_of_isDomain hM polynomial_rings_eq_lem_1442]
  omega

private def IsPrimeExistsPred246 : V.dependent → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2) :=
  fun j => X (mvpolyPolyDef_1226 (j : ι))

private theorem prime_exists_lem_62 {s : ℕ} (hs : V.AbelianHeightsNs38 s) :
    ∃ E : ℕ, E ≤ polynomialRingsDef_1198 s ∧ ∀ (p : ℕ) [Fact p.Prime] (l : ι),
    ∃ L, MatrixLinearNs102 p V 1 (p * E) L ∧
      V.primeDef_178 p * X (mvpolyPolyDef_1226 l) - mvpolyPolyDef_474 _ L ∈ IsCoeffAbsSumExistsPred p V E := by
  obtain ⟨q, hq, h_nat_deg_hyp_38⟩ := mvpoly_poly_matrix_le_lem_22 V
  set IsPolyCardExistsPred := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with h_ne_zero_hyp_434
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (IsPolyCardExistsPred.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, ?_, ?_⟩
  · have hn : Fintype.card V.dependent ≤ s := by
      rw [Fintype.card_coe]
      exact V.dependent.card_le_univ.trans hs.1
    have hm : Fintype.card ι ≤ s := hs.1
    have h_tot_deg_le_hyp_72 : V.Δ.totalDegree ≤ s := hs.2.2.1
    have hpd : ∀ i (j : ι), (pderiv j (V.eqn i)).totalDegree ≤ s := fun i j =>
      (deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ _).trans (hs.2.1 i).1
    have hadj : ∀ d i, (IsPolyCardExistsPred.adjugate d i).totalDegree ≤ Fintype.card V.dependent * s := by
      intro d i
      rw [Matrix.adjugate_apply]
      refine det_card_le_of_mvpoly_poly_lem_14 _ _ fun a b => ?_
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hb : b = d
        · subst hb
          simp
        · simp [hb]
      · simpa [h_ne_zero_hyp_434] using hpd a b
    have h1 : ∑ d, ∑ i, (IsPolyCardExistsPred.adjugate d i).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card V.dependent * (Fintype.card V.dependent * s)) :=
      calc ∑ d, ∑ i, (IsPolyCardExistsPred.adjugate d i).totalDegree
          ≤ ∑ _d : V.dependent, ∑ _i : V.dependent, Fintype.card V.dependent * s :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ => hadj d i
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2 : ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card ι * s) :=
      calc ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree
          ≤ ∑ _i : V.dependent, ∑ _j : ι, s :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpd i j
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : ∑ i, (V.eqn i).totalDegree ≤ Fintype.card V.dependent * s :=
      calc ∑ i, (V.eqn i).totalDegree ≤ ∑ _i : V.dependent, s :=
            Finset.sum_le_sum fun i _ => (hs.2.1 i).1
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have g1 := Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul_right s hn))
    have g2 := Nat.mul_le_mul hn (Nat.mul_le_mul_right s hm)
    have coreArithmeticDef_2204 := Nat.mul_le_mul_right s hn
    have hqs : q.totalDegree ≤ s := h_nat_deg_hyp_38.trans h_tot_deg_le_hyp_72
    have h_exp_le_hyp_114 : E ≤ s + s * (s * (s * s)) + s * (s * s) + s * s + s := by
      rw [hE]
      omega
    refine h_exp_le_hyp_114.trans ?_
    simp only [polynomialRingsDef_1198]
    nlinarith [Nat.zero_le (s * (s * (s * s))), Nat.zero_le (s * (s * s)), Nat.zero_le (s * s)]
  intro p _ l
  by_cases hl : l ∈ V.dependent
  · set d : V.dependent := ⟨l, hl⟩ with hd
    let φ : MvPolynomial ι ℤ →+* MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p) :=
      (frobenius (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)) p).comp (map (Int.castRingHom _))
    have hφ : ∀ g, φ g = map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) g ^ p := fun g => rfl
    have h_step_hyp_63018 : ∀ g, (φ g).totalDegree ≤ p * g.totalDegree := fun g => by
      rw [hφ]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (tot_deg_le_of_mvpoly_poly_lem_326 _ g))
    let ψ : MvPolynomial ι ℤ →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2) :=
      (mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p)).toRingHom.comp φ
    have hψ : ∀ g, ψ g = IsPolynomialRingsExistsPred102 p _ _ (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) g) := fun g => by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_178]
      rfl
    choose h h_step_hyp_48972 hrel using fun i => mvpoly_poly_deriv_le_lem_22 p V i
    let h_mvpoly_poly_hyp_74 : V.dependent → MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)) := fun i =>
      ∑ j ∈ (V.dependent)ᶜ, C (φ (pderiv j (V.eqn i))) * X j + C (h i)
    let L := -(C (φ q) * ∑ i, C (φ (IsPolyCardExistsPred.adjugate d i)) * h_mvpoly_poly_hyp_74 i)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ⟨L, ?_, ?_⟩
    · have hS1 : ∀ i j, (pderiv j (V.eqn i)).totalDegree ≤
          ∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree := fun i j =>
        (Finset.single_le_sum (f := fun j' => (pderiv j' (V.eqn i)).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', (pderiv j' (V.eqn i')).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have val_fld_3972 : ∀ i, (V.eqn i).totalDegree ≤ ∑ i', (V.eqn i').totalDegree := fun i =>
        Finset.single_le_sum (f := fun i' => (V.eqn i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hS2 : ∀ i, (IsPolyCardExistsPred.adjugate d i).totalDegree ≤
          ∑ d', ∑ i', (IsPolyCardExistsPred.adjugate d' i').totalDegree := fun i =>
        (Finset.single_le_sum (f := fun i' => (IsPolyCardExistsPred.adjugate d i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun d' => ∑ i', (IsPolyCardExistsPred.adjugate d' i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
      have h_step_hyp_26488 : ∀ i, MatrixLinearNs102 p V 1 (p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) +
          ∑ i', (V.eqn i').totalDegree)) (h_mvpoly_poly_hyp_74 i) := by
        intro i
        refine MatrixLinearNs102.add p V (MatrixLinearNs102.core_arithmetic_prop_lem_8 p V _ _ fun j hj => ?_) ?_
        · refine MatrixLinearNs102.mono p V (MatrixLinearNs102.mul p V (tot_deg_prop_of_mvpoly_poly_lem_8 p V _)
            (mvpoly_poly_prop_lem_352 p V (Finset.mem_compl.1 hj))) le_rfl ?_
          have := (h_step_hyp_63018 (pderiv j (V.eqn i))).trans (Nat.mul_le_mul_left p (hS1 i j))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_right (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree)
              (∑ i', (V.eqn i').totalDegree))
          omega
        · refine MatrixLinearNs102.mono p V (tot_deg_prop_of_mvpoly_poly_lem_8 p V _) (Nat.zero_le _) ?_
          have := (h_step_hyp_48972 i).trans (Nat.mul_le_mul_left p (val_fld_3972 i))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_left (∑ i', (V.eqn i').totalDegree)
              (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree))
          omega
      have h_sum_hyp_226 : MatrixLinearNs102 p V 1 (p * (∑ d', ∑ i', (IsPolyCardExistsPred.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          (∑ i, C (φ (IsPolyCardExistsPred.adjugate d i)) * h_mvpoly_poly_hyp_74 i) := by
        refine MatrixLinearNs102.core_arithmetic_prop_lem_8 p V _ _ fun i _ => ?_
        refine MatrixLinearNs102.mono p V (MatrixLinearNs102.mul p V (tot_deg_prop_of_mvpoly_poly_lem_8 p V _) (h_step_hyp_26488 i)) le_rfl ?_
        have := (h_step_hyp_63018 (IsPolyCardExistsPred.adjugate d i)).trans (Nat.mul_le_mul_left p (hS2 i))
        omega
      refine MatrixLinearNs102.mono p V (MatrixLinearNs102.mvpoly_poly_eq_lem_14 p V
        (MatrixLinearNs102.mul p V (tot_deg_prop_of_mvpoly_poly_lem_8 p V (φ q)) h_sum_hyp_226)) le_rfl ?_
      have hq' := h_step_hyp_63018 q
      have : p * q.totalDegree + (p * (∑ d', ∑ i', (IsPolyCardExistsPred.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          ≤ p * E := by
        rw [hE]
        nlinarith
      omega
    · refine ⟨fun i => ψ (q * IsPolyCardExistsPred.adjugate d i), fun i => ?_, ?_⟩
      · refine witt_subspace_mem_lem_182 (tot_deg_mem_of_mvpoly_poly_lem_22 p _ (φ (q * IsPolyCardExistsPred.adjugate d i))) ?_
        have hS2 : (IsPolyCardExistsPred.adjugate d i).totalDegree ≤
            ∑ d', ∑ i', (IsPolyCardExistsPred.adjugate d' i').totalDegree :=
          (Finset.single_le_sum (f := fun i' => (IsPolyCardExistsPred.adjugate d i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun d' => ∑ i', (IsPolyCardExistsPred.adjugate d' i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
        have polynomial_rings_le_lem_1128 : q.totalDegree + (IsPolyCardExistsPred.adjugate d i).totalDegree ≤ E := by rw [hE]; omega
        have polynomial_rings_le_lem_1056 : (φ (q * IsPolyCardExistsPred.adjugate d i)).totalDegree ≤ p * E :=
          (h_step_hyp_63018 _).trans (Nat.mul_le_mul_left p ((totalDegree_mul _ _).trans polynomial_rings_le_lem_1128))
        have polynomial_rings_exists_lem_148 : ((φ (q * IsPolyCardExistsPred.adjugate d i)).totalDegree : ℝ) ≤ p * E := by exact_mod_cast polynomial_rings_le_lem_1056
        rw [div_le_iff₀ hp0]
        linarith
      · set Mat := ψ.mapMatrix IsPolyCardExistsPred with h_abs_le_hyp_108
        have hadj : ∀ i, ψ (IsPolyCardExistsPred.adjugate d i) = Mat.adjugate d i := fun i => by
          rw [h_abs_le_hyp_108, ← RingHom.map_adjugate]
          rfl
        have diff_det_eq_of_matrix_lem_6 : V.primeDef_178 p = Mat.det * ψ q := by
          rw [WittSubspaceNs72.primeDef_178, ← hψ, hq, map_mul, RingHom.map_det]
        have h_prod_mem_hyp_4 : ∀ i, (V.primePrimeDef p i).coeff 1 =
            Matrix.mulVec Mat (IsPrimeExistsPred246 p V) i + mvpolyPolyDef_474 _ (h_mvpoly_poly_hyp_74 i) := fun i => by
          rw [hrel i]
          simp only [h_mvpoly_poly_hyp_74, map_add, map_sum, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_322, Matrix.mulVec, dotProduct,
            IsPrimeExistsPred246, h_abs_le_hyp_108, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h_ne_zero_hyp_434]
          rw [← Finset.sum_add_sum_compl V.dependent, ← Finset.sum_coe_sort V.dependent]
          simp only [mvpolyPolyDef_474, eval₂Hom_X', add_assoc, ← hψ]
          rfl
        have hL : mvpolyPolyDef_474 _ L =
            -(ψ q * Matrix.mulVec Mat.adjugate (fun i => mvpolyPolyDef_474 _ (h_mvpoly_poly_hyp_74 i)) d) := by
          simp only [L, map_neg, map_mul, map_sum, matrix_linear_eq_of_mvpoly_poly_lem_322, Matrix.mulVec, dotProduct, ← hadj]
          rfl
        have key : ∑ i, ψ (q * IsPolyCardExistsPred.adjugate d i) * (V.primePrimeDef p i).coeff 1 =
            ψ q * Matrix.mulVec Mat.adjugate (fun i => (V.primePrimeDef p i).coeff 1) d := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_mul, hadj]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [key, show (fun i => (V.primePrimeDef p i).coeff 1) =
            Matrix.mulVec Mat (IsPrimeExistsPred246 p V) + (fun i => mvpolyPolyDef_474 _ (h_mvpoly_poly_hyp_74 i))
              from funext h_prod_mem_hyp_4,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec, hL, diff_det_eq_of_matrix_lem_6]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, IsPrimeExistsPred246, hd]
        ring
  · refine ⟨C (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ ^ p) * X l, ?_, ?_⟩
    · refine MatrixLinearNs102.mono p V (MatrixLinearNs102.mul p V (tot_deg_prop_of_mvpoly_poly_lem_8 p V _) (mvpoly_poly_prop_lem_352 p V hl))
        le_rfl ?_
      have h1 := (totalDegree_pow (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ) p).trans
        (Nat.mul_le_mul_left p (tot_deg_le_of_mvpoly_poly_lem_326 _ V.Δ))
      have h2 : V.Δ.totalDegree ≤ E := by rw [hE]; omega
      have h3 := Nat.mul_le_mul_left p h2
      omega
    · have e : V.primeDef_178 p * X (mvpolyPolyDef_1226 l) -
          mvpolyPolyDef_474 _ (C (map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ ^ p) * X l) = 0 := by
        rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_322, witt_subspace_eq_lem_1400, map_pow]
        simp [mvpolyPolyDef_474]
      rw [e]
      exact submodule_mem_lem_154 p V _

omit [Fintype ι] in
private theorem tot_deg_prop_lem_4 (N₀ : ℕ) (inf_place_fld_8 : ℝ) (h_le_hyp_8596 : 0 ≤ inf_place_fld_8) (k : ℕ)
    (hL : ∀ l, ∃ L, MatrixLinearNs102 p V 1 (p * N₀) L ∧
      V.primeDef_178 p * X (mvpolyPolyDef_1226 l) - mvpolyPolyDef_474 _ L ∈ IsCoeffAbsSumExistsPred p V inf_place_fld_8)
    (a : CombinatoricsGraphNs4 (fun _ : ι => 2)) (ha : deg_ne_lem p 1 a ≤ k) :
    MatrixLinearNs64 p V (matrixLinearDef_964 a) (matrixLinearDef_186 a + matrixLinearDef_964 a * (p * N₀))
      ((matrixLinearDef_186 a : ℝ) / p +
        matrixLinearDef_964 a * (inf_place_fld_8 + V.Δ.totalDegree + 1 + (k + N₀ * k + k))) (monomial a 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction a using Finsupp.induction with
  | zero => simpa [matrixLinearDef_186, matrixLinearDef_964] using mvpoly_poly_eq_lem_2146 p V
  | single_add v e a _ _ ih =>
    have h1 : deg_ne_lem p 1 (Finsupp.single v e + a) = deg_ne_lem p 1 (Finsupp.single v e) + deg_ne_lem p 1 a :=
      map_add _ _ _
    have artin_galois_eq_lem_3870 : 0 ≤ deg_ne_lem p 1 (Finsupp.single v e) := witt_subspace_le_lem_98 (fun _ => zero_le_one) _
    have iha := ih (by linarith)
    have hca := matrix_linear_eq_lem_2872 p (Finsupp.single v e + a)
    have e1 : matrixLinearDef_964 (Finsupp.single v e + a) = e * v.1.2 + matrixLinearDef_964 a := by
      rw [matrixLinearDef_964, matrixLinearDef_964, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : matrixLinearDef_186 (Finsupp.single v e + a) = e * (1 - v.1.2) + matrixLinearDef_186 a := by
      rw [matrixLinearDef_186, matrixLinearDef_186, map_add, Finsupp.weight_single, smul_eq_mul]
    rw [monomial_single_add]
    rw [e1, e2] at hca ⊢
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h2 := MatrixLinearNs64.matrix_linear_prop_lem_1946 p V iha l e
      simp only [mul_zero, zero_add, Nat.sub_zero, mul_one]
      refine MatrixLinearNs64.core_arithmetic_le_lem_78 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring
    · obtain ⟨L, h_ne_zero_hyp_1758, h_step_hyp_15964⟩ := hL l
      simp only [mul_one, Nat.sub_self, mul_zero, zero_add] at hca ⊢
      have h_step_hyp_21172 : (0 : ℝ) ≤ (matrixLinearDef_186 a : ℝ) / p := by positivity
      have hR : ((matrixLinearDef_186 a + matrixLinearDef_964 a * (p * N₀) + e * (p * N₀) : ℕ) : ℝ) / p +
          (matrixLinearDef_964 a + e) ≤ (k + N₀ * k + k : ℕ) := by
        have artin_galois_eq_lem_7136 : ((e + matrixLinearDef_964 a : ℕ) : ℝ) ≤ k := by push_cast at hca ⊢; linarith
        have matrix_linear_eq_lem_8390 : (matrixLinearDef_186 a : ℝ) / p ≤ k := by push_cast at hca; linarith
        have hN : ((e + matrixLinearDef_964 a : ℕ) : ℝ) * N₀ ≤ k * N₀ :=
          mul_le_mul_of_nonneg_right artin_galois_eq_lem_7136 (by positivity)
        push_cast at artin_galois_eq_lem_7136 hN ⊢
        rw [add_div, add_div]
        have : ((matrixLinearDef_964 a : ℝ) * (p * N₀)) / p = matrixLinearDef_964 a * N₀ := by
          field_simp
        have h' : ((e : ℝ) * (p * N₀)) / p = e * N₀ := by field_simp
        rw [this, h']
        nlinarith
      have hκ : (0 : ℝ) ≤ (matrixLinearDef_186 a : ℝ) / p +
          matrixLinearDef_964 a * (inf_place_fld_8 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) := by positivity
      have h2 := MatrixLinearNs64.matrix_linear_prop_of_mvpoly_poly_lem_200 p V iha hκ h_le_hyp_8596 l L h_ne_zero_hyp_1758 h_step_hyp_15964 e hR
      rw [show e + matrixLinearDef_964 a = matrixLinearDef_964 a + e by ring]
      refine MatrixLinearNs64.core_arithmetic_le_lem_78 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring

private theorem mvpoly_poly_prime_exists_lem_10 {s : ℕ} (hs : V.AbelianHeightsNs38 s) (k : ℕ) :
    ∀ (p : ℕ) [Fact p.Prime] (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)), A ∈ IsSubmoduleAbsLePred p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)))
      (B : V.dependent → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * polynomialRingsDef_476 s k) ∧
      (∀ i, B i ∈ IsSubmoduleAbsLePred p _ _ 1 (polynomialRingsDef_62 s k)) ∧
      V.primeDef_178 p ^ k * A = mvpolyPolyDef_474 _ Q + ∑ i, B i * (V.primePrimeDef p i).coeff 1 := by
  obtain ⟨N₀, hN₀, hL⟩ := prime_exists_lem_62 V hs
  have h_tot_deg_le_hyp_72 : V.Δ.totalDegree ≤ s := hs.2.2.1
  have hc : k + N₀ * k + k * V.Δ.totalDegree ≤ polynomialRingsDef_476 s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k h_tot_deg_le_hyp_72
    simp only [polynomialRingsDef_476]
    nlinarith
  have hk₂ : k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree ≤
      polynomialRingsDef_62 s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k h_tot_deg_le_hyp_72
    have inner : N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k) ≤
        polynomialRingsDef_1198 s + s + 1 + polynomialRingsDef_476 s k + k := by
      simp only [polynomialRingsDef_476]
      nlinarith
    have c2 := Nat.mul_le_mul_right k inner
    simp only [polynomialRingsDef_62]
    omega
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_abs_hyp_36 : ∀ a ∈ A.support, MatrixLinearNs64 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
      (monomial a (A.coeff a)) := by
    intro a ha
    have hda : deg_ne_lem p 1 a ≤ k := (supp_iff_lem_50.1 hA) a ha
    have hc := matrix_linear_eq_lem_2872 p a
    have h_step_hyp_21172 : (0 : ℝ) ≤ (matrixLinearDef_186 a : ℝ) / p := by positivity
    have hs : (matrixLinearDef_964 a : ℝ) ≤ k := by linarith
    have matrix_linear_eq_lem_8390 : (matrixLinearDef_186 a : ℝ) / p ≤ k := by
      have : (0 : ℝ) ≤ matrixLinearDef_964 a := by positivity
      linarith
    have hz' : matrixLinearDef_186 a ≤ p * k := by
      have : (matrixLinearDef_186 a : ℝ) ≤ p * k := by
        rw [div_le_iff₀ hp0] at matrix_linear_eq_lem_8390
        linarith
      exact_mod_cast this
    have hs' : matrixLinearDef_964 a ≤ k := by exact_mod_cast hs
    have h1 := tot_deg_prop_lem_4 p V N₀ N₀ (by positivity) k (hL p) a hda
    have h2 := MatrixLinearNs64.tot_deg_prop_lem_6 p V h1 (k - matrixLinearDef_964 a)
    rw [show matrixLinearDef_964 a + (k - matrixLinearDef_964 a) = k by omega] at h2
    have h3 := MatrixLinearNs64.nat_deg_eq_lem p V h2 (A.coeff a)
    rw [show monomial a (A.coeff a) = C (A.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one]]
    refine MatrixLinearNs64.core_arithmetic_le_lem_78 p V h3 ?_ ?_
    · have a1 : matrixLinearDef_964 a * (p * N₀) ≤ k * (p * N₀) := Nat.mul_le_mul_right _ hs'
      have a2 : (k - matrixLinearDef_964 a) * (p * V.Δ.totalDegree) ≤ k * (p * V.Δ.totalDegree) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      refine (Nat.add_le_add (Nat.add_le_add hz' a1) a2).trans (le_of_eq ?_)
      ring
    · have matrix_linear_exists_of_surj_lem : ((k - matrixLinearDef_964 a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      have mvpoly_poly_eq_lem_1986 : (matrixLinearDef_964 a : ℝ) * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have polynomial_rings_eq_lem_4406 : ((k - matrixLinearDef_964 a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right matrix_linear_exists_of_surj_lem (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (CombinatoricsGraphNs4 (fun _ : ι => 2)), s ⊆ A.support →
      MatrixLinearNs64 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
        (∑ a ∈ s, monomial a (A.coeff a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using matrix_linear_eq_lem_876 p V k _ _
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact MatrixLinearNs64.add p V (h_abs_hyp_36 a (hs (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hs))
  have hfin := hsum A.support subset_rfl
  rw [← A.as_sum] at hfin
  have h_tot_deg_hyp_8 : ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k +
      k * V.Δ.totalDegree : ℕ) : ℝ) ≤ (polynomialRingsDef_62 s k : ℝ) := by exact_mod_cast hk₂
  have h_prod_hyp_16 := MatrixLinearNs64.core_arithmetic_le_lem_78 p V hfin (Nat.mul_le_mul_left p hc) h_tot_deg_hyp_8
  obtain ⟨Q, hQ, B, hB, hBe⟩ := h_prod_hyp_16
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => hB i, ?_⟩
  rw [← hBe]
  ring

end MatrixLinearNs2658

open MatrixLinearNs2658

theorem matrix_linear_eq_lem_1694 : IsPolynomialRingsEqPred1090 := by
  intro T C hM ι _ _ V s k hs p _ _ A hA h_mem_hyp_1406
  obtain ⟨Q, B, hQ, hB, h_zmod_eq_hyp_14⟩ := mvpoly_poly_prime_exists_lem_10 V hs k p A hA
  set c := polynomialRingsDef_476 s k with hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h_tot_deg_le_hyp_72 : V.Δ.totalDegree ≤ s := hs.2.2.1
  have h_step_hyp_24324 : ∀ m, (Q.coeff m).totalDegree ≤ p * c := fun m => by
    by_cases hm : m ∈ Q.support
    · exact (hQ m hm).2.2
    · rw [notMem_support_iff.1 hm, totalDegree_zero]
      exact Nat.zero_le _
  have hQp : ∀ m, (Q.coeff m).totalDegree + 1 ≤ p * (c + 1) := fun m => by
    have := h_step_hyp_24324 m
    rw [Nat.mul_succ]
    omega
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p),
      (∀ i, (c' i).totalDegree ≤ C s * ((Q.coeff m).totalDegree + 1)) ∧
      map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ ^ (T s * ((Q.coeff m).totalDegree + 1)) *
          Q.coeff m = ∑ i, c' i * map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) (V.eqn i) :=
    fun m => hM ι V s hs (MatrixLinearNs370.AlgClosureLoc6 p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      witt_subspace_prop_of_mvpoly_poly_lem_2 p V A h_mem_hyp_1406 k Q B (fun m hm => (hQ m hm).1) h_zmod_eq_hyp_14 m S x hx hΔ)
  choose c' h_step_hyp_26818 h_step_hyp_61320 using hm
  set Δ' := map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ with h_step_hyp_55418
  set N := p * (T s * (c + 1)) with hN
  have matrix_linear_eq_lem_5150 : ∀ m, T s * ((Q.coeff m).totalDegree + 1) ≤ N := fun m => by
    calc T s * ((Q.coeff m).totalDegree + 1) ≤ T s * (p * (c + 1)) :=
          Nat.mul_le_mul_left _ (hQp m)
      _ = N := by rw [hN]; ring
  have key : ∀ m, V.primeDef_178 p ^ (T s * (c + 1)) * mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (Q.coeff m) =
      ∑ i, mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i) *
          (V.primePrimeDef p i).coeff 0 := by
    intro m
    rw [witt_subspace_eq_lem_1400, ← pow_mul, ← map_pow, ← map_mul]
    have e : Δ' ^ (p * (T s * (c + 1))) * Q.coeff m =
        Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) *
          (Δ' ^ (T s * ((Q.coeff m).totalDegree + 1)) * Q.coeff m) := by
      rw [← mul_assoc (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))), ← pow_add,
        Nat.sub_add_cancel (matrix_linear_eq_lem_5150 m)]
    rw [e, h_step_hyp_61320 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_eq_lem_920, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, IsMvpolyPolyPrimeLePred48 (MatrixLinearNs370.AlgClosureLoc6 p) m *
        mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
    else V.primeDef_178 p ^ (T s * (c + 1)) * B i, ?_, ?_⟩
  · intro i j
    have hk₂ : (0 : ℝ) ≤ (polynomialRingsDef_62 s k : ℝ) := by positivity
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m h_le_hyp_11174 => ?_
      have h1 := deg_mem_lem_6 p (MatrixLinearNs370.AlgClosureLoc6 p) m
      have h2 := tot_deg_mem_of_mvpoly_poly_lem_22 p (MatrixLinearNs370.AlgClosureLoc6 p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 h1 h2) ?_
      have IsPolyCoeffNatDegLePred6 : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree ≤
          p * ((c + 1) * (s * T s + C s)) := by
        have a1 := totalDegree_mul (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))) (c' m i)
        have a2 : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))).totalDegree ≤
            (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (tot_deg_le_of_mvpoly_poly_lem_326 _ _))
        have a3 : (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree ≤ N * s :=
          Nat.mul_le_mul (Nat.sub_le _ _) h_tot_deg_le_hyp_72
        have polynomial_rings_le_lem_1128 : (c' m i).totalDegree ≤ C s * (p * (c + 1)) :=
          (h_step_hyp_26818 m i).trans (Nat.mul_le_mul_left _ (hQp m))
        have polynomial_rings_le_lem_1056 : N * s + C s * (p * (c + 1)) = p * ((c + 1) * (s * T s + C s)) := by
          rw [hN]; ring
        omega
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m h_le_hyp_11174).2.1
      have hq : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
          ℝ) / p ≤ ((c + 1) * (s * T s + C s) : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
            ℝ) ≤ (p : ℝ) * (((c + 1) * (s * T s + C s) : ℕ) : ℝ) := by exact_mod_cast IsPolyCoeffNatDegLePred6
        linarith
      simp only [polynomialRingsDef_484, ← hc]
      push_cast at hq ⊢
      have : (0 : ℝ) ≤ s := by positivity
      linarith
    · simp only [hj, ite_false]
      have h1 : V.primeDef_178 p ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 V.Δ.totalDegree := by
        rw [witt_subspace_eq_lem_1400]
        refine witt_subspace_mem_lem_182 (abs_mem_lem_232 (tot_deg_mem_of_mvpoly_poly_lem_22 p _ Δ') p) ?_
        have : ((Δ'.totalDegree : ℕ) : ℝ) ≤ V.Δ.totalDegree := by
          exact_mod_cast tot_deg_le_of_mvpoly_poly_lem_326 _ _
        rw [mul_div_assoc']
        rw [div_le_iff₀ hp0]
        nlinarith
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h1 (T s * (c + 1))) (hB i)) ?_
      have log_height_abs_le_lem : T s * (c + 1) * V.Δ.totalDegree + polynomialRingsDef_62 s k ≤
          polynomialRingsDef_484 T C s k := by
        have a := Nat.mul_le_mul_left (T s * (c + 1)) h_tot_deg_le_hyp_72
        simp only [polynomialRingsDef_484, ← hc]
        nlinarith
      have hr : (((T s * (c + 1) * V.Δ.totalDegree + polynomialRingsDef_62 s k : ℕ)) : ℝ) ≤
          (polynomialRingsDef_484 T C s k : ℝ) := by exact_mod_cast log_height_abs_le_lem
      push_cast at hr ⊢
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [show polynomialRingsDef_720 T s k = T s * (c + 1) + k by
      simp only [polynomialRingsDef_720, ← hc]; ring]
    rw [pow_add, mul_assoc, h_zmod_eq_hyp_14, mul_add, supp_coeff_mem_of_mvpoly_poly_lem_136, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, key m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring

end Arithmetic2.AbelianHeights

