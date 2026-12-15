module
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceWitt
public import Proofs.MatrixLinear.AbelianHeightsCoeffAbsSum

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

namespace MatrixLinearNs2460

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι)

private def IsPrimeExistsPred246 : V.dependent → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2) :=
  fun j => X (mvpolyPolyDef_1226 (j : ι))

omit [Fintype ι] in
private theorem prime_exists_lem_62 [Finite ι] : ∃ N₀ inf_place_fld_8 : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (l : ι), ∃ L, MatrixLinearNs102 p V 1 (p * N₀) L ∧
      V.primeDef_178 p * X (mvpolyPolyDef_1226 l) - mvpolyPolyDef_474 _ L ∈ IsCoeffAbsSumExistsPred p V inf_place_fld_8 := by
  have := Fintype.ofFinite ι
  obtain ⟨q, hq⟩ := V.matrix_det_dvd_fld
  set IsPolyCardExistsPred := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with h_ne_zero_hyp_434
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (IsPolyCardExistsPred.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, E, ?_⟩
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
    have hS2 : ∀ i, (IsPolyCardExistsPred.adjugate d i).totalDegree ≤
        ∑ d', ∑ i', (IsPolyCardExistsPred.adjugate d' i').totalDegree := fun i =>
      (Finset.single_le_sum (f := fun i' => (IsPolyCardExistsPred.adjugate d i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun d' => ∑ i', (IsPolyCardExistsPred.adjugate d' i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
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
        have polynomial_rings_le_lem_1128 : q.totalDegree + (IsPolyCardExistsPred.adjugate d i).totalDegree ≤ E := by
          have := hS2 i
          rw [hE]; omega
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

omit [Fintype ι] in
private theorem mvpoly_poly_prime_exists_lem_10 [Finite ι] (k : ℕ) : ∃ c k₂ : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)), A ∈ IsSubmoduleAbsLePred p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p)))
      (B : V.dependent → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * c) ∧
      (∀ i, B i ∈ IsSubmoduleAbsLePred p _ _ 1 k₂) ∧
      V.primeDef_178 p ^ k * A = mvpolyPolyDef_474 _ Q + ∑ i, B i * (V.primePrimeDef p i).coeff 1 := by
  obtain ⟨N₀, inf_place_fld_8, hL⟩ := prime_exists_lem_62 V
  refine ⟨k + N₀ * k + k * V.Δ.totalDegree,
    k + (inf_place_fld_8 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree, ?_⟩
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_abs_hyp_36 : ∀ a ∈ A.support, MatrixLinearNs64 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (inf_place_fld_8 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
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
    have h1 := tot_deg_prop_lem_4 p V N₀ inf_place_fld_8 (by positivity) k (hL p) a hda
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
      have mvpoly_poly_eq_lem_1986 : (matrixLinearDef_964 a : ℝ) * (inf_place_fld_8 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (inf_place_fld_8 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have polynomial_rings_eq_lem_4406 : ((k - matrixLinearDef_964 a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right matrix_linear_exists_of_surj_lem (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (CombinatoricsGraphNs4 (fun _ : ι => 2)), s ⊆ A.support →
      MatrixLinearNs64 p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (inf_place_fld_8 + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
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
  obtain ⟨Q, hQ, B, hB, hBe⟩ := hfin
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => ?_, ?_⟩
  · exact_mod_cast hB i
  · rw [← hBe]
    ring

end MatrixLinearNs2460

open MatrixLinearNs2460

theorem matrix_linear_eq_lem_4396 : IsPolynomialRingsEqPred802 := by
  intro hS ι _ _ V k
  obtain ⟨T₀, K₀, p₁, hT⟩ := hS ι V
  obtain ⟨c, k₂, hE⟩ := mvpoly_poly_prime_exists_lem_10 V k
  refine ⟨k + 1, k + k₂ + V.Δ.totalDegree + c + K₀, max p₁ T₀, ?_⟩
  intro p _ hp A hA h_mem_hyp_1406
  obtain ⟨Q, B, hQ, hB, h_zmod_eq_hyp_14⟩ := hE p A hA
  have hp₁ : p₁ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpT : T₀ ≤ p := (le_max_right _ _).trans hp.le
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (MatrixLinearNs370.AlgClosureLoc6 p),
      (∀ i, (c' i).totalDegree ≤ (Q.coeff m).totalDegree + K₀) ∧
      map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ ^ T₀ * Q.coeff m =
        ∑ i, c' i * map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) (V.eqn i) :=
    fun m => hT p hp₁ (MatrixLinearNs370.AlgClosureLoc6 p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      witt_subspace_prop_of_mvpoly_poly_lem_2 p V A h_mem_hyp_1406 k Q B (fun m hm => (hQ m hm).1) h_zmod_eq_hyp_14 m S x hx hΔ)
  choose c' h_step_hyp_26818 h_step_hyp_61320 using hm
  set Δ' := map (Int.castRingHom (MatrixLinearNs370.AlgClosureLoc6 p)) V.Δ with h_step_hyp_55418
  have key : ∀ m, V.primeDef_178 p * mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (Q.coeff m) =
      ∑ i, mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (Δ' ^ (p - T₀) * c' m i) * (V.primePrimeDef p i).coeff 0 := by
    intro m
    rw [witt_subspace_eq_lem_1400, ← map_pow, ← map_mul]
    have e : Δ' ^ p * Q.coeff m = Δ' ^ (p - T₀) * (Δ' ^ T₀ * Q.coeff m) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hpT]
    rw [e, h_step_hyp_61320 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_eq_lem_920, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, IsMvpolyPolyPrimeLePred48 (MatrixLinearNs370.AlgClosureLoc6 p) m *
        mvpolyPolyDef_314 (MatrixLinearNs370.AlgClosureLoc6 p) (Δ' ^ (p - T₀) * c' m i)
    else V.primeDef_178 p * B i, ?_, ?_⟩
  · intro i j
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m h_le_hyp_11174 => ?_
      have h1 := deg_mem_lem_6 p (MatrixLinearNs370.AlgClosureLoc6 p) m
      have h2 := tot_deg_mem_of_mvpoly_poly_lem_22 p (MatrixLinearNs370.AlgClosureLoc6 p) (Δ' ^ (p - T₀) * c' m i)
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 h1 h2) ?_
      have IsPolyCoeffNatDegLePred6 : (Δ' ^ (p - T₀) * c' m i).totalDegree ≤
          p * (V.Δ.totalDegree + c + K₀) := by
        have a1 := totalDegree_mul (Δ' ^ (p - T₀)) (c' m i)
        have a2 : (Δ' ^ (p - T₀)).totalDegree ≤ (p - T₀) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (tot_deg_le_of_mvpoly_poly_lem_326 _ _))
        have a3 := h_step_hyp_26818 m i
        have polynomial_rings_le_lem_1128 := (hQ m h_le_hyp_11174).2.2
        have polynomial_rings_le_lem_1056 : (p - T₀) * V.Δ.totalDegree ≤ p * V.Δ.totalDegree :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have polynomial_rings_exists_lem_148 : K₀ ≤ p * K₀ := Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
        nlinarith
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m h_le_hyp_11174).2.1
      have hq : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) / p ≤
          (V.Δ.totalDegree + c + K₀ : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) ≤
            (p : ℝ) * ((V.Δ.totalDegree + c + K₀ : ℕ) : ℝ) := by exact_mod_cast IsPolyCoeffNatDegLePred6
        linarith
      push_cast at hq ⊢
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
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 h1 (hB i)) ?_
      push_cast
      have : (0 : ℝ) ≤ k := by positivity
      have : (0 : ℝ) ≤ c := by positivity
      have : (0 : ℝ) ≤ K₀ := by positivity
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [pow_succ', mul_assoc, h_zmod_eq_hyp_14, mul_add, supp_coeff_mem_of_mvpoly_poly_lem_136, Finset.mul_sum, Finset.mul_sum]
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
