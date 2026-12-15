module
public import Proofs.PolynomialRings.CurvesMatrixDetProd

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs958
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Corollaries.Curves


theorem det_ne_zero_of_matrix_lem_34 {ν F : Type} [Fintype ν] [DecidableEq ν] [Field F]
    (A : Matrix ν ν F) (rk : ν → ℕ) (hoff : ∀ r j, j ≠ r → rk r ≤ rk j → A r j = 0)
    (hdiag : ∀ r, A r r ≠ 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hw0
  have key : ∀ n, ∀ r, rk r = n → w r = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro r hr
      have artin_galois_le_lem_3434 := congrFun hw r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at artin_galois_le_lem_3434
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at artin_galois_le_lem_3434
      have h_prod_mem_hyp_4 : ∑ j ∈ Finset.univ.erase r, A r j * w j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have h_le_hyp_10940 : j ≠ r := Finset.ne_of_mem_erase hj
        by_cases hlt : rk j < n
        · rw [ih (rk j) hlt j rfl, mul_zero]
        · rw [hoff r j h_le_hyp_10940 (by omega), zero_mul]
      rw [h_prod_mem_hyp_4, add_zero] at artin_galois_le_lem_3434
      exact (mul_eq_zero.mp artin_galois_le_lem_3434).resolve_left (hdiag r)
  funext r
  exact key _ r rfl

theorem deriv_ne_zero_lem_46 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P₀ : F[X][X]} {t y : K} (h : IsModel P₀ t y) :
    (derivative P₀).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  intro h0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set E : IntermediateField F K := IntermediateField.adjoin F {t} with hE
  let core_arithmetic_eq_lem_17194 : E := ⟨t, IntermediateField.mem_adjoin_simple_self F t⟩
  let φ : F[X] →+* E := (Polynomial.aeval core_arithmetic_eq_lem_17194 : F[X] →ₐ[F] E).toRingHom
  have hcomp : (algebraMap E K).comp φ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ, core_arithmetic_eq_lem_17194]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have : aeval t f = 0 := by
      have := congrArg (algebraMap E K) hf
      rw [map_zero] at this
      rw [← this]
      exact (RingHom.congr_fun hcomp f).symm
    by_contra coeff_ne_zero_of_val_lem
    exact h.transcendental ⟨f, coeff_ne_zero_of_val_lem, this⟩
  set p : E[X] := P₀.map φ with hp
  have IsPolyCoeffNatDegLePred6 : p.natDegree = P₀.natDegree := Polynomial.natDegree_map_eq_of_injective hinj _
  have hfin : Module.finrank E K = P₀.natDegree := h.natDegree_eq.symm
  have : FiniteDimensional E K := Module.finite_of_finrank_pos (by rw [hfin]; exact h.natDegree_pos)
  have hint : IsIntegral E y := IsIntegral.of_finite E y
  have diff_deriv_eq_lem_12 : aeval y (derivative p) = 0 := by
    rw [hp, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact h0
  have h_mem_hyp_4368 : derivative p ≠ 0 := by
    intro hz
    have := Polynomial.derivative_eq_zero.mp hz
    rw [IsPolyCoeffNatDegLePred6] at this
    exact (Nat.pos_iff_ne_zero.mp h.natDegree_pos) this
  have hdvd := minpoly.dvd E y diff_deriv_eq_lem_12
  have hle := Polynomial.natDegree_le_of_dvd hdvd h_mem_hyp_4368
  have hlt : (derivative p).natDegree < p.natDegree :=
    Polynomial.natDegree_derivative_lt (by rw [IsPolyCoeffNatDegLePred6]; exact Nat.pos_iff_ne_zero.mp h.natDegree_pos)
  have htop : IntermediateField.adjoin E {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact h.adjoin_eq
  have artin_galois_exists_of_submodule_matrix_lem : (minpoly E y).natDegree = Module.finrank E K := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  omega

theorem finrank_le_lem_156 (L : Type) [Field L] [NumberField L] : (0 : ℝ) < finrank ℚ L := by
  exact_mod_cast Module.finrank_pos

theorem log_height_le_lem_50 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (finrank_le_lem_156 F).le

theorem log_height_le_lem_132 {F : Type} [Field F] [NumberField F] (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (finrank_le_lem_156 F).le

theorem log_height_eq_lem_34 {F : Type} [Field F] [NumberField F] (x : F) : ht x⁻¹ = ht x := by
  unfold ht
  rw [Height.logHeight₁_inv]

theorem log_le_lem_886 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x + y) ≤ ht x + ht y + 1 := by
  have hd := finrank_le_lem_156 F
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  unfold ht
  calc Height.logHeight₁ (x + y) / (finrank ℚ F : ℝ)
      ≤ ((finrank ℚ F : ℝ) * Real.log 2 + Height.logHeight₁ x + Height.logHeight₁ y) /
          finrank ℚ F :=
        div_le_div_of_nonneg_right h hd.le
    _ = Height.logHeight₁ x / finrank ℚ F + Height.logHeight₁ y / finrank ℚ F + Real.log 2 := by
        rw [add_div, add_div, mul_div_cancel_left₀ _ hd.ne']; ring
    _ ≤ _ := by linarith

theorem log_height_eq_zero_lem_6 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 ∧ ht (1 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, Height.logHeight₁_one, zero_div]
  exact ⟨rfl, rfl⟩

theorem log_le_lem_392 {F : Type} [Field F] [NumberField F] (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [log_height_eq_zero_lem_6.1]
  | succ n ih =>
    have h := log_le_lem_886 (n : F) 1
    rw [log_height_eq_zero_lem_6.2] at h
    push_cast
    linarith

theorem artin_galois_le_lem_1370 {F : Type} [Field F] [NumberField F] (n : ℕ) (x : F) :
    ht ((n : F) * x) ≤ n + ht x := by
  have := log_height_le_lem_132 (n : F) x
  have := log_le_lem_392 (F := F) n
  linarith

theorem deriv_sum_eq_of_mvpoly_poly_lem_144 {k L ι : Type} [CommRing k] [CommRing L] [Algebra k L] [Fintype ι]
    (d : Derivation k L L) (w : ι → L) (q : MvPolynomial ι ℤ) :
    d (MvPolynomial.aeval w q) =
      ∑ l, MvPolynomial.aeval w (MvPolynomial.pderiv l q) * d (w l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C n =>
    have h : d ((n : ℤ) : L) = 0 := by
      rw [← zsmul_one, d.map_smul_of_tower, d.map_one_eq_zero, smul_zero]
    simp [h]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have e : ∀ l, MvPolynomial.aeval w (MvPolynomial.pderiv l (p * MvPolynomial.X i)) * d (w l) =
        w i * (MvPolynomial.aeval w (MvPolynomial.pderiv l p) * d (w l)) +
          (if l = i then MvPolynomial.aeval w p * d (w i) else 0) := by
      intro l
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : l = i
      · subst h; simp; ring
      · simp [h]; ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.mul_sum, ← hp,
      Finset.sum_ite_eq']
    simp [Derivation.leibniz]
    ring

theorem matrix_linear_eq_lem_10 {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F) (a : z.A) : z.val a = z.φ a := by
  simp [CoreArithmeticNs62.val]

theorem mvpoly_poly_mem_lem_304 {L F κ : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F) (w : κ → L)
    (hw : ∀ k, w k ∈ z.A) (q : MvPolynomial κ ℤ) :
    MvPolynomial.aeval w q ∈ z.A ∧
      z.val (MvPolynomial.aeval w q) = MvPolynomial.aeval (fun k => z.val (w k)) q := by
  have artin_galois_eq_lem_4406 : z.φ (MvPolynomial.aeval (fun k => (⟨w k, hw k⟩ : z.A)) q) =
      MvPolynomial.aeval (fun k => z.val (w k)) q := by
    have hf : (fun k => z.val (w k)) = fun k => z.φ ⟨w k, hw k⟩ :=
      funext fun k => matrix_linear_eq_lem_10 z ⟨w k, hw k⟩
    rw [hf]
    induction q using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have key : MvPolynomial.aeval w q =
      ((MvPolynomial.aeval (fun k => (⟨w k, hw k⟩ : z.A)) q : z.A) : L) := by
    clear artin_galois_eq_lem_4406
    induction q using MvPolynomial.induction_on with
    | C n => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, Subring.coe_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Subring.coe_mul]
  refine ⟨key ▸ Subtype.property _, ?_⟩
  rw [key, matrix_linear_eq_lem_10, artin_galois_eq_lem_4406]

theorem sum_eq_lem_1676 {L F ι : Type} [Field L] [Field F] [Fintype ι] (z : CoreArithmeticNs62 L F)
    (a b : ι → L)
    (ha : ∀ l, a l ∈ z.A) (hb : ∀ l, b l ∈ z.A) :
    z.val (∑ l, a l * b l) = ∑ l, z.val (a l) * z.val (b l) := by
  have e : ∑ l, a l * b l = ((∑ l, (⟨a l, ha l⟩ : z.A) * ⟨b l, hb l⟩ : z.A) : L) := by
    simp
  rw [e, matrix_linear_eq_lem_10, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, ← matrix_linear_eq_lem_10, ← matrix_linear_eq_lem_10]

theorem artin_galois_eq_zero_lem_70 {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F) :
    z.val 0 = 0 ∧ z.val 1 = 1 := by
  constructor
  · have := matrix_linear_eq_lem_10 z 0
    simpa using this
  · have := matrix_linear_eq_lem_10 z 1
    simpa using this

theorem artin_galois_prop_of_mvpoly_poly_lem_90 {Z M ν L F : Type} [Finite Z] [Fintype M] [DecidableEq M] [Fintype ν]
    [DecidableEq ν] [Field L] [Field F] [Algebra F L] (z : CoreArithmeticNs62 L F)
    (ρ : ν → MvPolynomial (Z ⊕ M ⊕ ν) ℤ)
    (c : Z → F) (W : M ⊕ ν → L) (d : M → Derivation F L L)
    (hc : ∀ j, algebraMap F L (c j) ∈ z.A ∧ z.val (algebraMap F L (c j)) = c j)
    (hW : ∀ l, W l ∈ z.A) (h_tot_deg_le_hyp_12 : ∀ s l, d s (W l) ∈ z.A)
    (h_supp_mem_hyp_54 : ∀ s t, d s (W (.inl t)) = if s = t then 1 else 0)
    (heq : ∀ i, MvPolynomial.aeval (Sum.elim (fun j => algebraMap F L (c j)) W) (ρ i) = 0)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim c fun l => z.val (W l))
      (MvPolynomial.pderiv (.inr (.inr j)) (ρ i))).det ≠ 0) :
    IsMatrixLinearEqZeroPred40 ρ c (fun l => z.val (W l)) (fun s l => z.val (d s (W l))) := by
  have := Fintype.ofFinite Z
  set w : Z ⊕ M ⊕ ν → L := Sum.elim (fun j => algebraMap F L (c j)) W with h_step_hyp_2108
  have h_step_hyp_3576 : ∀ k, w k ∈ z.A := by
    rintro (j | l)
    · exact (hc j).1
    · exact hW l
  have hwv : (fun k => z.val (w k)) = Sum.elim c fun l => z.val (W l) := by
    funext k
    rcases k with j | l
    · exact (hc j).2
    · rfl
  have zmodDef_48 : ∀ q : MvPolynomial (Z ⊕ M ⊕ ν) ℤ,
      z.val (MvPolynomial.aeval w q) = MvPolynomial.aeval (Sum.elim c fun l => z.val (W l)) q := by
    intro q
    rw [(mvpoly_poly_mem_lem_304 z w h_step_hyp_3576 q).2, hwv]
  refine ⟨fun i => ?_, diff_det_eq_of_matrix_lem_6, fun s t => ?_, fun s i => ?_⟩
  · rw [← zmodDef_48, heq i, (artin_galois_eq_zero_lem_70 z).1]
  · change z.val (d s (W (.inl t))) = _
    rw [h_supp_mem_hyp_54 s t]
    split_ifs
    · exact (artin_galois_eq_zero_lem_70 z).2
    · exact (artin_galois_eq_zero_lem_70 z).1
  · have h0 := deriv_sum_eq_of_mvpoly_poly_lem_144 (d s) w (ρ i)
    rw [heq i, map_zero, Fintype.sum_sum_type] at h0
    have IsConvexMeasureExistsPred82 : ∑ j : Z, MvPolynomial.aeval w (MvPolynomial.pderiv (Sum.inl j) (ρ i)) *
        d s (w (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [w, Derivation.map_algebraMap]
    rw [IsConvexMeasureExistsPred82, zero_add] at h0
    have h1 := congrArg z.val h0
    rw [(artin_galois_eq_zero_lem_70 z).1,
      sum_eq_lem_1676 z (fun l => MvPolynomial.aeval w (MvPolynomial.pderiv (Sum.inr l) (ρ i)))
        (fun l => d s (w (Sum.inr l))) (fun l => (mvpoly_poly_mem_lem_304 z w h_step_hyp_3576 _).1) (fun l => h_tot_deg_le_hyp_12 s l)] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [zmodDef_48, mul_comm]
    rfl

theorem coeff_eq_of_nat_deg_sum_lem_2 {F R : Type} [Field F] [CommRing R] [Algebra F R] (B : F[X]) (g : ℕ)
    (h : B.natDegree ≤ g) (T : R) :
    ∑ b : Fin (g + 1), algebraMap F R (B.coeff b) * T ^ (b : ℕ) = aeval T B := by
  rw [aeval_eq_sum_range' (n := g + 1) (by omega),
    ← Fin.sum_univ_eq_sum_range (fun b => B.coeff b • T ^ b)]
  simp [Algebra.smul_def]

theorem coeff_eq_of_sum_lem_22 {F R : Type} [Field F] [CommRing R] [Algebra F R] (P₀ : F[X][X]) (g : ℕ)
    (h : DegreeLe P₀ g) (T Y : R) :
    ∑ matrixLinearDef_184 : Fin (g + 1) × Fin (g + 1),
      algebraMap F R ((P₀.coeff matrixLinearDef_184.1).coeff matrixLinearDef_184.2) * T ^ (matrixLinearDef_184.2 : ℕ) * Y ^ (matrixLinearDef_184.1 : ℕ) =
        P₀.eval₂ (aeval T : F[X] →ₐ[F] R).toRingHom Y := by
  rw [Fintype.sum_prod_type, eval₂_eq_sum_range' _ (n := g + 1) (by have := h.1; omega),
    ← Fin.sum_univ_eq_sum_range
      (fun a => (aeval T : F[X] →ₐ[F] R).toRingHom (P₀.coeff a) * Y ^ a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← coeff_eq_of_nat_deg_sum_lem_2 _ g (h.2 a) T,
    Finset.sum_mul]

theorem deriv_coeff_eq_lem_10 {F : Type} [Field F] (P₀ : F[X][X]) (g : ℕ) (h : DegreeLe P₀ g) :
    DegreeLe (derivative P₀) g ∧ ∀ a b, ((derivative P₀).coeff a).coeff b =
      ((P₀.coeff (a + 1)).coeff b) * ((a + 1 : ℕ) : F) := by
  have hc : ∀ a, (derivative P₀).coeff a = P₀.coeff (a + 1) * C ((a + 1 : ℕ) : F) := by
    intro a
    rw [coeff_derivative]
    congr 1
    simp
  refine ⟨⟨(natDegree_derivative_le P₀).trans (by have := h.1; omega), fun i => ?_⟩,
    fun a b => ?_⟩
  · rw [hc]
    exact (natDegree_mul_C_le _ _).trans (h.2 _)
  · rw [hc, coeff_mul_C]

theorem deriv_coeff_eq_of_sum_lem_4 {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (P₀ : F[X][X]) (g : ℕ) (h : DegreeLe P₀ g) (T Y : R) :
    ∑ matrixLinearDef_184 : Fin (g + 1) × Fin (g + 1), algebraMap F R ((P₀.coeff matrixLinearDef_184.1).coeff matrixLinearDef_184.2) *
      T ^ (matrixLinearDef_184.2 : ℕ) * (((matrixLinearDef_184.1 : ℕ) : R) * Y ^ ((matrixLinearDef_184.1 : ℕ) - 1)) =
        (derivative P₀).eval₂ (aeval T : F[X] →ₐ[F] R).toRingHom Y := by
  have hd := deriv_coeff_eq_lem_10 P₀ g h
  rw [Fintype.sum_prod_type, eval₂_eq_sum_range' _ (n := g + 1) (by have := hd.1.1; omega)]
  have hl : ∀ a : Fin (g + 1), ∑ b : Fin (g + 1), algebraMap F R ((P₀.coeff a).coeff b) *
      T ^ (b : ℕ) * (((a : ℕ) : R) * Y ^ ((a : ℕ) - 1)) =
        aeval T (P₀.coeff a) * (((a : ℕ) : R) * Y ^ ((a : ℕ) - 1)) := by
    intro a
    rw [← coeff_eq_of_nat_deg_sum_lem_2 _ g (h.2 a) T, Finset.sum_mul]
  simp_rw [hl]
  rw [Fin.sum_univ_eq_sum_range (fun a => aeval T (P₀.coeff a) * (((a : ℕ) : R) * Y ^ (a - 1))),
    Finset.sum_range_succ', Finset.sum_range_succ]
  have htop : P₀.coeff (g + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by have := h.1; omega)
  simp only [coeff_derivative, htop, zero_mul, map_zero, add_zero, Nat.cast_zero, zero_mul,
    mul_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_add, map_natCast, map_one,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

theorem coeff_eq_of_nat_deg_sum_lem_4 {F R : Type} [Field F] [CommRing R] [Algebra F R] (B : F[X]) (g : ℕ)
    (h : B.natDegree ≤ g) (T : R) :
    ∑ b : Fin (g + 1), algebraMap F R (B.coeff b) * T ^ (b : ℕ) = aeval T B :=
  coeff_eq_of_nat_deg_sum_lem_2 B g h T

theorem ncard_le_of_card_lem_10 {α ι : Type} [Fintype ι] (s : ι → Set α) (n : ℕ∞)
    (h : ∀ i, (s i).encard ≤ n) :
    (⋃ i, s i).encard ≤ Fintype.card ι * n := by
  classical
  have key : ∀ t : Finset ι, (⋃ i ∈ t, s i).encard ≤ t.card * n := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
      calc (s a ∪ ⋃ i ∈ t, s i).encard ≤ (s a).encard + (⋃ i ∈ t, s i).encard :=
            Set.encard_union_le _ _
        _ ≤ n + t.card * n := add_le_add (h a) ih
        _ = ((t.card + 1 : ℕ) : ℕ∞) * n := by push_cast; ring
  simpa using key Finset.univ

theorem matrix_linear_eq_lem_4102 {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  unfold CoreArithmeticNs62.val
  simp only [ha, hb, z.A.mul_mem ha hb, ↓reduceDIte]
  rw [← map_mul]
  rfl

theorem artin_galois_le_lem_326 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_50 _

theorem coeff_le_lem_48 {F : Type} [Field F] [NumberField F] (P : F[X][X]) (i j : ℕ) :
    ht ((P.coeff i).coeff j) ≤ height_2 P := by
  by_cases hi : P.coeff i = 0
  · rw [hi, Polynomial.coeff_zero, (log_height_eq_zero_lem_6).1]; exact artin_galois_le_lem_326 P
  by_cases hj : (P.coeff i).coeff j = 0
  · rw [hj, (log_height_eq_zero_lem_6).1]; exact artin_galois_le_lem_326 P
  exact le_trans (Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
    (fun _ _ => log_height_le_lem_50 _) (Polynomial.mem_support_iff.mpr hj)) (Finset.single_le_sum
      (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_50 _) (Polynomial.mem_support_iff.mpr hi))

theorem artin_galois_le_lem_1830 (h_step_hyp_30772 : IsPolynomialRingsLePred138) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    g ≤ G^[3] g ∧ G g ≤ G^[3] g ∧ 10 ^ 9 ≤ G^[3] g ∧ (G^[3] g) ^ 8 ≤ G^[40] g := by
  obtain ⟨-, -, -, h4, h5, core_arithmetic_eq_lem_23628, -⟩ := h_step_hyp_30772 G hG
  have hT := core_arithmetic_eq_lem_23628 g
  refine ⟨h4 0 3 g g (by norm_num) le_rfl, h4 1 3 g g (by norm_num) le_rfl, hT, ?_⟩
  set T := G^[3] g with h_step_hyp_60652
  have h_dvd_hyp_98 : 8 ≤ T := le_trans (by norm_num) hT
  calc T ^ 8 ≤ T ^ T := Nat.pow_le_pow_right (by omega) h_dvd_hyp_98
    _ ≤ G^[3 + 1] g := (h5 3 g T T le_rfl le_rfl).2.2.1
    _ ≤ G^[40] g := h4 4 40 g g (by norm_num) le_rfl

theorem core_arithmetic_le_lem_3882 (m T : ℕ) (hm : m ≤ T) (hT : 10 ^ 9 ≤ T) : 100 * (m + 2) ^ 5 ≤ T ^ 8 := by
  have h3 : 3200 ≤ T ^ 3 := le_trans (le_trans (by norm_num) hT) (Nat.le_self_pow (by norm_num) T)
  calc 100 * (m + 2) ^ 5 ≤ 100 * (2 * T) ^ 5 := by gcongr; omega
    _ = 3200 * T ^ 5 := by ring
    _ ≤ T ^ 3 * T ^ 5 := by gcongr
    _ = T ^ 8 := by ring

theorem sum_prop_of_card_lem_2 {M φ U : Type} [Fintype M] [Fintype φ] [Fintype U] (g Gg : ℕ) (H : ℝ)
    (hM : Fintype.card M ≤ g) (hφ : Fintype.card φ ≤ g) (hU : Fintype.card U ≤ g) (hH : 0 ≤ H)
    (measurableDef_2 mvpolyPolyMvpolyDef_202 : M → ℝ) (val_fld_2292 : M × φ → ℝ) (norm_sum_le_lem_4 : U → ℝ) (het : ∀ i, 0 ≤ measurableDef_2 i) (h_step_hyp_43492 : ∀ i, 0 ≤ mvpolyPolyMvpolyDef_202 i)
    (hΦ : ∀ p, val_fld_2292 p ≤ Gg * (1 + H + (measurableDef_2 p.1 + mvpolyPolyMvpolyDef_202 p.1)))
    (hu : ∀ u, norm_sum_le_lem_4 u ≤ 2 * (g * (1 + ∑ p, val_fld_2292 p))) :
    ∑ i, measurableDef_2 i + (0 + (∑ i, mvpolyPolyMvpolyDef_202 i + (∑ p, val_fld_2292 p + ∑ u, norm_sum_le_lem_4 u))) ≤
      ((1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) : ℕ) : ℝ) * (1 + H + ∑ i, (measurableDef_2 i + mvpolyPolyMvpolyDef_202 i)) := by
  set E := ∑ i, (measurableDef_2 i + mvpolyPolyMvpolyDef_202 i) with hE
  have h_step_hyp_4904 : 0 ≤ E := Finset.sum_nonneg fun i _ => add_nonneg (het i) (h_step_hyp_43492 i)
  have hR : 1 ≤ 1 + H + E := by linarith
  have hsplit : ∑ i, measurableDef_2 i + ∑ i, mvpolyPolyMvpolyDef_202 i = E := by rw [hE, Finset.sum_add_distrib]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_le_hyp_724 : (0 : ℝ) ≤ Gg := Nat.cast_nonneg Gg
  have h_step_hyp_14068 : 0 ≤ 1 + H + E := by linarith
  have h_step_hyp_48670 : ∀ p, val_fld_2292 p ≤ Gg * (1 + H + E) := by
    intro p
    have : measurableDef_2 p.1 + mvpolyPolyMvpolyDef_202 p.1 ≤ E := Finset.single_le_sum (f := fun i => measurableDef_2 i + mvpolyPolyMvpolyDef_202 i)
      (fun i _ => add_nonneg (het i) (h_step_hyp_43492 i)) (Finset.mem_univ p.1)
    calc val_fld_2292 p ≤ Gg * (1 + H + (measurableDef_2 p.1 + mvpolyPolyMvpolyDef_202 p.1)) := hΦ p
      _ ≤ Gg * (1 + H + E) := by gcongr
  have h_card_le_hyp_2 : ((Fintype.card (M × φ) : ℕ) : ℝ) ≤ g * g := by
    rw [Fintype.card_prod]; push_cast
    exact mul_le_mul (by exact_mod_cast hM) (by exact_mod_cast hφ) (Nat.cast_nonneg _) hg
  have h_sum_le_hyp_40 : ∑ p, val_fld_2292 p ≤ g * g * Gg * (1 + H + E) := by
    calc ∑ p, val_fld_2292 p ≤ ∑ _p : M × φ, Gg * (1 + H + E) := Finset.sum_le_sum fun p _ => h_step_hyp_48670 p
      _ = (Fintype.card (M × φ) : ℝ) * (Gg * (1 + H + E)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ (g * g) * (Gg * (1 + H + E)) := by gcongr
      _ = g * g * Gg * (1 + H + E) := by ring
  have hu' : ∀ u, norm_sum_le_lem_4 u ≤ 2 * g * (1 + g * g * Gg) * (1 + H + E) := by
    intro u
    have h1 : 2 * (g * (1 + ∑ p, val_fld_2292 p)) ≤ 2 * (g * (1 + g * g * Gg * (1 + H + E))) := by gcongr
    have h2 : (2 * g : ℝ) * 1 ≤ 2 * g * (1 + H + E) := mul_le_mul_of_nonneg_left hR (by positivity)
    nlinarith [hu u]
  have h_sum_hyp_20 : ∑ u, norm_sum_le_lem_4 u ≤ g * (2 * g * (1 + g * g * Gg) * (1 + H + E)) := by
    calc ∑ u, norm_sum_le_lem_4 u ≤ ∑ _u : U, 2 * g * (1 + g * g * Gg) * (1 + H + E) :=
          Finset.sum_le_sum fun u _ => hu' u
      _ = (Fintype.card U : ℝ) * (2 * g * (1 + g * g * Gg) * (1 + H + E)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (2 * g * (1 + g * g * Gg) * (1 + H + E)) := by
          gcongr
  have hcast : ((1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) : ℕ) : ℝ) =
      1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) := by push_cast; ring
  rw [hcast]
  have h_le_hyp_8260 : E ≤ 1 + H + E := by linarith
  nlinarith [hsplit, h_sum_le_hyp_40, h_sum_hyp_20, h_le_hyp_8260]

theorem artin_galois_le_lem_2052 (g Gg T a b c d N : ℕ) (habcd : a + b + c + d ≤ g) (h_eq_hyp_538 : g ≤ T) (h_step_hyp_14776 : Gg ≤ T)
    (hT : 10 ^ 9 ≤ T) (hN : T ^ 8 ≤ N) :
    (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d + a + (a + a * b + c + 1) ≤ N ∧
    3 * (g + 2) ^ 2 ≤ N ∧ Gg + Gg + b * (Gg + Gg) ≤ N ∧ c + c ≤ N ∧ g ≤ N ∧
    1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) ≤ N ∧
    (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d ≤ N := by
  have hP := core_arithmetic_le_lem_3882 T T le_rfl hT
  have ha : a ≤ T := by omega
  have hb : b ≤ T := by omega
  have hc : c ≤ T := by omega
  have hd : d ≤ T := by omega
  have hQ : 100 * (T + 2) ^ 5 ≤ N := hP.trans hN
  have matrix_linear_eq_lem_8308 : (T + 2) ^ 5 = T ^ 5 + 10 * T ^ 4 + 40 * T ^ 3 + 80 * T ^ 2 + 80 * T + 32 := by ring
  have h1 : (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d + a +
      (a + a * b + c + 1) ≤
      (T + 1) * (T + 1) + T * ((T + 1) * (T + 1)) + T * (T + 1) + T + T + (T + T * T + T + 1) := by
    gcongr
  have h2 : 3 * (g + 2) ^ 2 ≤ 3 * (T + 2) ^ 2 := by gcongr
  have h3 : Gg + Gg + b * (Gg + Gg) ≤ T + T + T * (T + T) := by gcongr
  have core_arithmetic_eq_lem_23628 : 1 + g * g * Gg + 2 * g * g * (1 + g * g * Gg) ≤
      1 + T * T * T + 2 * T * T * (1 + T * T * T) := by
    gcongr
  have h7 : (g + 1) * (g + 1) + b * ((g + 1) * (g + 1)) + b * (g + 1) + d ≤
      (T + 1) * (T + 1) + T * ((T + 1) * (T + 1)) + T * (T + 1) + T := by gcongr
  have n1 := Nat.zero_le T
  have polynomial_rings_not_lem_24 := Nat.zero_le (T ^ 2)
  have convexMeasureDef_106 := Nat.zero_le (T ^ 3)
  have polynomial_rings_le_lem_1608 := Nat.zero_le (T ^ 4)
  have polynomial_rings_le_lem_1756 := Nat.zero_le (T ^ 5)
  have polynomial_rings_le_lem_1080 := Nat.zero_le (T ^ 6)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h1.trans (le_trans ?_ hQ); rw [matrix_linear_eq_lem_8308]; ring_nf; linarith
  · refine h2.trans (le_trans ?_ hQ); rw [matrix_linear_eq_lem_8308]; ring_nf; linarith
  · refine h3.trans (le_trans ?_ hQ); rw [matrix_linear_eq_lem_8308]; ring_nf; linarith
  · refine le_trans ?_ hQ; rw [matrix_linear_eq_lem_8308]; linarith
  · refine le_trans ?_ hQ; rw [matrix_linear_eq_lem_8308]; linarith
  · refine core_arithmetic_eq_lem_23628.trans (le_trans ?_ hQ); rw [matrix_linear_eq_lem_8308]; ring_nf; linarith
  · refine h7.trans (le_trans ?_ hQ); rw [matrix_linear_eq_lem_8308]; ring_nf; linarith

theorem tot_deg_le_of_mvpoly_poly_lem_354 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

end Corollaries.Curves.ArtinGaloisNs958
