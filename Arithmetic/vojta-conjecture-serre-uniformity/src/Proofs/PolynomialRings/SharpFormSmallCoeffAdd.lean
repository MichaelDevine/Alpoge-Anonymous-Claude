module
public import Proofs.PolynomialRings.SharpFormCoreArithmeticNs88
public import Proofs.PolynomialRings.SharpFormValuedSum552

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial

namespace PolynomialRingsValuedNs

private lemma coeff_add' {R : Type} [CommRing R] {c : ℕ} (F G : MvPolynomial (Fin c) R)
    (α : Fin c →₀ ℕ) : (F + G).coeff α = F.coeff α + G.coeff α := by
  simp

section Small

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {c : ℕ}

private def ConvexMeasurePermNs (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, O.valuation (F.coeff α) < 1

private def Integral (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, F.coeff α ∈ O

private lemma val_sum_lt_lem_4 {ι : Type} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, O.valuation (f i) < 1) :
    O.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Valuation.map_add_lt _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_2 {F G : MvPolynomial (Fin c) Ω} (hF : ConvexMeasurePermNs O F) (hG : ConvexMeasurePermNs O G) :
    ConvexMeasurePermNs O (F + G) := fun α => by
  have : (F + G).coeff α = F.coeff α + G.coeff α := by simp
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (hG α)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_4 {F G : MvPolynomial (Fin c) Ω} (hF : ConvexMeasurePermNs O F) (hG : ConvexMeasurePermNs O G) :
    ConvexMeasurePermNs O (F - G) := fun α => by
  have : (F - G).coeff α = F.coeff α + -G.coeff α := by simp [sub_eq_add_neg]
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (by rw [Valuation.map_neg]; exact hG α)

private lemma sum_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) (F : ι → MvPolynomial (Fin c) Ω)
    (h : ∀ i ∈ s, ConvexMeasurePermNs O (F i)) : ConvexMeasurePermNs O (∑ i ∈ s, F i) := fun α => by
  rw [coeff_sum]
  exact val_sum_lt_lem_4 O _ _ fun i hi => h i hi α

private lemma core_arithmetic_prop_of_log_abs_lem {F G : MvPolynomial (Fin c) Ω} (hF : ConvexMeasurePermNs O F) (hG : Integral O G) :
    ConvexMeasurePermNs O (F * G) := fun α => by
  classical
  rw [coeff_mul]
  refine val_sum_lt_lem_4 O _ _ fun x _ => ?_
  rw [mul_comm]
  exact val_lt_lem_310 O ((O.valuation_le_one_iff _).2 (hG _)) (hF _)

private lemma artin_galois_prop_lem_14 (G : MvPolynomial (Fin c) O) : Integral O (map O.subtype G) :=
    fun α => by
  rw [coeff_map]
  exact (G.coeff α).2

private lemma polynomial_rings_prop_of_val_lem_4 (b₀ : Ω) (b : Fin c → Ω) (h₀ : O.valuation b₀ < 1)
    (hb : ∀ j, O.valuation (b j) < 1) : ConvexMeasurePermNs O (mvpolyPolySumDef_74 b₀ b) := by
  classical
  refine polynomial_rings_prop_of_mvpoly_poly_lem_2 O (fun α => ?_) (sum_mem_of_mvpoly_poly_lem O _ _ fun j _ α => ?_)
  · rw [coeff_C]
    split_ifs
    · exact h₀
    · simp
  · rw [coeff_C_mul, mul_comm]
    refine val_lt_lem_310 O ?_ (hb j)
    rw [X, coeff_monomial]
    split_ifs <;> simp

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_252 (G : MvPolynomial (Fin c) O) (h : ConvexMeasurePermNs O (map O.subtype G)) :
    map (IsLocalRing.residue O) G = 0 := by
  ext α
  rw [coeff_map, show (0 : MvPolynomial (Fin c) (IsLocalRing.ResidueField O)).coeff α = 0 by simp]
  have := h α
  rw [coeff_map] at this
  exact (val_iff_lem_430 O _).1 this

end Small

private lemma coeff_prod_eq_of_mvpoly_poly_lem {Ω : Type} [Field Ω] {c : ℕ} (s : Fin c → Ω) (F : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) :
    (aeval (fun j => C (s j) * X j) F).coeff α = (∏ j, s j ^ α j) * F.coeff α := by
  classical
  refine MvPolynomial.induction_on' F (fun β x => ?_) (fun p q hp hq => ?_)
  · have h : aeval (fun j => C (s j) * X j) (monomial β x) = monomial β ((∏ j, s j ^ β j) * x) := by
      rw [aeval_monomial, monomial_eq, algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [← map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hβ
    · subst hβ; rfl
    · simp
  · rw [map_add, coeff_add', coeff_add', hp, hq, mul_add]

private lemma polynomial_rings_prop_of_val_sum_lem {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {n c : ℕ}
    (S : Finset (Fin n))
    (j₀ : Fin c) (h_step_hyp_21748 : Fin n → O) (core_arithmetic_eq_lem_13698 combinatoricsGraphDef_350 : Fin n → Fin c → O) (AbsStruct50 : Fin c → O)
    (h_step_hyp_39002 : map (IsLocalRing.residue O) (∑ l, mvpolyPolySumDef_74 0 (fun j => core_arithmetic_eq_lem_13698 l j * combinatoricsGraphDef_350 l j) *
      ∏ k ∈ Finset.univ.erase l, mvpolyPolySumDef_74 (h_step_hyp_21748 k) (core_arithmetic_eq_lem_13698 k)) = 0)
    (hκ : O.valuation (AbsStruct50 j₀ : Ω) = 1)
    (h_step_hyp_57186 : ∀ l ∈ S, h_step_hyp_21748 l = 1 ∧ ∀ j, O.valuation ((core_arithmetic_eq_lem_13698 l j : Ω) - AbsStruct50 j) < 1)
    (hTm : ∀ l ∉ S, (h_step_hyp_21748 l = 1 ∧ ¬ ∀ j, O.valuation ((core_arithmetic_eq_lem_13698 l j : Ω) - AbsStruct50 j) < 1) ∨
      (O.valuation (h_step_hyp_21748 l : Ω) < 1 ∧ ∃ j, core_arithmetic_eq_lem_13698 l j = -1)) :
    O.valuation (∑ l ∈ S, (combinatoricsGraphDef_350 l j₀ : Ω)) < 1 := by
  have hres : ∀ x y : O, IsLocalRing.residue O x = IsLocalRing.residue O y ↔
      O.valuation ((x : Ω) - y) < 1 := fun x y => by
    rw [← sub_eq_zero, ← map_sub, ← val_iff_lem_430]
    exact Iff.rfl
  have hκ' : IsLocalRing.residue O (AbsStruct50 j₀) ≠ 0 := fun h => by
    have h1 := (val_iff_lem_430 O _).2 h
    rw [hκ] at h1
    exact lt_irrefl _ h1
  have hS' : ∀ l ∈ S, map (IsLocalRing.residue O) (mvpolyPolySumDef_74 (h_step_hyp_21748 l) (core_arithmetic_eq_lem_13698 l)) =
      mvpolyPolySumDef_74 1 (fun j => IsLocalRing.residue O (AbsStruct50 j)) := fun l hl => by
    rw [polynomial_rings_eq_lem_446, (h_step_hyp_57186 l hl).1, map_one]
    congr 1
    funext j
    exact (hres _ _).2 ((h_step_hyp_57186 l hl).2 j)
  have hT' : ∀ l ∉ S, ∃ b₀ b, map (IsLocalRing.residue O) (mvpolyPolySumDef_74 (h_step_hyp_21748 l) (core_arithmetic_eq_lem_13698 l)) = mvpolyPolySumDef_74 b₀ b ∧
      ¬ ∀ j, b j = b₀ * IsLocalRing.residue O (AbsStruct50 j) := by
    intro l hl
    refine ⟨IsLocalRing.residue O (h_step_hyp_21748 l), fun j => IsLocalRing.residue O (core_arithmetic_eq_lem_13698 l j), polynomial_rings_eq_lem_446 _ _ _,
      fun core_arithmetic_eq_lem_7230 => ?_⟩
    rcases hTm l hl with ⟨h1, h2⟩ | ⟨h1, matrix_linear_ne_zero_lem_760, h2⟩
    · refine h2 fun j => ?_
      have h3 := core_arithmetic_eq_lem_7230 j
      rw [h1, map_one, one_mul] at h3
      exact (hres _ _).1 h3
    · have h3 := core_arithmetic_eq_lem_7230 matrix_linear_ne_zero_lem_760
      rw [(val_iff_lem_430 O _).1 h1, zero_mul] at h3
      dsimp only at h3
      rw [h2, map_neg, map_one, neg_eq_zero] at h3
      exact one_ne_zero h3
  have hsum : ∑ l, mvpolyPolySumDef_74 0 (fun j => IsLocalRing.residue O (core_arithmetic_eq_lem_13698 l j * combinatoricsGraphDef_350 l j)) *
      ∏ k ∈ Finset.univ.erase l, map (IsLocalRing.residue O) (mvpolyPolySumDef_74 (h_step_hyp_21748 k) (core_arithmetic_eq_lem_13698 k)) = 0 := by
    rw [← h_step_hyp_39002, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_prod, polynomial_rings_eq_lem_446, map_zero]
  have key := sum_eq_zero_of_mvpoly_poly_lem_10 (fun l => map (IsLocalRing.residue O) (mvpolyPolySumDef_74 (h_step_hyp_21748 l) (core_arithmetic_eq_lem_13698 l)))
    (fun l j => IsLocalRing.residue O (core_arithmetic_eq_lem_13698 l j * combinatoricsGraphDef_350 l j)) S _ j₀ hκ' hS' hT' hsum
  have artin_galois_eq_lem_4406 : IsLocalRing.residue O (AbsStruct50 j₀) * IsLocalRing.residue O (∑ l ∈ S, combinatoricsGraphDef_350 l j₀) = 0 := by
    rw [← key, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, (hres _ _).2 ((h_step_hyp_57186 l hl).2 j₀)]
  have h := (val_iff_lem_430 O _).2 ((mul_eq_zero.1 artin_galois_eq_lem_4406).resolve_left hκ')
  rwa [show ((∑ l ∈ S, combinatoricsGraphDef_350 l j₀ : O) : Ω) = ∑ l ∈ S, (combinatoricsGraphDef_350 l j₀ : Ω) from map_sum O.subtype _ _] at h

section Main

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : CoreArithmeticNs88 O N)
  (D : Derivation ℚ Ω Ω)

private lemma val_sum_lt_of_mvpoly_poly_lem_2 {n c : ℕ} (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c)
    (S : Finset (Fin n))
    (hp : ∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O)
    (hr : ∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) (hi : O.valuation (p i j₀ / r j₀) = 1)
    (h_step_hyp_47996 : ∀ α, 𝒲.MatrixLinearExpansionNs D ((∏ l, (1 - ∑ j, X j * C (p l j)) : MvPolynomial (Fin c) Ω).coeff α))
    (hS : ∀ l, l ∈ S ↔ ∀ j, O.valuation ((p l j - p i j) / r j) < 1) :
    O.valuation (∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1 := by
  classical
  have hr0 : ∀ j, r j ≠ 0 := fun j => val_ne_zero_lem_114 𝒲 (hr j).1
  have h_step_hyp_56624 : ∀ j, (r j)⁻¹ ∈ 𝒲.H := fun j => (polynomial_rings_mem_lem_262 𝒲 (hr j).1).1
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin c → Ω, q = fun l j => p l j * (r j)⁻¹ := ⟨_, rfl⟩
  have hqv : ∀ l j, q l j = p l j * (r j)⁻¹ := fun l j => by rw [hq]
  have h_ideal_mem_hyp_54 : ∀ j, q i j ∈ O := fun j => by rw [hqv, ← div_eq_mul_inv]; exact (hr j).2
  have h_ne_zero_hyp_4 : ∀ l j, p l j ≠ 0 → q l j ∈ 𝒲.H := fun l j h => by
    rw [hqv]; exact (polynomial_rings_mem_lem_508 𝒲 ((hp l j).resolve_left h).1 (h_step_hyp_56624 j)).1
  have h_ideal_hyp_96 : ∀ l ∈ S, ∀ j, O.valuation (q l j - q i j) < 1 := fun l hl j => by
    have := (hS l).1 hl j
    rwa [div_eq_mul_inv, sub_mul, ← hqv, ← hqv] at this
  have h_mem_hyp_3486 : ∀ l ∈ S, ∀ j, q l j ∈ O := fun l hl j => by
    have h1 : q l j - q i j ∈ O := (O.valuation_le_one_iff _).1 (h_ideal_hyp_96 l hl j).le
    simpa using O.add_mem _ _ h1 (h_ideal_mem_hyp_54 j)
  have val_fld_4140 : ∀ l, ∃ μ : Ω, μ ∈ 𝒲.H ∧ μ⁻¹ ∈ O ∧ (∀ j, q l j * μ⁻¹ ∈ O) ∧
      ((∀ j, q l j ∈ O) → μ = 1) ∧ (μ = 1 ∨ O.valuation μ⁻¹ < 1 ∧ ∃ j, q l j * μ⁻¹ = 1) := by
    intro l
    by_cases h : ∀ j, q l j ∈ O
    · exact ⟨1, (one_mem' 𝒲).1, by simp, fun j => by simpa using h j,
        fun _ => rfl, Or.inl rfl⟩
    · push Not at h
      obtain ⟨j₁, hj₁⟩ := h
      obtain ⟨matrix_linear_ne_zero_lem_760, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (q l j))
        ⟨j₁, Finset.mem_univ _⟩
      have h1 : 1 < O.valuation (q l j₁) := not_le.1 fun h' => hj₁ ((O.valuation_le_one_iff _).1 h')
      have hgt : 1 < O.valuation (q l matrix_linear_ne_zero_lem_760) := lt_of_lt_of_le h1 (hjm j₁ (Finset.mem_univ _))
      have coeff_ne_zero_of_val_lem : q l matrix_linear_ne_zero_lem_760 ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; simp at hgt
      have hp0 : p l matrix_linear_ne_zero_lem_760 ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by rw [hqv, h0, zero_mul])
      have hpos : 0 < O.valuation (q l matrix_linear_ne_zero_lem_760) := lt_trans zero_lt_one hgt
      refine ⟨q l matrix_linear_ne_zero_lem_760, h_ne_zero_hyp_4 l matrix_linear_ne_zero_lem_760 hp0, (O.valuation_le_one_iff _).1 ?_,
        fun j => (O.valuation_le_one_iff _).1 ?_, fun h' => absurd (h' j₁) hj₁,
        Or.inr ⟨?_, matrix_linear_ne_zero_lem_760, mul_inv_cancel₀ coeff_ne_zero_of_val_lem⟩⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      · rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact (div_le_one₀ hpos).2 (hjm j (Finset.mem_univ _))
      · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  choose lam h_step_hyp_6200 h_step_hyp_726 h_step_hyp_46782 h_le_hyp_9244 h_step_hyp_48580 using val_fld_4140
  have h_le_hyp_11608 : ∀ l, lam l ≠ 0 := fun l => val_ne_zero_lem_114 𝒲 (h_step_hyp_6200 l)
  have h_mem_hyp_2012 : ∀ l ∈ S, lam l = 1 := fun l hl => h_le_hyp_9244 l (h_mem_hyp_3486 l hl)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin c → Ω,
      a = fun l j => if p l j = 0 then 0 else D (p l j) / p l j - 𝒲.ch (p l j) := ⟨_, rfl⟩
  have h_mem_hyp_1278 : ∀ l j, a l j ∈ O := fun l j => by
    rw [ha]
    dsimp only
    split_ifs with h
    · exact O.zero_mem
    · exact sub_mem ((hp l j).resolve_left h).2 (𝒲.integral _ ((hp l j).resolve_left h).1)
  obtain ⟨matrix_det_ne_zero_of_lin_indep_lem_4, h_ne_zero_hyp_1932⟩ : ∃ matrix_det_ne_zero_of_lin_indep_lem_4 : Fin n → Fin c → Ω, matrix_det_ne_zero_of_lin_indep_lem_4 = fun l j => -(q l j * (lam l)⁻¹) := ⟨_, rfl⟩
  have h_step_hyp_57000 : ∀ l j, matrix_det_ne_zero_of_lin_indep_lem_4 l j = -(q l j * (lam l)⁻¹) := fun l j => by rw [h_ne_zero_hyp_1932]
  have h_mem_hyp_1058 : ∀ l j, matrix_det_ne_zero_of_lin_indep_lem_4 l j ∈ O := fun l j => by rw [h_step_hyp_57000]; exact O.neg_mem _ (h_step_hyp_46782 l j)
  let CoreArithmeticNs3500 : Fin n → MvPolynomial (Fin c) O :=
    fun l => mvpolyPolySumDef_74 ⟨(lam l)⁻¹, h_step_hyp_726 l⟩ (fun j => ⟨matrix_det_ne_zero_of_lin_indep_lem_4 l j, h_mem_hyp_1058 l j⟩)
  let ComplexAnalyticNs172 : Fin n → MvPolynomial (Fin c) O :=
    fun l => mvpolyPolySumDef_74 0 (fun j => ⟨matrix_det_ne_zero_of_lin_indep_lem_4 l j, h_mem_hyp_1058 l j⟩ * ⟨a l j, h_mem_hyp_1278 l j⟩)
  have h_step_hyp_14004 : ∀ l, map O.subtype (CoreArithmeticNs3500 l) = mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l) := fun l => by
    simp only [CoreArithmeticNs3500, polynomial_rings_eq_lem_446]; rfl
  have h_step_hyp_15024 : ∀ l, map O.subtype (ComplexAnalyticNs172 l) = mvpolyPolySumDef_74 0 (fun j => matrix_det_ne_zero_of_lin_indep_lem_4 l j * a l j) := fun l => by
    simp only [ComplexAnalyticNs172, polynomial_rings_eq_lem_446, map_zero, map_mul]; rfl
  have h_step_hyp_20352 : ∀ s : Finset (Fin n), Integral O (∏ k ∈ s, mvpolyPolySumDef_74 (lam k)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 k)) := fun s => by
    have : ∏ k ∈ s, mvpolyPolySumDef_74 (lam k)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 k) = map O.subtype (∏ k ∈ s, CoreArithmeticNs3500 k) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun k _ => (h_step_hyp_14004 k).symm
    rw [this]; exact artin_galois_prop_lem_14 O _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin c → Ω, ρ = fun j => D (r j) / r j - 𝒲.ch (r j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → Ω, κ = fun l => D (lam l) / lam l - 𝒲.ch (lam l) := ⟨_, rfl⟩
  have hA : ∀ l, ConvexMeasurePermNs O (mvpolyPolyDef_18 D ρ (mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l)) +
      C (κ l) * mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l) -
      mvpolyPolySumDef_74 0 (fun j => matrix_det_ne_zero_of_lin_indep_lem_4 l j * a l j)) := by
    intro l
    rw [polynomial_rings_eq_lem_4316, polynomial_rings_eq_lem_192]
    refine polynomial_rings_prop_of_val_lem_4 O _ _ ?_ fun j => ?_
    · have h_eq_hyp_4772 := polynomial_rings_mem_lem_262 𝒲 (h_step_hyp_6200 l)
      have e : D (lam l)⁻¹ + κ l * (lam l)⁻¹ - 0 = (lam l)⁻¹ * ((-polynomialRingsDef_708 𝒲 (lam l) : O) : Ω) := by
        rw [hκ]
        push_cast
        rw [polynomial_rings_eq_lem_5012 𝒲 (h_step_hyp_6200 l), Derivation.leibniz_inv, smul_eq_mul]
        field_simp [h_le_hyp_11608 l]
        ring
      rw [e]
      refine val_lt_lem_100 𝒲 (h_step_hyp_726 l) h_eq_hyp_4772.1 _ ?_
      rw [map_neg, h_eq_hyp_4772.2]
      rfl
    · by_cases h0 : p l j = 0
      · have polynomial_rings_eq_lem_496 : matrix_det_ne_zero_of_lin_indep_lem_4 l j = 0 := by rw [h_step_hyp_57000, hqv, h0]; simp
        simp [polynomial_rings_eq_lem_496]
      · have h_le_hyp_7664 := ((hp l j).resolve_left h0).1
        have h1 := polynomial_rings_mem_lem_508 𝒲 h_le_hyp_7664 (polynomial_rings_mem_lem_262 𝒲 (hr j).1).1
        have h2 := polynomial_rings_mem_lem_508 𝒲 h1.1 (polynomial_rings_mem_lem_262 𝒲 (h_step_hyp_6200 l)).1
        have h3 := polynomial_rings_mem_lem_508 𝒲 (polynomial_rings_eq_zero_lem_24 𝒲).1 h2.1
        have hbe : matrix_det_ne_zero_of_lin_indep_lem_4 l j = -1 * (p l j * (r j)⁻¹ * (lam l)⁻¹) := by rw [h_step_hyp_57000, hqv]; ring
        have h_mem_hyp_2858 : matrix_det_ne_zero_of_lin_indep_lem_4 l j ∈ 𝒲.H ∧
            polynomialRingsDef_218 𝒲 (matrix_det_ne_zero_of_lin_indep_lem_4 l j) =
              polynomialRingsDef_218 𝒲 (p l j) - polynomialRingsDef_218 𝒲 (r j) - polynomialRingsDef_218 𝒲 (lam l) := by
          rw [hbe]
          refine ⟨h3.1, ?_⟩
          rw [h3.2, h2.2, h1.2, (polynomial_rings_eq_zero_lem_24 𝒲).2, (polynomial_rings_mem_lem_262 𝒲 (hr j).1).2,
            (polynomial_rings_mem_lem_262 𝒲 (h_step_hyp_6200 l)).2]
          ring
        have e : D (matrix_det_ne_zero_of_lin_indep_lem_4 l j) + ρ j * matrix_det_ne_zero_of_lin_indep_lem_4 l j + κ l * matrix_det_ne_zero_of_lin_indep_lem_4 l j - matrix_det_ne_zero_of_lin_indep_lem_4 l j * a l j =
            matrix_det_ne_zero_of_lin_indep_lem_4 l j * ((polynomialRingsDef_708 𝒲 (p l j) - polynomialRingsDef_708 𝒲 (r j) - polynomialRingsDef_708 𝒲 (lam l) : O) : Ω) := by
          push_cast
          rw [polynomial_rings_eq_lem_5012 𝒲 h_le_hyp_7664, polynomial_rings_eq_lem_5012 𝒲 (hr j).1, polynomial_rings_eq_lem_5012 𝒲 (h_step_hyp_6200 l), hbe, hρ, hκ, ha]
          simp only [h0, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv,
            Derivation.leibniz_inv]
          simp only [smul_eq_mul, map_neg, Derivation.map_one_eq_zero]
          field_simp [h0, hr0 j, h_le_hyp_11608 l]
          ring
        rw [e]
        refine val_lt_lem_100 𝒲 (h_mem_hyp_1058 l j) h_mem_hyp_2858.1 _ ?_
        rw [map_sub, map_sub, h_mem_hyp_2858.2]
        rfl
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin c) Ω, P = ∏ l, (1 - ∑ j, X j * C (p l j)) := ⟨_, rfl⟩
  have h_step_hyp_30130 : ∀ l, mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l) =
      C (lam l)⁻¹ * aeval (fun j => C (r j)⁻¹ * X j) (1 - ∑ j, X j * C (p l j)) := by
    intro l
    rw [map_sub, map_one, map_sum, mvpolyPolySumDef_74, mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq, h_step_hyp_57000, hqv, map_neg]
    ring
  have hQ : ∏ l, mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l) =
      C (∏ l, (lam l)⁻¹) * aeval (fun j => C (r j)⁻¹ * X j) P := by
    rw [hP, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => h_step_hyp_30130 l
  have hB : ConvexMeasurePermNs O (mvpolyPolyDef_18 D ρ (∏ l, mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l)) +
      C (∑ l, κ l) * ∏ l, mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l)) := by
    intro α
    have h_mem_hyp_2236 := h_step_hyp_20352 Finset.univ α
    have hcoeff : (∏ l, mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l)).coeff α =
        (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) := by
      rw [hQ, coeff_C_mul, coeff_prod_eq_of_mvpoly_poly_lem]
    rw [coeff_add', coeff_eq_of_mvpoly_poly_lem_32, coeff_C_mul, hcoeff]
    rw [hcoeff] at h_mem_hyp_2236
    have hnα := h_step_hyp_47996 α
    rw [← hP] at hnα
    rcases hnα with he | ⟨heH, h_step_hyp_654⟩
    · rw [he]; simp
    have hu := sum_prod_mem_lem_96 𝒲 Finset.univ (fun l => (lam l)⁻¹) fun l _ => (polynomial_rings_mem_lem_262 𝒲 (h_step_hyp_6200 l)).1
    have hs := sum_prod_mem_lem_96 𝒲 Finset.univ (fun j => (r j)⁻¹ ^ α j)
      fun j _ => (polynomial_rings_mem_lem_368 𝒲 (h_step_hyp_56624 j) _).1
    have artin_galois_eq_lem_7136 := polynomial_rings_mem_lem_508 𝒲 hs.1 heH
    have hc := polynomial_rings_mem_lem_508 𝒲 hu.1 artin_galois_eq_lem_7136.1
    have hu0 := val_ne_zero_lem_114 𝒲 hu.1
    have hs0 := val_ne_zero_lem_114 𝒲 hs.1
    have he0 := val_ne_zero_lem_114 𝒲 heH
    have hc0 := val_ne_zero_lem_114 𝒲 hc.1
    have h_step_hyp_36800 : D (∏ l, (lam l)⁻¹) / ∏ l, (lam l)⁻¹ = -∑ l, D (lam l) / lam l := by
      rw [sum_prod_mem_lem_54 D _ _ fun l _ => inv_ne_zero (h_le_hyp_11608 l), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => polynomial_rings_ne_zero_lem_228 D (h_le_hyp_11608 l)
    have hDs : D (∏ j, (r j)⁻¹ ^ α j) / ∏ j, (r j)⁻¹ ^ α j =
        -∑ j, (α j : Ω) * (D (r j) / r j) := by
      rw [sum_prod_mem_lem_54 D _ _ fun j _ => pow_ne_zero _ (inv_ne_zero (hr0 j)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_sum_prod_ne_zero_lem_2 D (inv_ne_zero (hr0 j)), polynomial_rings_ne_zero_lem_228 D (hr0 j)]
      ring
    have h_step_hyp_3686 := polynomial_rings_eq_lem_116 D hu0 (mul_ne_zero hs0 he0)
    rw [polynomial_rings_eq_lem_116 D hs0 he0, h_step_hyp_36800, hDs] at h_step_hyp_3686
    set cc := (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) with hcc
    have h_step_hyp_23758 : D cc = cc * (-∑ l, D (lam l) / lam l + (-∑ j, (α j : Ω) * (D (r j) / r j) +
        D (P.coeff α) / P.coeff α)) := by
      rw [← h_step_hyp_3686]; field_simp
    have hwt : sumDef_552 ρ α = ∑ j, (α j : Ω) * (D (r j) / r j) - ∑ j, (α j : Ω) * 𝒲.ch (r j) := by
      simp only [sumDef_552, hρ, mul_sub, Finset.sum_sub_distrib]
    have hκs : ∑ l, κ l = ∑ l, D (lam l) / lam l - ∑ l, 𝒲.ch (lam l) := by
      simp only [hκ, Finset.sum_sub_distrib]
    let IsArtinGaloisEqPred476 : O := polynomialRingsDef_708 𝒲 (P.coeff α) - ∑ j, (α j : O) * polynomialRingsDef_708 𝒲 (r j) - ∑ l, polynomialRingsDef_708 𝒲 (lam l)
    have h_coeff_sum_eq_hyp : (IsArtinGaloisEqPred476 : Ω) = 𝒲.ch (P.coeff α) - ∑ j, (α j : Ω) * 𝒲.ch (r j) - ∑ l, 𝒲.ch (lam l) := by
      simp only [IsArtinGaloisEqPred476]
      push_cast
      rw [polynomial_rings_eq_lem_5012 𝒲 heH]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [polynomial_rings_eq_lem_5012 𝒲 (hr j).1]
      · exact Finset.sum_congr rfl fun l _ => polynomial_rings_eq_lem_5012 𝒲 (h_step_hyp_6200 l)
    have e : D cc + sumDef_552 ρ α * cc + (∑ l, κ l) * cc =
        cc * (D (P.coeff α) / P.coeff α - 𝒲.ch (P.coeff α)) + cc * IsArtinGaloisEqPred476 := by
      rw [h_step_hyp_23758, hwt, hκs, h_coeff_sum_eq_hyp]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (val_lt_lem_310 O ((O.valuation_le_one_iff _).2 h_mem_hyp_2236) h_step_hyp_654) ?_
    refine val_lt_lem_100 𝒲 h_mem_hyp_2236 hc.1 IsArtinGaloisEqPred476 ?_
    rw [hc.2, artin_galois_eq_lem_7136.2, hu.2, hs.2]
    simp only [IsArtinGaloisEqPred476, map_sub, map_sum, map_mul, map_natCast]
    have h1 : ∑ l, polynomialRingsDef_218 𝒲 (lam l)⁻¹ = -∑ l, polynomialRingsDef_218 𝒲 (lam l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => (polynomial_rings_mem_lem_262 𝒲 (h_step_hyp_6200 l)).2
    have h2 : ∑ j, polynomialRingsDef_218 𝒲 ((r j)⁻¹ ^ α j) =
        -∑ j, (α j : IsLocalRing.ResidueField O) * polynomialRingsDef_218 𝒲 (r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(polynomial_rings_mem_lem_368 𝒲 (h_step_hyp_56624 j) _).2, (polynomial_rings_mem_lem_262 𝒲 (hr j).1).2]
      ring
    rw [h1, h2]
    simp only [polynomialRingsDef_218]
    ring
  have hF : ConvexMeasurePermNs O (∑ l, mvpolyPolySumDef_74 0 (fun j => matrix_det_ne_zero_of_lin_indep_lem_4 l j * a l j) *
      ∏ k ∈ Finset.univ.erase l, mvpolyPolySumDef_74 (lam k)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 k)) := by
    have h_eq_hyp_9710 := sum_prod_mem_of_mvpoly_poly_lem_14 D ρ Finset.univ (fun l => mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l))
    have h_step_hyp_58806 : C (∑ l, κ l) * ∏ l, mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l) =
        ∑ l, (C (κ l) * mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l)) *
        ∏ k ∈ Finset.univ.erase l, mvpolyPolySumDef_74 (lam k)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 k) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun k => mvpolyPolySumDef_74 (lam k)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 k))
          (Finset.mem_univ l)]
    have e : ∑ l, mvpolyPolySumDef_74 0 (fun j => matrix_det_ne_zero_of_lin_indep_lem_4 l j * a l j) *
        ∏ k ∈ Finset.univ.erase l, mvpolyPolySumDef_74 (lam k)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 k) =
        (mvpolyPolyDef_18 D ρ (∏ l, mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l)) + C (∑ l, κ l) * ∏ l, mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l)) -
        ∑ l, (mvpolyPolyDef_18 D ρ (mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l)) + C (κ l) * mvpolyPolySumDef_74 (lam l)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 l) -
          mvpolyPolySumDef_74 0 (fun j => matrix_det_ne_zero_of_lin_indep_lem_4 l j * a l j)) *
            ∏ k ∈ Finset.univ.erase l, mvpolyPolySumDef_74 (lam k)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 k) := by
      rw [h_eq_hyp_9710, h_step_hyp_58806, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_4 O hB (sum_mem_of_mvpoly_poly_lem O _ _ fun l _ => core_arithmetic_prop_of_log_abs_lem O (hA l) (h_step_hyp_20352 _))
  have h_step_hyp_39002 : map (IsLocalRing.residue O) (∑ l, ComplexAnalyticNs172 l * ∏ k ∈ Finset.univ.erase l, CoreArithmeticNs3500 k) = 0 := by
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_252 O _ ?_
    have : map O.subtype (∑ l, ComplexAnalyticNs172 l * ∏ k ∈ Finset.univ.erase l, CoreArithmeticNs3500 k) =
        ∑ l, mvpolyPolySumDef_74 0 (fun j => matrix_det_ne_zero_of_lin_indep_lem_4 l j * a l j) *
          ∏ k ∈ Finset.univ.erase l, mvpolyPolySumDef_74 (lam k)⁻¹ (matrix_det_ne_zero_of_lin_indep_lem_4 k) := by
      simp only [map_sum, map_mul, map_prod, h_step_hyp_14004, h_step_hyp_15024]
    rw [this]
    exact hF
  have hfin := polynomial_rings_prop_of_val_sum_lem S j₀ (fun l => ⟨(lam l)⁻¹, h_step_hyp_726 l⟩) (fun l j => ⟨matrix_det_ne_zero_of_lin_indep_lem_4 l j, h_mem_hyp_1058 l j⟩)
    (fun l j => ⟨a l j, h_mem_hyp_1278 l j⟩) (fun j => ⟨-(q i j), O.neg_mem _ (h_ideal_mem_hyp_54 j)⟩) h_step_hyp_39002 ?_ ?_ ?_
  · have e : ∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀)) = ∑ l ∈ S, a l j₀ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hp0 : p l j₀ ≠ 0 := by
        intro h0
        have h1 := h_ideal_hyp_96 l hl j₀
        rw [hqv l j₀, h0, zero_mul, zero_sub, Valuation.map_neg, hqv, ← div_eq_mul_inv, hi] at h1
        exact lt_irrefl _ h1
      rw [ha]
      simp only [hp0, ↓reduceIte]
    rw [e]
    exact hfin
  · change O.valuation (-(q i j₀)) = 1
    rw [Valuation.map_neg, hqv, ← div_eq_mul_inv, hi]
  · intro l hl
    refine ⟨Subtype.ext (by simp [h_mem_hyp_2012 l hl]), fun j => ?_⟩
    change O.valuation (matrix_det_ne_zero_of_lin_indep_lem_4 l j - -(q i j)) < 1
    rw [h_step_hyp_57000, h_mem_hyp_2012 l hl, inv_one, mul_one, show -q l j - -q i j = -(q l j - q i j) by ring,
      Valuation.map_neg]
    exact h_ideal_hyp_96 l hl j
  · intro l hl
    rcases h_step_hyp_48580 l with h1 | ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, matrix_linear_ne_zero_lem_760, hjm⟩
    · left
      refine ⟨Subtype.ext (by simp [h1]), fun core_arithmetic_eq_lem_7230 => hl ((hS l).2 fun j => ?_)⟩
      have h2 := core_arithmetic_eq_lem_7230 j
      change O.valuation (matrix_det_ne_zero_of_lin_indep_lem_4 l j - -(q i j)) < 1 at h2
      rw [h_step_hyp_57000, h1, inv_one, mul_one, hqv, hqv,
        show -(p l j * (r j)⁻¹) - -(p i j * (r j)⁻¹) = -((p l j - p i j) / r j) by ring,
        Valuation.map_neg] at h2
      exact h2
    · right
      exact ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, matrix_linear_ne_zero_lem_760, Subtype.ext (by change matrix_det_ne_zero_of_lin_indep_lem_4 l matrix_linear_ne_zero_lem_760 = -1; rw [h_step_hyp_57000, hjm])⟩

end Main

end PolynomialRingsValuedNs

open PolynomialRingsValuedNs in
theorem polynomial_rings_eq_lem_3904 : PolynomialRingsValuedNs := by
  intro _ Ω _ _ _ O N n c 𝒲 D p r i j₀ hp hr hi h_step_hyp_47996
  exact val_sum_lt_of_mvpoly_poly_lem_2 𝒲 D p r i j₀ _ hp hr hi h_step_hyp_47996 fun l => by simp

end Arithmetic2.V.SharpForm
