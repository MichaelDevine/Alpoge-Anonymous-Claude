import Proofs.CoreArithmetic.ArtinGaloisNs304ConvexMeasureNs1206

noncomputable section

namespace Arithmetic2.ArtinGaloisNs304

open Arithmetic2.CoreArithmeticNs2070
open Classical


namespace PolynomialRingsNs2254

def schemesCurvesDef_786 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun a := Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    apply ofLex.injective
    ext <;> simp

def proj : Γ →*₀ Γ := WithZero.map' schemesCurvesDef_786

theorem mono_abs_eq_lem : Monotone proj := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      simp only [proj, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      simp only [schemesCurvesDef_786, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Prod.Lex.le_iff] at h ⊢
      simp only [ofLex_toLex, le_refl, and_true]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.1

def normPrimeDef (p : ℕ) [Fact p.Prime] : Setoid {a : PadicAlgCl p // ‖a‖ = 1} where
  r a b := ‖(a : PadicAlgCl p) - b‖ < 1
  iseqv := ⟨fun a => by simp, fun h => by rwa [norm_sub_rev], fun {a b c} h1 h2 => by
    calc ‖(a : PadicAlgCl p) - c‖ = ‖((a : PadicAlgCl p) - b) + ((b : PadicAlgCl p) - c)‖ := by ring_nf
      _ ≤ max ‖(a : PadicAlgCl p) - b‖ ‖(b : PadicAlgCl p) - c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt h1 h2⟩

def PrimePrimeStruct6 (p : ℕ) [Fact p.Prime] : Type := Quotient (normPrimeDef p)

def rep {p : ℕ} [Fact p.Prime] (q : PrimePrimeStruct6 p) : PadicAlgCl p := (Quotient.out q).1

theorem prime_norm_eq_lem_2 {p : ℕ} [Fact p.Prime] (q : PrimePrimeStruct6 p) : ‖rep q‖ = 1 := (Quotient.out q).2

def mvpoly_poly_eq_lem (p : ℕ) [Fact p.Prime] : PrimePrimeStruct6 p := Quotient.mk _ ⟨1, norm_one⟩

structure CoreArithmeticNs1322 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (X Y Z : F) : Prop where
  sum : X + Y + Z = algebraMap (PadicAlgCl p) F α
  prod : X * Y * Z = 1
  dX : D X = X * (Z - Y)
  detDef_12 : D Y = Y * (X - Z)
  gen : IntermediateField.adjoin (PadicAlgCl p) {X / Y, Z} = ⊤
  free : Transcendental (PadicAlgCl p) (X / Y)
  deg : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {X / Y}) F = 3

def primeDef_176 {F : Type} [Field F] (x y : F) : Fin 3 → F := ![-y / x, -1 / x, x ^ 2 / y]

def mvpolyPolyPrimeDef_2 (p : ℕ) [Fact p.Prime] : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.X 1 * (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def mvpolyPolyPrimeDef_24 {p : ℕ} [Fact p.Prime] (c a : PadicAlgCl p) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.C (c / a) * (MvPolynomial.C (1 + a) + MvPolynomial.X 0) ^ 2
    - MvPolynomial.C a⁻¹ * MvPolynomial.X 0 *
      (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
    + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def IsPrimePropPred16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : ComplexAnalyticNs64 l D z c) (b : Bool) (w : Valuation F Γ) : Prop :=
  H.Germ b w ∧ ConvexMeasureNs14 p w (H.δ 0) ∧
    (∀ g, ∃ t : PadicAlgCl p, matrixLinearDef_900 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1

structure IsWittSubspaceLePred52 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (X Y Z zp : F) (h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)) (h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3))
    (CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0)
    (w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ) : Prop where
  coeffAbsSumDef : IsNormNeZeroPred12 p l
  flow : IsDerivNormExistsPred D
  matrix_linear_mem_of_mvpoly_poly_lem_134 : 1 < ‖α‖
  det_eq_lem_342 : CoreArithmeticNs1322 D α X Y Z
  val_fld_5314 : CoreArithmeticNs1322 D α Z X Y
  abs_eq_lem_1152 : zp = Z / X
  val_fld_972 : h_step_hyp_9940.toCoreArithmeticNs228.MatrixLinearNs364 (Z / algebraMap (PadicAlgCl p) F α)
  val_fld_1212 : MatrixLinearNs1334 (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α)
  val_fld_3564 : h_step_hyp_18088.toCoreArithmeticNs228.MatrixLinearNs364 (Y / algebraMap (PadicAlgCl p) F α)
  h_step_hyp_2748 : MatrixLinearNs1334 zp (α⁻¹ ^ 3) (Y / algebraMap (PadicAlgCl p) F α)
  prop_fld_2114 : ∀ q, (CoreArithmeticNs3214 q).toCoreArithmeticNs228.MatrixLinearNs364 (Z / algebraMap (PadicAlgCl p) F α)
  prop_fld_2024 : ∀ q, MatrixLinearNs1334 (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p) (Z / algebraMap (PadicAlgCl p) F α)
  matrix_linear_prop_of_analytic_matrix_lem : IsPrimePropPred16 h_step_hyp_9940 true (w none)
  val_fld_2962 : IsPrimePropPred16 h_step_hyp_18088 false (w (some none))
  prop_fld_1200 : ∀ q, IsPrimePropPred16 (CoreArithmeticNs3214 q) true (w (some (some q)))

def polynomial_rings_lt_lem_158 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ) : Valuation F Γ :=
  (w (some (some (mvpoly_poly_eq_lem p)))).map proj mono_abs_eq_lem

def primeDef_24 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y zp : F} (h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)) (h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3))
    (CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Option (Option (PrimePrimeStruct6 p)) → F → F
  | none => h_step_hyp_9940.δ 0
  | some none => h_step_hyp_18088.δ 0
  | some (some q) => (CoreArithmeticNs3214 q).δ 0

def mvpolyPolyDef_626 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (v : Fin 3 → F) :
    Fin 3 × Option (PrimePrimeStruct6 p) → F
  | (j, none) => v j / v (j + 1)
  | (j, some q) => v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)

def IsPrimeAbsPrimeEqPred {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Fin 3 × Option (PrimePrimeStruct6 p) → PadicAlgCl p
  | (_, none) => α⁻¹ ^ 3
  | (_, some _) => 0

def primeDef_252 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {v : Fin 3 → F} (h_step_hyp_9940 : ∀ j : Fin 3, ComplexAnalyticNs64 l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (CoreArithmeticNs3214 : ∀ (j : Fin 3) (q : PrimePrimeStruct6 p), ComplexAnalyticNs64 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    ∀ i, ComplexAnalyticNs64 l D (mvpolyPolyDef_626 v i) (IsPrimeAbsPrimeEqPred α i)
  | (j, none) => h_step_hyp_9940 j
  | (j, some q) => CoreArithmeticNs3214 j q

structure ConvexMeasureNs1988 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (v : Fin 3 → F) (h_step_hyp_9940 : ∀ j : Fin 3, ComplexAnalyticNs64 l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (CoreArithmeticNs3214 : ∀ (j : Fin 3) (q : PrimePrimeStruct6 p), ComplexAnalyticNs64 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Prop where
  coeffAbsSumDef : IsNormNeZeroPred12 p l
  flow : IsDerivNormExistsPred D
  matrix_linear_mem_of_mvpoly_poly_lem_134 : 1 < ‖α‖
  det_eq_lem_342 : ∀ j, CoreArithmeticNs1322 D α (v j) (v (j + 1)) (v (j + 2))
  val_fld_972 : ∀ j, (h_step_hyp_9940 j).toCoreArithmeticNs228.MatrixLinearNs364 (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  val_fld_1212 : ∀ j, MatrixLinearNs1334 (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  prop_fld_2114 : ∀ j q, (CoreArithmeticNs3214 j q).toCoreArithmeticNs228.MatrixLinearNs364 (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  prop_fld_2024 : ∀ j q, MatrixLinearNs1334 (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) (0 : PadicAlgCl p)
    (v (j + 2) / algebraMap (PadicAlgCl p) F α)

def polyPrimeDef_4 {p : ℕ} [Fact p.Prime] (j : Fin 3) : Option (Option (PrimePrimeStruct6 p)) → (Fin 3 × Option (PrimePrimeStruct6 p)) × Bool
  | none => ((j, none), true)
  | some none => ((j + 2, none), false)
  | some (some q) => ((j, some q), true)

open Polynomial in
theorem polynomial_rings_ne_zero_lem_468 {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0) :
    P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 ≠ 0 := by
  have hX2 : (X ^ 2 + X : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have h_ne_zero_hyp_22 : (X ^ 2 + X : K[X]) ≠ 0 := by
    intro h; rw [h] at hX2; simp at hX2
  have h_le_hyp_13352 : Q ^ 3 ≠ 0 := pow_ne_zero _ hQ
  have h3 : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 2 + 3 * Q.natDegree := by
    rw [natDegree_mul h_ne_zero_hyp_22 h_le_hyp_13352, hX2, natDegree_pow]
  have hCX : (C α * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree := by
    calc (C α * X * P * Q ^ 2).natDegree
        ≤ (C α * X * P).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ ((C α * X).natDegree + P.natDegree) + 2 * Q.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 1 + P.natDegree + 2 * Q.natDegree := by omega
  have h1 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
  intro h
  rcases lt_or_ge Q.natDegree P.natDegree with hab | hab
  · have hlt : (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3).natDegree < (P ^ 3).natDegree := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_neg, h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show P ^ 3 + (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3)
      = P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 by ring, h, h1] at e
    simp at e
    omega
  · have hlt : (P ^ 3 - C α * X * P * Q ^ 2).natDegree < ((X ^ 2 + X) * Q ^ 3).natDegree := by
      refine (natDegree_sub_le _ _).trans_lt ?_
      rw [h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [h, h3, natDegree_zero] at e
    omega

open Polynomial in
theorem polynomial_rings_ne_zero_lem_314 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) {s : F}
    (hs : Transcendental K s) (r : F) (hr : r ∈ IntermediateField.adjoin K {s}) :
    r ^ 3 - algebraMap K F α * s * r + (s ^ 2 + s) ≠ 0 := by
  have key : ∀ P Q : K[X], Q ≠ 0 → (aeval s P / aeval s Q) ^ 3
      - algebraMap K F α * s * (aeval s P / aeval s Q) + (s ^ 2 + s) ≠ 0 := by
    intro P Q hQ h
    have hQs : aeval s Q ≠ 0 := fun h0 => hs ⟨Q, hQ, h0⟩
    apply hs
    refine ⟨_, polynomial_rings_ne_zero_lem_468 α P Q hQ, ?_⟩
    have e : aeval s (P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3) = aeval s Q ^ 3 *
        ((aeval s P / aeval s Q) ^ 3 - algebraMap K F α * s * (aeval s P / aeval s Q)
          + (s ^ 2 + s)) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      field_simp
    rw [e, h, mul_zero]
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hr
  by_cases hQ : Q = 0
  · have := key 0 1 one_ne_zero
    simpa [hQ] using this
  · exact key P Q hQ

theorem polynomial_rings_eq_zero_lem_64 {F : Type} [Field F] (α a b c : F) (hsum : a + b + c = α)
    (mvpoly_poly_tot_deg_le_lem_206 : a * b * c = 1) : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = 0 := by
  have hb : b ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have e : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = (1 - a * b * c) / b ^ 3 := by
    rw [← hsum]; field_simp; ring
  rw [e, mvpoly_poly_tot_deg_le_lem_206, sub_self, zero_div]

open Polynomial in
theorem nat_deg_eq_zero_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (mvpoly_poly_tot_deg_le_lem_206 : a * b * c = 1) :
    ∃ q : (IntermediateField.adjoin K {a / b})[X], q.Monic ∧ q.natDegree = 3 ∧ aeval b⁻¹ q = 0 ∧
      (Transcendental K (a / b) → ∀ r, ¬ q.IsRoot r) := by
  set L := IntermediateField.adjoin K {a / b}
  set g : L := IntermediateField.AdjoinSimple.gen K (a / b)
  have hg : (g : F) = a / b := rfl
  refine ⟨X ^ 3 - C (algebraMap K L α * g) * X + C (g ^ 2 + g), ?_, ?_, ?_, ?_⟩
  · monicity!
  · compute_degree!
  · have := polynomial_rings_eq_zero_lem_64 _ a b c hsum mvpoly_poly_tot_deg_le_lem_206
    simpa [hg] using this
  · intro hs r hr
    apply polynomial_rings_ne_zero_lem_314 α hs r r.2
    have := congrArg (algebraMap L F) hr
    simpa [hg] using this

theorem finrank_eq_lem_212 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (mvpoly_poly_tot_deg_le_lem_206 : a * b * c = 1) (hs : Transcendental K (a / b))
    (hgen : IntermediateField.adjoin K {a / b, c} = ⊤) :
    Module.finrank (IntermediateField.adjoin K {a / b}) F = 3 := by
  set L := IntermediateField.adjoin K {a / b} with hL
  obtain ⟨q, hm, hd, hq, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := nat_deg_eq_zero_lem_6 α a b c hsum mvpoly_poly_tot_deg_le_lem_206
  have ha : a ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have hb : b ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have hirr : Irreducible q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) (witt_subspace_prop_of_mvpoly_poly_lem_138 hs)
  have artin_galois_exists_of_submodule_matrix_lem := minpoly.eq_of_irreducible_of_monic hirr hq hm
  have hint : IsIntegral L b⁻¹ := ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have hsL : a / b ∈ IntermediateField.adjoin L {b⁻¹} :=
    (IntermediateField.adjoin L {b⁻¹}).algebraMap_mem
      ⟨a / b, IntermediateField.mem_adjoin_simple_self K (a / b)⟩
  have hc : c = b⁻¹ ^ 2 * (a / b)⁻¹ := by
    have hc' : c = (a * b)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination mvpoly_poly_tot_deg_le_lem_206)
    rw [hc']; field_simp
  have prop_fld_2202 : c ∈ IntermediateField.adjoin L {b⁻¹} := by
    rw [hc]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self L _) _) (inv_mem hsL)
  have htop : IntermediateField.adjoin L {b⁻¹} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K {a / b, c} := hgen ▸ trivial
    have hle : IntermediateField.adjoin K {a / b, c} ≤
        (IntermediateField.adjoin L {b⁻¹}).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (rfl | rfl)
      · exact hsL
      · exact prop_fld_2202
    exact hle hz
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← artin_galois_exists_of_submodule_matrix_lem, hd]

theorem polynomial_rings_prop_lem_1322 {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (mvpoly_poly_tot_deg_le_lem_206 : a * b * c = 1) (hs : IsAlgebraic K (a / b)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c := by
  obtain ⟨q, hm, -, hq, -⟩ := nat_deg_eq_zero_lem_6 α a b c hsum mvpoly_poly_tot_deg_le_lem_206
  have ha0 : a ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have hint : IsIntegral (IntermediateField.adjoin K {a / b}) b⁻¹ :=
    ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a / b}) :=
    IntermediateField.isAlgebraic_adjoin_simple hs.isIntegral
  have hu : IsAlgebraic K b⁻¹ := hint.isAlgebraic.restrictScalars_of_isIntegral K
  have hs' : a / b ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hs
  have hu' : b⁻¹ ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hu
  have hb : b ∈ algebraicClosure K F := by simpa using inv_mem hu'
  have ha : a ∈ algebraicClosure K F := by
    have := mul_mem hs' hb
    rwa [div_mul_cancel₀ _ polynomial_rings_eq_lem_496] at this
  have hc' : c = (a * b)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by linear_combination mvpoly_poly_tot_deg_le_lem_206)
  have hc : c ∈ algebraicClosure K F := by rw [hc']; exact inv_mem (mul_mem ha hb)
  exact ⟨mem_algebraicClosure_iff.1 ha, mem_algebraicClosure_iff.1 hb,
    mem_algebraicClosure_iff.1 hc⟩

theorem polynomial_rings_eq_lem_5354 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (mvpoly_poly_tot_deg_le_lem_206 : a * b * c = 1) (artin_galois_eq_lem_276 : D a = a * (c - b)) (cont_sum_eq_lem_2 : D b = b * (a - c)) :
    D c = c * (b - a) := by
  have ha : a ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have hb : b ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have h := congrArg D mvpoly_poly_tot_deg_le_lem_206
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, artin_galois_eq_lem_276, cont_sum_eq_lem_2] at h
  have e : a * b * (D c - c * (b - a)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 (mul_ne_zero ha hb)
  · exact sub_eq_zero.1 h0

theorem polynomial_rings_prop_of_prime_lem_32 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (a b c : F)
    (hsum : a + b + c = algebraMap (PadicAlgCl p) F α) (mvpoly_poly_tot_deg_le_lem_206 : a * b * c = 1)
    (artin_galois_eq_lem_276 : D a = a * (c - b)) (cont_sum_eq_lem_2 : D b = b * (a - c))
    (hgen : IntermediateField.adjoin (PadicAlgCl p) {a / b, c} = ⊤)
    (halg : IsAlgebraic (PadicAlgCl p) a → IsAlgebraic (PadicAlgCl p) b →
      IsAlgebraic (PadicAlgCl p) c → False) : CoreArithmeticNs1322 D α a b c :=
  have h_supp_mem_hyp_54 : Transcendental (PadicAlgCl p) (a / b) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := polynomial_rings_prop_lem_1322 α a b c hsum mvpoly_poly_tot_deg_le_lem_206 hs
    exact halg h1 h2 h3
  { sum := hsum, prod := mvpoly_poly_tot_deg_le_lem_206, dX := artin_galois_eq_lem_276, detDef_12 := cont_sum_eq_lem_2, gen := hgen, free := h_supp_mem_hyp_54,
    deg := finrank_eq_lem_212 α a b c hsum mvpoly_poly_tot_deg_le_lem_206 h_supp_mem_hyp_54 hgen }

open Polynomial in
theorem polynomial_rings_ne_zero_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hd : FinPlaceStruct8 D α x y) :
    x ≠ 0 ∧ y ≠ 0 ∧ D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have hx : x ≠ 0 := by rintro rfl; exact hd.free isAlgebraic_zero
  have hy : y ≠ 0 := by
    intro h0
    have h := hd.eq
    rw [h0] at h
    have h3 : x ^ 3 = 0 := by linear_combination -h
    exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
  have hf : 2 * y + algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
    intro hf
    apply hd.free
    have IsPolyCoeffNatDegLePred6 : (4 * X ^ 3 + (C α * X + 1) ^ 2 : (PadicAlgCl p)[X]).natDegree = 3 := by
      compute_degree!
    refine ⟨4 * X ^ 3 + (C α * X + 1) ^ 2, ?_, ?_⟩
    · intro h0
      rw [h0, natDegree_zero] at IsPolyCoeffNatDegLePred6
      omega
    · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat]
      linear_combination (-4) * hd.eq + (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) * hf
  refine ⟨hx, hy, ?_⟩
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  have e : (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) *
      (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 hf
  · exact sub_eq_zero.1 h0

theorem polynomial_rings_prop_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hd : FinPlaceStruct8 D α x y) (hα : 1 < ‖α‖) :
    ∀ j : Fin 3, CoreArithmeticNs1322 D α (primeDef_176 x y j) (primeDef_176 x y (j + 1)) (primeDef_176 x y (j + 2)) := by
  obtain ⟨hx, hy, h_step_hyp_13630⟩ := polynomial_rings_ne_zero_of_prime_lem_14 hd
  have hE : y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3 = 0 := sub_eq_zero.2 hd.eq
  have hsum : -y / x + -1 / x + x ^ 2 / y = algebraMap (PadicAlgCl p) F α := by
    have e : -y / x + -1 / x + x ^ 2 / y - algebraMap (PadicAlgCl p) F α =
        -(y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x * y) := by
      field_simp; ring
    rw [← sub_eq_zero, e, hE, neg_zero, zero_div]
  have mvpoly_poly_tot_deg_le_lem_206 : -y / x * (-1 / x) * (x ^ 2 / y) = 1 := by field_simp
  have dX : D (-y / x) = -y / x * (x ^ 2 / y - -1 / x) := by
    have e : D (-y / x) - -y / x * (x ^ 2 / y - -1 / x) =
        2 * (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x ^ 2 := by
      rw [Derivation.leibniz_div, map_neg, h_step_hyp_13630, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, mul_zero, zero_div]
  have detDef_12 : D (-1 / x) = -1 / x * (-y / x - x ^ 2 / y) := by
    have e : D (-1 / x) - -1 / x * (-y / x - x ^ 2 / y) =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x ^ 2 * y) := by
      rw [Derivation.leibniz_div, map_neg, Derivation.map_one_eq_zero, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, zero_div]
  have derivDef_74 := polynomial_rings_eq_lem_5354 D _ _ _ mvpoly_poly_tot_deg_le_lem_206 dX detDef_12
  have hY : IsAlgebraic (PadicAlgCl p) (-1 / x) → False := fun h => by
    apply hd.free
    apply mem_algebraicClosure_iff.1
    rw [show x = -(-1 / x)⁻¹ by field_simp]
    exact neg_mem (inv_mem (mem_algebraicClosure_iff.2 h))
  have MvpolyPolyCardStruct48 : IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y} = ⊤ := by
    set PolynomialRingsNs1206 := IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y}
    have h_submodule_mem_hyp_62 : y ∈ PolynomialRingsNs1206 := by
      have e : -y / x / (-1 / x) = y := by field_simp
      rw [← e]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have IsConvexMeasureExistsPred82 : x ^ 2 / y ∈ PolynomialRingsNs1206 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ PolynomialRingsNs1206 := by
      have e : x ^ 2 = y * (x ^ 2 / y) := by field_simp
      rw [e]; exact mul_mem h_submodule_mem_hyp_62 IsConvexMeasureExistsPred82
    have coeff_ne_zero_of_val_lem : x ^ 2 - algebraMap (PadicAlgCl p) F α * y ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2,
        (show (Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2 :
          Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination algebraMap (PadicAlgCl p) F α ^ 2 * hd.eq +
        (x ^ 2 + algebraMap (PadicAlgCl p) F α * y + algebraMap (PadicAlgCl p) F α +
          algebraMap (PadicAlgCl p) F α ^ 2 * x) * h
    have hxE : x ∈ PolynomialRingsNs1206 := by
      have e : x = (y ^ 2 + y) / (x ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
        rw [eq_div_iff coeff_ne_zero_of_val_lem]; linear_combination (-1 : F) * hd.eq
      rw [e]
      exact div_mem (add_mem (pow_mem h_submodule_mem_hyp_62 2) h_submodule_mem_hyp_62)
        (sub_mem hx2 (mul_mem (PolynomialRingsNs1206.algebraMap_mem α) h_submodule_mem_hyp_62))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_submodule_mem_hyp_62
  have artin_galois_eq_zero_of_mvpoly_poly_lem_72 : IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x} = ⊤ := by
    set CoreArithmeticNs3744 := IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x}
    have hm1 : -1 / x / (x ^ 2 / y) ∈ CoreArithmeticNs3744 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have matrix_linear_eq_zero_lem_508 : -y / x ∈ CoreArithmeticNs3744 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ CoreArithmeticNs3744 := by
      have e : x ^ 2 = (-y / x) / (-1 / x / (x ^ 2 / y)) := by field_simp
      rw [e]; exact div_mem matrix_linear_eq_zero_lem_508 hm1
    have coeff_ne_zero_of_val_lem : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) ≠ 0 := by
      intro h
      have e : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) =
          y * (y + algebraMap (PadicAlgCl p) F α * x) / x ^ 2 := by field_simp; ring
      rw [e, div_eq_zero_iff, mul_eq_zero] at h
      rcases h with (h | h) | h
      · exact hy h
      · apply hd.free
        refine ⟨Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X,
          (show (Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X :
            Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        linear_combination (-1 : F) * hd.eq + (y + 1) * h
      · exact hx (pow_eq_zero_iff (by norm_num) |>.1 h)
    have hxE : x ∈ CoreArithmeticNs3744 := by
      have e : x = (x ^ 2 + -y / x) /
          ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) := by
        rw [eq_div_iff coeff_ne_zero_of_val_lem, ← sub_eq_zero]
        have e2 : x * ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) - (x ^ 2 + -y / x)
            = (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x := by
          field_simp; ring
        rw [e2, hE, zero_div]
      rw [e]
      exact div_mem (add_mem hx2 matrix_linear_eq_zero_lem_508)
        (sub_mem (pow_mem matrix_linear_eq_zero_lem_508 2) (mul_mem (CoreArithmeticNs3744.algebraMap_mem α) matrix_linear_eq_zero_lem_508))
    have h_submodule_mem_hyp_62 : y ∈ CoreArithmeticNs3744 := by
      have e : y = -(-y / x) * x := by field_simp
      rw [e]; exact mul_mem (neg_mem matrix_linear_eq_zero_lem_508) hxE
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_submodule_mem_hyp_62
  have IsAbsExistsPred358 : IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x} = ⊤ := by
    set E2 := IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x}
    have hm1 : x ^ 2 / y / (-y / x) ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have matrix_linear_eq_zero_lem_508 : -1 / x ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hxE : x ∈ E2 := by
      have e : x = -(-1 / x)⁻¹ := by field_simp
      rw [e]; exact neg_mem (inv_mem matrix_linear_eq_zero_lem_508)
    have hy2 : y ^ 2 ∈ E2 := by
      have e : y ^ 2 = -x ^ 3 / (x ^ 2 / y / (-y / x)) := by field_simp
      rw [e]; exact div_mem (neg_mem (pow_mem hxE 3)) hm1
    have coeff_ne_zero_of_val_lem : algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.C α * Polynomial.X + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      · simpa using h
    have h_submodule_mem_hyp_62 : y ∈ E2 := by
      have e : y = (x ^ 3 - y ^ 2) / (algebraMap (PadicAlgCl p) F α * x + 1) := by
        rw [eq_div_iff coeff_ne_zero_of_val_lem]; linear_combination hd.eq
      rw [e]
      exact div_mem (sub_mem (pow_mem hxE 3) hy2)
        (add_mem (mul_mem (E2.algebraMap_mem α) hxE) (one_mem _))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact h_submodule_mem_hyp_62
  have t0 : CoreArithmeticNs1322 D α (-y / x) (-1 / x) (x ^ 2 / y) :=
    polynomial_rings_prop_of_prime_lem_32 D α _ _ _ hsum mvpoly_poly_tot_deg_le_lem_206 dX detDef_12 MvpolyPolyCardStruct48 fun _ h _ => hY h
  have t1 : CoreArithmeticNs1322 D α (-1 / x) (x ^ 2 / y) (-y / x) :=
    polynomial_rings_prop_of_prime_lem_32 D α _ _ _ (by linear_combination hsum) (by linear_combination mvpoly_poly_tot_deg_le_lem_206)
      detDef_12 derivDef_74 artin_galois_eq_zero_of_mvpoly_poly_lem_72 fun h _ _ => hY h
  have t2 : CoreArithmeticNs1322 D α (x ^ 2 / y) (-y / x) (-1 / x) :=
    polynomial_rings_prop_of_prime_lem_32 D α _ _ _ (by linear_combination hsum) (by linear_combination mvpoly_poly_tot_deg_le_lem_206)
      derivDef_74 dX IsAbsExistsPred358 fun _ _ h => hY h
  intro j
  fin_cases j
  · exact t0
  · exact t1
  · exact t2

def primeDef_200 (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a‖ ≤ 1 at ha
    change ‖b‖ ≤ 1 at hb
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mvpoly_poly_coeff_le_lem_18 {p : ℕ} [Fact p.Prime]
    (Q : MvPolynomial (Fin 3) (primeDef_200 p)) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.map (primeDef_200 p).subtype Q).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem mvpoly_poly_deriv_eq_lem_270 {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    P.coeff (Finsupp.single 2 1) = MvPolynomial.constantCoeff (MvPolynomial.pderiv 2 P) := by
  have h := MvPolynomial.coeff_pderiv (i := (2 : Fin 3)) P 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  exact h.symm

theorem norm_ne_zero_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : CoreArithmeticNs1322 D α X Y Z) (hα : 1 < ‖α‖) :
    ArtinGaloisNs90 (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α) (mvpolyPolyPrimeDef_2 p) ∧
    (∀ a : PadicAlgCl p, ‖a‖ = 1 → ArtinGaloisNs90 (X / Y - algebraMap (PadicAlgCl p) F a) 0
      (Z / algebraMap (PadicAlgCl p) F α) (mvpolyPolyPrimeDef_24 (α⁻¹ ^ 3) a)) ∧ D (X / Y) ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, X = s * Y := by
    have hY : Y ≠ 0 := by
      rintro rfl
      have h := ht.prod
      simp at h
    exact ⟨X / Y, (div_mul_cancel₀ X hY).symm⟩
  have hY : Y ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hs : s ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hsY : s * Y / Y = s := mul_div_cancel_right₀ s hY
  have hgen := ht.gen
  have h_supp_mem_hyp_54 := ht.free
  have IsPolyCoeffNatDegLePred6 := ht.deg
  rw [hsY] at hgen h_supp_mem_hyp_54 IsPolyCoeffNatDegLePred6
  rw [hsY]
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα0
  have hc : ‖α⁻¹ ^ 3‖ < 1 := by
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hα) (by norm_num)
  have key : s * Z * (algebraMap (PadicAlgCl p) F α - Z) ^ 2 = (1 + s) ^ 2 := by
    rw [← ht.sum]
    linear_combination (1 + s) ^ 2 * ht.prod
  have core_arithmetic_eq_of_matrix_lem_356 : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 * (1 + s) ^ 2 =
      s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
        (Z / algebraMap (PadicAlgCl p) F α) ^ 3) := by
    rw [← key]
    field_simp
    ring
  refine ⟨⟨hc, h_supp_mem_hyp_54, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    refine Set.insert_subset_iff.mpr ⟨IntermediateField.subset_adjoin _ _ (by simp), ?_⟩
    rw [Set.singleton_subset_iff]
    have h1 : Z / algebraMap (PadicAlgCl p) F α ∈
        IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 := mul_mem h1 (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α}) α)
    rwa [div_mul_cancel₀ _ hA] at h2
  · intro m
    have h : MvPolynomial.map (primeDef_200 p).subtype (MvPolynomial.X 1 *
        (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) =
        mvpolyPolyPrimeDef_2 p := by
      simp [mvpolyPolyPrimeDef_2]
    rw [← h]
    exact mvpoly_poly_coeff_le_lem_18 _ m
  · show ‖MvPolynomial.constantCoeff (mvpolyPolyPrimeDef_2 p)‖ < 1
    simp [mvpolyPolyPrimeDef_2]
  · rw [mvpoly_poly_deriv_eq_lem_270]
    simp [mvpolyPolyPrimeDef_2]
  · have e : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 / s * (1 + s) ^ 2 =
        s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) / s := by
      rw [div_mul_eq_mul_div, core_arithmetic_eq_of_matrix_lem_356]
    rw [mul_div_cancel_left₀ _ hs] at e
    simp only [mvpolyPolyPrimeDef_2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -e
  · rw [IsPolyCoeffNatDegLePred6]
    convert Polynomial.natDegree_cubic (R := F) one_ne_zero (b := -2) (c := 1)
      (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / s * (1 + s) ^ 2)) using 2
    simp only [mvpolyPolyPrimeDef_2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    have h_le_hyp_6602 : algebraMap (PadicAlgCl p) F a ≠ 0 := (map_ne_zero _).mpr ha0
    have hca : ‖α⁻¹ ^ 3 / a‖ < 1 := by
      rw [norm_div, ha, div_one]
      exact hc
    have h_step_hyp_62540 : ‖1 + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [ha])
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv, ha, inv_one]
    have hadj : IntermediateField.adjoin (PadicAlgCl p) {s - algebraMap (PadicAlgCl p) F a} =
        IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _ _)
      · rw [IntermediateField.adjoin_simple_le_iff]
        have h := add_mem (IntermediateField.mem_adjoin_simple_self (PadicAlgCl p)
          (s - algebraMap (PadicAlgCl p) F a)) (IntermediateField.algebraMap_mem _ a)
        simpa using h
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := h_supp_mem_hyp_54.aeval (Polynomial.X - Polynomial.C a)
        (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
        (by rw [Polynomial.leadingCoeff_X_sub_C]; exact Submonoid.one_mem _)
      simpa using h
    · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      have h0 : s - algebraMap (PadicAlgCl p) F a ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h1 : Z / algebraMap (PadicAlgCl p) F α ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
      · have h2 := add_mem h0 (IntermediateField.algebraMap_mem _ a)
        simpa using h2
      · have h2 := mul_mem h1 (IntermediateField.algebraMap_mem _ α)
        rwa [div_mul_cancel₀ _ hA] at h2
    · intro m
      have h : MvPolynomial.map (primeDef_200 p).subtype
          (MvPolynomial.C ⟨α⁻¹ ^ 3 / a, hca.le⟩ *
            (MvPolynomial.C ⟨1 + a, h_step_hyp_62540⟩ + MvPolynomial.X 0) ^ 2
          - MvPolynomial.C ⟨a⁻¹, hia⟩ * MvPolynomial.X 0 *
            (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
          + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) = mvpolyPolyPrimeDef_24 (α⁻¹ ^ 3) a := by
        simp [mvpolyPolyPrimeDef_24]
      rw [← h]
      exact mvpoly_poly_coeff_le_lem_18 _ m
    · have h : MvPolynomial.constantCoeff (mvpolyPolyPrimeDef_24 (α⁻¹ ^ 3) a) = α⁻¹ ^ 3 / a * (1 + a) ^ 2 := by
        simp [mvpolyPolyPrimeDef_24]
      show ‖MvPolynomial.constantCoeff (mvpolyPolyPrimeDef_24 (α⁻¹ ^ 3) a)‖ < 1
      rw [h, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h_step_hyp_62540)).trans_lt hca
    · rw [mvpoly_poly_deriv_eq_lem_270]
      simp [mvpolyPolyPrimeDef_24]
    · have hinv : algebraMap (PadicAlgCl p) F a * (algebraMap (PadicAlgCl p) F a)⁻¹ = 1 :=
        mul_inv_cancel₀ h_le_hyp_6602
      simp only [mvpolyPolyPrimeDef_24, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
        map_div₀, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(algebraMap (PadicAlgCl p) F a)⁻¹) * core_arithmetic_eq_of_matrix_lem_356 -
        (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) * hinv
    · rw [hadj, IsPolyCoeffNatDegLePred6]
      have hb : 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
        rw [map_inv₀, mul_sub, inv_mul_cancel₀ h_le_hyp_6602, add_sub_cancel]
        exact mul_ne_zero (inv_ne_zero h_le_hyp_6602) hs
      convert Polynomial.natDegree_cubic (R := F) hb
        (b := -2 * (1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a)))
        (c := 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a))
        (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3 / a) *
          (algebraMap (PadicAlgCl p) F (1 + a) + (s - algebraMap (PadicAlgCl p) F a)) ^ 2))
        using 2
      simp only [mvpolyPolyPrimeDef_24, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro h0
    have e := ht.dX
    rw [Derivation.leibniz, ht.detDef_12, h0, smul_eq_mul, smul_eq_mul] at e
    have e2 : s * Y * (s * Y + Y - 2 * Z) = 0 := by linear_combination e
    have matrix_linear_eq_lem_9940 : s * Y + Y - 2 * Z = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hs hY)
    have matrix_linear_eq_lem_662 : (3 : F) * Z = algebraMap (PadicAlgCl p) F α := by linear_combination -matrix_linear_eq_lem_9940 + ht.sum
    have h3 : (3 : F) ≠ 0 := by
      intro h
      rw [h, zero_mul] at matrix_linear_eq_lem_662
      exact hA matrix_linear_eq_lem_662.symm
    have IsConvexMeasureExistsPred82 : Z = algebraMap (PadicAlgCl p) F (α / 3) := by
      rw [map_div₀, map_ofNat, eq_div_iff h3]
      linear_combination matrix_linear_eq_lem_662
    have htop : IntermediateField.adjoin (PadicAlgCl p) {s} = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      refine Set.insert_subset_iff.mpr
        ⟨IntermediateField.mem_adjoin_simple_self _ _, Set.singleton_subset_iff.mpr ?_⟩
      rw [IsConvexMeasureExistsPred82]
      exact IntermediateField.algebraMap_mem _ _
    rw [htop, IntermediateField.finrank_top] at IsPolyCoeffNatDegLePred6
    norm_num at IsPolyCoeffNatDegLePred6

theorem polynomial_rings_eq_lem_3896 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
    rfl

theorem abs_eq_zero_lem_180 {γ : Γ} (hl : matrixLinearDef_900 γ < 0) : γ < 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [polynomial_rings_eq_lem_3896 γ h, WithZero.coe_lt_one, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  show toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem prime_abs_le_lem_2 {γ : Γ} (ho : IsPolynomialRingsIffPred48 γ = 0) (hl : matrixLinearDef_900 γ ≤ 0) : γ ≤ 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [polynomial_rings_eq_lem_3896 γ h, WithZero.coe_le_one, ← ofAdd_zero, Multiplicative.ofAdd_le]
  show toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) ≤ toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases hl.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simp [ho]⟩

theorem norm_le_of_prime_lem_60 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : CoreArithmeticNs228 D z c) (a ρ t : PadicAlgCl p) :
    (‖t‖ < 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1) ∧
      (‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1) := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    simp
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr h
  refine ⟨fun ht => abs_eq_zero_lem_180 ?_,
    fun ht => prime_abs_le_lem_2 (H.real _ _ _) ?_⟩
  · rw [H.norm]
    exact Real.log_neg hn ht
  · rw [H.norm]
    exact Real.log_nonpos hn.le ht

theorem polynomial_rings_eq_of_prime_lem_32 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : CoreArithmeticNs1322 D α X Y Z) :
    D (X / Y) = X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) := by
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have h2 := D.leibniz (X / Y) Y
  rw [div_mul_cancel₀ X hY, smul_eq_mul, smul_eq_mul, ht.dX, ht.detDef_12] at h2
  rw [← ht.sum]
  apply mul_left_cancel₀ hY
  have e : Y * D (X / Y) = X * (Z - Y) - X / Y * (Y * (X - Z)) := by rw [h2]; ring
  rw [e]
  field_simp
  ring

theorem polynomial_rings_prop_of_prime_norm_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : CoreArithmeticNs1322 D α X Y Z) (hα : 1 < ‖α‖) :
    (∀ H : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3), H.toCoreArithmeticNs228.MatrixLinearNs364 (Z / algebraMap (PadicAlgCl p) F α) → H.IsArtinGaloisExistsPred454) ∧
    ∀ a : PadicAlgCl p, ‖a‖ = 1 → ∀ H : ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F a) 0,
      H.toCoreArithmeticNs228.MatrixLinearNs364 (Z / algebraMap (PadicAlgCl p) F α) → H.IsArtinGaloisExistsPred454 := by
  have hX : X ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have h_step_hyp_37582 : algebraMap (PadicAlgCl p) F α ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
  have hds := polynomial_rings_eq_of_prime_lem_32 ht
  have h3 : ‖(-3 : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_neg]
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 3
  refine ⟨fun H hf => ⟨-α, neg_ne_zero.mpr hα0, fun a ρ hadm => ?_⟩,
    fun a ha H hf => ⟨-α * a, ?_, fun b ρ hadm => ?_⟩⟩
  · have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
    have hs : X / Y ≠ 0 := div_ne_zero hX hY
    simp only [hc, ↓reduceIte]
    rw [hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        (algebraMap (PadicAlgCl p) F (-α) * (X / Y)) - 1 =
        algebraMap (PadicAlgCl p) F (-3) * (Z / algebraMap (PadicAlgCl p) F α) := by
      simp only [map_neg, map_ofNat]
      field_simp
      ring
    rw [e, map_mul]
    calc _ ≤ H.v a ρ (Z / algebraMap (PadicAlgCl p) F α) :=
          mul_le_of_le_one_left' ((norm_le_of_prime_lem_60 H.toCoreArithmeticNs228 a ρ (-3)).2 h3)
      _ < 1 := hf.small a ρ hadm
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    have h_le_hyp_6602 : algebraMap (PadicAlgCl p) F a ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    have hκ : algebraMap (PadicAlgCl p) F (-α * a) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
    have hC := norm_le_of_prime_lem_60 H.toCoreArithmeticNs228 b ρ
    have h_norm_lt_hyp_44 : D (X / Y - algebraMap (PadicAlgCl p) F a) = D (X / Y) := by
      rw [D.map_sub, D.map_algebraMap, sub_zero]
    simp only [↓reduceIte, mul_one]
    rw [h_norm_lt_hyp_44, hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        algebraMap (PadicAlgCl p) F (-α * a) - 1 =
        algebraMap (PadicAlgCl p) F a⁻¹ * (X / Y - algebraMap (PadicAlgCl p) F a) +
          algebraMap (PadicAlgCl p) F (-3 * a⁻¹) *
            (X / Y * (Z / algebraMap (PadicAlgCl p) F α)) := by
      simp only [map_neg, map_mul, map_inv₀, map_ofNat]
      field_simp
      ring
    have hzb : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b) =
        H.v b ρ (algebraMap (PadicAlgCl p) F ρ) := by
      have hg := H.matrix_linear_dvd_of_ideal_prime_lem b ρ hadm Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
        map_one, map_one, map_div₀] at hg
      have hρ : H.v b ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
        exact hadm.2.1
      rwa [div_eq_one_iff_eq hρ] at hg
    have hb : ‖b‖ < 1 := by
      rcases hadm.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hz : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) < 1 := by
      have h := Valuation.map_add_lt (H.v b ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b)
        (y := algebraMap (PadicAlgCl p) F b) (by rw [hzb]; exact (hC ρ).1 hadm.2.2.1) ((hC b).1 hb)
      rwa [sub_add_cancel] at h
    have hs : H.v b ρ (X / Y) ≤ 1 := by
      have h := (Valuation.map_add (H.v b ρ) (X / Y - algebraMap (PadicAlgCl p) F a)
        (algebraMap (PadicAlgCl p) F a)).trans (max_le hz.le ((hC a).2 ha.le))
      rwa [sub_add_cancel] at h
    have hη := hf.small b ρ hadm
    have h3a : ‖(-3 * a⁻¹ : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ha, inv_one, mul_one]
      exact h3
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) :=
            mul_le_of_le_one_left' ((hC a⁻¹).2 (by rw [norm_inv, ha, inv_one]))
        _ < 1 := hz
    · rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ H.v b ρ (X / Y) * H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) :=
            mul_le_of_le_one_left' ((hC _).2 h3a)
        _ ≤ H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) := mul_le_of_le_one_left' hs
        _ < 1 := hη

theorem norm_lt_of_prime_lem_16 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have h_ne_zero_hyp_608 : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have val_fld_1682 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h_ne_zero_hyp_608 (max_lt hA one_pos)
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero core_arithmetic_le_lem_1142)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem log_norm_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (b : Bool)
    (w : Valuation F Γ) (hg : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      matrixLinearDef_900 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  obtain ⟨hb, hG⟩ := hg
  have h_step_hyp_3974 : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr ht
  obtain ⟨r, hr1, hr⟩ := hG _ h_step_hyp_3974
  have key : ∀ σ : PadicAlgCl p, max r ‖c‖ < ‖σ‖ → ‖σ‖ < 1 →
      Real.log ‖t‖ = matrixLinearDef_900 (w (algebraMap (PadicAlgCl p) F t)) +
        IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl p) F t)) * Real.log ‖σ‖ := by
    intro σ h_step_hyp_40506 h_step_hyp_22900
    have h_eq_hyp_352 : ‖c‖ < ‖σ‖ := lt_of_le_of_lt (le_max_right _ _) h_step_hyp_40506
    have h_le_hyp_12526 : r < ‖σ‖ := lt_of_le_of_lt (le_max_left _ _) h_step_hyp_40506
    have h_le_hyp_11494 : σ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h_eq_hyp_352
      linarith [norm_nonneg c]
    cases b with
    | true =>
      have hadm : ConvexMeasureNs1540 c 0 σ := ⟨Or.inr rfl, h_le_hyp_11494, h_step_hyp_22900, by
        rw [norm_zero, max_eq_right (norm_nonneg σ)]; exact h_eq_hyp_352⟩
      have h1 := hr σ hadm (by simpa using h_le_hyp_12526)
      rw [H.norm] at h1
      simpa using h1
    | false =>
      have hc : c ≠ 0 := hb rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have h_lt_hyp_774 : 0 < ‖σ‖ := norm_pos_iff.mpr h_le_hyp_11494
      have log_height_le_lem_26 : c / (c / σ) = σ := by field_simp
      have hadm : ConvexMeasureNs1540 c 0 (c / σ) := by
        refine ⟨Or.inr rfl, div_ne_zero hc h_le_hyp_11494, ?_, ?_⟩
        · rw [norm_div, div_lt_one h_lt_hyp_774]; exact h_eq_hyp_352
        · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ h_lt_hyp_774]
          nlinarith
      have h1 := hr (c / σ) hadm (by simpa [log_height_le_lem_26] using h_le_hyp_12526)
      rw [H.norm] at h1
      simpa [log_height_le_lem_26] using h1
  obtain ⟨σ1, h_step_hyp_62540, h1b⟩ := norm_lt_of_prime_lem_16 (p := p) (max r ‖c‖) (max_lt hr1 H.thin)
  obtain ⟨σ2, h_step_hyp_34306, h2b⟩ := norm_lt_of_prime_lem_16 (p := p) ‖σ1‖ h1b
  have linear_recurrence_eq_lem_486 := key σ1 h_step_hyp_62540 h1b
  have linear_recurrence_eq_lem_500 := key σ2 (lt_trans h_step_hyp_62540 h_step_hyp_34306) h2b
  have h_lt_hyp_2276 : 0 < ‖σ1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right r _)) h_step_hyp_62540
  have diff_on_diff_exists_lem_8 : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log h_lt_hyp_2276 h_step_hyp_34306
  have ho : (IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl p) F t)) : ℝ) = 0 := by
    have h3 : (IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl p) F t)) : ℝ) *
        (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · linarith
  have ho' : IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by exact_mod_cast ho
  refine ⟨ho', ?_⟩
  rw [ho] at linear_recurrence_eq_lem_486
  linarith

theorem polynomial_rings_eq_lem_706 (γ : Γ) (h : γ ≠ 0) :
    proj γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, schemesCurvesDef_786, matrixLinearDef_900, WithZero.unzero_coe]

theorem prime_eq_zero_lem_16 (γ : Γ) : IsPolynomialRingsIffPred48 (proj γ) = 0 := by
  by_cases h : γ = 0
  · subst h
    simp [IsPolynomialRingsIffPred48]
  · rw [polynomial_rings_eq_lem_706 γ h]
    simp [IsPolynomialRingsIffPred48, WithZero.unzero_coe]

theorem polynomial_rings_prop_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)} {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w) :
    polynomial_rings_lt_lem_158 w (p : F) < 1 ∧ (∀ g, IsPolynomialRingsIffPred48 (polynomial_rings_lt_lem_158 w g) = 0) ∧
    (∀ g, ∃ c : PadicAlgCl p, polynomial_rings_lt_lem_158 w g = polynomial_rings_lt_lem_158 w (algebraMap (PadicAlgCl p) F c)) ∧
    ConvexMeasureNs14 p (polynomial_rings_lt_lem_158 w) ((CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).δ 0) ∧ ∀ d (c : PadicAlgCl p), IsPolynomialRingsIffPred48 (w d (algebraMap (PadicAlgCl p) F c)) = 0 := by
  have val_fld_2938 := h.prop_fld_1200 (mvpoly_poly_eq_lem p)
  have hw0 : ∀ g, polynomial_rings_lt_lem_158 w g = proj (w (some (some (mvpoly_poly_eq_lem p))) g) := fun g => rfl
  have hconst : ∀ d (t : PadicAlgCl p), t ≠ 0 → IsPolynomialRingsIffPred48 (w d (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      matrixLinearDef_900 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro d t ht
    rcases d with _ | _ | q
    · exact log_norm_eq_zero_of_prime_lem _ _ _ h.matrix_linear_prop_of_analytic_matrix_lem.1 t ht
    · exact log_norm_eq_zero_of_prime_lem _ _ _ h.val_fld_2962.1 t ht
    · exact log_norm_eq_zero_of_prime_lem _ _ _ (h.prop_fld_1200 q).1 t ht
  have h_step_hyp_50286 : ∀ g g', g ≠ 0 → g' ≠ 0 → matrixLinearDef_900 (w (some (some (mvpoly_poly_eq_lem p))) g) =
      matrixLinearDef_900 (w (some (some (mvpoly_poly_eq_lem p))) g') →
      polynomial_rings_lt_lem_158 w g = polynomial_rings_lt_lem_158 w g' := by
    intro g g' hg hg' he
    rw [hw0, hw0, polynomial_rings_eq_lem_706 _ ((Valuation.ne_zero_iff _).mpr hg),
      polynomial_rings_eq_lem_706 _ ((Valuation.ne_zero_iff _).mpr hg'), he]
  refine ⟨?_, fun g => prime_eq_zero_lem_16 _, ?_, ?_, ?_⟩
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h_step_hyp_43114 : (p : F) = algebraMap (PadicAlgCl p) F (p : PadicAlgCl p) := (map_natCast _ p).symm
    have hc := (hconst (some (some (mvpoly_poly_eq_lem p))) _ hp0).2
    have coeff_ne_zero_of_val_lem : w (some (some (mvpoly_poly_eq_lem p))) (algebraMap (PadicAlgCl p) F (p : PadicAlgCl p)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hp0)
    rw [h_step_hyp_43114, hw0, polynomial_rings_eq_lem_706 _ coeff_ne_zero_of_val_lem,     hc]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
      have h' := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
      rw [PadicAlgCl.valuation_p] at h'
      rw [← h']
      simp
    have hlt : Real.log ‖(p : PadicAlgCl p)‖ < 0 := by
      apply Real.log_neg
      · rw [hpn]; positivity
      · rw [hpn, div_lt_one (by linarith)]; linarith
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      Prod.Lex.lt_iff]
    left
    simpa using hlt
  · intro g
    obtain ⟨t, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := val_fld_2938.2.2.1 g
    refine ⟨t, ?_⟩
    by_cases hg : g = 0
    · have matrix_linear_exists_lem_1318 : t = 0 := polynomial_rings_eq_lem_2624.mpr hg
      simp [hg, matrix_linear_exists_lem_1318]
    · have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h0 => hg (polynomial_rings_eq_lem_2624.mp h0)
      apply h_step_hyp_50286 _ _ hg ((map_ne_zero _).mpr matrix_linear_exists_lem_1318)
      rw [core_arithmetic_eq_lem_1284, (hconst (some (some (mvpoly_poly_eq_lem p))) t matrix_linear_exists_lem_1318).2]
  · have hA := val_fld_2938.2.1
    refine ⟨fun g g' => ?_, fun g g' => ?_, ?_⟩
    · simp only [hw0]
      calc proj (w (some (some (mvpoly_poly_eq_lem p))) _)
          ≤ proj (w (some (some (mvpoly_poly_eq_lem p))) (p : F) *
            max (w (some (some (mvpoly_poly_eq_lem p))) g) (w (some (some (mvpoly_poly_eq_lem p))) g')) :=
            mono_abs_eq_lem (hA.add g g')
        _ = _ := by rw [map_mul, mono_abs_eq_lem.map_max]
    · simp only [hw0]
      calc proj (w (some (some (mvpoly_poly_eq_lem p))) _)
          ≤ proj (w (some (some (mvpoly_poly_eq_lem p))) (p : F) *
            (w (some (some (mvpoly_poly_eq_lem p))) g * w (some (some (mvpoly_poly_eq_lem p))) g')) :=
            mono_abs_eq_lem (hA.mul g g')
        _ = _ := by rw [map_mul, map_mul]
    · simp only [hw0]
      calc proj (w (some (some (mvpoly_poly_eq_lem p))) _)
          ≤ proj (w (some (some (mvpoly_poly_eq_lem p))) (p : F) * w (some (some (mvpoly_poly_eq_lem p))) (p : F)) :=
            mono_abs_eq_lem hA.prime
        _ = _ := by rw [map_mul]
  · intro d t
    by_cases ht : t = 0
    · simp [ht, IsPolynomialRingsIffPred48]
    · exact (hconst d t ht).1


theorem polynomial_rings_eq_lem_2238 (γ : Γ) (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ k : ℤ, γ = ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
        by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd a)).1, (ofLex (Multiplicative.toAdd a)).2, by simp⟩

theorem polynomial_rings_eq_lem_406 (r : ℝ) (k : ℤ) :
    matrixLinearDef_900 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [matrixLinearDef_900]

theorem polynomial_rings_eq_lem_432 (r : ℝ) (k : ℤ) :
    IsPolynomialRingsIffPred48 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  simp [IsPolynomialRingsIffPred48]

theorem polynomial_rings_eq_lem_3736 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : matrixLinearDef_900 (γ * δ) = matrixLinearDef_900 γ + matrixLinearDef_900 δ := by
  obtain ⟨r, k, rfl⟩ := polynomial_rings_eq_lem_2238 γ hγ
  obtain ⟨r', k', rfl⟩ := polynomial_rings_eq_lem_2238 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, polynomial_rings_eq_lem_406]

theorem polynomial_rings_eq_lem_2650 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ := by
  obtain ⟨r, k, rfl⟩ := polynomial_rings_eq_lem_2238 γ hγ
  obtain ⟨r', k', rfl⟩ := polynomial_rings_eq_lem_2238 δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, polynomial_rings_eq_lem_432]
  ring

theorem polynomial_rings_eq_zero_lem_56 (γ : Γ) : matrixLinearDef_900 γ⁻¹ = -matrixLinearDef_900 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [matrixLinearDef_900]
  obtain ⟨r, k, rfl⟩ := polynomial_rings_eq_lem_2238 γ hγ
  rw [← WithZero.coe_inv, ← ofAdd_neg, ← toLex_neg]
  simp only [Prod.neg_mk, polynomial_rings_eq_lem_406]

theorem abs_iff_lem_122 (γ : Γ) (hγ : γ ≠ 0) (n : ℕ) : matrixLinearDef_900 (γ ^ n) = n * matrixLinearDef_900 γ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact polynomial_rings_eq_lem_406 0 0
  | succ n ih =>
    rw [pow_succ, polynomial_rings_eq_lem_3736 _ _ (pow_ne_zero _ hγ) hγ, ih]
    push_cast; ring

theorem polynomial_rings_iff_lem_386 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : IsPolynomialRingsIffPred48 γ = 0) (h2 : IsPolynomialRingsIffPred48 δ = 0) :
    γ < δ ↔ matrixLinearDef_900 γ < matrixLinearDef_900 δ := by
  obtain ⟨r, k, rfl⟩ := polynomial_rings_eq_lem_2238 γ hγ
  obtain ⟨r', k', rfl⟩ := polynomial_rings_eq_lem_2238 δ hδ
  rw [polynomial_rings_eq_lem_432] at h1 h2
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk'
  rw [polynomial_rings_eq_lem_406, polynomial_rings_eq_lem_406, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt,
    toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.toLex_lt_toLex]
  simp

theorem polynomial_rings_eq_lem_118 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : IsPolynomialRingsIffPred48 γ = 0) (h2 : IsPolynomialRingsIffPred48 δ = 0)
    (h : matrixLinearDef_900 γ = matrixLinearDef_900 δ) : γ = δ := by
  obtain ⟨r, k, rfl⟩ := polynomial_rings_eq_lem_2238 γ hγ
  obtain ⟨r', k', rfl⟩ := polynomial_rings_eq_lem_2238 δ hδ
  rw [polynomial_rings_eq_lem_432] at h1 h2
  rw [polynomial_rings_eq_lem_406, polynomial_rings_eq_lem_406] at h
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk' h
  rfl

theorem polynomial_rings_eq_zero_lem_62 (γ : Γ) : matrixLinearDef_900 (proj γ) = matrixLinearDef_900 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [matrixLinearDef_900]
  obtain ⟨r, k, rfl⟩ := polynomial_rings_eq_lem_2238 γ hγ
  simp [proj, schemesCurvesDef_786, matrixLinearDef_900]

theorem polynomial_rings_eq_zero_lem_182 (γ : Γ) : IsPolynomialRingsIffPred48 (proj γ) = 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [IsPolynomialRingsIffPred48]
  obtain ⟨r, k, rfl⟩ := polynomial_rings_eq_lem_2238 γ hγ
  simp [proj, schemesCurvesDef_786, IsPolynomialRingsIffPred48]

theorem polynomial_rings_eq_zero_lem_418 : matrixLinearDef_900 (1 : Γ) = 0 := polynomial_rings_eq_lem_406 0 0

theorem polynomial_rings_ne_zero_lem_346 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  exact polynomial_rings_eq_lem_432 0 0

theorem polynomial_rings_lt_lem_252 (γ : Γ) (hγ : γ ≠ 0) (h : matrixLinearDef_900 γ < 0 ∨ (matrixLinearDef_900 γ = 0 ∧ 0 < IsPolynomialRingsIffPred48 γ)) :
    γ < 1 := by
  obtain ⟨r, k, rfl⟩ := polynomial_rings_eq_lem_2238 γ hγ
  rw [polynomial_rings_eq_lem_406, polynomial_rings_eq_lem_432] at h
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ))
      : Γ) :=
    rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem polynomial_rings_eq_lem_6326 (a o A B L : ℝ) (hL : L < 0) (N : ℕ)
    (h : ∀ n ≥ N, a + o * (L / (n + 1)) = A + B * (L / (n + 1))) : a = A := by
  have h1 := h N le_rfl
  have h2 := h (N + 1) (Nat.le_succ N)
  push_cast at h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hd : L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1) ≠ 0 := by
    rw [div_sub_div _ _ (ne_of_gt hN) (by positivity)]
    apply div_ne_zero
    · have : L * ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) * L = L := by ring
      rw [this]; exact ne_of_lt hL
    · positivity
  have : (o - B) * (L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h0 | h0
  · have : o = B := by linarith
    subst this; linarith
  · exact absurd h0 hd

theorem polynomial_rings_eq_of_log_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : ComplexAnalyticNs64 l D z c) (b : Bool) (w : Valuation F Γ) (hG : H.Germ b w) (ρ : ℕ → PadicAlgCl p)
    (L : ℝ) (hL : L < 0) (hadm : ∀ n, ConvexMeasureNs1540 c 0 (ρ n))
    (IsTensorLiouvillePropPred10 : ∀ n : ℕ, Real.log ‖if b then ρ n else c / ρ n‖ = L / (n + 1)) :
    ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, matrixLinearDef_900 (H.v 0 (ρ n) g) = matrixLinearDef_900 (w g) + IsPolynomialRingsIffPred48 (w g) * (L / (n + 1)) := by
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  have hpos : ∀ n : ℕ, ‖(if b then ρ n else c / ρ n)‖ = Real.exp (L / (n + 1)) := by
    intro n
    have h1 := IsTensorLiouvillePropPred10 n
    have coeff_ne_zero_of_val_lem : ‖(if b then ρ n else c / ρ n)‖ ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at h1
      have : L / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
      linarith
    rw [← h1, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm coeff_ne_zero_of_val_lem))]
  by_cases hr0 : r ≤ 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hr (ρ n) (hadm n) (by rw [hpos n]; exact lt_of_le_of_lt hr0 (Real.exp_pos _)), IsTensorLiouvillePropPred10 n]
  · have hr0 : 0 < r := not_le.mp hr0
    have hlr : Real.log r < 0 := (Real.log_neg_iff hr0).mpr hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (L / Real.log r)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have key : Real.log r < L / (n + 1) := by
      have h1 : L / Real.log r < n + 1 := by linarith
      rw [div_lt_iff_of_neg hlr] at h1
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt : r < ‖(if b then ρ n else c / ρ n)‖ := by
      rw [hpos n, ← Real.exp_log hr0]
      exact Real.exp_lt_exp.mpr key
    rw [hr (ρ n) (hadm n) hlt, IsTensorLiouvillePropPred10 n]

theorem polynomial_rings_eq_lem_2286 {F : Type} [Field F] (v : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (y u : F) (hy : y ≠ 0) (hu : u ≠ 0) (h : matrixLinearDef_900 (v y) ≠ matrixLinearDef_900 (v u)) :
    matrixLinearDef_900 (v (y - u)) = max (matrixLinearDef_900 (v y)) (matrixLinearDef_900 (v u)) := by
  have hy' : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  have hu' : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : v y < v u := (polynomial_rings_iff_lem_386 _ _ hy' hu' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_right v this, max_eq_right h1.le]
  · have : v u < v y := (polynomial_rings_iff_lem_386 _ _ hu' hy' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_left v this, max_eq_left h1.le]

theorem polynomial_rings_prop_of_log_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hr : ∀ n g, IsPolynomialRingsIffPred48 (v n g) = 0)
    (hk : ∀ n t, matrixLinearDef_900 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (y : F) (k : ℝ) (schemes_curves_mem_lem_272 : k = 1 ∨ k = -1) (hy : ∀ n : ℕ, matrixLinearDef_900 (v n y) = k * (L / (n + 1)))
    (coeff_ne_zero_of_val_lem : ∀ t, y - algebraMap (PadicAlgCl p) F t ≠ 0)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, matrixLinearDef_900 (v n g) = matrixLinearDef_900 (w g) + IsPolynomialRingsIffPred48 (w g) * (L / (n + 1))) :
    ∀ t, matrixLinearDef_900 (w (y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖) := by
  intro t
  obtain ⟨N, hN⟩ := hW _ (coeff_ne_zero_of_val_lem t)
  have hx : ∀ n : ℕ, L / ((n : ℝ) + 1) < 0 := fun n => div_neg_of_neg_of_pos hL (by positivity)
  have hy0 : y ≠ 0 := by simpa using coeff_ne_zero_of_val_lem 0
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, sub_zero, norm_zero] at hN ⊢
    rw [max_eq_left zero_le_one, Real.log_one]
    exact polynomial_rings_eq_lem_6326 _ _ 0 k L hL N (fun n hn => by rw [← hN n hn, hy n]; ring)
  have hsub : ∀ n : ℕ, k * (L / (n + 1)) ≠ Real.log ‖t‖ →
      matrixLinearDef_900 (v n (y - algebraMap (PadicAlgCl p) F t)) = max (k * (L / (n + 1))) (Real.log ‖t‖) := by
    intro n hn
    rw [polynomial_rings_eq_lem_2286 (v n) (hr n) y _ hy0 (by simpa using ht) (by rw [hy n, hk n]; exact hn),
      hy n, hk n]
  have h_lt_hyp_462 : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rcases lt_trichotomy (Real.log ‖t‖) 0 with hb | hb | hb
  · have h1 : ‖t‖ < 1 := (Real.log_neg_iff h_lt_hyp_462).mp hb
    rw [max_eq_left h1.le, Real.log_one]
    obtain ⟨M, hM⟩ := exists_nat_gt (L / Real.log ‖t‖)
    refine polynomial_rings_eq_lem_6326 (matrixLinearDef_900 (w (y - algebraMap (PadicAlgCl p) F t))) (IsPolynomialRingsIffPred48 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 k L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have h_le_hyp_11278 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : Real.log ‖t‖ < L / (n + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 : L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff_of_neg hb] at h2
      linarith
    have hkx : Real.log ‖t‖ < k * (L / (n + 1)) := by
      rcases schemes_curves_mem_lem_272 with rfl | rfl
      · linarith
      · have := hx n; linarith
    rw [← hN n hnN, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : ‖t‖ = 1 := by
      rcases Real.log_eq_zero.mp hb with h | h | h
      · exact absurd h (ne_of_gt h_lt_hyp_462)
      · exact h
      · linarith [norm_nonneg t]
    rw [h1, max_self, Real.log_one]
    rcases schemes_curves_mem_lem_272 with rfl | rfl
    · refine polynomial_rings_eq_lem_6326 (matrixLinearDef_900 (w (y - algebraMap (PadicAlgCl p) F t))) (IsPolynomialRingsIffPred48 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 0 L hL N (fun n hn => ?_)
      have hkx : 1 * (L / (n + 1)) < Real.log ‖t‖ := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_lt hkx), max_eq_right hkx.le, hb]; ring
    · refine polynomial_rings_eq_lem_6326 (matrixLinearDef_900 (w (y - algebraMap (PadicAlgCl p) F t))) (IsPolynomialRingsIffPred48 (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 (-1) L hL N (fun n hn => ?_)
      have hkx : Real.log ‖t‖ < -1 * (L / (n + 1)) := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : 1 < ‖t‖ := (Real.log_pos_iff h_lt_hyp_462.le).mp hb
    rw [max_eq_right h1.le]
    obtain ⟨M, hM⟩ := exists_nat_gt (-L / Real.log ‖t‖)
    refine polynomial_rings_eq_lem_6326 (matrixLinearDef_900 (w (y - algebraMap (PadicAlgCl p) F t))) (IsPolynomialRingsIffPred48 (w (y -
        algebraMap (PadicAlgCl p) F t))) _ 0 L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have h_le_hyp_11278 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : -L / (n + 1) < Real.log ‖t‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : -L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff₀ hb] at h2
      linarith
    have hkx : k * (L / (n + 1)) < Real.log ‖t‖ := by
      have e1 : -L / ((n : ℝ) + 1) = -1 * (L / (n + 1)) := by ring
      rcases schemes_curves_mem_lem_272 with rfl | rfl
      · linarith [hx n]
      · linarith
    rw [← hN n hnN, hsub n (ne_of_lt hkx), max_eq_right hkx.le]; ring

theorem polynomial_rings_lt_lem_254 {F : Type} [Field F] (v : ℕ → Valuation F Γ) (w : Valuation F Γ)
    (L : ℝ) (hL : L < 0) (hr : ∀ n g, IsPolynomialRingsIffPred48 (v n g) = 0) (g : F) (hg : g ≠ 0) (N : ℕ)
    (hN : ∀ n ≥ N, matrixLinearDef_900 (v n g) = matrixLinearDef_900 (w g) + IsPolynomialRingsIffPred48 (w g) * (L / (n + 1))) (hlt : ∀ n, v n g < 1) :
    w g < 1 := by
  have hneg : ∀ n ≥ N, matrixLinearDef_900 (w g) + IsPolynomialRingsIffPred48 (w g) * (L / (n + 1)) < 0 := by
    intro n hn
    rw [← hN n hn]
    have h0 : v n g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have := (polynomial_rings_iff_lem_386 _ _ h0 one_ne_zero (hr n g) polynomial_rings_ne_zero_lem_346).mp (hlt n)
    rwa [polynomial_rings_eq_zero_lem_418] at this
  have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply polynomial_rings_lt_lem_252 _ hw
  rcases lt_trichotomy (matrixLinearDef_900 (w g)) 0 with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have h1 := hneg N le_rfl
    rw [h, zero_add] at h1
    have hx : L / ((N : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
    have : (0 : ℝ) < IsPolynomialRingsIffPred48 (w g) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast this
  · exfalso
    obtain ⟨M, hM⟩ := exists_nat_gt (|(IsPolynomialRingsIffPred48 (w g) : ℝ) * L| / matrixLinearDef_900 (w g))
    have h1 := hneg (max N M) (le_max_left _ _)
    have h_le_hyp_8008 : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
    set n : ℕ := max N M
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have h2 : |(IsPolynomialRingsIffPred48 (w g) : ℝ) * L| < matrixLinearDef_900 (w g) * (n + 1) := by
      rw [div_lt_iff₀ h] at hM; nlinarith
    have h3 : -|(IsPolynomialRingsIffPred48 (w g) : ℝ) * L| ≤ (IsPolynomialRingsIffPred48 (w g) : ℝ) * L := neg_abs_le _
    have h4 : (IsPolynomialRingsIffPred48 (w g) : ℝ) * (L / (n + 1)) = (IsPolynomialRingsIffPred48 (w g) : ℝ) * L / (n + 1) := by ring
    rw [h4] at h1
    have h5 : (IsPolynomialRingsIffPred48 (w g) : ℝ) * L / (n + 1) * (n + 1) = (IsPolynomialRingsIffPred48 (w g) : ℝ) * L := by field_simp
    nlinarith

theorem polynomial_rings_eq_lem_6722 {F : Type} [Field F] (v : Valuation F Γ) (η φ : F) (hη : v η < 1)
    (h_lt_hyp_1032 : η ≠ 0) (heq : η = φ + 2 * η ^ 2 - η ^ 3) : v η = v φ := by
  have hφ : φ = η - η ^ 2 * (2 - η) := by linear_combination (-1 : F) * heq
  have h2 : v (2 : F) ≤ 1 := by
    have : (2 : F) = 1 + 1 := by norm_num
    rw [this]
    exact le_trans (v.map_add 1 1) (by simp)
  have h_step_hyp_40256 : v (2 - η) ≤ 1 := v.map_sub_le h2 hη.le
  have abs_sum_le_lem_246 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr h_lt_hyp_1032
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : v (η ^ 2 * (2 - η)) < v η := by
    rw [v.map_mul, v.map_pow]
    calc v η ^ 2 * v (2 - η) ≤ v η ^ 2 * 1 := mul_le_mul' le_rfl h_step_hyp_40256
      _ = v η * v η := by rw [mul_one, sq]
      _ < 1 * v η := mul_lt_mul_of_pos_right hη (zero_lt_iff.mpr abs_sum_le_lem_246)
      _ = v η := one_mul _
  rw [hφ, Valuation.map_sub_eq_of_lt_left v polynomial_rings_eq_of_mvpoly_poly_lem_560]

theorem log_norm_eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c)
    (ρ : PadicAlgCl p) (h : ConvexMeasureNs1540 c 0 ρ) : matrixLinearDef_900 (H.v 0 ρ z) = Real.log ‖ρ‖ := by
  have hg := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_zero, sub_zero, map_one] at hg
  have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using h.2.1
  have h0 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hρ
  rw [Valuation.map_div, div_eq_one_iff_eq h0] at hg
  rw [hg, H.norm]

theorem polynomial_rings_prop_of_log_prime_lem_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0)
    (hk : ∀ t, matrixLinearDef_900 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (zp η' s ζ : F) (c ρ : PadicAlgCl p) (h_norm_lt_hyp_2 : matrixLinearDef_900 (v zp) = Real.log ‖ρ‖) (h_le_hyp_10326 : ‖ρ‖ < 1)
    (h_lt_hyp_894 : ρ ≠ 0) (hc : c ≠ 0) (hη : v η' < 1) (h_lt_hyp_1032 : η' ≠ 0)
    (heq : η' = algebraMap (PadicAlgCl p) F c / zp * (1 + zp) ^ 2 + 2 * η' ^ 2 - η' ^ 3)
    (hs : s * η' * (1 + zp) = 1 - η') (hζ : ζ * (1 + zp) = zp * (1 - η')) :
    matrixLinearDef_900 (v s) = Real.log ‖ρ‖ - Real.log ‖c‖ ∧ v ζ < 1 := by
  have h_lt_hyp_184 : 0 < ‖ρ‖ := norm_pos_iff.mpr h_lt_hyp_894
  have h_eq_hyp_5592 : Real.log ‖ρ‖ < 0 := Real.log_neg h_lt_hyp_184 h_le_hyp_10326
  have h_ne_zero_hyp_390 : zp ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at h_norm_lt_hyp_2
    have : matrixLinearDef_900 (0 : Γ) = 0 := by simp [matrixLinearDef_900]
    linarith
  have h_step_hyp_30824 : v zp ≠ 0 := (Valuation.ne_zero_iff v).mpr h_ne_zero_hyp_390
  have h_lt_hyp_128 : v zp < 1 := (polynomial_rings_iff_lem_386 _ _ h_step_hyp_30824 one_ne_zero (hr _)
      polynomial_rings_ne_zero_lem_346).mpr
    (by rw [h_norm_lt_hyp_2, polynomial_rings_eq_zero_lem_418]; exact h_eq_hyp_5592)
  have h_step_hyp_2092 : v (1 + zp) = 1 := v.map_one_add_of_lt h_lt_hyp_128
  have h_step_hyp_5524 : v (1 - η') = 1 := by
    rw [sub_eq_add_neg]; exact v.map_one_add_of_lt (by rwa [Valuation.map_neg])
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := polynomial_rings_eq_lem_6722 v η' _ hη h_lt_hyp_1032 heq
  have hvc : v (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff v).mpr (by simpa using
      hc)
  have h_val_hyp_118 : matrixLinearDef_900 (v η') = Real.log ‖c‖ - Real.log ‖ρ‖ := by
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, h_step_hyp_2092, one_pow, mul_one,
      div_eq_mul_inv, polynomial_rings_eq_lem_3736 _ _ hvc (inv_ne_zero h_step_hyp_30824), polynomial_rings_eq_zero_lem_56, hk,
          h_norm_lt_hyp_2]
    ring
  have hs' : v s * v η' = 1 := by
    have := congrArg v hs
    rwa [Valuation.map_mul, Valuation.map_mul, h_step_hyp_2092, h_step_hyp_5524, mul_one] at this
  have hvs : v s ≠ 0 := by intro h0; rw [h0, zero_mul] at hs'; exact zero_ne_one hs'
  have h_val_ne_zero_hyp_16 : v η' ≠ 0 := (Valuation.ne_zero_iff v).mpr h_lt_hyp_1032
  have hsum := congrArg matrixLinearDef_900 hs'
  rw [polynomial_rings_eq_lem_3736 _ _ hvs h_val_ne_zero_hyp_16, polynomial_rings_eq_zero_lem_418, h_val_hyp_118] at hsum
  refine ⟨by linarith, ?_⟩
  have := congrArg v hζ
  rw [Valuation.map_mul, Valuation.map_mul, h_step_hyp_2092, h_step_hyp_5524, mul_one, mul_one] at this
  rw [this]; exact h_lt_hyp_128

theorem log_norm_eq_of_prime_lem_26 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hk : ∀ n t, matrixLinearDef_900 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, matrixLinearDef_900 (v n g) = matrixLinearDef_900 (w g) + IsPolynomialRingsIffPred48 (w g) * (L / (n + 1))) :
    ∀ t, matrixLinearDef_900 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  intro t
  by_cases ht : t = 0
  · subst ht; simp [matrixLinearDef_900]
  obtain ⟨N, hN⟩ := hW (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
  exact polynomial_rings_eq_lem_6326 (matrixLinearDef_900 (w (algebraMap (PadicAlgCl p) F t)))
    (IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl p) F t))) _ 0 L hL N (fun n hn => by rw [← hN n hn, hk]; ring)

theorem polynomial_rings_prop_of_log_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (s η : F) (c : PadicAlgCl p) (hc : c ≠ 0)
    (hC : ∀ t, matrixLinearDef_900 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hS : ∀ t, matrixLinearDef_900 (w (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (coeff_ne_zero_of_val_lem : ∀ t, s - algebraMap (PadicAlgCl p) F t ≠ 0) (hη : w η < 1) (h_lt_hyp_1032 : η ≠ 0)
    (heq : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3) :
    matrixLinearDef_900 (w η) = Real.log ‖c‖ := by
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := polynomial_rings_eq_lem_6722 w η _ hη h_lt_hyp_1032 heq
  have hs0 : s ≠ 0 := by simpa using coeff_ne_zero_of_val_lem 0
  have h1s : 1 + s = s - algebraMap (PadicAlgCl p) F (-1) := by simp; ring
  have h_ne_zero_hyp_2066 : 1 + s ≠ 0 := by rw [h1s]; exact coeff_ne_zero_of_val_lem _
  have hls : matrixLinearDef_900 (w s) = 0 := by simpa using hS 0
  have h_step_hyp_1098 : matrixLinearDef_900 (w (1 + s)) = 0 := by rw [h1s, hS]; simp
  have hvc : w (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff w).mpr (by simpa using
      hc)
  have hws : w s ≠ 0 := (Valuation.ne_zero_iff w).mpr hs0
  have h_step_hyp_39140 : w (1 + s) ≠ 0 := (Valuation.ne_zero_iff w).mpr h_ne_zero_hyp_2066
  rw [witt_subspace_prop_of_mvpoly_poly_lem_138, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, div_eq_mul_inv,
    polynomial_rings_eq_lem_3736 _ _ (mul_ne_zero hvc (inv_ne_zero hws)) (pow_ne_zero _ h_step_hyp_39140),
    polynomial_rings_eq_lem_3736 _ _ hvc (inv_ne_zero hws), polynomial_rings_eq_zero_lem_56,
    abs_iff_lem_122 _ h_step_hyp_39140, hC, hls, h_step_hyp_1098]
  ring

theorem norm_eq_of_prime_lem_28 {p : ℕ} [Fact p.Prime] (t a : PadicAlgCl p) (ha : ‖a‖ = 1) :
    max 1 ‖t - a‖ = max 1 ‖t‖ := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    calc ‖t - a‖ = ‖t + (-a)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖t‖ ‖-a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t‖ := by rw [norm_neg, ha, max_comm]
  · apply max_le (le_max_left _ _)
    calc ‖t‖ = ‖(t - a) + a‖ := by ring_nf
      _ ≤ max ‖t - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t - a‖ := by rw [ha, max_comm]

theorem polynomial_rings_eq_of_prime_lem_26 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (hY : Y ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠
        0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + Z / X) = 1 - Y / algebraMap (PadicAlgCl p) F
        α := by
  field_simp
  linear_combination hsum

theorem polynomial_rings_eq_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠ 0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    Z / algebraMap (PadicAlgCl p) F α * (1 + Z / X) = Z / X * (1 - Y / algebraMap (PadicAlgCl p) F
        α) := by
  field_simp
  linear_combination Z * hsum


theorem polynomial_rings_eq_zero_lem_348 : matrixLinearDef_900 (1 : Γ) = 0 :=
  show matrixLinearDef_900 ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 from
    polynomial_rings_eq_lem_406 0 0

theorem polynomial_rings_eq_zero_lem_236 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have h := polynomial_rings_eq_lem_432 0 0
  rw [neg_zero] at h
  exact h

theorem polynomial_rings_le_lem_1350 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, IsPolynomialRingsIffPred48 (ω g) = 0) (x : F) (h : matrixLinearDef_900 (ω x) ≤ 0) : ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hc
  rw [not_le] at hc
  have h' := (polynomial_rings_iff_lem_386 1 (ω x) one_ne_zero ((Valuation.ne_zero_iff ω).mpr hx)
    polynomial_rings_eq_zero_lem_236 (hr x)).mp hc
  rw [polynomial_rings_eq_zero_lem_348] at h'
  linarith

theorem polynomial_rings_lt_lem_42 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, IsPolynomialRingsIffPred48 (ω g) = 0) (x : F) (h : matrixLinearDef_900 (ω x) < 0) : ω x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (polynomial_rings_iff_lem_386 (ω x) 1 ((Valuation.ne_zero_iff ω).mpr hx) one_ne_zero (hr x)
    polynomial_rings_eq_zero_lem_236).mpr (by rw [polynomial_rings_eq_zero_lem_348]; exact h)

theorem polynomial_rings_eq_lem_5572 {F : Type} [Field F] (abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 : Valuation F Γ)
    (hr1 : ∀ g, IsPolynomialRingsIffPred48 (abs_eq_zero_lem_310 g) = 0) (norm_le_lem_480 : ∀ g, IsPolynomialRingsIffPred48 (core_arithmetic_eq_lem_11754 g) = 0) (x : F)
    (h : matrixLinearDef_900 (abs_eq_zero_lem_310 x) = matrixLinearDef_900 (core_arithmetic_eq_lem_11754 x)) : abs_eq_zero_lem_310 x = core_arithmetic_eq_lem_11754 x := by
  by_cases hx : x = 0
  · simp [hx]
  exact polynomial_rings_eq_lem_118 _ _ ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hx) (hr1 x) (norm_le_lem_480 x) h

theorem poly_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 : Valuation F Γ)
    (hk : ∀ t, abs_eq_zero_lem_310 (algebraMap (PadicAlgCl p) F t) = core_arithmetic_eq_lem_11754 (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, abs_eq_zero_lem_310 (s - algebraMap (PadicAlgCl p) F t) = core_arithmetic_eq_lem_11754 (s - algebraMap (PadicAlgCl p) F t))
    (P : Polynomial (PadicAlgCl p)) : abs_eq_zero_lem_310 (Polynomial.aeval s P) = core_arithmetic_eq_lem_11754 (Polynomial.aeval s P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, hk, hs]

theorem polynomial_rings_eq_of_prime_lem_62 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 : Valuation F Γ)
    (hk : ∀ t, abs_eq_zero_lem_310 (algebraMap (PadicAlgCl p) F t) = core_arithmetic_eq_lem_11754 (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, abs_eq_zero_lem_310 (s - algebraMap (PadicAlgCl p) F t) = core_arithmetic_eq_lem_11754 (s - algebraMap (PadicAlgCl p) F t))
    (g : F) (hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) {s}) : abs_eq_zero_lem_310 g = core_arithmetic_eq_lem_11754 g := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (PadicAlgCl p) g).mp hg
  rw [Valuation.map_div, Valuation.map_div, poly_eq_of_prime_lem_2 s abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 hk hs r,
    poly_eq_of_prime_lem_2 s abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 hk hs q]

def absDef_572 {F : Type} [Field F] (a : F) : ℕ → F
  | 0 => 0
  | n + 1 => a + 2 * absDef_572 a n ^ 2 - absDef_572 a n ^ 3

theorem polynomial_rings_mem_lem_544 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (a : F) (ha : a ∈ S) (n : ℕ) : absDef_572 a n ∈ S := by
  induction n with
  | zero => exact zero_mem S
  | succ n ih =>
    have h2 : (2 : F) ∈ S := by
      have h := add_mem (one_mem S) (one_mem S)
      rwa [one_add_one_eq_two] at h
    exact sub_mem (add_mem ha (mul_mem h2 (pow_mem ih 2))) (pow_mem ih 3)

theorem polynomial_rings_le_lem_88 (θ : Γ) (h : θ ≤ 1) (k : ℕ) : θ ^ (k + 1) ≤ θ := by
  rw [pow_succ]
  calc θ ^ k * θ ≤ 1 * θ := mul_le_mul' (pow_le_one' h k) le_rfl
    _ = θ := one_mul θ

theorem polynomial_rings_le_lem_168 {F : Type} [Field F] (ω : Valuation F Γ) (a b : F) (δ : Γ)
    (ha : ω a ≤ 1) (hb : ω b ≤ 1) (hab : ω (a - b) ≤ δ) (k : ℕ) : ω (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul]
      calc ω a * ω (a ^ k - b ^ k) ≤ 1 * δ := mul_le_mul' ha ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, ω.map_pow]
      calc ω b ^ k * ω (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' hb k) hab
        _ = δ := one_mul δ

theorem prod_le_lem_194 {F ι' : Type} [Field F] (ω : Valuation F Γ) (x y : ι' → F)
    (d : ι' → ℕ) (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1)
    (hxy : ∀ i, ω (x i - y i) ≤ δ) (S : Finset ι') :
    ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j ^ d j * ∏ i ∈ S, x i ^ d i - y j ^ d j * ∏ i ∈ S, y i ^ d i =
        x j ^ d j * (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) +
          (x j ^ d j - y j ^ d j) * ∏ i ∈ S, y i ^ d i := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul, ω.map_pow]
      calc ω (x j) ^ d j * ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ 1 * δ :=
          mul_le_mul' (pow_le_one' (hx j) _) ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, map_prod]
      calc ω (x j ^ d j - y j ^ d j) * ∏ i ∈ S, ω (y i ^ d i) ≤ δ * 1 :=
          mul_le_mul' (polynomial_rings_le_lem_168 ω _ _ δ (hx j) (hy j) (hxy j) _)
            (Finset.prod_le_one' fun i _ => by rw [ω.map_pow]; exact pow_le_one' (hy i) _)
        _ = δ := mul_one δ

theorem mvpoly_poly_le_lem_80 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (ω : Valuation F Γ)
    (hk : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (x y : Fin 3 → F)
    (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1) (hxy : ∀ i, ω (x i - y i) ≤ δ) :
    ω (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ δ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply ω.map_sum_le
  intro m _
  rw [← mul_sub, ω.map_mul]
  calc _ ≤ 1 * δ := mul_le_mul' (hk _ (hA m))
        (prod_le_lem_194 ω x y (fun i => m i) δ hx hy hxy _)
    _ = δ := one_mul δ

theorem mvpoly_poly_mem_lem_234 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (A : MvPolynomial (Fin 3) K) (y : Fin 3 → F)
    (hy : ∀ i, y i ∈ S) : MvPolynomial.aeval y A ∈ S := by
  induction A using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.aeval_C]
    exact S.algebraMap_mem a
  next f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  next f i hf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hf (hy i)

theorem polynomial_rings_le_lem_1568 {F : Type} [Field F] (ω : Valuation F Γ) (a η : F)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : η = a + 2 * η ^ 2 - η ^ 3) (hη : ω η ≤ 1) (n : ℕ) :
    ω (absDef_572 a n) ≤ ω η ∧ ω (η - absDef_572 a n) ≤ ω η ^ (n + 1) := by
  have h2 : ω 2 ≤ 1 := by
    have h := ω.map_add 1 1
    rwa [one_add_one_eq_two, ω.map_one, max_self] at h
  have hsq : ∀ e : F, ω e ≤ ω η → ω (2 * e ^ 2) ≤ ω η := by
    intro e he
    rw [ω.map_mul, ω.map_pow]
    calc ω 2 * ω e ^ 2 ≤ 1 * ω η ^ (1 + 1) := mul_le_mul' h2 (pow_le_pow_left' he 2)
      _ ≤ ω η := by rw [one_mul]; exact polynomial_rings_le_lem_88 _ hη 1
  have hcu : ∀ e : F, ω e ≤ ω η → ω (e ^ 3) ≤ ω η := by
    intro e he
    rw [ω.map_pow]
    exact (pow_le_pow_left' he 3).trans (polynomial_rings_le_lem_88 _ hη 2)
  have ha : ω a ≤ ω η := by
    have e : a = η - 2 * η ^ 2 + η ^ 3 := by linear_combination -witt_subspace_prop_of_mvpoly_poly_lem_138
    rw [e]
    exact ω.map_add_le (ω.map_sub_le le_rfl (hsq η le_rfl)) (hcu η le_rfl)
  induction n with
  | zero =>
    simp only [absDef_572, map_zero, sub_zero, zero_add, pow_one]
    exact ⟨zero_le', le_rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set e := absDef_572 a n with he
    have core_arithmetic_le_of_exp_norm_lem : absDef_572 a (n + 1) = a + 2 * e ^ 2 - e ^ 3 := rfl
    rw [core_arithmetic_le_of_exp_norm_lem]
    refine ⟨ω.map_sub_le (ω.map_add_le ha (hsq e ih1)) (hcu e ih1), ?_⟩
    have eq : η - (a + 2 * e ^ 2 - e ^ 3) =
        (η - e) * (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) := by linear_combination witt_subspace_prop_of_mvpoly_poly_lem_138
    suffices hb : ω (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) ≤ ω η by
      rw [eq, ω.map_mul, pow_succ (ω η) (n + 1)]
      exact mul_le_mul' ih2 hb
    have h_step_hyp_21680 : ω (η * e) ≤ ω η := by
      rw [ω.map_mul]
      calc ω η * ω e ≤ 1 * ω η := mul_le_mul' hη ih1
        _ = ω η := one_mul _
    have h_sqrt_le_hyp_24 : ∀ f : F, ω f ≤ ω η → ω (f ^ 2) ≤ ω η := by
      intro f hf
      rw [ω.map_pow]
      exact (pow_le_pow_left' hf 2).trans (polynomial_rings_le_lem_88 _ hη 1)
    apply ω.map_sub_le
    · rw [ω.map_mul]
      calc ω 2 * ω (η + e) ≤ 1 * ω η := mul_le_mul' h2 (ω.map_add_le le_rfl ih1)
        _ = ω η := one_mul _
    · exact ω.map_add_le (ω.map_add_le (h_sqrt_le_hyp_24 η le_rfl) h_step_hyp_21680) (h_sqrt_le_hyp_24 e ih1)

theorem polynomial_rings_le_lem_206 {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, IsPolynomialRingsIffPred48 (ω g) = 0) (x z : F) (hx : matrixLinearDef_900 (ω x) < 0) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ω x ^ (n + 1) < ω z := by
  have h_eq_hyp_7932 : ω z ≠ 0 := (Valuation.ne_zero_iff ω).mpr hz
  by_cases hx0 : x = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hx0, ω.map_zero, zero_pow (Nat.succ_ne_zero n)]
    exact zero_lt_iff.mpr h_eq_hyp_7932
  have hxz : ω x ≠ 0 := (Valuation.ne_zero_iff ω).mpr hx0
  obtain ⟨N, hN⟩ := exists_nat_gt (matrixLinearDef_900 (ω z) / matrixLinearDef_900 (ω x))
  refine ⟨N, fun n hn => ?_⟩
  rw [← ω.map_pow, polynomial_rings_iff_lem_386 _ _ ((Valuation.ne_zero_iff ω).mpr (pow_ne_zero _ hx0))
    h_eq_hyp_7932 (hr _) (hr _), ω.map_pow, abs_iff_lem_122 _ hxz]
  have h_le_hyp_12796 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : matrixLinearDef_900 (ω z) / matrixLinearDef_900 (ω x) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff_of_neg hx] at h1
  linarith

theorem norm_le_of_log_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (h_supp_mem_hyp_54 : Transcendental (PadicAlgCl p) s) (ω : Valuation F Γ)
    (hr : ∀ g, IsPolynomialRingsIffPred48 (ω g) = 0) (hk : ∀ t, matrixLinearDef_900 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, matrixLinearDef_900 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : matrixLinearDef_900 (ω η) < 0) :
    ω s = 1 ∧ (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1) ∧
      ω (algebraMap (PadicAlgCl p) F c / s) ≤ 1 ∧ ω η ≤ 1 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h_supp_mem_hyp_54 (isAlgebraic_zero)
  have log_height_finrank_log_le_lem_8 : matrixLinearDef_900 (ω s) = 0 := by
    have h := hs 0
    simpa using h
  have h1 : ω s = 1 := polynomial_rings_eq_lem_118 _ _ ((Valuation.ne_zero_iff ω).mpr hs0) one_ne_zero
    (hr s) polynomial_rings_eq_zero_lem_236 (by rw [log_height_finrank_log_le_lem_8, polynomial_rings_eq_zero_lem_348])
  have schemes_curves_mem_lem_272 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t ht =>
    polynomial_rings_le_lem_1350 ω hr _ (by rw [hk]; exact Real.log_nonpos (norm_nonneg _) ht)
  refine ⟨h1, schemes_curves_mem_lem_272, ?_, (polynomial_rings_lt_lem_42 ω hr η he).le⟩
  rw [Valuation.map_div, h1, div_one]
  exact schemes_curves_mem_lem_272 c hc.le

theorem polynomial_rings_prop_of_log_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (h_supp_mem_hyp_54 : Transcendental (PadicAlgCl p) s)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (ω : Valuation F Γ)
    (hr : ∀ g, IsPolynomialRingsIffPred48 (ω g) = 0) (hk : ∀ t, matrixLinearDef_900 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, matrixLinearDef_900 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : matrixLinearDef_900 (ω η) < 0) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (N : ℕ) :
    ω (MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s, η] M -
      MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s,
        absDef_572 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) N] M) ≤
      ω η ^ (N + 1) := by
  obtain ⟨h1, schemes_curves_mem_lem_272, hcs, hη⟩ := norm_le_of_log_prime_lem_2 hc h_supp_mem_hyp_54 ω hr hk hs he
  obtain ⟨h_le_hyp_2648, h_step_hyp_55630⟩ := polynomial_rings_le_lem_1568 ω _ η witt_subspace_prop_of_mvpoly_poly_lem_138 hη N
  apply mvpoly_poly_le_lem_80 ω schemes_curves_mem_lem_272 M hM
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hη
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using h_le_hyp_2648.trans hη
  · intro i
    fin_cases i
    · simp
    · simp
    · simpa using h_step_hyp_55630

theorem polynomial_rings_prop_of_log_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1) (h_supp_mem_hyp_54 : Transcendental (PadicAlgCl p) s)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (h_step_hyp_9952 : MatrixLinearNs1334 s c η) (abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 : Valuation F Γ)
    (hr1 : ∀ g, IsPolynomialRingsIffPred48 (abs_eq_zero_lem_310 g) = 0) (schemes_curves_mem_lem_272 : ∀ t, matrixLinearDef_900 (abs_eq_zero_lem_310 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs1 : ∀ t, matrixLinearDef_900 (abs_eq_zero_lem_310 (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he1 : matrixLinearDef_900 (abs_eq_zero_lem_310 η) < 0)
    (norm_le_lem_480 : ∀ g, IsPolynomialRingsIffPred48 (core_arithmetic_eq_lem_11754 g) = 0) (core_arithmetic_eq_lem_1694 : ∀ t, matrixLinearDef_900 (core_arithmetic_eq_lem_11754 (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (det_eq_lem_132 : ∀ t, matrixLinearDef_900 (core_arithmetic_eq_lem_11754 (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (matrix_linear_eq_lem_6442 : matrixLinearDef_900 (core_arithmetic_eq_lem_11754 η) < 0) :
    ∀ g, abs_eq_zero_lem_310 g = core_arithmetic_eq_lem_11754 g := by
  intro g
  by_cases hg : g = 0
  · simp [hg]
  have hk : ∀ t, abs_eq_zero_lem_310 (algebraMap (PadicAlgCl p) F t) = core_arithmetic_eq_lem_11754 (algebraMap (PadicAlgCl p) F t) :=
    fun t => polynomial_rings_eq_lem_5572 abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 hr1 norm_le_lem_480 _ (by rw [schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694])
  have hs : ∀ t, abs_eq_zero_lem_310 (s - algebraMap (PadicAlgCl p) F t) = core_arithmetic_eq_lem_11754 (s - algebraMap (PadicAlgCl p) F t) :=
    fun t => polynomial_rings_eq_lem_5572 abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 hr1 norm_le_lem_480 _ (by rw [hs1, det_eq_lem_132])
  obtain ⟨P, Q, -, hP, hQ, ⟨A, B, hA, hB, -, hAB⟩, -⟩ := h_step_hyp_9952 g hg
  have hPs : Polynomial.aeval s P ≠ 0 := fun h => h_supp_mem_hyp_54 ⟨P, hP, h⟩
  have hQs : Polynomial.aeval s Q ≠ 0 := fun h => h_supp_mem_hyp_54 ⟨Q, hQ, h⟩
  have coeff_ne_zero_of_val_lem : g * Polynomial.aeval s Q / Polynomial.aeval s P ≠ 0 :=
    div_ne_zero (mul_ne_zero hg hQs) hPs
  set x : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s, η] with hx
  have hAx : MvPolynomial.aeval x A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact coeff_ne_zero_of_val_lem hAB
  have h_ne_zero_hyp_872 : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact coeff_ne_zero_of_val_lem hAB
  have h_norm_hyp_92 : g = MvPolynomial.aeval x A / MvPolynomial.aeval x B *
      (Polynomial.aeval s P / Polynomial.aeval s Q) := by
    rw [← hAB]
    field_simp
  have h_mem_hyp_4196 : s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    IntermediateField.mem_adjoin_simple_self _ s
  have h_step_hyp_546 : algebraMap (PadicAlgCl p) F c / s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    div_mem (IntermediateField.algebraMap_mem _ c) h_mem_hyp_4196
  have h_sum_hyp_320 : algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 ∈
      IntermediateField.adjoin (PadicAlgCl p) {s} :=
    mul_mem h_step_hyp_546 (pow_mem (add_mem (one_mem _) h_mem_hyp_4196) 2)
  have key : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x M ≠ 0 → abs_eq_zero_lem_310 (MvPolynomial.aeval x M) = core_arithmetic_eq_lem_11754 (MvPolynomial.aeval x M) := by
    intro M hM h_step_hyp_480
    obtain ⟨WittSubspaceWeightNs10, hN1⟩ := polynomial_rings_le_lem_206 abs_eq_zero_lem_310 hr1 η _ he1 h_step_hyp_480
    obtain ⟨N2, hN2⟩ := polynomial_rings_le_lem_206 core_arithmetic_eq_lem_11754 norm_le_lem_480 η _ matrix_linear_eq_lem_6442 h_step_hyp_480
    set y : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s,
      absDef_572 (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) (max WittSubspaceWeightNs10 N2)] with hy
    have hyS : MvPolynomial.aeval y M ∈ IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply mvpoly_poly_mem_lem_234
      intro i
      fin_cases i
      · simpa [hy] using h_mem_hyp_4196
      · simpa [hy] using h_step_hyp_546
      · simpa [hy] using polynomial_rings_mem_lem_544 _ _ h_sum_hyp_320 (max WittSubspaceWeightNs10 N2)
    have c1 := polynomial_rings_prop_of_log_prime_lem hc h_supp_mem_hyp_54 witt_subspace_prop_of_mvpoly_poly_lem_138 abs_eq_zero_lem_310 hr1 schemes_curves_mem_lem_272 hs1 he1 M hM (max WittSubspaceWeightNs10 N2)
    have c2 := polynomial_rings_prop_of_log_prime_lem hc h_supp_mem_hyp_54 witt_subspace_prop_of_mvpoly_poly_lem_138 core_arithmetic_eq_lem_11754 norm_le_lem_480 core_arithmetic_eq_lem_1694 det_eq_lem_132 matrix_linear_eq_lem_6442 M hM (max WittSubspaceWeightNs10 N2)
    have e1 : abs_eq_zero_lem_310 (MvPolynomial.aeval y M) = abs_eq_zero_lem_310 (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact abs_eq_zero_lem_310.map_sub_eq_of_lt_left (lt_of_le_of_lt c1 (hN1 _ (le_max_left _ _)))
    have e2 : core_arithmetic_eq_lem_11754 (MvPolynomial.aeval y M) = core_arithmetic_eq_lem_11754 (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact core_arithmetic_eq_lem_11754.map_sub_eq_of_lt_left (lt_of_le_of_lt c2 (hN2 _ (le_max_right _ _)))
    rw [← e1, ← e2]
    exact polynomial_rings_eq_of_prime_lem_62 s abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 hk hs _ hyS
  rw [h_norm_hyp_92, map_mul, map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_div,
    Valuation.map_div, key A hA hAx, key B hB h_ne_zero_hyp_872, poly_eq_of_prime_lem_2 s abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 hk hs P,
    poly_eq_of_prime_lem_2 s abs_eq_zero_lem_310 core_arithmetic_eq_lem_11754 hk hs Q]

theorem polynomial_rings_prop_of_prime_lem_58 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)} {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w) :
    ∀ d g, matrixLinearDef_900 (w d g) = matrixLinearDef_900 (polynomial_rings_lt_lem_158 w g) := by
  intro d g
  have hB := norm_ne_zero_of_prime_lem_12 h.det_eq_lem_342 h.matrix_linear_mem_of_mvpoly_poly_lem_134
  have h_eq_hyp_7758 := norm_ne_zero_of_prime_lem_12 h.val_fld_5314 h.matrix_linear_mem_of_mvpoly_poly_lem_134
  have hα0 : α ≠ 0 := by rintro rfl; have := h.matrix_linear_mem_of_mvpoly_poly_lem_134; rw [norm_zero] at this; linarith
  have h_step_hyp_61424 : X ≠ 0 := by intro h0; have := h.det_eq_lem_342.prod; rw [h0] at this; simp at this
  have h_mem_hyp_2608 : Y ≠ 0 := by intro h0; have := h.det_eq_lem_342.prod; rw [h0] at this; simp at this
  have h_diff_hyp : Z ≠ 0 := by intro h0; have := h.det_eq_lem_342.prod; rw [h0] at this; simp at this
  have h_step_hyp_37582 : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have he0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have he1 : ‖α⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h.matrix_linear_mem_of_mvpoly_poly_lem_134
  have h_lt_hyp_36 : 0 < ‖α⁻¹‖ := norm_pos_iff.mpr he0
  have hL : Real.log ‖α⁻¹‖ < 0 := Real.log_neg h_lt_hyp_36 he1
  choose π hπ using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (α⁻¹) (Nat.succ_pos n)
  have h_ne_zero_hyp_852 : ∀ n : ℕ, ‖π n‖ ^ (n + 1) = ‖α⁻¹‖ := fun n => by rw [← norm_pow, hπ n]
  have nat_deg_lt_fld_2 : ∀ n, π n ≠ 0 := fun n h0 => he0 (by rw [← hπ n, h0, zero_pow (Nat.succ_ne_zero n)])
  have h_step_hyp_15080 : ∀ n, ‖π n‖ < 1 := fun n =>
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp (by rw [h_ne_zero_hyp_852 n]; exact he1)
  have h_val_hyp_198 : ∀ n, ‖α⁻¹‖ ≤ ‖π n‖ := fun n => by
    rw [← h_ne_zero_hyp_852 n]; exact pow_le_of_le_one (norm_nonneg _) (h_step_hyp_15080 n).le (Nat.succ_ne_zero n)
  have h_step_hyp_37406 : ∀ n : ℕ, Real.log ‖π n‖ = Real.log ‖α⁻¹‖ / (n + 1) := fun n => by
    have := congrArg Real.log (h_ne_zero_hyp_852 n)
    rw [Real.log_pow] at this
    rw [← this]; push_cast; field_simp
  have hc3 : ‖α⁻¹ ^ 3‖ < ‖α⁻¹‖ := by
    rw [norm_pow]
    have : ‖α⁻¹‖ ^ 3 < ‖α⁻¹‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ h_lt_hyp_36 he1 (by norm_num)
    simpa using this
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ he0
  have h_step_hyp_23942 : ∀ n, ConvexMeasureNs1540 (α⁻¹ ^ 3) 0 (π n) := fun n =>
    ⟨Or.inr rfl, nat_deg_lt_fld_2 n, h_step_hyp_15080 n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact lt_of_lt_of_le hc3 (h_val_hyp_198 n)⟩
  have h_step_hyp_20406 : ∀ n, ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 (π n) := fun n =>
    ⟨Or.inr rfl, nat_deg_lt_fld_2 n, h_step_hyp_15080 n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.mpr (nat_deg_lt_fld_2 n)⟩
  have h_step_hyp_1054 : ∀ n, ConvexMeasureNs1540 (α⁻¹ ^ 3) 0 (α⁻¹ ^ 3 / π n) := fun n => by
    refine ⟨Or.inr rfl, div_ne_zero hc0 (nat_deg_lt_fld_2 n), ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (nat_deg_lt_fld_2 n))]; exact lt_of_lt_of_le hc3 (h_val_hyp_198 n)
    · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ (norm_pos_iff.mpr (nat_deg_lt_fld_2 n))]
      have := norm_pos_iff.mpr hc0
      nlinarith [h_step_hyp_15080 n]
  have cont_mem_lem_4 := polynomial_rings_eq_of_log_prime_lem h_step_hyp_9940 true (w none) h.matrix_linear_prop_of_analytic_matrix_lem.1 π _ hL h_step_hyp_23942
    (fun n => by simpa using h_step_hyp_37406 n)
  have coreArithmeticDef_2922 := fun q => polynomial_rings_eq_of_log_prime_lem (CoreArithmeticNs3214 q) true (w (some (some q))) (h.prop_fld_1200 q).1 π _ hL
    h_step_hyp_20406 (fun n => by simpa using h_step_hyp_37406 n)
  have IsAbelianHeightsLePred110 := polynomial_rings_eq_of_log_prime_lem h_step_hyp_18088 false (w (some none)) h.val_fld_2962.1 (fun n => α⁻¹ ^ 3 / π n) _
    hL h_step_hyp_1054 (fun n => by
      show Real.log ‖α⁻¹ ^ 3 / (α⁻¹ ^ 3 / π n)‖ = _
      rw [div_div_cancel₀ hc0]; exact h_step_hyp_37406 n)
  have h_supp_mem_hyp_54 := hB.1.free
  have coeff_ne_zero_of_val_lem : ∀ t, X / Y - algebraMap (PadicAlgCl p) F t ≠ 0 := by
    intro t h0; apply h_supp_mem_hyp_54; rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap t
  have h_lt_hyp_1032 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero h_diff_hyp h_step_hyp_37582
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Z / algebraMap (PadicAlgCl p) F α = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / (X / Y) *
      (1 + X / Y) ^ 2 + 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 -
      (Z / algebraMap (PadicAlgCl p) F α) ^ 3 := by
    have := hB.1.root
    simp only [mvpolyPolyPrimeDef_2, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [map_pow]; exact this
  have key : ∀ d, (∀ t, matrixLinearDef_900 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, matrixLinearDef_900 (w d (X / Y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖)) ∧
      w d (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    rintro (_ | _ | q)
    · refine ⟨log_norm_eq_of_prime_lem_26 (fun n => h_step_hyp_9940.v 0 (π n)) _ _ hL (fun n t => h_step_hyp_9940.norm 0 (π n)
        t) cont_mem_lem_4,
        polynomial_rings_prop_of_log_prime_lem_4 (fun n => h_step_hyp_9940.v 0 (π n)) _ _ hL (fun n g => h_step_hyp_9940.real 0 (π n) g)
          (fun n t => h_step_hyp_9940.norm 0 (π n) t) (X / Y) 1 (Or.inl rfl)
          (fun n => by rw [one_mul]; exact (log_norm_eq_of_prime_lem_24 h_step_hyp_9940.toCoreArithmeticNs228 (π n) (h_step_hyp_23942 n)).trans
                         (h_step_hyp_37406 n))
          coeff_ne_zero_of_val_lem cont_mem_lem_4, ?_⟩
      obtain ⟨N, hN⟩ := cont_mem_lem_4 _ h_lt_hyp_1032
      exact polynomial_rings_lt_lem_254 (fun n => h_step_hyp_9940.v 0 (π n)) _ _ hL (fun n g => h_step_hyp_9940.real 0 (π n) g) _
        h_lt_hyp_1032 N hN (fun n => h.val_fld_972.small 0 (π n) (h_step_hyp_23942 n))
    · have h_subset_hyp_210 := h_eq_hyp_7758.1.root
      simp only [mvpolyPolyPrimeDef_2, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one,
          map_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h_subset_hyp_210
      rw [← h.abs_eq_lem_1152, ← map_pow] at h_subset_hyp_210
      have hY' : Y / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero h_mem_hyp_2608 h_step_hyp_37582
      have hsum := h.det_eq_lem_342.sum
      have hs : X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + zp) =
          1 - Y / algebraMap (PadicAlgCl p) F α := by
        rw [h.abs_eq_lem_1152]; exact polynomial_rings_eq_of_prime_lem_26 X Y Z α h_step_hyp_61424 h_mem_hyp_2608 h_step_hyp_37582 hsum
      have hζ : Z / algebraMap (PadicAlgCl p) F α * (1 + zp) =
          zp * (1 - Y / algebraMap (PadicAlgCl p) F α) := by
        rw [h.abs_eq_lem_1152]; exact polynomial_rings_eq_of_prime_lem_16 X Y Z α h_step_hyp_61424 h_step_hyp_37582 hsum
      have core_arithmetic_prop_lem_2620 := fun n : ℕ => polynomial_rings_prop_of_log_prime_lem_10 (h_step_hyp_18088.v 0 (α⁻¹ ^ 3 / π n)) (h_step_hyp_18088.real 0 _)
        (h_step_hyp_18088.norm 0 _) zp _ (X / Y) (Z / algebraMap (PadicAlgCl p) F α) (α⁻¹ ^ 3) (α⁻¹ ^ 3 / π n)
        (log_norm_eq_of_prime_lem_24 h_step_hyp_18088.toCoreArithmeticNs228 _ (h_step_hyp_1054 n)) (h_step_hyp_1054 n).2.2.1 (h_step_hyp_1054 n).2.1 hc0
        (h.val_fld_3564.small 0 _ (h_step_hyp_1054 n)) hY' h_subset_hyp_210 hs hζ
      have hy : ∀ n : ℕ, matrixLinearDef_900 (h_step_hyp_18088.v 0 (α⁻¹ ^ 3 / π n) (X / Y)) = -1 * (Real.log ‖α⁻¹‖ / (n + 1))
          := by
        intro n
        rw [(core_arithmetic_prop_lem_2620 n).1, norm_div, Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr (nat_deg_lt_fld_2
            n)),
          h_step_hyp_37406]
        ring
      refine ⟨log_norm_eq_of_prime_lem_26 (fun n => h_step_hyp_18088.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL
        (fun n t => h_step_hyp_18088.norm 0 _ t) IsAbelianHeightsLePred110,
        polynomial_rings_prop_of_log_prime_lem_4 (fun n => h_step_hyp_18088.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => h_step_hyp_18088.real 0 _
            g)
          (fun n t => h_step_hyp_18088.norm 0 _ t) (X / Y) (-1) (Or.inr rfl) hy coeff_ne_zero_of_val_lem IsAbelianHeightsLePred110, ?_⟩
      obtain ⟨N, hN⟩ := IsAbelianHeightsLePred110 _ h_lt_hyp_1032
      exact polynomial_rings_lt_lem_254 (fun n => h_step_hyp_18088.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => h_step_hyp_18088.real
          0 _ g) _
        h_lt_hyp_1032 N hN (fun n => (core_arithmetic_prop_lem_2620 n).2)
    · have hy : ∀ n : ℕ, matrixLinearDef_900 ((CoreArithmeticNs3214 q).v 0 (π n) (X / Y - algebraMap (PadicAlgCl p) F (rep q))) =
          1 * (Real.log ‖α⁻¹‖ / (n + 1)) := fun n => by
        rw [one_mul]; exact (log_norm_eq_of_prime_lem_24 (CoreArithmeticNs3214 q).toCoreArithmeticNs228 (π n) (h_step_hyp_20406 n)).trans (h_step_hyp_37406 n)
      have hne' : ∀ t, X / Y - algebraMap (PadicAlgCl p) F (rep q) - algebraMap (PadicAlgCl p) F t
          ≠ 0 := by
        intro t; rw [sub_sub, ← map_add]; exact coeff_ne_zero_of_val_lem _
      have hS := polynomial_rings_prop_of_log_prime_lem_4 (fun n => (CoreArithmeticNs3214 q).v 0 (π n)) _ _ hL
        (fun n g => (CoreArithmeticNs3214 q).real 0 (π n) g) (fun n t => (CoreArithmeticNs3214 q).norm 0 (π n) t) _ 1 (Or.inl rfl) hy
            hne' (coreArithmeticDef_2922 q)
      refine ⟨log_norm_eq_of_prime_lem_26 (fun n => (CoreArithmeticNs3214 q).v 0 (π n)) _ _ hL (fun n t => (CoreArithmeticNs3214 q).norm 0 (π
          n) t)
        (coreArithmeticDef_2922 q), fun t => ?_, ?_⟩
      · have e1 : X / Y - algebraMap (PadicAlgCl p) F t = X / Y - algebraMap (PadicAlgCl p) F (rep
          q) -
            algebraMap (PadicAlgCl p) F (t - rep q) := by rw [map_sub]; ring
        rw [e1, hS, norm_eq_of_prime_lem_28 _ _ (prime_norm_eq_lem_2 q)]
      · obtain ⟨N, hN⟩ := coreArithmeticDef_2922 q _ h_lt_hyp_1032
        exact polynomial_rings_lt_lem_254 (fun n => (CoreArithmeticNs3214 q).v 0 (π n)) _ _ hL (fun n g => (CoreArithmeticNs3214 q).real 0 (π
            n) g) _
          h_lt_hyp_1032 N hN (fun n => (h.prop_fld_2114 q).small 0 (π n) (h_step_hyp_20406 n))
  have hc : ‖α⁻¹ ^ 3‖ < 1 := lt_trans hc3 he1
  have nice : ∀ d, (∀ g, IsPolynomialRingsIffPred48 ((w d).map proj mono_abs_eq_lem g) = 0) ∧
      (∀ t, matrixLinearDef_900 ((w d).map proj mono_abs_eq_lem (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, matrixLinearDef_900 ((w d).map proj mono_abs_eq_lem (X / Y - algebraMap (PadicAlgCl p) F t)) =
        Real.log (max 1 ‖t‖)) ∧
      matrixLinearDef_900 ((w d).map proj mono_abs_eq_lem (Z / algebraMap (PadicAlgCl p) F α)) < 0 := by
    intro d
    obtain ⟨hC, hS, hE⟩ := key d
    refine ⟨fun g => by rw [Valuation.map_apply]; exact polynomial_rings_eq_zero_lem_182 _,
      fun t => by rw [Valuation.map_apply, polynomial_rings_eq_zero_lem_62]; exact hC t,
      fun t => by rw [Valuation.map_apply, polynomial_rings_eq_zero_lem_62]; exact hS t, ?_⟩
    rw [Valuation.map_apply, polynomial_rings_eq_zero_lem_62,
      polynomial_rings_prop_of_log_prime_lem_6 (w d) _ _ _ hc0 hC hS coeff_ne_zero_of_val_lem hE h_lt_hyp_1032 witt_subspace_prop_of_mvpoly_poly_lem_138]
    exact Real.log_neg (norm_pos_iff.mpr hc0) hc
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := nice d
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := nice (some (some (mvpoly_poly_eq_lem p)))
  have e := congrArg matrixLinearDef_900 (polynomial_rings_prop_of_log_prime_lem_2 hc h_supp_mem_hyp_54 witt_subspace_prop_of_mvpoly_poly_lem_138 h.val_fld_1212 _ _ a1 a2 a3 polynomial_rings_le_lem_1128 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 g)
  rw [Valuation.map_apply, Valuation.map_apply, polynomial_rings_eq_zero_lem_62, polynomial_rings_eq_zero_lem_62] at e
  rw [show polynomial_rings_lt_lem_158 w g = proj (w (some (some (mvpoly_poly_eq_lem p))) g) from rfl, polynomial_rings_eq_zero_lem_62]
  exact e

def polynomialRingsDef_634 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem polynomial_rings_ne_zero_lem_400 (r : ℝ) : matrixLinearDef_900 (polynomialRingsDef_634 r) = r := by
  simp [matrixLinearDef_900, polynomialRingsDef_634]

theorem polynomial_rings_ne_zero_lem_502 (r : ℝ) : polynomialRingsDef_634 r ≠ 0 := WithZero.coe_ne_zero

theorem polynomial_rings_eq_lem_1610 {a : Γ} (ha : a ≠ 0) (h : IsPolynomialRingsIffPred48 a = 0) :
    a = polynomialRingsDef_634 (matrixLinearDef_900 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp only [IsPolynomialRingsIffPred48, matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h ⊢
  unfold polynomialRingsDef_634
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simp
  · simp [h]

theorem abs_iff_lem_192 {r s : ℝ} : polynomialRingsDef_634 r ≤ polynomialRingsDef_634 s ↔ r ≤ s := by
  unfold polynomialRingsDef_634
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.le_iff, ofLex_toLex, le_refl, and_true]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem polynomial_rings_iff_lem_528 {r s : ℝ} : polynomialRingsDef_634 r < polynomialRingsDef_634 s ↔ r < s := by
  rw [lt_iff_not_ge, lt_iff_not_ge, abs_iff_lem_192]

theorem polynomial_rings_ne_zero_lem_48 : polynomialRingsDef_634 0 = 1 := rfl

theorem polynomial_rings_exists_lem_198 {a : Γ} (ha : a ≠ 0) : proj a = polynomialRingsDef_634 (matrixLinearDef_900 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp [proj, schemesCurvesDef_786, matrixLinearDef_900, polynomialRingsDef_634]

theorem polynomial_rings_eq_zero_lem_520 (a : Γ) : matrixLinearDef_900 (proj a) = matrixLinearDef_900 a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [polynomial_rings_exists_lem_198 ha, polynomial_rings_ne_zero_lem_400]

theorem prime_norm_exists_lem_4 (a : Γ) : IsPolynomialRingsIffPred48 (proj a) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [IsPolynomialRingsIffPred48]
  · rw [polynomial_rings_exists_lem_198 ha]; simp [IsPolynomialRingsIffPred48, polynomialRingsDef_634]

theorem norm_ne_zero_of_prime_lem_14 (p : ℕ) [Fact p.Prime] (r : ℝ) (hr : r < 1) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ := by
  have hpn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpn
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max r 0 ^ n < ‖(p : PadicAlgCl p)‖ :=
    exists_pow_lt_of_lt_one hp0 (max_lt hr one_pos)
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p))
    (by rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero core_arithmetic_le_lem_1142)]; exact_mod_cast core_arithmetic_le_lem_1142)
  have h_norm_hyp_176 : ρ ^ n = p := by simpa [sub_eq_zero] using hρ
  have hnorm : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, h_norm_hyp_176]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow core_arithmetic_le_lem_1142] at h_norm_hyp_176
    exact hpn h_norm_hyp_176.symm
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := n) h
    linarith
  · by_contra h
    push Not at h
    have : ‖ρ‖ ^ n ≤ max r 0 ^ n := pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_left _ _)) n
    linarith

theorem polynomial_rings_prop_of_prime_norm_lem_4 {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 ρ := by
  refine ⟨Or.inr rfl, h0, h1, ?_⟩
  rw [norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_pos_iff.2 h0

theorem log_norm_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, matrixLinearDef_900 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = polynomialRingsDef_634 (Real.log ‖t‖) := by
  rw [← hlg t]
  exact polynomial_rings_eq_lem_1610 ((Valuation.ne_zero_iff u).2 ((map_ne_zero _).2 ht)) (matrix_linear_eq_lem_1488 _)

theorem polynomial_rings_le_of_log_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, matrixLinearDef_900 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) :
    u (algebraMap (PadicAlgCl p) F s) ≤ u (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.1 h)
  rw [log_norm_eq_of_prime_lem_14 matrix_linear_eq_lem_1488 hlg hs, log_norm_eq_of_prime_lem_14 matrix_linear_eq_lem_1488 hlg ht, abs_iff_lem_192]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem polynomial_rings_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : ComplexAnalyticNs64 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (hB : ∀ ρ, ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 ρ → matrixLinearDef_900 (H.v 0 ρ g) ≤ B) : matrixLinearDef_900 (W g) ≤ B := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (IsPolynomialRingsIffPred48 (W g) : ℝ)
  set ε : ℝ := (matrixLinearDef_900 (W g) - B) / (|k| + 1) with h_step_hyp_42006
  have schemes_curves_mem_lem_272 : 0 < |k| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) schemes_curves_mem_lem_272
  obtain ⟨ρ, h_lt_hyp_894, h_le_hyp_10326, hρr⟩ := norm_ne_zero_of_prime_lem_14 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 ρ := polynomial_rings_prop_of_prime_norm_lem_4 h_lt_hyp_894 h_le_hyp_10326
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h_lt_hyp_894) h_le_hyp_10326
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h_lt_hyp_894)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : -(|k| * ε) ≤ k * Real.log ‖ρ‖ := by
    rcases abs_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k| * ε < matrixLinearDef_900 (W g) - B := by
    rw [h_step_hyp_42006, mul_div_assoc', div_lt_iff₀ schemes_curves_mem_lem_272]
    nlinarith [abs_nonneg k]
  linarith

theorem polynomial_rings_le_of_log_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : ComplexAnalyticNs64 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (N : ℕ) (hB : ∀ ρ, ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 ρ → B + N * Real.log ‖ρ‖ ≤ matrixLinearDef_900 (H.v 0 ρ g)) :
    B ≤ matrixLinearDef_900 (W g) := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (IsPolynomialRingsIffPred48 (W g) : ℝ)
  set ε : ℝ := (B - matrixLinearDef_900 (W g)) / (|k - N| + 1) with h_step_hyp_42006
  have schemes_curves_mem_lem_272 : 0 < |k - N| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) schemes_curves_mem_lem_272
  obtain ⟨ρ, h_lt_hyp_894, h_le_hyp_10326, hρr⟩ := norm_ne_zero_of_prime_lem_14 p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 ρ := polynomial_rings_prop_of_prime_norm_lem_4 h_lt_hyp_894 h_le_hyp_10326
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 h_lt_hyp_894) h_le_hyp_10326
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 h_lt_hyp_894)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : k * Real.log ‖ρ‖ - N * Real.log ‖ρ‖ ≤ |k - N| * ε := by
    rcases abs_cases (k - N) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k - N| * ε < B - matrixLinearDef_900 (W g) := by
    rw [h_step_hyp_42006, mul_div_assoc', div_lt_iff₀ schemes_curves_mem_lem_272]
    nlinarith [abs_nonneg (k - N)]
  linarith

theorem log_norm_eq_of_prime_lem_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : ComplexAnalyticNs64 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hc : ∀ t : PadicAlgCl p, IsPolynomialRingsIffPred48 (W (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p) :
    matrixLinearDef_900 (W (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  by_cases ht : t = 0
  · subst ht; simp [matrixLinearDef_900]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).2 ht
  obtain ⟨r, hr1, hr⟩ := hG.2 _ hg
  obtain ⟨ρ, h_lt_hyp_894, h_le_hyp_10326, hρr⟩ := norm_ne_zero_of_prime_lem_14 p r hr1
  have he := hr ρ (polynomial_rings_prop_of_prime_norm_lem_4 h_lt_hyp_894 h_le_hyp_10326) (by simpa using hρr)
  rw [hc t, H.norm 0 ρ t] at he
  simpa using he.symm

theorem poly_log_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : ComplexAnalyticNs64 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hz : Transcendental (PadicAlgCl p) z) (P : Polynomial (PadicAlgCl p)) (n1 : ℕ)
    (hn1 : n1 ∈ P.support) (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) :
    matrixLinearDef_900 (W (Polynomial.aeval z P)) = Real.log ‖P.coeff n1‖ := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hn1
  have coeff_ne_zero_of_val_lem : Polynomial.aeval z P ≠ 0 := fun h0 => hz ⟨P, hP, h0⟩
  have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
  have witt_subspace_prop_lem_538 : ∀ ρ, ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 ρ →
      H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    intro ρ hρ
    have h1 := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have h_le_hyp_10960 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hρ.2.1)
    rw [map_div₀, div_eq_one_iff_eq h_le_hyp_10960] at h1
    exact h1
  apply le_antisymm
  · apply polynomial_rings_le_of_prime_lem_2 hG coeff_ne_zero_of_val_lem
    intro ρ hρ
    have matrix_linear_eq_lem_1488 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have h_le_hyp_11138 : H.v 0 ρ z ≤ 1 := by
      rw [witt_subspace_prop_lem_538 ρ hρ, ← map_one (H.v 0 ρ), ← map_one (algebraMap (PadicAlgCl p) F)]
      exact polynomial_rings_le_of_log_prime_lem_4 matrix_linear_eq_lem_1488 hlg (by rw [norm_one]; exact hρ.2.2.1.le)
    have hle : H.v 0 ρ (Polynomial.aeval z P) ≤ H.v 0 ρ (algebraMap _ F (P.coeff n1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      apply Valuation.map_sum_le
      intro n _
      rw [Algebra.smul_def, map_mul, map_pow]
      refine (mul_le_of_le_one_right' (pow_le_one' h_le_hyp_11138 n)).trans ?_
      by_cases hn : n ∈ P.support
      · exact polynomial_rings_le_of_log_prime_lem_4 matrix_linear_eq_lem_1488 hlg (hmax n hn)
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
        exact zero_le
    rw [polynomial_rings_eq_lem_1610 ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem) (matrix_linear_eq_lem_1488 _),
      log_norm_eq_of_prime_lem_14 matrix_linear_eq_lem_1488 hlg hc1, abs_iff_lem_192] at hle
    exact hle
  · apply polynomial_rings_le_of_log_prime_lem hG coeff_ne_zero_of_val_lem n1
    intro ρ hρ
    have matrix_linear_eq_lem_1488 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have h_lt_hyp_894 : ρ ≠ 0 := hρ.2.1
    have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (map_ne_zero _).2 h_lt_hyp_894
    have hcomp : Polynomial.aeval z P = Polynomial.aeval
        ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (P.comp (Polynomial.C ρ * Polynomial.X)) := by
      rw [Polynomial.aeval_comp]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero, sub_zero]
      rw [mul_div_cancel₀ _ hι]
    have hg := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ (P.comp (Polynomial.C ρ * Polynomial.X))
    rw [← hcomp] at hg
    have h_step_hyp_40776 : (P.comp (Polynomial.C ρ * Polynomial.X)).coeff n1 = P.coeff n1 * ρ ^ n1 :=
      Polynomial.comp_C_mul_X_coeff
    have hmem : n1 ∈ (P.comp (Polynomial.C ρ * Polynomial.X)).support := by
      rw [Polynomial.mem_support_iff, h_step_hyp_40776]
      exact mul_ne_zero hc1 (pow_ne_zero _ h_lt_hyp_894)
    have hle := Finset.le_sup (f := fun n =>
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ((P.comp (Polynomial.C ρ * Polynomial.X)).coeff n))) hmem
    rw [← hg] at hle
    simp only [h_step_hyp_40776] at hle
    rw [polynomial_rings_eq_lem_1610 ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem) (matrix_linear_eq_lem_1488 (Polynomial.aeval z P)),
      log_norm_eq_of_prime_lem_14 matrix_linear_eq_lem_1488 hlg (mul_ne_zero hc1 (pow_ne_zero _ h_lt_hyp_894)),
      abs_iff_lem_192] at hle
    rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hc1)
      (pow_ne_zero _ (norm_ne_zero_iff.2 h_lt_hyp_894)), Real.log_pow] at hle
    exact hle

theorem log_norm_le_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : ComplexAnalyticNs64 l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {η : F} (hη : η ≠ 0)
    {c : PadicAlgCl p} (hc : c ≠ 0)
    (h : ∀ ρ, ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 ρ → H.v 0 ρ η ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F c)) :
    matrixLinearDef_900 (W η) ≤ Real.log ‖c‖ := by
  apply polynomial_rings_le_of_prime_lem_2 hG hη
  intro ρ hρ
  have h1 := h ρ hρ
  rw [log_norm_eq_of_prime_lem_14 (H.real 0 ρ) (H.norm 0 ρ) hc,
    polynomial_rings_eq_lem_1610 ((Valuation.ne_zero_iff _).2 hη) (H.real 0 ρ η),
    abs_iff_lem_192] at h1
  exact h1

theorem polynomial_rings_prop_lem_678 {p : ℕ} {F : Type} [Field F] {u w' : Valuation F Γ} {δ : F → F}
    (hu : ConvexMeasureNs14 p u δ) (h : ∀ g, proj (u g) = w' g) : ConvexMeasureNs14 p w' δ := by
  refine ⟨fun g k => ?_, fun g k => ?_, ?_⟩
  · simp only [← h]
    rw [← mono_abs_eq_lem.map_max, ← map_mul]
    exact mono_abs_eq_lem (hu.add g k)
  · simp only [← h]
    rw [← map_mul, ← map_mul]
    exact mono_abs_eq_lem (hu.mul g k)
  · simp only [← h]
    rw [← map_mul]
    exact mono_abs_eq_lem hu.prime

theorem polynomial_rings_mem_of_poly_log_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, matrixLinearDef_900 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {z η : F} (h_ne_zero_hyp_186 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      u (Polynomial.aeval z P) = polynomialRingsDef_634 (Real.log ‖P.coeff n1‖))
    (hz : u z ≤ 1) (hη : u η < 1) : ∀ g ∈ core_arithmetic_eq_lem_236 z (0 : PadicAlgCl p) η, u g ≤ 1 := by
  rintro g ⟨A, B, hA, hB, hB0, rfl⟩
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro t ht
    rw [← map_one u, ← map_one (algebraMap (PadicAlgCl p) F)]
    exact polynomial_rings_le_of_log_prime_lem_4 matrix_linear_eq_lem_1488 hlg (by rwa [norm_one])
  have he : ∀ m : Fin 3 →₀ ℕ,
      ∏ i, (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) i ^ m i =
        z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, zero_div]
  have matrix_linear_eq_zero_lem_1192 : ∀ m : Fin 3 →₀ ℕ, ∏ i, (![z, 0, 0] : Fin 3 → F) i ^ m i =
      z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have h0 : u ((0 : F) ^ 0) ≤ 1 ∧ ∀ k : ℕ, u ((0 : F) ^ k) ≤ 1 := by
    refine ⟨by simp, fun k => ?_⟩
    rw [map_pow]
    exact pow_le_one' (by rw [map_zero]; exact zero_le) k
  have hA1 : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) ≤ 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Valuation.map_sum_le
    intro m _
    rw [he, map_mul, map_mul, map_mul]
    exact mul_le_one' (hc1 _ (hA m))
      (mul_le_one' (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _))
        (by rw [map_pow]; exact pow_le_one' hη.le _))
  set B' : Polynomial (PadicAlgCl p) :=
    MvPolynomial.aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) B with hB'
  have h_step_hyp_42790 : Polynomial.aeval z B' = MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B := by
    rw [hB', MvPolynomial.comp_aeval_apply]
    have hf : (fun i => Polynomial.aeval z
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = ![z, 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have h_le_hyp_490 : B'.coeff 0 = B.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hB',
      MvPolynomial.comp_aeval_apply]
    have h_step_hyp_49946 : (fun i => Polynomial.aeval (0 : PadicAlgCl p)
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = 0 := by
      funext i
      fin_cases i <;> simp
    rw [h_step_hyp_49946, MvPolynomial.aeval_zero]
    rfl
  have h_step_hyp_62996 : 0 ∈ B'.support := by
    rw [Polynomial.mem_support_iff, h_le_hyp_490]
    exact norm_ne_zero_iff.1 (by rw [hB0]; exact one_ne_zero)
  have h_eq_hyp_4780 : 1 ≤ u (MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by
    rw [← h_step_hyp_42790]
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image B'.support (fun n => ‖B'.coeff n‖) ⟨0, h_step_hyp_62996⟩
    rw [h_ne_zero_hyp_186 B' n1 hn1 hmax, ← polynomial_rings_ne_zero_lem_48, abs_iff_lem_192]
    apply Real.log_nonneg
    have := hmax 0 h_step_hyp_62996
    rw [h_le_hyp_490, hB0] at this
    exact this
  have hdiff : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
      MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) < 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m _
    rw [← mul_sub, he, matrix_linear_eq_zero_lem_1192]
    have hfac : z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 - z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 =
        z ^ m 0 * (0 : F) ^ m 1 * (η ^ m 2 - (0 : F) ^ m 2) := by ring
    rw [hfac, map_mul, map_mul, map_mul]
    have hlast : u (η ^ m 2 - (0 : F) ^ m 2) < 1 := by
      by_cases hm : m 2 = 0
      · rw [hm, pow_zero, pow_zero, sub_self, map_zero]
        exact zero_lt_one
      · rw [zero_pow hm, sub_zero, map_pow]
        exact pow_lt_one' hη hm
    have h_step_hyp_48874 : u (z ^ m 0) * u ((0 : F) ^ m 1) ≤ 1 :=
      mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _)
    have core_arithmetic_prop_lem_2620 : u (z ^ m 0) * u ((0 : F) ^ m 1) * u (η ^ m 2 - (0 : F) ^ m 2) < 1 :=
      (mul_le_mul' h_step_hyp_48874 le_rfl).trans_lt (by rw [one_mul]; exact hlast)
    exact (mul_le_mul' (hc1 _ (hB m)) le_rfl).trans_lt (by rw [one_mul]; exact core_arithmetic_prop_lem_2620)
  have hBe : 1 ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) := by
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B =
        MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B +
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
            MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hdiff.trans_le h_eq_hyp_4780)]
    exact h_eq_hyp_4780
  have h_exists_hyp_30 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B ≠ 0 := by
    intro h_deriv_hyp_28
    rw [h_deriv_hyp_28, map_zero] at hBe
    exact absurd hBe (not_le.2 zero_lt_one)
  calc u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B)
      ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) *
          u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) :=
        le_mul_of_one_le_right' hBe
    _ = u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) := by
        rw [← map_mul, div_mul_cancel₀ _ h_exists_hyp_30]
    _ ≤ 1 := hA1


theorem polynomial_rings_prop_of_prime_lem_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)} {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w) (hU : IsLogSuppCoeffExistsPred) :
    ∀ d, ∃ φ : F, ∀ g, polynomial_rings_lt_lem_158 w (primeDef_24 h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 d g - (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).δ 0 g - φ * D g) ≤
      polynomial_rings_lt_lem_158 w (p : F) * polynomial_rings_lt_lem_158 w g := by
  intro d
  have hBt := norm_ne_zero_of_prime_lem_12 h.det_eq_lem_342 h.matrix_linear_mem_of_mvpoly_poly_lem_134
  have h_step_hyp_35400 := hBt.2.1 (rep (mvpoly_poly_eq_lem p)) (prime_norm_eq_lem_2 _)
  have hDz : D (X / Y - algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p))) ≠ 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact hBt.2.2
  have h_le_hyp_5934 := polynomial_rings_prop_of_prime_lem h
  have hE := polynomial_rings_prop_of_prime_lem_58 h
  have hG := (h.prop_fld_1200 (mvpoly_poly_eq_lem p)).1
  have h_prod_ne_zero_hyp_6 : ∀ g, polynomial_rings_lt_lem_158 w g = proj (w (some (some (mvpoly_poly_eq_lem p))) g) := fun g => rfl
  have matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (polynomial_rings_lt_lem_158 w g) = 0 := h_le_hyp_5934.2.1
  have h_eq_hyp_1132 := log_norm_eq_of_prime_lem_28 hG (h_le_hyp_5934.2.2.2.2 _)
  have hlg : ∀ t : PadicAlgCl p, matrixLinearDef_900 (polynomial_rings_lt_lem_158 w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro t
    rw [h_prod_ne_zero_hyp_6, polynomial_rings_eq_zero_lem_520, h_eq_hyp_1132]
  have hz := h_step_hyp_35400.free
  have h_step_hyp_46626 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      polynomial_rings_lt_lem_158 w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p))) P) =
        polynomialRingsDef_634 (Real.log ‖P.coeff n1‖) := by
    intro P n1 hn1 hmax
    have hP : P ≠ 0 := by
      rintro rfl
      simp at hn1
    have coeff_ne_zero_of_val_lem : Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p))) P ≠ 0 :=
      fun h0 => hz ⟨P, hP, h0⟩
    rw [polynomial_rings_eq_lem_1610 ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem) (matrix_linear_eq_lem_1488 _), h_prod_ne_zero_hyp_6, polynomial_rings_eq_zero_lem_520,
      poly_log_eq_of_prime_lem hG hz P n1 hn1 hmax]
  have h_step_hyp_43754 : ∀ P : Polynomial (PadicAlgCl p),
      polynomial_rings_lt_lem_158 w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p))) P) =
        P.support.sup fun n => polynomial_rings_lt_lem_158 w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
    intro P
    by_cases hP : P = 0
    · subst hP
      simp only [map_zero, Polynomial.support_zero, Finset.sup_empty]
      exact le_antisymm zero_le bot_le
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖)
      (Polynomial.support_nonempty.2 hP)
    rw [h_step_hyp_46626 P n1 hn1 hmax]
    have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
    apply le_antisymm
    · rw [← log_norm_eq_of_prime_lem_14 matrix_linear_eq_lem_1488 hlg hc1]
      exact Finset.le_sup (f := fun n => polynomial_rings_lt_lem_158 w (algebraMap (PadicAlgCl p) F (P.coeff n))) hn1
    · apply Finset.sup_le
      intro n hn
      rw [← log_norm_eq_of_prime_lem_14 matrix_linear_eq_lem_1488 hlg hc1]
      exact polynomial_rings_le_of_log_prime_lem_4 matrix_linear_eq_lem_1488 hlg (hmax n hn)
  have matrix_linear_eq_lem_13028 : polynomial_rings_lt_lem_158 w (X / Y - algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p))) ≤ 1 := by
    have h1 := h_step_hyp_46626 Polynomial.X 1 (by rw [Polynomial.support_X]; exact Finset.mem_singleton_self 1)
      (by
        intro n hn
        rw [Polynomial.support_X, Finset.mem_singleton] at hn
        rw [hn])
    rw [Polynomial.aeval_X, Polynomial.coeff_X_one, norm_one, Real.log_one,
      polynomial_rings_ne_zero_lem_48] at h1
    exact h1.le
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.matrix_linear_mem_of_mvpoly_poly_lem_134
    rw [norm_zero] at this
    linarith
  have h_le_hyp_8708 := h.det_eq_lem_342.prod
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at h_le_hyp_8708
  have IsConvexMeasureExistsPred82 : Z ≠ 0 := by
    rintro rfl
    simp at h_le_hyp_8708
  have h_step_hyp_37582 : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).2 hα0
  have h_lt_hyp_1032 : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero IsConvexMeasureExistsPred82 h_step_hyp_37582
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have h_eq_hyp_322 : X / Y * (Z / algebraMap (PadicAlgCl p) F α) *
      (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
    have hs := h.det_eq_lem_342.sum
    have hX : X ≠ 0 := by
      rintro rfl
      simp at h_le_hyp_8708
    have hZ' : Z = (X * Y)⁻¹ := eq_inv_of_mul_eq_one_right h_le_hyp_8708
    have h1 : 1 - Z / algebraMap (PadicAlgCl p) F α = (X + Y) / algebraMap (PadicAlgCl p) F α := by
      rw [eq_div_iff h_step_hyp_37582, sub_mul, div_mul_cancel₀ _ h_step_hyp_37582, one_mul]
      linear_combination -hs
    have h2 : 1 + X / Y = (X + Y) / Y := by
      rw [one_add_div hY, add_comm]
    rw [h1, h2, hZ', map_pow, map_inv₀]
    field_simp
  have core_arithmetic_eq_lem_15176 : ∀ ρ, ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 ρ →
      (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) ≤
        (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) := by
    intro ρ hρ
    have h_step_hyp_17744 := (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).real 0 ρ
    have h_le_hyp_5274 := (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).norm 0 ρ
    have h_lt_hyp_894 : ρ ≠ 0 := hρ.2.1
    have h1 := (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).matrix_linear_dvd_of_ideal_prime_lem 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have h_le_hyp_10960 : (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h_lt_hyp_894)
    rw [map_div₀, div_eq_one_iff_eq h_le_hyp_10960] at h1
    have h_log_height_finrank_le_hyp : (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ (X / Y - algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p))) < 1 := by
      rw [h1, log_norm_eq_of_prime_lem_14 h_step_hyp_17744 h_le_hyp_5274 h_lt_hyp_894, ← polynomial_rings_ne_zero_lem_48, polynomial_rings_iff_lem_528]
      exact Real.log_neg (norm_pos_iff.2 h_lt_hyp_894) hρ.2.2.1
    have ha0 : rep (mvpoly_poly_eq_lem p) ≠ 0 := norm_ne_zero_iff.1 (by rw [prime_norm_eq_lem_2]; exact one_ne_zero)
    have polynomial_rings_lt_lem_106 : (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ (algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p))) = 1 := by
      rw [log_norm_eq_of_prime_lem_14 h_step_hyp_17744 h_le_hyp_5274 ha0, prime_norm_eq_lem_2, Real.log_one, polynomial_rings_ne_zero_lem_48]
    have hs : (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ (X / Y) = 1 := by
      have h3 := Valuation.map_add_eq_of_lt_right ((CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p)))
        (y := algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p))) (by rw [polynomial_rings_lt_lem_106]; exact h_log_height_finrank_le_hyp)
      rw [sub_add_cancel, polynomial_rings_lt_lem_106] at h3
      exact h3
    have h_mem_hyp_140 : (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) < 1 :=
      (h.prop_fld_2114 (mvpoly_poly_eq_lem p)).small 0 ρ hρ
    have h_step_hyp_5524 : (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ (1 - Z / algebraMap (PadicAlgCl p) F α) = 1 :=
      Valuation.map_one_sub_of_lt _ h_mem_hyp_140
    have h1s : (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ (1 + X / Y) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_one]) hs.le)
    have hk := congrArg (⇑((CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).v 0 ρ)) h_eq_hyp_322
    rw [map_mul, map_mul, map_pow, hs, h_step_hyp_5524, one_pow, one_mul, mul_one, map_mul, map_pow] at hk
    rw [hk]
    refine (mul_le_of_le_one_right' ?_).trans (le_of_eq ?_)
    · rw [map_pow]
      exact pow_le_one' h1s 2
    · rw [map_pow (algebraMap (PadicAlgCl p) F)]
  have h_val_hyp_40 : polynomial_rings_lt_lem_158 w (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 := log_norm_le_of_prime_lem hG h_lt_hyp_1032 hc0 core_arithmetic_eq_lem_15176
    rw [polynomial_rings_eq_lem_1610 ((Valuation.ne_zero_iff _).2 h_lt_hyp_1032) (matrix_linear_eq_lem_1488 _), h_prod_ne_zero_hyp_6, polynomial_rings_eq_zero_lem_520,
      ← polynomial_rings_ne_zero_lem_48, polynomial_rings_iff_lem_528]
    refine polynomial_rings_eq_of_mvpoly_poly_lem_560.trans_lt ?_
    apply Real.log_neg (norm_pos_iff.2 hc0)
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h.matrix_linear_mem_of_mvpoly_poly_lem_134) (by norm_num)
  have h_step_hyp_27034 : ∀ d' g, proj (w d' g) = polynomial_rings_lt_lem_158 w g := by
    intro d' g
    by_cases hg : g = 0
    · subst hg
      simp
    rw [polynomial_rings_exists_lem_198 ((Valuation.ne_zero_iff _).2 hg), hE d' g,
      ← polynomial_rings_eq_lem_1610 ((Valuation.ne_zero_iff _).2 hg) (matrix_linear_eq_lem_1488 g)]
  have h_step_hyp_21544 : ConvexMeasureNs14 p (polynomial_rings_lt_lem_158 w) (primeDef_24 h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 d) := by
    rcases d with _ | _ | q
    · exact polynomial_rings_prop_lem_678 h.matrix_linear_prop_of_analytic_matrix_lem.2.1 (h_step_hyp_27034 none)
    · exact polynomial_rings_prop_lem_678 h.val_fld_2962.2.1 (h_step_hyp_27034 (some none))
    · exact polynomial_rings_prop_lem_678 (h.prop_fld_1200 q).2.1 (h_step_hyp_27034 (some (some q)))
  have h_step_hyp_48690 : ∀ t : PadicAlgCl p, (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).δ 0 (algebraMap (PadicAlgCl p) F t) =
      primeDef_24 h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 d (algebraMap (PadicAlgCl p) F t) := by
    intro t
    rcases d with _ | _ | q
    · exact ((CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).IsAbelianHeightsLePred24 0 t).trans (h_step_hyp_9940.IsAbelianHeightsLePred24 0 t).symm
    · exact ((CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).IsAbelianHeightsLePred24 0 t).trans (h_step_hyp_18088.IsAbelianHeightsLePred24 0 t).symm
    · exact ((CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).IsAbelianHeightsLePred24 0 t).trans ((CoreArithmeticNs3214 q).IsAbelianHeightsLePred24 0 t).symm
  exact hU p F D _ _ _ (polynomial_rings_lt_lem_158 w) ((CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).δ 0) (primeDef_24 h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 d) h_step_hyp_35400 (h.prop_fld_2024 (mvpoly_poly_eq_lem p)) hDz
    matrix_linear_eq_lem_1488 hlg h_step_hyp_43754 (polynomial_rings_mem_of_poly_log_lem matrix_linear_eq_lem_1488 hlg h_step_hyp_46626 matrix_linear_eq_lem_13028 h_val_hyp_40) h_le_hyp_5934.2.2.2.1 h_step_hyp_21544 h_step_hyp_48690

theorem polynomial_rings_iff_lem_428 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (matrixLinearDef_1582 : IsPolynomialRingsIffPred48 a = 0)
    (IsNormAbsLtPred : IsPolynomialRingsIffPred48 b = 0) : a ≤ b ↔ matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [IsPolynomialRingsIffPred48, matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at matrixLinearDef_1582 IsNormAbsLtPred ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [matrixLinearDef_1582, IsNormAbsLtPred]⟩

theorem polynomial_rings_iff_lem_88 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (matrixLinearDef_1582 : IsPolynomialRingsIffPred48 a = 0)
    (IsNormAbsLtPred : IsPolynomialRingsIffPred48 b = 0) : a < b ↔ matrixLinearDef_900 a < matrixLinearDef_900 b := by
  rw [← not_le, ← not_le, polynomial_rings_iff_lem_428 b a hb ha IsNormAbsLtPred matrixLinearDef_1582]

theorem polynomial_rings_ne_zero_lem_238 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  constructor <;> simp [matrixLinearDef_900, IsPolynomialRingsIffPred48, ← WithZero.coe_one, WithZero.unzero_coe]

theorem polynomial_rings_ne_zero_lem_54 (γ : Γ) (h : γ ≠ 0) :
    matrixLinearDef_900 (proj γ) = matrixLinearDef_900 γ ∧ IsPolynomialRingsIffPred48 (proj γ) = 0 ∧ proj γ ≠ 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, schemesCurvesDef_786, matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.unzero_coe]

theorem norm_lt_of_prime_lem_22 {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have h_ne_zero_hyp_608 : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have val_fld_1682 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h_ne_zero_hyp_608 (max_lt hA one_pos)
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero core_arithmetic_le_lem_1142)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem abs_lt_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : ComplexAnalyticNs64 l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : PadicAlgCl p, ConvexMeasureNs1540 0 0 σ ∧ |matrixLinearDef_900 (H.v 0 σ f) - matrixLinearDef_900 (w f)| < ε := by
  obtain ⟨r, hr1, hr⟩ := hw.2 f hf
  set m : ℝ := (IsPolynomialRingsIffPred48 (w f) : ℝ) with hm
  have hδ : 0 < ε / (|m| + 1) := by positivity
  obtain ⟨σ, h_step_hyp_40506, h_step_hyp_22900⟩ := norm_lt_of_prime_lem_22 (p := p) (max r (Real.exp (-(ε / (|m| + 1)))))
    (max_lt hr1 (by
      have h5 := Real.exp_lt_exp.mpr (show -(ε / (|m| + 1)) < 0 by linarith)
      simpa using h5))
  have h_lt_hyp_774 : 0 < ‖σ‖ :=
    lt_of_le_of_lt (Real.exp_pos _).le (lt_of_le_of_lt (le_max_right _ _) h_step_hyp_40506)
  have h_le_hyp_11494 : σ ≠ 0 := norm_pos_iff.mp h_lt_hyp_774
  have hadm : ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 σ := ⟨Or.inr rfl, h_le_hyp_11494, h_step_hyp_22900, by simpa using h_lt_hyp_774⟩
  refine ⟨σ, hadm, ?_⟩
  have h1 := hr σ hadm (by simpa using lt_of_le_of_lt (le_max_left _ _) h_step_hyp_40506)
  simp only [↓reduceIte] at h1
  rw [h1]
  have h_log_le_hyp_998 : Real.log ‖σ‖ < 0 := Real.log_neg h_lt_hyp_774 h_step_hyp_22900
  have h_log_hyp_282 : -(ε / (|m| + 1)) < Real.log ‖σ‖ := by
    rw [Real.lt_log_iff_exp_lt h_lt_hyp_774]
    exact lt_of_le_of_lt (le_max_right _ _) h_step_hyp_40506
  have key : |m * Real.log ‖σ‖| < ε := by
    rw [abs_mul, abs_of_neg h_log_le_hyp_998]
    have h2 : |m| * -Real.log ‖σ‖ ≤ |m| * (ε / (|m| + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m)
    have h3 : |m| * (ε / (|m| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg m]
    linarith
  have h4 : matrixLinearDef_900 (w f) + m * Real.log ‖σ‖ - matrixLinearDef_900 (w f) = m * Real.log ‖σ‖ := by ring
  rw [h4]
  exact key

theorem polynomial_rings_le_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : ComplexAnalyticNs64 l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, ConvexMeasureNs1540 0 0 σ → matrixLinearDef_900 (H.v 0 σ f) ≤ L) : matrixLinearDef_900 (w f) ≤ L := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := abs_lt_of_prime_lem_2 H w hw f hf (matrixLinearDef_900 (w f) - L) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.1]

theorem polynomial_rings_le_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : ComplexAnalyticNs64 l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, ConvexMeasureNs1540 0 0 σ → L ≤ matrixLinearDef_900 (H.v 0 σ f)) : L ≤ matrixLinearDef_900 (w f) := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := abs_lt_of_prime_lem_2 H w hw f hf (L - matrixLinearDef_900 (w f)) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.2]

theorem polynomial_rings_iff_lem_392 (γ : Γ) (h0 : γ ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = 0) :
    (γ ≤ 1 ↔ matrixLinearDef_900 γ ≤ 0) ∧ (γ < 1 ↔ matrixLinearDef_900 γ < 0) ∧ (1 ≤ γ ↔ 0 ≤ matrixLinearDef_900 γ) := by
  obtain ⟨l1, matrix_linear_le_lem_2040⟩ := polynomial_rings_ne_zero_lem_238
  refine ⟨?_, ?_, ?_⟩
  · rw [polynomial_rings_iff_lem_428 γ 1 h0 one_ne_zero ho matrix_linear_le_lem_2040, l1]
  · rw [polynomial_rings_iff_lem_88 γ 1 h0 one_ne_zero ho matrix_linear_le_lem_2040, l1]
  · rw [polynomial_rings_iff_lem_428 1 γ one_ne_zero h0 matrix_linear_le_lem_2040 ho, l1]

theorem polynomial_rings_lt_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : ComplexAnalyticNs64 l D z 0) (σ : PadicAlgCl p)
    (hσ : ConvexMeasureNs1540 0 0 σ) : H.v 0 σ z < 1 := by
  have hg := H.matrix_linear_dvd_of_ideal_prime_lem 0 σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one] at hg
  have h_le_hyp_11494 : algebraMap (PadicAlgCl p) F σ ≠ 0 := (map_ne_zero _).mpr hσ.2.1
  have abs_sum_le_lem_246 : H.v 0 σ (algebraMap (PadicAlgCl p) F σ) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_le_hyp_11494
  rw [map_div₀, div_eq_one_iff_eq abs_sum_le_lem_246] at hg
  rw [hg, (polynomial_rings_iff_lem_392 _ abs_sum_le_lem_246 (H.real 0 σ _)).2.1, H.norm]
  exact Real.log_neg (norm_pos_iff.mpr hσ.2.1) hσ.2.2.1

theorem prod_le_lem_228 {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hf : ∀ i, V (f i) ≤ 1) (j : Fin 3) (hj : V (f j) ≤ B) (m : Fin 3 →₀ ℕ) (hm : m j ≠ 0) :
    V (∏ i, f i ^ m i) ≤ B := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  calc V (f j ^ m j) * ∏ i ∈ Finset.univ.erase j, V (f i ^ m i) ≤ V (f j) * 1 := by
        apply mul_le_mul'
        · rw [map_pow, hk, pow_succ]
          calc V (f j) ^ k * V (f j) ≤ 1 * V (f j) :=
                mul_le_mul' (pow_le_one' (hf j) k) le_rfl
            _ = V (f j) := one_mul _
        · apply Finset.prod_le_one
          intro i _
          rw [map_pow]
          exact pow_le_one' (hf i) _
    _ = V (f j) := mul_one _
    _ ≤ B := hj

theorem prod_le_lem_166 {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hB : B ≤ 1) (hf : ∀ i, V (f i) ≤ B) (m : Fin 3 →₀ ℕ) :
    V (∏ i, f i ^ m i - ∏ i, (fun _ => (0 : F)) i ^ m i) ≤ B := by
  by_cases hm : m = 0
  · subst hm
    simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hm (Finsupp.ext hc)
    have h0 : ∏ i, (fun _ => (0 : F)) i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [h0, sub_zero]
    exact prod_le_lem_228 V f B (fun i => (hf i).trans hB) j (hf j) m hj

theorem prod_le_lem_184 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (hx : V x ≤ 1)
    (hy : V y ≤ 1) (m : Fin 3 →₀ ℕ) :
    V (∏ i, ![x, 0, y] i ^ m i - ∏ i, ![x, 0, 0] i ^ m i) ≤ V y := by
  by_cases hm : m 2 = 0
  · have h1 : ∏ i, ![x, 0, y] i ^ m i = ∏ i, ![x, 0, (0 : F)] i ^ m i := by
      simp [Fin.prod_univ_three, hm]
    rw [h1, sub_self, map_zero]
    exact zero_le
  · have h0 : ∏ i, ![x, 0, (0 : F)] i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [hm])
    rw [h0, sub_zero]
    refine prod_le_lem_228 V _ _ ?_ 2 (by simp) m hm
    intro i
    fin_cases i <;> simp [hx, hy]

theorem mvpoly_poly_le_lem_248 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (V : Valuation F Γ)
    (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (f f' : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (B : Γ) (hB : ∀ m : Fin 3 →₀ ℕ, V (∏ i, f i ^ m i - ∏ i, f' i ^ m i) ≤ B) :
    V (MvPolynomial.aeval f M - MvPolynomial.aeval f' M) ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply V.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * B := mul_le_mul' (hc _ (hM m)) (hB m)
    _ = B := one_mul B

theorem polynomial_rings_eq_of_prime_lem_52 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y Z : F} (ht : CoreArithmeticNs1322 D α X Y Z) (hα : α ≠ 0) :
    Z / algebraMap (PadicAlgCl p) F α * (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 * (X / Y) =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα
  have hp := ht.prod
  have hs := ht.sum
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hp
  rw [map_pow, map_inv₀]
  set A := algebraMap (PadicAlgCl p) F α
  have h1 : 1 - Z / A = (X + Y) / A := by
    field_simp
    linear_combination -hs
  rw [h1]
  field_simp
  linear_combination (X + Y) ^ 2 * hp

theorem polynomial_rings_prop_of_prime_lem_46 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)} {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w) :
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      polynomial_rings_lt_lem_158 w (g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P - 1) < 1 := by
  intro g hg
  have polynomial_rings_lt_lem_106 : ‖rep (mvpoly_poly_eq_lem p)‖ = 1 := prime_norm_eq_lem_2 _
  have h_supp_mem_hyp_54 : Transcendental (PadicAlgCl p) (X / Y - algebraMap (PadicAlgCl p) F (rep (mvpoly_poly_eq_lem p))) :=
    ((norm_ne_zero_of_prime_lem_12 h.det_eq_lem_342 h.matrix_linear_mem_of_mvpoly_poly_lem_134).2.1 _ polynomial_rings_lt_lem_106).free
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.matrix_linear_mem_of_mvpoly_poly_lem_134
    simp at this
    linarith
  have he := polynomial_rings_eq_of_prime_lem_52 h.det_eq_lem_342 hα0
  have h_val_hyp_118 := fun σ (hσ : ConvexMeasureNs1540 0 0 σ) => (h.prop_fld_2114 (mvpoly_poly_eq_lem p)).small 0 σ hσ
  have hG : (CoreArithmeticNs3214 (mvpoly_poly_eq_lem p)).Germ true (w (some (some (mvpoly_poly_eq_lem p)))) := (h.prop_fld_1200 (mvpoly_poly_eq_lem p)).1
  have h_step_hyp_9952 := h.prop_fld_2024 (mvpoly_poly_eq_lem p) g hg
  have hXY : X / Y ≠ 0 := by
    have hp := h.det_eq_lem_342.prod
    intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0 <;> simp [h0] at hp
  set a : PadicAlgCl p := rep (mvpoly_poly_eq_lem p) with ha
  set matrix_linear_mem_lem_1776 := X / Y - algebraMap (PadicAlgCl p) F a with matrix_linear_eq_lem_13028
  set η := Z / algebraMap (PadicAlgCl p) F α with hη
  set H := CoreArithmeticNs3214 (mvpoly_poly_eq_lem p) with hH
  set abelianHeightsDef_260 := w (some (some (mvpoly_poly_eq_lem p))) with hw1
  have hW : ∀ f, polynomial_rings_lt_lem_158 w f = proj (abelianHeightsDef_260 f) := fun f => rfl
  have h_ne_zero_hyp_46 : ∀ f, f ≠ 0 → (polynomial_rings_lt_lem_158 w f ≤ 1 ↔ matrixLinearDef_900 (abelianHeightsDef_260 f) ≤ 0) ∧ (polynomial_rings_lt_lem_158 w f < 1 ↔ matrixLinearDef_900 (abelianHeightsDef_260 f) < 0) ∧
      (1 ≤ polynomial_rings_lt_lem_158 w f ↔ 0 ≤ matrixLinearDef_900 (abelianHeightsDef_260 f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := polynomial_rings_ne_zero_lem_54 _ ((Valuation.ne_zero_iff _).mpr hf)
    rw [hW, ← h1]
    exact polynomial_rings_iff_lem_392 _ h3 h2
  have h_ne_zero_hyp_1488 : ∀ σ f, f ≠ 0 → (H.v 0 σ f ≤ 1 ↔ matrixLinearDef_900 (H.v 0 σ f) ≤ 0) ∧
      (H.v 0 σ f < 1 ↔ matrixLinearDef_900 (H.v 0 σ f) < 0) ∧ (1 ≤ H.v 0 σ f ↔ 0 ≤ matrixLinearDef_900 (H.v 0 σ f)) :=
    fun σ f hf => polynomial_rings_iff_lem_392 _ ((Valuation.ne_zero_iff _).mpr hf) (H.real 0 σ f)
  have hle : ∀ f, (∀ σ, ConvexMeasureNs1540 0 0 σ → H.v 0 σ f ≤ 1) → polynomial_rings_lt_lem_158 w f ≤ 1 := by
    intro f hf
    by_cases h0 : f = 0
    · simp [h0]
    rw [(h_ne_zero_hyp_46 f h0).1]
    exact polynomial_rings_le_of_prime_lem_6 H abelianHeightsDef_260 hG f h0 0 (fun σ hσ => ((h_ne_zero_hyp_1488 σ f h0).1).mp (hf σ hσ))
  have IsSumExistsPred28 : ∀ f, f ≠ 0 → (∀ σ, ConvexMeasureNs1540 0 0 σ → 1 ≤ H.v 0 σ f) → 1 ≤ polynomial_rings_lt_lem_158 w f := by
    intro f h0 hf
    rw [(h_ne_zero_hyp_46 f h0).2.2]
    exact polynomial_rings_le_of_prime_lem H abelianHeightsDef_260 hG f h0 0 (fun σ hσ => ((h_ne_zero_hyp_1488 σ f h0).2.2).mp (hf σ hσ))
  have hlt : ∀ f, f ≠ 0 → polynomial_rings_lt_lem_158 w f < 1 → ∃ σ, ConvexMeasureNs1540 0 0 σ ∧ H.v 0 σ f < 1 := by
    intro f h0 hf
    rw [(h_ne_zero_hyp_46 f h0).2.1] at hf
    obtain ⟨σ, hσ, h1⟩ := abs_lt_of_prime_lem_2 H abelianHeightsDef_260 hG f h0 (-(matrixLinearDef_900 (abelianHeightsDef_260 f))) (by linarith)
    refine ⟨σ, hσ, (h_ne_zero_hyp_1488 σ f h0).2.1.mpr ?_⟩
    rw [abs_lt] at h1
    linarith [h1.2]
  have hvc : ∀ σ, ConvexMeasureNs1540 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro σ hσ t ht
    by_cases t0 : t = 0
    · simp [t0]
    rw [(h_ne_zero_hyp_1488 σ _ ((map_ne_zero _).mpr t0)).1, H.norm]
    exact Real.log_nonpos (norm_nonneg t) ht
  have h_step_hyp_38682 : ∀ σ, ConvexMeasureNs1540 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ = 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro σ hσ t ht
    have t0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    apply le_antisymm (hvc σ hσ t ht.le)
    rw [(h_ne_zero_hyp_1488 σ _ ((map_ne_zero _).mpr t0)).2.2, H.norm, ht, Real.log_one]
  have h_cont_hyp_88 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → polynomial_rings_lt_lem_158 w (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => hle _ (fun σ hσ => hvc σ hσ t ht)
  have h_step_hyp_41034 : ∀ t : PadicAlgCl p, ‖t‖ < 1 → polynomial_rings_lt_lem_158 w (algebraMap (PadicAlgCl p) F t) < 1 := by
    intro t ht
    by_cases t0 : t = 0
    · simp [t0]
    have ne : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr t0
    rw [(h_ne_zero_hyp_46 _ ne).2.1]
    have h1 := polynomial_rings_le_of_prime_lem_6 H abelianHeightsDef_260 hG _ ne (Real.log ‖t‖) (fun σ hσ => by rw [H.norm])
    linarith [Real.log_neg (norm_pos_iff.mpr t0) ht]
  have h_step_hyp_30824 : ∀ σ, ConvexMeasureNs1540 0 0 σ → H.v 0 σ matrix_linear_mem_lem_1776 < 1 := polynomial_rings_lt_of_prime_lem_8 H
  have h_step_hyp_59616 : polynomial_rings_lt_lem_158 w matrix_linear_mem_lem_1776 ≤ 1 := hle _ (fun σ hσ => (h_step_hyp_30824 σ hσ).le)
  have h_le_hyp_12340 : polynomial_rings_lt_lem_158 w η ≤ 1 := hle _ (fun σ hσ => (h_val_hyp_118 σ hσ).le)
  have hvs : ∀ σ, ConvexMeasureNs1540 0 0 σ → H.v 0 σ (X / Y) = 1 := by
    intro σ hσ
    have e : X / Y = matrix_linear_mem_lem_1776 + algebraMap (PadicAlgCl p) F a := by rw [matrix_linear_eq_lem_13028]; ring
    rw [congrArg (fun x => H.v 0 σ x) e,
      Valuation.map_add_eq_of_lt_right _ (by rw [h_step_hyp_38682 σ hσ a polynomial_rings_lt_lem_106]; exact h_step_hyp_30824 σ hσ),
      h_step_hyp_38682 σ hσ a polynomial_rings_lt_lem_106]
  have hWs : polynomial_rings_lt_lem_158 w (X / Y) = 1 :=
    le_antisymm (hle _ (fun σ hσ => (hvs σ hσ).le)) (IsSumExistsPred28 _ hXY (fun σ hσ => (hvs σ hσ).ge))
  obtain ⟨h_step_hyp_7516, h_step_hyp_40506, h_step_hyp_22900⟩ := norm_lt_of_prime_lem_22 (p := p) 0 one_pos
  have h_le_hyp_11494 : ConvexMeasureNs1540 (0 : PadicAlgCl p) 0 h_step_hyp_7516 :=
    ⟨Or.inr rfl, norm_pos_iff.mp h_step_hyp_40506, h_step_hyp_22900, by simpa using h_step_hyp_40506⟩
  have h_lt_hyp_1136 : polynomial_rings_lt_lem_158 w η < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have h_le_hyp_6070 : polynomial_rings_lt_lem_158 w η = 1 := le_antisymm h_le_hyp_12340 hc
    have hc3 : ‖α⁻¹ ^ 3‖ < 1 := by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h.matrix_linear_mem_of_mvpoly_poly_lem_134) (by norm_num)
    have h1 : polynomial_rings_lt_lem_158 w (1 - η) < 1 := by
      have h2 : polynomial_rings_lt_lem_158 w (1 - η) ^ 2 = polynomial_rings_lt_lem_158 w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) *
          polynomial_rings_lt_lem_158 w (1 + X / Y) ^ 2 := by
        have h5 := congrArg (polynomial_rings_lt_lem_158 w) he
        simpa only [map_mul, map_pow, h_le_hyp_6070, hWs, one_mul, mul_one] using h5
      have hr : polynomial_rings_lt_lem_158 w (1 - η) ^ 2 < 1 := by
        rw [h2]
        calc _ ≤ polynomial_rings_lt_lem_158 w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) * 1 :=
              mul_le_mul' le_rfl (pow_le_one' (le_trans (Valuation.map_add _ _ _)
                (max_le (by simp) hWs.le)) 2)
          _ < 1 := by rw [mul_one]; exact h_step_hyp_41034 _ hc3
      by_contra h3
      rw [not_lt] at h3
      exact absurd hr (not_lt.mpr (one_le_pow_of_one_le' h3 2))
    have coeff_ne_zero_of_val_lem : 1 - η ≠ 0 := by
      intro h0
      have h4 := h_val_hyp_118 h_step_hyp_7516 h_le_hyp_11494
      rw [show η = 1 by linear_combination -h0, map_one] at h4
      exact lt_irrefl _ h4
    obtain ⟨σ, hσ, h2⟩ := hlt _ coeff_ne_zero_of_val_lem h1
    have h3 : H.v 0 σ 1 < 1 := by
      calc H.v 0 σ 1 = H.v 0 σ (η + (1 - η)) := by ring_nf
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (h_val_hyp_118 σ hσ) h2
    rw [map_one] at h3
    exact lt_irrefl _ h3

  have hfv : (![matrix_linear_mem_lem_1776, algebraMap (PadicAlgCl p) F 0 / matrix_linear_mem_lem_1776, η] : Fin 3 → F) = ![matrix_linear_mem_lem_1776, 0, η] := by
    simp
  have h_step_hyp_44340 : ∀ V : Valuation F Γ,
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1) →
      V matrix_linear_mem_lem_1776 ≤ 1 → V η ≤ 1 → ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      V (MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) ≤
        max (V matrix_linear_mem_lem_1776) (V η) := by
    intro V hc hz val_fld_128 M hM
    have h1 := mvpoly_poly_le_lem_248 V hc ![matrix_linear_mem_lem_1776, 0, η] (fun _ => 0) M hM (max (V matrix_linear_mem_lem_1776) (V η))
      (prod_le_lem_166 V _ _ (max_le hz val_fld_128) (by intro i; fin_cases i <;> simp))
    rwa [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq] at h1
  have h_step_hyp_28896 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      ‖M.coeff 0‖ = 1 → polynomial_rings_lt_lem_158 w (MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] M) = 1 := by
    intro M hM h0
    have core_arithmetic_eq_lem_15176 : ∀ σ, ConvexMeasureNs1540 0 0 σ → H.v 0 σ (MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] M) = 1 := by
      intro σ hσ
      have h1 := h_step_hyp_44340 (H.v 0 σ) (hvc σ hσ) (h_step_hyp_30824 σ hσ).le (h_val_hyp_118 σ hσ).le M hM
      rw [← h_step_hyp_38682 σ hσ _ h0]
      apply Valuation.map_eq_of_sub_lt
      rw [h_step_hyp_38682 σ hσ _ h0]
      exact lt_of_le_of_lt h1 (max_lt (h_step_hyp_30824 σ hσ) (h_val_hyp_118 σ hσ))
    have coeff_ne_zero_of_val_lem : MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] M ≠ 0 := by
      intro h_deriv_hyp_28
      have h2 := core_arithmetic_eq_lem_15176 h_step_hyp_7516 h_le_hyp_11494
      rw [h_deriv_hyp_28, map_zero] at h2
      exact zero_ne_one h2
    exact le_antisymm (hle _ (fun σ hσ => (core_arithmetic_eq_lem_15176 σ hσ).le)) (IsSumExistsPred28 _ coeff_ne_zero_of_val_lem (fun σ hσ => (core_arithmetic_eq_lem_15176 σ hσ).ge))
  have h_le_hyp_8260 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      polynomial_rings_lt_lem_158 w (MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] M) ≤ 1 := by
    intro M hM
    have h1 := h_step_hyp_44340 (polynomial_rings_lt_lem_158 w) h_cont_hyp_88 h_step_hyp_59616 h_le_hyp_12340 M hM
    calc polynomial_rings_lt_lem_158 w (MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] M)
        = polynomial_rings_lt_lem_158 w ((MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) +
          algebraMap (PadicAlgCl p) F (M.coeff 0)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (h1.trans (max_le h_step_hyp_59616 h_le_hyp_12340)) (h_cont_hyp_88 _ (hM 0))
  have h_step_hyp_2542 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      polynomial_rings_lt_lem_158 w (MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] M - MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, 0] M) ≤ polynomial_rings_lt_lem_158 w η :=
    fun M hM => mvpoly_poly_le_lem_248 (polynomial_rings_lt_lem_158 w) h_cont_hyp_88 _ _ M hM _ (prod_le_lem_184 (polynomial_rings_lt_lem_158 w) matrix_linear_mem_lem_1776 η h_step_hyp_59616 h_le_hyp_12340)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), Polynomial.aeval (X / Y)
      (MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] M) =
        MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, 0] M := by
    intro M
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval ![Polynomial.X - Polynomial.C a, 0, 0]
      (Polynomial.aeval (R := PadicAlgCl p) (X / Y))) M
    rw [AlgHom.comp_apply] at h1
    have core_arithmetic_eq_lem_15176 : (fun i => Polynomial.aeval (X / Y)
        ((![Polynomial.X - Polynomial.C a, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) =
        ![matrix_linear_mem_lem_1776, 0, 0] := by
      funext i
      fin_cases i <;> simp [matrix_linear_eq_lem_13028]
    rw [h1, core_arithmetic_eq_lem_15176]
  have hcomp : ∀ R : Polynomial (PadicAlgCl p),
      Polynomial.aeval (X / Y) (R.comp (Polynomial.X - Polynomial.C a)) =
        Polynomial.aeval matrix_linear_mem_lem_1776 R := by
    intro R
    rw [Polynomial.aeval_comp]
    simp [matrix_linear_eq_lem_13028]
  obtain ⟨P, Q, -, hP0, h_ne_zero_hyp_604, hu, hu'⟩ := h_step_hyp_9952
  unfold core_arithmetic_eq_lem_236 at hu hu'
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hu
  obtain ⟨A', B', hA', hB', h_deg_ne_hyp, hu'⟩ := hu'
  rw [hfv] at hu hu'
  have hPz : Polynomial.aeval matrix_linear_mem_lem_1776 P ≠ 0 := fun h0 => h_supp_mem_hyp_54 ⟨P, hP0, h0⟩
  have hQz : Polynomial.aeval matrix_linear_mem_lem_1776 Q ≠ 0 := fun h0 => h_supp_mem_hyp_54 ⟨Q, h_ne_zero_hyp_604, h0⟩
  have h_step_hyp_11080 := h_step_hyp_28896 B hB hB0
  have h_eq_hyp_8802 := h_step_hyp_28896 B' hB' h_deg_ne_hyp
  have h_mvpoly_poly_hyp_124 : MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_hyp_11080
    exact zero_ne_one h_step_hyp_11080
  have h_le_hyp_8298 : polynomial_rings_lt_lem_158 w (g * Polynomial.aeval matrix_linear_mem_lem_1776 Q / Polynomial.aeval matrix_linear_mem_lem_1776 P) = 1 := by
    have h1 : polynomial_rings_lt_lem_158 w (g * Polynomial.aeval matrix_linear_mem_lem_1776 Q / Polynomial.aeval matrix_linear_mem_lem_1776 P) ≤ 1 := by
      rw [hu, map_div₀, h_step_hyp_11080, div_one]
      exact h_le_hyp_8260 A hA
    have h2 : polynomial_rings_lt_lem_158 w (Polynomial.aeval matrix_linear_mem_lem_1776 P / (g * Polynomial.aeval matrix_linear_mem_lem_1776 Q)) ≤ 1 := by
      rw [hu', map_div₀, h_eq_hyp_8802, div_one]
      exact h_le_hyp_8260 A' hA'
    have h3 : g * Polynomial.aeval matrix_linear_mem_lem_1776 Q / Polynomial.aeval matrix_linear_mem_lem_1776 P *
        (Polynomial.aeval matrix_linear_mem_lem_1776 P / (g * Polynomial.aeval matrix_linear_mem_lem_1776 Q)) = 1 := by
      field_simp
    have h4 := congrArg (polynomial_rings_lt_lem_158 w) h3
    rw [map_mul, map_one] at h4
    by_contra coeff_ne_zero_of_val_lem
    have h5 : polynomial_rings_lt_lem_158 w (g * Polynomial.aeval matrix_linear_mem_lem_1776 Q / Polynomial.aeval matrix_linear_mem_lem_1776 P) < 1 := lt_of_le_of_ne h1 coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_lem_23628 : polynomial_rings_lt_lem_158 w (g * Polynomial.aeval matrix_linear_mem_lem_1776 Q / Polynomial.aeval matrix_linear_mem_lem_1776 P) *
        polynomial_rings_lt_lem_158 w (Polynomial.aeval matrix_linear_mem_lem_1776 P / (g * Polynomial.aeval matrix_linear_mem_lem_1776 Q)) < 1 :=
      calc _ ≤ polynomial_rings_lt_lem_158 w (g * Polynomial.aeval matrix_linear_mem_lem_1776 Q / Polynomial.aeval matrix_linear_mem_lem_1776 P) * 1 := mul_le_mul' le_rfl h2
        _ < 1 := by rw [mul_one]; exact h5
    rw [h4] at core_arithmetic_eq_lem_23628
    exact lt_irrefl _ core_arithmetic_eq_lem_23628
  have h_step_hyp_45492 : polynomial_rings_lt_lem_158 w (MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] A) = 1 := by
    have h1 : MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] A =
        g * Polynomial.aeval matrix_linear_mem_lem_1776 Q / Polynomial.aeval matrix_linear_mem_lem_1776 P * MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] B := by
      rw [hu]
      field_simp
    rw [h1, map_mul, h_le_hyp_8298, h_step_hyp_11080, one_mul]
  have h_step_hyp_36432 := lt_of_le_of_lt (h_step_hyp_2542 A hA) h_lt_hyp_1136
  have h_log_hyp_276 := lt_of_le_of_lt (h_step_hyp_2542 B hB) h_lt_hyp_1136
  have h_step_hyp_32526 : polynomial_rings_lt_lem_158 w (MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, 0] A) = 1 := by
    rw [← h_step_hyp_45492]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_step_hyp_45492]
    exact h_step_hyp_36432
  have h_step_hyp_33982 : polynomial_rings_lt_lem_158 w (MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, 0] B) = 1 := by
    rw [← h_step_hyp_11080]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_step_hyp_11080]
    exact h_log_hyp_276
  have h_lt_hyp_686 : MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, 0] A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_hyp_32526
    exact zero_ne_one h_step_hyp_32526
  have h_mvpoly_poly_hyp_40 : MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, 0] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_step_hyp_33982
    exact zero_ne_one h_step_hyp_33982
  obtain ⟨IsPolynomialRingsLePred180, h_step_hyp_8266⟩ : ∃ x, x = MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] A := ⟨_, rfl⟩
  obtain ⟨EB, h_eq_hyp_3718⟩ : ∃ x, x = MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, η] B := ⟨_, rfl⟩
  obtain ⟨PolynomialRingsNs498, h_ne_zero_hyp_1368⟩ : ∃ x, x = MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, 0] A := ⟨_, rfl⟩
  obtain ⟨constantZero, h_deg_ne_hyp⟩ : ∃ x, x = MvPolynomial.aeval ![matrix_linear_mem_lem_1776, 0, 0] B := ⟨_, rfl⟩
  rw [← h_step_hyp_8266, ← h_eq_hyp_3718] at hu
  rw [← h_eq_hyp_3718] at h_step_hyp_11080 h_mvpoly_poly_hyp_124
  rw [← h_ne_zero_hyp_1368] at h_step_hyp_32526 h_lt_hyp_686
  rw [← h_deg_ne_hyp] at h_step_hyp_33982 h_mvpoly_poly_hyp_40
  rw [← h_step_hyp_8266, ← h_ne_zero_hyp_1368] at h_step_hyp_36432
  rw [← h_eq_hyp_3718, ← h_deg_ne_hyp] at h_log_hyp_276
  refine ⟨P.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] A,
    Q.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] B, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, matrix_linear_eq_of_mvpoly_poly_lem_444, ← h_ne_zero_hyp_1368, map_zero] at h1
    exact mul_ne_zero hPz h_lt_hyp_686 h1
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, matrix_linear_eq_of_mvpoly_poly_lem_444, ← h_deg_ne_hyp, map_zero] at h1
    exact mul_ne_zero hQz h_mvpoly_poly_hyp_40 h1
  · rw [map_mul, map_mul, hcomp, hcomp, matrix_linear_eq_of_mvpoly_poly_lem_444, matrix_linear_eq_of_mvpoly_poly_lem_444, ← h_ne_zero_hyp_1368, ← h_deg_ne_hyp]
    have key : g * (Polynomial.aeval matrix_linear_mem_lem_1776 Q * constantZero) / (Polynomial.aeval matrix_linear_mem_lem_1776 P * PolynomialRingsNs498) - 1 =
        ((IsPolynomialRingsLePred180 - PolynomialRingsNs498) * constantZero - PolynomialRingsNs498 * (EB - constantZero)) / (EB * PolynomialRingsNs498) := by
      have h1 : g * (Polynomial.aeval matrix_linear_mem_lem_1776 Q * constantZero) / (Polynomial.aeval matrix_linear_mem_lem_1776 P * PolynomialRingsNs498) =
          g * Polynomial.aeval matrix_linear_mem_lem_1776 Q / Polynomial.aeval matrix_linear_mem_lem_1776 P * constantZero / PolynomialRingsNs498 := by
        ring
      rw [h1, hu]
      field_simp
      ring
    rw [key, map_div₀, map_mul, h_step_hyp_11080, h_step_hyp_32526, mul_one, div_one]
    calc polynomial_rings_lt_lem_158 w ((IsPolynomialRingsLePred180 - PolynomialRingsNs498) * constantZero - PolynomialRingsNs498 * (EB - constantZero))
        ≤ max (polynomial_rings_lt_lem_158 w ((IsPolynomialRingsLePred180 - PolynomialRingsNs498) * constantZero)) (polynomial_rings_lt_lem_158 w (PolynomialRingsNs498 * (EB - constantZero))) := Valuation.map_sub _ _ _
      _ < 1 := by
        rw [map_mul, map_mul, h_step_hyp_33982, h_step_hyp_32526, mul_one, one_mul]
        exact max_lt h_step_hyp_36432 h_log_hyp_276

theorem polynomial_rings_eq_lem_3272 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem polynomial_rings_eq_lem_4222 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    matrixLinearDef_900 (γ * δ) = matrixLinearDef_900 γ + matrixLinearDef_900 δ ∧ IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add, and_self]

theorem polynomial_rings_iff_lem_510 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ < δ ↔ matrixLinearDef_900 γ < matrixLinearDef_900 δ ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 δ ∧ IsPolynomialRingsIffPred48 δ < IsPolynomialRingsIffPred48 γ) := by
  rw [polynomial_rings_eq_lem_3272 γ hγ, polynomial_rings_eq_lem_3272 δ hδ, WithZero.coe_lt_coe,
    ← Multiplicative.toAdd_lt]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff]
  rw [← polynomial_rings_eq_lem_3272 γ hγ, ← polynomial_rings_eq_lem_3272 δ hδ]

theorem polynomial_rings_iff_lem_54 : matrixLinearDef_900 (1 : Γ) = 0 ∧ IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, one_ne_zero, dite_false]
  exact ⟨rfl, rfl⟩

theorem polynomial_rings_iff_lem_446 (γ : Γ) (hγ : γ ≠ 0) :
    γ < 1 ↔ matrixLinearDef_900 γ < 0 ∨ (matrixLinearDef_900 γ = 0 ∧ 0 < IsPolynomialRingsIffPred48 γ) := by
  rw [polynomial_rings_iff_lem_510 γ 1 hγ one_ne_zero, polynomial_rings_iff_lem_54.1, polynomial_rings_iff_lem_54.2]

theorem polynomial_rings_iff_lem_68 (γ : Γ) (hγ : γ ≠ 0) :
    1 < γ ↔ 0 < matrixLinearDef_900 γ ∨ (matrixLinearDef_900 γ = 0 ∧ IsPolynomialRingsIffPred48 γ < 0) := by
  rw [polynomial_rings_iff_lem_510 1 γ one_ne_zero hγ, polynomial_rings_iff_lem_54.1, polynomial_rings_iff_lem_54.2]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩

theorem norm_lt_of_prime_lem_20 {p : ℕ} [Fact p.Prime] (m : ℝ) (hm : m < 1) :
    ∃ t : PadicAlgCl p, m < ‖t‖ ∧ ‖t‖ < 1 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  set y := max m 0 with hy
  have hy1 : y < 1 := max_lt hm one_pos
  have hy0 : 0 ≤ y := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hy1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hnt : ‖t‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, ht]
  refine ⟨t, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ‖t‖ ≤ y := hc.trans (le_max_left _ _)
    have h2 : ‖t‖ ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 : y ^ (n + 1) ≤ y ^ n := pow_le_pow_of_le_one hy0 hy1.le (Nat.le_succ n)
    linarith
  · by_contra hc
    push Not at hc
    have : 1 ≤ ‖t‖ ^ (n + 1) := one_le_pow₀ hc
    linarith


theorem polynomial_rings_prop_of_log_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (g : F) (hg : g ≠ 0) (A : ℝ) (B : ℤ) (m : ℝ)
    (hm : m < 1) (hA : ∀ ρ, ConvexMeasureNs1540 c 0 ρ → m < ‖if b then ρ else c / ρ‖ →
      matrixLinearDef_900 (H.v 0 ρ g) = A + B * Real.log ‖if b then ρ else c / ρ‖) :
    matrixLinearDef_900 (w g) = A ∧ IsPolynomialRingsIffPred48 (w g) = B := by
  obtain ⟨r, hr, hρ⟩ := hG.2 g hg
  have hc := H.thin
  have key : ∀ t : PadicAlgCl p, max (max m r) ‖c‖ < ‖t‖ → ‖t‖ < 1 →
      ∃ ρ, ConvexMeasureNs1540 c 0 ρ ∧ ‖if b then ρ else c / ρ‖ = ‖t‖ := by
    intro t core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624
    have hct : ‖c‖ < ‖t‖ := lt_of_le_of_lt (le_max_right _ _) core_arithmetic_eq_lem_1284
    have matrix_linear_exists_lem_1318 : t ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hct
      linarith [norm_nonneg c]
    cases b with
    | true =>
      refine ⟨t, ⟨Or.inr rfl, matrix_linear_exists_lem_1318, polynomial_rings_eq_lem_2624, ?_⟩, by simp⟩
      simpa using hct
    | false =>
      have hc0 : c ≠ 0 := hG.1 rfl
      have hn : ‖c / t‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr matrix_linear_exists_lem_1318)]
        exact hct
      refine ⟨c / t, ⟨Or.inr rfl, div_ne_zero hc0 matrix_linear_exists_lem_1318, hn, ?_⟩, ?_⟩
      · simp only [norm_zero, norm_div]
        rw [max_eq_right (by positivity), lt_div_iff₀ (norm_pos_iff.mpr matrix_linear_exists_lem_1318)]
        calc ‖c‖ * ‖t‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left polynomial_rings_eq_lem_2624 (norm_pos_iff.mpr hc0)
          _ = ‖c‖ := mul_one _
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_div_cancel₀ hc0]
  have hM : max (max m r) ‖c‖ < 1 := max_lt (max_lt hm hr) hc
  obtain ⟨t1, h_step_hyp_13094, h12⟩ := norm_lt_of_prime_lem_20 (p := p) _ hM
  obtain ⟨t2, h21, h_step_hyp_13280⟩ := norm_lt_of_prime_lem_20 (p := p) _ (max_lt hM h12)
  have h_step_hyp_37952 : max (max m r) ‖c‖ < ‖t2‖ := lt_of_le_of_lt (le_max_left _ _) h21
  have h_eq_hyp_6714 : ‖t1‖ < ‖t2‖ := lt_of_le_of_lt (le_max_right _ _) h21
  obtain ⟨h_step_hyp_18308, hA1, hn1⟩ := key t1 h_step_hyp_13094 h12
  obtain ⟨matrix_linear_eq_zero_lem_828, hA2, hn2⟩ := key t2 h_step_hyp_37952 h_step_hyp_13280
  have hm1 : m < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_hyp_13094
  have matrix_linear_eq_zero_lem_508 : m < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_hyp_37952
  have hr1 : r < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_hyp_13094
  have norm_le_lem_480 : r < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_hyp_37952
  have e1 := hA h_step_hyp_18308 hA1 (hn1 ▸ hm1)
  have e2 := hA matrix_linear_eq_zero_lem_828 hA2 (hn2 ▸ matrix_linear_eq_zero_lem_508)
  have f1 := hρ h_step_hyp_18308 hA1 (hn1 ▸ hr1)
  have f2 := hρ matrix_linear_eq_zero_lem_828 hA2 (hn2 ▸ norm_le_lem_480)
  rw [hn1] at e1 f1
  rw [hn2] at e2 f2
  have hpos : 0 < ‖t1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right _ _)) h_step_hyp_13094
  have hx : Real.log ‖t1‖ < Real.log ‖t2‖ := Real.log_lt_log hpos h_eq_hyp_6714
  have h_eq_hyp_8564 : ((B : ℝ) - IsPolynomialRingsIffPred48 (w g)) * (Real.log ‖t2‖ - Real.log ‖t1‖) = 0 := by
    linear_combination f2 - e2 - f1 + e1
  rcases mul_eq_zero.mp h_eq_hyp_8564 with h | h
  · have hB : (IsPolynomialRingsIffPred48 (w g) : ℝ) = B := by linarith
    refine ⟨?_, by exact_mod_cast hB⟩
    rw [hB] at f1
    linarith
  · linarith

theorem polynomial_rings_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c) (ρ : PadicAlgCl p)
    (hA : ConvexMeasureNs1540 c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have := H.matrix_linear_dvd_of_ideal_prime_lem 0 ρ hA (Polynomial.monomial 1 ρ)
  rw [Polynomial.support_monomial _ hρ, Finset.sup_singleton, Polynomial.coeff_monomial_same,
    Polynomial.aeval_monomial, pow_one, map_zero, sub_zero] at this
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hρ
  rwa [mul_div_cancel₀ _ hι] at this

theorem polynomial_rings_lt_of_prime_norm_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : CoreArithmeticNs228 D z c) (a ρ s t : PadicAlgCl p)
    (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    linarith [norm_nonneg s]
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simpa using ht
  by_cases hs : s = 0
  · subst hs
    simpa [zero_lt_iff] using hvt
  have hvs : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by simpa using hs
  rw [polynomial_rings_iff_lem_510 _ _ hvs hvt, H.norm, H.norm]
  exact Or.inl (Real.log_lt_log (norm_pos_iff.mpr hs) h)

theorem log_norm_eq_zero_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    matrixLinearDef_900 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      IsPolynomialRingsIffPred48 (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  have := polynomial_rings_prop_of_log_prime_lem_8 H b w hG (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
    (Real.log ‖t‖) 0 0 zero_lt_one
    (fun ρ _ _ => by simp [H.norm])
  exact_mod_cast this

theorem norm_lt_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (w : Valuation F Γ)
    (hG : H.Germ true w) (b : PadicAlgCl p) (hz : z - algebraMap (PadicAlgCl p) F b ≠ 0) :
    IsPolynomialRingsIffPred48 (w (z - algebraMap (PadicAlgCl p) F b)) = if ‖b‖ < 1 then 1 else 0 := by
  by_cases hb : ‖b‖ < 1
  · simp only [hb, ↓reduceIte]
    refine (polynomial_rings_prop_of_log_prime_lem_8 H true w hG _ hz 0 1 ‖b‖ hb ?_).2
    intro ρ hA hρ
    simp only [ite_true] at hρ ⊢
    rw [Valuation.map_sub_eq_of_lt_left, polynomial_rings_eq_of_prime_lem_2 H.toCoreArithmeticNs228 ρ hA, H.norm]
    · simp
    · rw [polynomial_rings_eq_of_prime_lem_2 H.toCoreArithmeticNs228 ρ hA]
      exact polynomial_rings_lt_of_prime_norm_lem H.toCoreArithmeticNs228 0 ρ b ρ hρ
  · simp only [hb, ↓reduceIte]
    push Not at hb
    refine (polynomial_rings_prop_of_log_prime_lem_8 H true w hG _ hz (Real.log ‖b‖) 0 0 zero_lt_one ?_).2
    intro ρ hA _
    rw [Valuation.map_sub_eq_of_lt_right, H.norm]
    · simp
    · rw [polynomial_rings_eq_of_prime_lem_2 H.toCoreArithmeticNs228 ρ hA]
      exact polynomial_rings_lt_of_prime_norm_lem H.toCoreArithmeticNs228 0 ρ ρ b (lt_of_lt_of_le hA.2.2.1 hb)

theorem log_norm_eq_of_prime_lem_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : ComplexAnalyticNs64 l D z c) (w : Valuation F Γ)
    (hG : H.Germ false w) (hz : z ≠ 0) : matrixLinearDef_900 (w z) = Real.log ‖c‖ ∧ IsPolynomialRingsIffPred48 (w z) = -1 := by
  have hc0 : c ≠ 0 := hG.1 rfl
  refine polynomial_rings_prop_of_log_prime_lem_8 H false w hG z hz (Real.log ‖c‖) (-1) 0 zero_lt_one ?_
  intro ρ hA _
  have hρ : ρ ≠ 0 := hA.2.1
  simp only [Bool.false_eq_true, ite_false]
  rw [polynomial_rings_eq_of_prime_lem_2 H.toCoreArithmeticNs228 ρ hA, H.norm, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hρ)]
  push_cast
  ring


def normPrimeNormDef {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    Option (Option (PrimePrimeStruct6 p)) → ℤ
  | none => if ‖r‖ < 1 then 1 else 0
  | some none => if ‖r‖ ≤ 1 then -1 else 0
  | some (some q) => if ‖r - rep q‖ < 1 then 1 else 0

theorem norm_eq_of_prime_lem_62 {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q : PrimePrimeStruct6 p)
    (h : ‖r - rep q‖ < 1) : ‖r‖ = 1 := by
  have hq := prime_norm_eq_lem_2 q
  apply le_antisymm
  · calc ‖r‖ = ‖(r - rep q) + rep q‖ := by ring_nf
      _ ≤ max ‖r - rep q‖ ‖rep q‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hq]; exact max_eq_right h.le
  · by_contra hr
    push Not at hr
    have : ‖rep q‖ < 1 :=
      calc ‖rep q‖ = ‖(rep q - r) + r‖ := by ring_nf
        _ ≤ max ‖rep q - r‖ ‖r‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt (by rwa [norm_sub_rev]) hr
    linarith

theorem polynomial_rings_eq_of_prime_norm_lem {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q q' : PrimePrimeStruct6 p)
    (h1 : ‖r - rep q‖ < 1) (h2 : ‖r - rep q'‖ < 1) : q = q' := by
  have h : ‖rep q - rep q'‖ < 1 :=
    calc ‖rep q - rep q'‖ = ‖(r - rep q') + -(r - rep q)‖ := by ring_nf
      _ ≤ max ‖r - rep q'‖ ‖-(r - rep q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := by rw [norm_neg]; exact max_lt h2 h1
  exact (Quotient.out_equiv_out (s := normPrimeDef p)).mp h

theorem norm_abs_lt_of_prime_lem {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    {q : PrimePrimeStruct6 p | ‖r - rep q‖ < 1}.Finite :=
  Set.Subsingleton.finite fun q hq q' hq' => polynomial_rings_eq_of_prime_norm_lem r q q' hq hq'

theorem supp_sum_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    (Function.support (normPrimeNormDef r)).Finite ∧ ∑ᶠ d, normPrimeNormDef r d = 0 := by
  have core_arithmetic_prop_lem_2620 : (Function.support fun q : PrimePrimeStruct6 p => normPrimeNormDef r (some (some q))).Finite := by
    refine (norm_abs_lt_of_prime_lem r).subset ?_
    intro q hq
    simp only [Function.mem_support, normPrimeNormDef, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hq
    exact hq
  have hmid :
      (Function.support fun o : Option (PrimePrimeStruct6 p) => normPrimeNormDef r (some o)).Finite := by
    refine ((core_arithmetic_prop_lem_2620.image some).insert none).subset ?_
    rintro (_ | q) hq
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have core_arithmetic_eq_lem_7230 : (Function.support (normPrimeNormDef r)).Finite := by
    refine ((hmid.image some).insert none).subset ?_
    rintro (_ | o) ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨o, ho, rfl⟩
  refine ⟨core_arithmetic_eq_lem_7230, ?_⟩
  rw [finsum_option (f := normPrimeNormDef r) hmid,
    finsum_option (f := fun o => normPrimeNormDef r (some o)) core_arithmetic_prop_lem_2620]
  have hq : (∑ᶠ q : PrimePrimeStruct6 p, normPrimeNormDef r (some (some q))) =
      if ‖r‖ = 1 then 1 else 0 := by
    split_ifs with hr
    · set q0 : PrimePrimeStruct6 p := Quotient.mk (normPrimeDef p) ⟨r, hr⟩
      have h0 : ‖r - rep q0‖ < 1 := by
        have := Quotient.mk_out (s := normPrimeDef p) ⟨r, hr⟩
        rw [norm_sub_rev]
        exact this
      rw [finsum_eq_single _ q0]
      · simp [normPrimeNormDef, h0]
      · intro q hq
        simp only [normPrimeNormDef]
        exact ite_eq_right_iff.mpr fun h' => (hq (polynomial_rings_eq_of_prime_norm_lem r q q0 h' h0)).elim
    · rw [finsum_eq_zero_of_forall_eq_zero]
      intro q
      simp only [normPrimeNormDef]
      exact ite_eq_right_iff.mpr fun h' => (hr (norm_eq_of_prime_lem_62 r q h')).elim
  rw [hq]
  simp only [normPrimeNormDef]
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

theorem polynomial_rings_eq_lem_450 {F : Type} [Field F] (A X Y Z zp c : F) (hA : A ≠ 0) (hX : X ≠ 0)
    (IsConvexMeasureExistsPred82 : Z ≠ 0) (h_norm_lt_hyp_2 : zp = Z / X) (matrix_linear_eq_lem_9940 : (X * Z)⁻¹ = Y) (hc : c = A⁻¹ ^ 3) :
    Y / A * ((X + Z) / A) ^ 2 = c / zp * ((X + Z) / X) ^ 2 := by
  rw [← matrix_linear_eq_lem_9940, h_norm_lt_hyp_2, hc]
  field_simp

theorem polynomial_rings_prop_of_prime_lem_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w) :
    matrixLinearDef_900 (w (some none) (X / Y)) = 0 ∧ IsPolynomialRingsIffPred48 (w (some none) (X / Y)) = -1 := by
  have hG := h.val_fld_2962.1
  have hsum := h.val_fld_5314.sum
  have mvpoly_poly_tot_deg_le_lem_206 := h.val_fld_5314.prod
  have hX : X ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have hY : Y ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have IsConvexMeasureExistsPred82 : Z ≠ 0 := by rintro rfl; simp at mvpoly_poly_tot_deg_le_lem_206
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.matrix_linear_mem_of_mvpoly_poly_lem_134
    simp at this
    linarith
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have h_norm_lt_hyp_2 : zp ≠ 0 := by rw [h.abs_eq_lem_1152]; exact div_ne_zero IsConvexMeasureExistsPred82 hX
  have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  obtain ⟨h_log_height_finrank_le_hyp, h_coeff_ne_hyp⟩ := log_norm_eq_of_prime_lem_30 h_step_hyp_18088 (w (some none)) hG h_norm_lt_hyp_2
  obtain ⟨polynomial_rings_eq_lem_148, matrix_linear_eq_lem_10524⟩ := log_norm_eq_zero_of_prime_lem_8 h_step_hyp_18088 false (w (some none)) hG (α⁻¹ ^ 3) hc
  set v := w (some none) with core_arithmetic_eq_lem_15176
  set A := algebraMap (PadicAlgCl p) F α with h_step_hyp_60346
  set u := algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / zp with hu
  set η := Y / A with hη
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hc) h_norm_lt_hyp_2
  have hvu : matrixLinearDef_900 (v u) = 0 ∧ IsPolynomialRingsIffPred48 (v u) = 1 := by
    have e : u * zp = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) := div_mul_cancel₀ _ h_norm_lt_hyp_2
    have m := polynomial_rings_eq_lem_4222 (v u) (v zp) ((Valuation.ne_zero_iff v).mpr hu0)
      ((Valuation.ne_zero_iff v).mpr h_norm_lt_hyp_2)
    rw [← map_mul, e, polynomial_rings_eq_lem_148, matrix_linear_eq_lem_10524, h_log_height_finrank_le_hyp, h_coeff_ne_hyp] at m
    constructor <;> linarith [m.1, m.2]
  have h_lt_hyp_1282 : v zp < 1 := by
    rw [polynomial_rings_iff_lem_446 _ ((Valuation.ne_zero_iff v).mpr h_norm_lt_hyp_2), h_log_height_finrank_le_hyp]
    left
    apply Real.log_neg (norm_pos_iff.mpr hc) h_step_hyp_18088.thin
  have h_eq_hyp_2000 : v (1 + zp) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> rw [Valuation.map_one]
    exact h_lt_hyp_1282
  have h_ne_zero_hyp_132 : 1 + zp ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at h_eq_hyp_2000
    exact zero_ne_one h_eq_hyp_2000
  have e1 : 1 - η = (X + Z) / A := by
    rw [hη, eq_div_iff hA, sub_mul, one_mul, div_mul_cancel₀ _ hA]
    linear_combination -hsum
  have e2 : 1 + zp = (X + Z) / X := by
    rw [h.abs_eq_lem_1152]
    field_simp
  have matrix_linear_eq_lem_9940 : (X * Z)⁻¹ = Y := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination mvpoly_poly_tot_deg_le_lem_206
  have coreArithmeticDef_2274 : η * (1 - η) ^ 2 = u * (1 + zp) ^ 2 := by
    rw [e1, e2, hη, hu]
    exact polynomial_rings_eq_lem_450 A X Y Z zp _ hA hX IsConvexMeasureExistsPred82 h.abs_eq_lem_1152 matrix_linear_eq_lem_9940 (by rw [map_pow, map_inv₀, h_step_hyp_60346])
  have hs : X / Y * ((1 + zp) * η) = 1 - η := by
    rw [e1, e2, hη]
    field_simp
  have h_lt_hyp_1032 : η ≠ 0 := div_ne_zero hY hA
  have h_step_hyp_5524 : 1 - η ≠ 0 := by
    intro h0
    have : u * (1 + zp) ^ 2 = 0 := by rw [← coreArithmeticDef_2274, h0]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu0 h'
    · exact h_ne_zero_hyp_132 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h')
  have h_step_hyp_62738 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr h_lt_hyp_1032
  have h_step_hyp_24322 : v (1 - η) ≠ 0 := (Valuation.ne_zero_iff v).mpr h_step_hyp_5524
  have zmodDef_48 : matrixLinearDef_900 (v η) + (matrixLinearDef_900 (v (1 - η)) + matrixLinearDef_900 (v (1 - η))) = 0 ∧
      IsPolynomialRingsIffPred48 (v η) + (IsPolynomialRingsIffPred48 (v (1 - η)) + IsPolynomialRingsIffPred48 (v (1 - η))) = 1 := by
    have hl := congrArg v coreArithmeticDef_2274
    rw [map_mul, map_mul, pow_two, pow_two, map_mul, map_mul, h_eq_hyp_2000, one_mul, mul_one] at hl
    have m1 := polynomial_rings_eq_lem_4222 (v (1 - η)) (v (1 - η)) h_step_hyp_24322 h_step_hyp_24322
    have log_sum_prod_exists_lem := polynomial_rings_eq_lem_4222 (v η) (v (1 - η) * v (1 - η)) h_step_hyp_62738 (mul_ne_zero h_step_hyp_24322 h_step_hyp_24322)
    rw [hl, hvu.1, hvu.2, m1.1, m1.2] at log_sum_prod_exists_lem
    exact ⟨log_sum_prod_exists_lem.1.symm, log_sum_prod_exists_lem.2.symm⟩
  have hb1 : v η < 1 ∧ v (1 - η) = 1 := by
    rcases lt_trichotomy (v η) 1 with hlt | heq | hgt
    · exact ⟨hlt, Valuation.map_one_sub_of_lt v hlt⟩
    · exfalso
      rw [heq, polynomial_rings_iff_lem_54.2] at zmodDef_48
      omega
    · exfalso
      have e : v (1 - η) = v η := by
        rw [Valuation.map_sub_eq_of_lt_right]
        rwa [Valuation.map_one]
      rw [e] at zmodDef_48
      rcases (polynomial_rings_iff_lem_68 _ h_step_hyp_62738).mp hgt with h' | ⟨h', _⟩
      · linarith [zmodDef_48.1]
      · omega
  obtain ⟨_, hb⟩ := hb1
  rw [hb, polynomial_rings_iff_lem_54.1, polynomial_rings_iff_lem_54.2] at zmodDef_48
  have polynomial_rings_eq_lem_5442 := congrArg v hs
  rw [map_mul, map_mul, h_eq_hyp_2000, one_mul, hb] at polynomial_rings_eq_lem_5442
  have hs0 : v (X / Y) ≠ 0 := (Valuation.ne_zero_iff v).mpr (div_ne_zero hX hY)
  have m := polynomial_rings_eq_lem_4222 _ _ hs0 h_step_hyp_62738
  rw [polynomial_rings_eq_lem_5442, polynomial_rings_iff_lem_54.1, polynomial_rings_iff_lem_54.2] at m
  constructor <;> linarith [m.1, m.2, zmodDef_48.1, zmodDef_48.2]

theorem polynomial_rings_prop_of_prime_lem_64 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w)
    (r : PadicAlgCl p) (d : Option (Option (PrimePrimeStruct6 p))) :
    IsPolynomialRingsIffPred48 (w d (X / Y - algebraMap (PadicAlgCl p) F r)) = normPrimeNormDef r d := by
  have hz : X / Y - algebraMap (PadicAlgCl p) F r ≠ 0 := fun h0 =>
    h.det_eq_lem_342.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap r)
  rcases d with _ | _ | q
  · exact norm_lt_of_prime_lem_8 h_step_hyp_9940 (w none) h.matrix_linear_prop_of_analytic_matrix_lem.1 r hz
  · obtain ⟨hl, ho⟩ := polynomial_rings_prop_of_prime_lem_28 h
    simp only [normPrimeNormDef]
    have hX : X / Y ≠ 0 := by
      intro h0
      apply h.det_eq_lem_342.free
      rw [h0]
      exact isAlgebraic_zero
    have hs0 : w (some none) (X / Y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hX
    have hs1 : 1 < w (some none) (X / Y) :=
      (polynomial_rings_iff_lem_68 _ hs0).mpr (Or.inr ⟨hl, by omega⟩)
    split_ifs with hr
    · have hlt : w (some none) (algebraMap (PadicAlgCl p) F r) < w (some none) (X / Y) := by
        by_cases abelianHeightsDef_526 : r = 0
        · rw [abelianHeightsDef_526, map_zero, map_zero]
          exact lt_trans zero_lt_one hs1
        · obtain ⟨cl, co⟩ := log_norm_eq_zero_of_prime_lem_8 h_step_hyp_18088 false _ h.val_fld_2962.1 r abelianHeightsDef_526
          have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr (by simpa using abelianHeightsDef_526)
          refine lt_of_le_of_lt (not_lt.mp fun h1 => ?_) hs1
          rcases (polynomial_rings_iff_lem_68 _ hn).mp h1 with h' | ⟨_, h'⟩
          · rw [cl] at h'
            linarith [Real.log_nonpos (norm_nonneg r) hr]
          · rw [co] at h'
            exact lt_irrefl _ h'
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, ho]
    · push Not at hr
      have abelianHeightsDef_526 : r ≠ 0 := by
        rintro rfl
        simp at hr
        linarith
      obtain ⟨cl, co⟩ := log_norm_eq_zero_of_prime_lem_8 h_step_hyp_18088 false _ h.val_fld_2962.1 r abelianHeightsDef_526
      have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (by simpa using abelianHeightsDef_526)
      have hlt : w (some none) (X / Y) < w (some none) (algebraMap (PadicAlgCl p) F r) := by
        rw [polynomial_rings_iff_lem_510 _ _ hs0 hn, hl, cl]
        exact Or.inl (Real.log_pos hr)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt, co]
  · have e : X / Y - algebraMap (PadicAlgCl p) F r =
        (X / Y - algebraMap (PadicAlgCl p) F (rep q)) -
          algebraMap (PadicAlgCl p) F (r - rep q) := by
      rw [map_sub]
      ring
    rw [e]
    exact norm_lt_of_prime_lem_8 (CoreArithmeticNs3214 q) _ (h.prop_fld_1200 q).1 (r - rep q) (e ▸ hz)

theorem polynomial_rings_prop_of_prime_lem_62 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w)
    (M : Multiset (PadicAlgCl p)) :
    (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod ≠ 0 ∧
      ∀ d, IsPolynomialRingsIffPred48 (w d (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod) =
        (M.map fun r => normPrimeNormDef r d).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun d => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, map_one]
    exact polynomial_rings_iff_lem_54.2
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : X / Y - algebraMap (PadicAlgCl p) F a ≠ 0 := fun h0 =>
      h.det_eq_lem_342.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    refine ⟨mul_ne_zero ha ih.1, fun d => ?_⟩
    rw [map_mul, (polynomial_rings_eq_lem_4222 _ _ ((Valuation.ne_zero_iff _).mpr ha)
      ((Valuation.ne_zero_iff _).mpr ih.1)).2, polynomial_rings_prop_of_prime_lem_64 h a d, ih.2 d]

theorem polynomial_rings_prop_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w)
    (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    Polynomial.aeval (X / Y) P ≠ 0 ∧ ∀ d, IsPolynomialRingsIffPred48 (w d (Polynomial.aeval (X / Y) P)) =
      (P.roots.map fun r => normPrimeNormDef r d).sum := by
  have e : Polynomial.aeval (X / Y) P = algebraMap (PadicAlgCl p) F P.leadingCoeff *
      (P.roots.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
      (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p))]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl' : algebraMap (PadicAlgCl p) F P.leadingCoeff ≠ 0 := by simpa using hl
  obtain ⟨h0, hd⟩ := polynomial_rings_prop_of_prime_lem_62 h P.roots
  refine ⟨e ▸ mul_ne_zero hl' h0, fun d => ?_⟩
  rw [e, map_mul, (polynomial_rings_eq_lem_4222 _ _ ((Valuation.ne_zero_iff _).mpr hl')
    ((Valuation.ne_zero_iff _).mpr h0)).2, (polynomial_rings_prop_of_prime_lem h).2.2.2.2 d _, hd d, zero_add]

theorem supp_sum_eq_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (M : Multiset (PadicAlgCl p)) :
    (Function.support fun d => (M.map fun r => normPrimeNormDef r d).sum).Finite ∧
      ∑ᶠ d, (M.map fun r => normPrimeNormDef r d).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨hf, hs⟩ := supp_sum_eq_zero_of_prime_lem a
    refine ⟨(hf.union ih.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hf ih.1, hs, ih.2, add_zero]

theorem polynomial_rings_prop_of_prime_lem_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)}
    {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w)
    (P Q : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    {d | IsPolynomialRingsIffPred48 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, IsPolynomialRingsIffPred48 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 := by
  obtain ⟨hP0, h_eq_hyp_4996⟩ := polynomial_rings_prop_of_prime_lem_4 h P hP
  obtain ⟨h_ne_zero_hyp_604, h_step_hyp_19510⟩ := polynomial_rings_prop_of_prime_lem_4 h Q hQ
  have key : ∀ d, IsPolynomialRingsIffPred48 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) =
      (P.roots.map fun r => normPrimeNormDef r d).sum -
        (Q.roots.map fun r => normPrimeNormDef r d).sum := by
    intro d
    have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q *
        Polynomial.aeval (X / Y) Q = Polynomial.aeval (X / Y) P := div_mul_cancel₀ _ h_ne_zero_hyp_604
    have m := polynomial_rings_eq_lem_4222 _ _
      ((Valuation.ne_zero_iff (w d)).mpr (div_ne_zero hP0 h_ne_zero_hyp_604))
      ((Valuation.ne_zero_iff (w d)).mpr h_ne_zero_hyp_604)
    rw [← map_mul, e, h_eq_hyp_4996 d, h_step_hyp_19510 d] at m
    omega
  obtain ⟨f1, s1⟩ := supp_sum_eq_zero_of_prime_lem_2 (p := p) P.roots
  obtain ⟨f2, s2⟩ := supp_sum_eq_zero_of_prime_lem_2 (p := p) Q.roots
  constructor
  · change (Function.support fun d =>
      IsPolynomialRingsIffPred48 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q))).Finite
    rw [funext key]
    exact (f1.union f2).subset (Function.support_sub _ _)
  · rw [finsum_congr key, finsum_sub_distrib f1 f2, s1, s2, sub_zero]

theorem poly_prop_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)} {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w) :
    ∀ P Q : Polynomial (PadicAlgCl p), P ≠ 0 → Q ≠ 0 →
      {d | IsPolynomialRingsIffPred48 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, IsPolynomialRingsIffPred48 (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 ∧
      ((∀ d, w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) ≤ 1) →
        ∃ c : PadicAlgCl p, polynomial_rings_lt_lem_158 w (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
          algebraMap (PadicAlgCl p) F c) < 1) := by
  intro P Q hP hQ
  obtain ⟨hfin, hsum⟩ := polynomial_rings_prop_of_prime_lem_34 h P Q hP hQ
  refine ⟨hfin, hsum, ?_⟩
  intro hle
  have h_ne_zero_hyp_604 := (polynomial_rings_prop_of_prime_lem_4 h Q hQ).1
  obtain ⟨t, ht⟩ := h.val_fld_2962.2.2.2 _ (hle (some none))
  refine ⟨t, ?_⟩
  by_cases h_step_hyp_29500 : P - Polynomial.C t * Q = 0
  · have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
        algebraMap (PadicAlgCl p) F t = 0 := by
      rw [sub_eq_zero.mp h_step_hyp_29500, map_mul, Polynomial.aeval_C, mul_div_cancel_right₀ _ h_ne_zero_hyp_604, sub_self]
    rw [e, map_zero]
    exact zero_lt_one
  have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t =
        Polynomial.aeval (X / Y) (P - Polynomial.C t * Q) / Polynomial.aeval (X / Y) Q := by
    rw [map_sub, map_mul, Polynomial.aeval_C, sub_div, mul_div_cancel_right₀ _ h_ne_zero_hyp_604]
  obtain ⟨h_prod_hyp_16, hsum'⟩ := polynomial_rings_prop_of_prime_lem_34 h _ Q h_step_hyp_29500 hQ
  have hg0 : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t ≠ 0 := by
    rw [e]
    exact div_ne_zero (polynomial_rings_prop_of_prime_lem_4 h _ h_step_hyp_29500).1 h_ne_zero_hyp_604
  rw [← e] at h_prod_hyp_16 hsum'
  set f := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hf
  set g := f - algebraMap (PadicAlgCl p) F t with hg
  have hE := polynomial_rings_prop_of_prime_lem_58 h
  have hD := polynomial_rings_prop_of_prime_lem h
  by_contra hcon
  have hw0 : polynomial_rings_lt_lem_158 w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  have hL : 0 ≤ matrixLinearDef_900 (polynomial_rings_lt_lem_158 w g) := by
    by_contra hneg
    push Not at hneg
    exact hcon ((polynomial_rings_iff_lem_446 _ hw0).mpr (Or.inl hneg))
  have hgt : w (some none) g < 1 := ht
  have hct : ∀ d, w d (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro d
    by_cases t0 : t = 0
    · rw [t0, map_zero, map_zero]
      exact zero_le
    have hι : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using t0
    have hn : w d (algebraMap (PadicAlgCl p) F t) ≠ 0 := (Valuation.ne_zero_iff _).mpr hι
    have hn' : w (some none) (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hι
    have h1 : w (some none) (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      have e' : algebraMap (PadicAlgCl p) F t = f - g := by rw [hg]; ring
      rw [e']
      exact (Valuation.map_sub _ _ _).trans (max_le (hle _) hgt.le)
    have val_fld_1682 : matrixLinearDef_900 (w (some none) (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact not_lt.mpr h1 ((polynomial_rings_iff_lem_68 _ hn').mpr (Or.inl hc))
    refine not_lt.mp fun h2 => ?_
    rcases (polynomial_rings_iff_lem_68 _ hn).mp h2 with h' | ⟨_, h'⟩
    · rw [hE d, ← hE (some none)] at h'
      linarith
    · rw [hD.2.2.2.2 d t] at h'
      exact lt_irrefl _ h'
  have hle' : ∀ d, w d g ≤ 1 := fun d =>
    (Valuation.map_sub _ _ _).trans (max_le (hle d) (hct d))
  have hlg : ∀ d, matrixLinearDef_900 (w d g) = 0 ∧ 0 ≤ IsPolynomialRingsIffPred48 (w d g) := by
    intro d
    have hn : w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    have h1 : ¬ 1 < w d g := not_lt.mpr (hle' d)
    rw [polynomial_rings_iff_lem_68 _ hn] at h1
    have hl : matrixLinearDef_900 (w d g) = 0 :=
      le_antisymm (not_lt.mp fun hc => h1 (Or.inl hc)) (by rw [hE d]; exact hL)
    exact ⟨hl, not_lt.mp fun hc => h1 (Or.inr ⟨hl, hc⟩)⟩
  have hpos : 0 < IsPolynomialRingsIffPred48 (w (some none) g) := by
    have hn : w (some none) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    rcases (polynomial_rings_iff_lem_446 _ hn).mp hgt with h' | ⟨_, h'⟩
    · linarith [(hlg (some none)).1]
    · exact h'
  have matrix_eq_lem_1888 : (Function.support fun d => IsPolynomialRingsIffPred48 (w d g)).Finite := h_prod_hyp_16
  rw [finsum_eq_sum _ matrix_eq_lem_1888] at hsum'
  have hmem : some none ∈ matrix_eq_lem_1888.toFinset := matrix_eq_lem_1888.mem_toFinset.mpr (ne_of_gt hpos)
  have := Finset.single_le_sum (f := fun d => IsPolynomialRingsIffPred48 (w d g)) (fun d _ => (hlg d).2) hmem
  simp only at this
  omega

theorem abs_eq_zero_lem_354 {γ : Γ} (h0 : γ ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 γ = 0) (h1 : γ < 1) : matrixLinearDef_900 γ < 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    have h_step_hyp_17744 : (ofLex (Multiplicative.toAdd a)).2 = 0 := by simpa [IsPolynomialRingsIffPred48] using matrix_linear_eq_lem_1488
    simp only [matrixLinearDef_900, WithZero.coe_ne_zero, WithZero.unzero_coe] at ⊢
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff] at h1
    rcases h1 with h | ⟨_, h⟩
    · simpa using h
    · simp only [ofLex_zero, Prod.snd_zero] at h
      omega

theorem prime_abs_lt_lem_6 {γ : Γ} (h0 : γ ≠ 0) (hlg : matrixLinearDef_900 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    simp only [matrixLinearDef_900, WithZero.coe_ne_zero, WithZero.unzero_coe] at hlg
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff]
    left
    simpa using hlg

theorem polynomial_rings_prop_of_prime_lem_40 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z zp : F}
    {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)} {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w)
    (g : F) (hg : g ≠ 0) :
    ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q ≠ 0 ∧
      polynomial_rings_lt_lem_158 w (g / (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) - 1) < 1 ∧
      ∀ d, w d g = w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) := by
  obtain ⟨P, Q, hP, hQ, hlt⟩ := polynomial_rings_prop_of_prime_lem_46 h g hg
  set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with h_step_hyp_7974
  have hgr : g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P = g / r := by
    rw [h_step_hyp_7974, div_div_eq_mul_div]
  rw [hgr] at hlt
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨P, Q, hP, hQ, hr, hlt, fun d => ?_⟩
  by_cases hu : g / r - 1 = 0
  · rw [sub_eq_zero, div_eq_one_iff_eq hr] at hu
    rw [hu]
  · have hneg := abs_eq_zero_lem_354 ((Valuation.ne_zero_iff _).2 hu)
      ((polynomial_rings_prop_of_prime_lem h).2.1 _) hlt
    have hd : w d (g / r - 1) < 1 :=
      prime_abs_lt_lem_6 ((Valuation.ne_zero_iff _).2 hu) (by rw [polynomial_rings_prop_of_prime_lem_58 h]; exact hneg)
    have h1 : w d (g / r) = 1 := by
      have : g / r = (g / r - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_one]),
        Valuation.map_one]
    calc w d g = w d (g / r * r) := by rw [div_mul_cancel₀ _ hr]
      _ = w d r := by rw [Valuation.map_mul, h1, one_mul]

theorem abs_prop_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {h_step_hyp_9940 : ComplexAnalyticNs64 l D (X / Y) (α⁻¹ ^ 3)} {h_step_hyp_18088 : ComplexAnalyticNs64 l D zp (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ q : PrimePrimeStruct6 p, ComplexAnalyticNs64 l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (PrimePrimeStruct6 p)) → Valuation F Γ} (h : IsWittSubspaceLePred52 α X Y Z zp h_step_hyp_9940 h_step_hyp_18088 CoreArithmeticNs3214 w) :
    (∀ g, {d | IsPolynomialRingsIffPred48 (w d g) ≠ 0}.Finite) ∧ (∀ g, ∑ᶠ d, IsPolynomialRingsIffPred48 (w d g) = 0) ∧
    ∀ g, (∀ d, w d g ≤ 1) → ∃ c : PadicAlgCl p, polynomial_rings_lt_lem_158 w (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · by_cases hg : g = 0
    · subst hg; simp [IsPolynomialRingsIffPred48]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := polynomial_rings_prop_of_prime_lem_40 h g hg
      simp_rw [hw]
      exact (poly_prop_of_prime_lem_2 h P Q hP hQ).1
  · by_cases hg : g = 0
    · subst hg; simp [IsPolynomialRingsIffPred48]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := polynomial_rings_prop_of_prime_lem_40 h g hg
      simp_rw [hw]
      exact (poly_prop_of_prime_lem_2 h P Q hP hQ).2.1
  · by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    obtain ⟨P, Q, hP, hQ, hr, hlt, hw⟩ := polynomial_rings_prop_of_prime_lem_40 h g hg0
    set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with h_step_hyp_7974
    have hr1 : ∀ d, w d r ≤ 1 := fun d => by rw [← hw d]; exact hg d
    obtain ⟨c, hc⟩ := (poly_prop_of_prime_lem_2 h P Q hP hQ).2.2 hr1
    have h_mem_hyp_1826 : polynomial_rings_lt_lem_158 w r ≤ 1 := by
      show proj (w (some (some (mvpoly_poly_eq_lem p))) r) ≤ 1
      calc proj (w (some (some (mvpoly_poly_eq_lem p))) r) ≤ proj 1 := mono_abs_eq_lem (hr1 _)
        _ = 1 := map_one proj
    have hgr : polynomial_rings_lt_lem_158 w (g - r) < 1 := by
      have : g - r = (g / r - 1) * r := by rw [sub_mul, div_mul_cancel₀ _ hr, one_mul]
      rw [this, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_mem_hyp_1826) hlt
    refine ⟨c, ?_⟩
    have : g - algebraMap (PadicAlgCl p) F c = (g - r) + (r - algebraMap (PadicAlgCl p) F c) := by
      ring
    rw [this]
    exact Valuation.map_add_lt _ hgr hc

theorem polynomial_rings_eq_lem_5950 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      IsPolynomialRingsIffPred48 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  constructor <;> simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem polynomial_rings_eq_zero_lem_490 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]

theorem polynomial_rings_eq_zero_lem_396 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, (polynomial_rings_eq_lem_5950 1).2]
  simp

theorem polynomial_rings_ne_zero_lem_22 {γ : Γ} (hl : matrixLinearDef_900 γ = 0) (ho : 0 < IsPolynomialRingsIffPred48 γ) : γ < 1 := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [polynomial_rings_eq_zero_lem_490] at ho
    exact lt_irrefl _ ho
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  rw [(polynomial_rings_eq_lem_5950 x).1] at hl
  rw [(polynomial_rings_eq_lem_5950 x).2] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
    Prod.Lex.lt_iff]
  right
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hl, by omega⟩

theorem polynomial_rings_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : Place (PadicAlgCl p) u) {c : PadicAlgCl p} (hc : c ≠ 0) :
    u (algebraMap (PadicAlgCl p) F c) = 1 := by
  have coeff_ne_zero_of_val_lem : u (algebraMap (PadicAlgCl p) F c) ≠ 0 :=
    (Valuation.ne_zero_iff u).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hc)
  have hl := hu.1 (algebraMap (PadicAlgCl p) F c)
  have ho := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp coeff_ne_zero_of_val_lem
  rw [← hx] at hl ho ⊢
  rw [(polynomial_rings_eq_lem_5950 x).1] at hl
  rw [(polynomial_rings_eq_lem_5950 x).2, neg_eq_zero] at ho
  have h0 : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [show x = 1 from Multiplicative.toAdd.injective (by simpa using h0)]
  rfl

theorem poly_le_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : Place (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p)) :
    u (Polynomial.aeval s P) ≤ 1 := by
  have hc : ∀ c : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F c) ≤ 1 := by
    intro c
    by_cases h : c = 0
    · rw [h, map_zero, map_zero]
      exact zero_le
    · rw [polynomial_rings_eq_of_prime_lem_4 hu h]
  have hs1 : u s ≤ 1 := by
    have : s = (s - algebraMap (PadicAlgCl p) F s0) + algebraMap (PadicAlgCl p) F s0 := by ring
    rw [this]
    exact (Valuation.map_add u _ _).trans (max_le hs.le (hc s0))
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le u fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' hs1 _)

theorem poly_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : Place (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p))
    (hP : P.eval s0 ≠ 0) : u (Polynomial.aeval s P) = 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s0) (p := P)
  have hPQ : Polynomial.aeval s P = (s - algebraMap (PadicAlgCl p) F s0) * Polynomial.aeval s Q +
      algebraMap (PadicAlgCl p) F (P.eval s0) := by
    have h2 : P = (Polynomial.X - Polynomial.C s0) * Q + Polynomial.C (P.eval s0) := by
      rw [← hQ]; ring
    conv_lhs => rw [h2]
    simp [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hPQ, Valuation.map_add_eq_of_lt_right, polynomial_rings_eq_of_prime_lem_4 hu hP]
  rw [polynomial_rings_eq_of_prime_lem_4 hu hP, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (poly_le_of_prime_lem hu hs Q)) hs

theorem poly_sum_exists_of_finrank_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s : F} (hd : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {s}) F = 3)
    {g : F} (hg : g ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0 := by
  classical
  set E := IntermediateField.adjoin (PadicAlgCl p) {s} with hE
  have : Module.Finite E F := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set P := minpoly E g with hP
  set n := P.natDegree with hn
  have hc : ∀ k, ∃ r t : Polynomial (PadicAlgCl p), Polynomial.aeval s t ≠ 0 ∧
      ((P.coeff k : E) : F) = Polynomial.aeval s r / Polynomial.aeval s t := by
    intro k
    obtain ⟨r, t, h⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := PadicAlgCl p) ((P.coeff k : E) : F)).mp
        (P.coeff k).2
    by_cases ht : Polynomial.aeval s t = 0
    · exact ⟨0, 1, by simp, by rw [h, ht]; simp⟩
    · exact ⟨r, t, ht, h⟩
  choose r t ht log_height_finrank_eq_zero_of_mvpoly_poly_lem using hc
  have hT : Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  have hA : ∀ k ∈ Finset.range (n + 1),
      Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) =
        ((P.coeff k : E) : F) * Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) := by
    intro k hk
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) t hk, log_height_finrank_eq_zero_of_mvpoly_poly_lem k, map_mul, map_mul,
      div_mul_eq_mul_div, eq_div_iff (ht k)]
    ring
  refine ⟨n, fun k => r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i, ?_, ?_, ?_⟩
  · intro h0
    beta_reduce at h0
    have h1 := hA 0 (by simp)
    rw [h0, map_zero] at h1
    have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hg
    exact mul_ne_zero (fun h => hc0 (by exact_mod_cast h)) hT h1.symm
  · intro h0
    beta_reduce at h0
    have h1 := hA n (by simp)
    rw [h0, map_zero] at h1
    have hc1 : P.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
    rw [hc1] at h1
    simp only [OneMemClass.coe_one, one_mul] at h1
    exact hT h1.symm
  · calc ∑ k ∈ Finset.range (n + 1),
          Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) * g ^ k
        = ∑ k ∈ Finset.range (n + 1),
            Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * (P.coeff k • g ^ k) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hA k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
      _ = Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * Polynomial.aeval g P := by
          rw [← Finset.mul_sum, Polynomial.aeval_eq_sum_range (p := P), ← hn]
      _ = 0 := by rw [hP, minpoly.aeval, mul_zero]

theorem polynomial_rings_prop_of_poly_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : Place (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) {g : F} {n : ℕ}
    {A : ℕ → Polynomial (PadicAlgCl p)}
    (hsum : ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0)
    (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (u g) ≠ 0) : (A 0 * A n).IsRoot s0 := by
  by_contra hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, not_or] at hr
  have h1 : u g ≠ 1 := fun h => matrix_linear_eq_lem_1488 (by rw [h]; exact polynomial_rings_eq_zero_lem_396)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have core_arithmetic_eq_lem_15176 : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Valuation.map_add_eq_of_lt_right,
        poly_eq_of_prime_lem hu hs _ hr.1]
      rw [poly_eq_of_prime_lem hu hs _ hr.1]
      refine Valuation.map_sum_lt u one_ne_zero fun k _ => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (poly_le_of_prime_lem hu hs _))
        (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero k))
    rw [hsum, map_zero] at core_arithmetic_eq_lem_15176
    exact zero_ne_one core_arithmetic_eq_lem_15176
  · have hg0 : u g ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
    have core_arithmetic_eq_lem_15176 : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = u g ^ n := by
      rw [Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, map_mul, map_pow,
        poly_eq_of_prime_lem hu hs _ hr.2, one_mul]
      rw [map_mul, map_pow, poly_eq_of_prime_lem hu hs _ hr.2, one_mul]
      refine Valuation.map_sum_lt u (pow_ne_zero _ hg0) fun k hk => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (poly_le_of_prime_lem hu hs _))
        (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hk))
    rw [hsum, map_zero] at core_arithmetic_eq_lem_15176
    exact pow_ne_zero _ hg0 core_arithmetic_eq_lem_15176.symm

theorem polynomial_rings_prop_of_prime_lem_48 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {h_step_hyp_9940 : ∀ j : Fin 3, ComplexAnalyticNs64 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ (j : Fin 3) (q : PrimePrimeStruct6 p), ComplexAnalyticNs64 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : ConvexMeasureNs1988 α v h_step_hyp_9940 CoreArithmeticNs3214) :
    ∀ g : F, {i | ∃ a, ArtinGaloisNs846 (IsPrimeAbsPrimeEqPred α i) a ∧ IsPolynomialRingsIffPred48 ((primeDef_252 h_step_hyp_9940 CoreArithmeticNs3214 i).u a g) ≠ 0}.Finite := by
  intro g
  classical
  by_cases hg : g = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro i ⟨a, -, h⟩
    rw [hg, map_zero] at h
    exact h polynomial_rings_eq_zero_lem_490
  have hrel : ∀ j : Fin 3, ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval (v j / v (j + 1)) (A k) * g ^ k = 0 :=
    fun j => poly_sum_exists_of_finrank_prime_lem (h.det_eq_lem_342 j).deg hg
  choose n A h_ne_zero_hyp_1368 hAn hsum using hrel
  let B : Finset (PadicAlgCl p) :=
    Finset.univ.biUnion fun j : Fin 3 => (A j 0 * A j (n j)).roots.toFinset
  let cls : PadicAlgCl p → PrimePrimeStruct6 p := fun x =>
    if hx : ‖x‖ = 1 then Quotient.mk (normPrimeDef p) ⟨x, hx⟩ else mvpoly_poly_eq_lem p
  let f : Fin 3 × Option (PadicAlgCl p) → Fin 3 × Option (PrimePrimeStruct6 p) := fun i => (i.1, i.2.map cls)
  refine (Finset.finite_toSet
    ((Finset.univ ×ˢ insert none (B.image some)).image f)).subset ?_
  rintro ⟨j, o⟩ ⟨a, ha, matrix_linear_eq_lem_1488⟩
  rw [Finset.coe_image, Set.mem_image]
  cases o with
  | none => exact ⟨(j, none), by simp, rfl⟩
  | some q =>
    change ArtinGaloisNs846 0 a at ha
    change IsPolynomialRingsIffPred48 ((CoreArithmeticNs3214 j q).u a g) ≠ 0 at matrix_linear_eq_lem_1488
    obtain ⟨matrix_linear_eq_lem_8968, h_step_hyp_30152⟩ := (CoreArithmeticNs3214 j q).place a ha
    have hs : (CoreArithmeticNs3214 j q).u a (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a)) < 1 := by
      have he : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a) =
          v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q) -
            algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [he]
      exact polynomial_rings_ne_zero_lem_22 (matrix_linear_eq_lem_8968.1 _) (by rw [h_step_hyp_30152]; norm_num)
    have witt_subspace_prop_of_mvpoly_poly_lem_138 := polynomial_rings_prop_of_poly_prime_lem_6 matrix_linear_eq_lem_8968 hs (hsum j) matrix_linear_eq_lem_1488
    have hmem : rep q + a ∈ B := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero (h_ne_zero_hyp_1368 j) (hAn j))).mpr witt_subspace_prop_of_mvpoly_poly_lem_138)⟩
    refine ⟨(j, some (rep q + a)), by simp [hmem], ?_⟩
    have polynomial_rings_lt_lem_106 : ‖a‖ < 1 := ha.1
    have hq := prime_norm_eq_lem_2 q
    have hn1 : ‖rep q + a‖ = 1 := by
      have h1 := IsUltrametricDist.norm_add_le_max (rep q) a
      have h2 := IsUltrametricDist.norm_add_le_max (rep q + a) (-a)
      rw [add_neg_cancel_right, norm_neg, hq] at h2
      rw [hq] at h1
      apply le_antisymm
      · exact h1.trans (max_le le_rfl polynomial_rings_lt_lem_106.le)
      · rcases le_max_iff.mp h2 with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt h polynomial_rings_lt_lem_106) (lt_irrefl _)
    have hc0 : cls (rep q + a) = Quotient.mk (normPrimeDef p) ⟨rep q + a, hn1⟩ := dif_pos hn1
    have hc : cls (rep q + a) = q := by
      rw [hc0]
      refine (Quotient.sound (s := normPrimeDef p) ?_).trans (Quotient.out_eq q)
      show ‖(rep q + a) - rep q‖ < 1
      rw [add_sub_cancel_left]
      exact polynomial_rings_lt_lem_106
    show (j, some (cls (rep q + a))) = (j, some q)
    rw [hc]

theorem abs_eq_lem_1100 {γ : Γ} (h0 : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) (ho : IsPolynomialRingsIffPred48 γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe g =>
    simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h2 : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by simpa using ho)
    have hg : g = 1 := by
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      rw [h2]
      rfl
    rw [hg]
    rfl

theorem polynomial_rings_eq_zero_lem_96 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  simp [IsPolynomialRingsIffPred48]
  rfl

theorem polynomial_rings_ne_zero_lem_396 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by
  simp [IsPolynomialRingsIffPred48]

theorem polynomial_rings_eq_lem_7090 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : Place K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  abs_eq_lem_1100 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem polynomial_rings_le_lem_1252 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (polynomial_rings_eq_lem_7090 hu hc).le

theorem polynomial_rings_eq_zero_lem_238 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place K u) {c : K} (h : u (algebraMap K F c) < 1) : c = 0 := by
  by_contra hc
  rw [polynomial_rings_eq_lem_7090 hu hc] at h
  exact lt_irrefl _ h

theorem polynomial_rings_lt_of_poly_nat_deg_lem {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place K u) {g : F} (hg : u g ≤ 1) :
    ∀ (n : ℕ) (P : Polynomial K), P.natDegree = n → P ≠ 0 → u (Polynomial.aeval g P) < 1 →
      ∃ r : K, u (g - algebraMap K F r) < 1 := by
  intro n
  induction n with
  | zero =>
    intro P hn hP hlt
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    simp only [Polynomial.aeval_C] at hlt
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    exact absurd hlt (by rw [polynomial_rings_eq_lem_7090 hu hc]; exact lt_irrefl _)
  | succ n ih =>
    intro P hn hP hlt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hmul := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
    by_cases h1 : u (g - algebraMap K F r) < 1
    · exact ⟨r, h1⟩
    · have hle : u (g - algebraMap K F r) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le hg (polynomial_rings_le_lem_1252 hu r))
      have heq : u (g - algebraMap K F r) = 1 := le_antisymm hle (not_lt.mp h1)
      have h_ne_zero_hyp_604 : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
        intro hQ
        rw [hQ, mul_zero] at hmul
        exact hP hmul.symm
      have hX : Polynomial.aeval g (Polynomial.X - Polynomial.C r) = g - algebraMap K F r := by
        simp
      refine ih _ ?_ h_ne_zero_hyp_604 ?_
      · rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), hn,
          Polynomial.natDegree_X_sub_C]
        rfl
      · rw [← hmul, map_mul, map_mul, hX, heq, one_mul] at hlt
        exact hlt

theorem poly_le_lem_54 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place K u) {g : F} (hg : u g ≤ 1) (P : Polynomial K) :
    u (Polynomial.aeval g P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (polynomial_rings_le_lem_1252 hu _) (pow_le_one' hg _)

theorem polynomial_rings_le_lem_864 {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (E : IntermediateField K F) [FiniteDimensional E F] (hE : ∀ e : E, e ≠ 0 → u (e : F) = 1)
    (g : F) : u g ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  have h0 := minpoly.aeval E g
  rw [(minpoly.monic hint).as_sum] at h0
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h0
  have hsum : u (∑ i ∈ Finset.range (minpoly E g).natDegree,
      algebraMap E F ((minpoly E g).coeff i) * g ^ i) < u g ^ (minpoly E g).natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt)))
    intro i hi
    rw [map_mul, map_pow]
    have hc : u (algebraMap E F ((minpoly E g).coeff i)) ≤ 1 := by
      by_cases h : (minpoly E g).coeff i = 0
      · simp [h]
      · exact (hE _ h).le
    calc u (algebraMap E F ((minpoly E g).coeff i)) * u g ^ i ≤ u g ^ i :=
          mul_le_of_le_one_left' hc
      _ < u g ^ (minpoly E g).natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have h1 := eq_neg_of_add_eq_zero_left h0
  rw [← map_pow, h1, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem polynomial_rings_ne_zero_lem_212 {F : Type} [Field F] {u : Valuation F Γ} {g : F}
    (hg : IsPolynomialRingsIffPred48 (u g) ≠ 0) : g ≠ 0 ∧ u g ≠ 1 := by
  constructor
  · rintro rfl
    rw [map_zero, polynomial_rings_ne_zero_lem_396] at hg
    exact hg rfl
  · intro h
    rw [h, polynomial_rings_eq_zero_lem_96] at hg
    exact hg rfl

theorem polynomial_rings_lt_lem_126 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place K u) {matrixLinearDef_936 : F} (h_ne_zero_hyp_1852 : matrixLinearDef_936 ≠ 0) (hg0 : u matrixLinearDef_936 ≠ 1) {s : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K {s}) F) (hs : u s ≤ 1) :
    ∃ b : K, u (s - algebraMap K F b) < 1 := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hP : ∀ P : Polynomial K, P ≠ 0 → u (Polynomial.aeval s P) = 1 := by
    intro P hP
    refine le_antisymm (poly_le_lem_54 hu hs P) (not_lt.mp fun hlt => ?_)
    obtain ⟨b, hb⟩ := polynomial_rings_lt_of_poly_nat_deg_lem hu hs _ P rfl hP hlt
    exact (not_lt.mpr (hno b)) hb
  have hE : ∀ e : IntermediateField.adjoin K {s}, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, t, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ := (IntermediateField.mem_adjoin_simple_iff K (e : F)).mp e.2
    have matrix_linear_eq_zero_lem_1192 : (e : F) ≠ 0 := by simpa using he
    have hr : r ≠ 0 := by rintro rfl; simp at log_height_finrank_eq_zero_of_mvpoly_poly_lem; exact he log_height_finrank_eq_zero_of_mvpoly_poly_lem
    have ht : t ≠ 0 := by rintro rfl; simp at log_height_finrank_eq_zero_of_mvpoly_poly_lem; exact he log_height_finrank_eq_zero_of_mvpoly_poly_lem
    rw [log_height_finrank_eq_zero_of_mvpoly_poly_lem, map_div₀, hP r hr, hP t ht, div_one]
  have h1 := polynomial_rings_le_lem_864 u _ hE matrixLinearDef_936
  have h2 := polynomial_rings_le_lem_864 u _ hE matrixLinearDef_936⁻¹
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr h_ne_zero_hyp_1852))] at h2
  exact hg0 (le_antisymm h1 h2)

theorem polynomial_rings_lt_lem_76 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h_step_hyp_26740 : u h ≤ 1) :
    u (g * h - algebraMap K F (c * d)) < 1 := by
  have e : g * h - algebraMap K F (c * d) =
      (g - algebraMap K F c) * h + algebraMap K F c * (h - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hg h_step_hyp_26740
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (polynomial_rings_le_lem_1252 hu c)

theorem polynomial_rings_lt_lem_230 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : Place K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h1 : u h = 1) :
    u (g / h - algebraMap K F (c / d)) < 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h1] at hh
    exact lt_irrefl _ hh
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hd' : algebraMap K F d ≠ 0 := by simpa using hd
  have e : g / h - algebraMap K F (c / d) = ((g - algebraMap K F c) * algebraMap K F d
      - algebraMap K F c * (h - algebraMap K F d)) / (h * algebraMap K F d) := by
    rw [map_div₀]
    field_simp
    ring
  rw [e, map_div₀, map_mul, h1, polynomial_rings_eq_lem_7090 hu hd, one_mul, div_one]
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  apply max_lt
  · rw [map_mul, polynomial_rings_eq_lem_7090 hu hd, mul_one]; exact hg
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (polynomial_rings_le_lem_1252 hu c)

theorem norm_le_of_prime_lem_86 {p : ℕ} [Fact p.Prime] {α a b c : PadicAlgCl p} (hα : 1 < ‖α‖)
    (hs : a + b + c = α) (hp : a * b * c = 1) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    (‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖α‖) ∨ (‖α‖ ≤ ‖b‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖b‖) ∨
      (‖α‖ ≤ ‖c‖ ∧ ‖b‖ < ‖α‖ ∧ ‖c‖ = ‖a‖) := by
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = 1 := by rw [← norm_mul, ← norm_mul, hp, norm_one]
  have hbc : ‖b + c‖ ≤ max ‖b‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
  have hsum : a + (b + c) = α := by rw [← hs]; ring
  have hA : ‖α‖ ≤ ‖a‖ := by
    rw [← hsum]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le le_rfl (hbc.trans (max_le hb hc)))
  have polynomial_rings_eq_lem_496 := norm_nonneg b
  have hc0 := norm_nonneg c
  have ha0 := norm_nonneg a
  have h_eq_hyp_6070 : ¬ (‖α‖ ≤ ‖b‖ ∧ ‖α‖ ≤ ‖c‖) := by
    rintro ⟨h1, h2⟩
    have h3 : ‖α‖ * ‖α‖ * ‖α‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
      mul_le_mul (mul_le_mul hA h1 (by positivity) ha0) h2 (by positivity) (by positivity)
    rw [hn] at h3
    nlinarith
  have heq : ∀ x : ℝ, ‖b + c‖ ≤ x → x < ‖a‖ → ‖a‖ = ‖α‖ := by
    intro x hx hxa
    have hlt : ‖b + c‖ < ‖a‖ := lt_of_le_of_lt hx hxa
    have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [hsum, max_eq_left hlt.le] at h1
    exact h1.symm
  by_cases h1 : ‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖
  · left
    exact ⟨h1.1, h1.2, heq _ hbc (max_lt (h1.1.trans_le hA) (h1.2.trans_le hA))⟩
  · right
    have h_mem_hyp_3830 : ‖α‖ ≤ ‖b‖ ∨ ‖α‖ ≤ ‖c‖ := by
      by_contra h
      simp only [not_or, not_le] at h
      exact h1 h
    rcases h_mem_hyp_3830 with hb1 | hc1
    · left
      have polynomial_rings_eq_lem_148 : ‖c‖ < ‖α‖ := not_le.mp fun h => h_eq_hyp_6070 ⟨hb1, h⟩
      refine ⟨hb1, polynomial_rings_eq_lem_148, ?_⟩
      by_contra coeff_ne_zero_of_val_lem
      have hlt' : ‖b‖ < ‖a‖ := lt_of_le_of_ne hb (Ne.symm coeff_ne_zero_of_val_lem)
      have h2 := heq _ hbc (max_lt hlt' (polynomial_rings_eq_lem_148.trans_le hA))
      linarith
    · right
      have hbl : ‖b‖ < ‖α‖ := not_le.mp fun h => h_eq_hyp_6070 ⟨h, hc1⟩
      refine ⟨hc1, hbl, ?_⟩
      by_contra coeff_ne_zero_of_val_lem
      have hlt' : ‖c‖ < ‖a‖ := lt_of_le_of_ne hc coeff_ne_zero_of_val_lem
      have h2 := heq _ hbc (max_lt (hbl.trans_le hA) hlt')
      linarith

theorem polynomial_rings_prop_of_prime_lem_44 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {h_step_hyp_9940 : ∀ j : Fin 3, ComplexAnalyticNs64 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ (j : Fin 3) (q : PrimePrimeStruct6 p),
      ComplexAnalyticNs64 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : ConvexMeasureNs1988 α v h_step_hyp_9940 CoreArithmeticNs3214) {u : Valuation F Γ} (hu : Place (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb : ‖b‖ = 1) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, ArtinGaloisNs846 (IsPrimeAbsPrimeEqPred α i) a ∧ ∀ g, u g ≤ 1 ↔ (primeDef_252 h_step_hyp_9940 CoreArithmeticNs3214 i).u a g ≤ 1 := by
  have hq : ‖rep (Quotient.mk (normPrimeDef p) ⟨b, hb⟩) - b‖ < 1 :=
    Quotient.mk_out (s := normPrimeDef p) ⟨b, hb⟩
  have hIn : ArtinGaloisNs846 (0 : PadicAlgCl p) (b - rep (Quotient.mk (normPrimeDef p) ⟨b, hb⟩)) :=
    ⟨by rw [norm_sub_rev]; exact hq, Or.inl rfl⟩
  refine ⟨(j, some (Quotient.mk (normPrimeDef p) ⟨b, hb⟩)), _, hIn, ?_⟩
  refine (h.prop_fld_2114 j _).only _ u t hIn hu ?_ ht hη
  convert hs using 2
  rw [map_sub (algebraMap (PadicAlgCl p) F)]
  ring

theorem polynomial_rings_prop_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {h_step_hyp_9940 : ∀ j : Fin 3, ComplexAnalyticNs64 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ (j : Fin 3) (q : PrimePrimeStruct6 p),
      ComplexAnalyticNs64 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : ConvexMeasureNs1988 α v h_step_hyp_9940 CoreArithmeticNs3214) {u : Valuation F Γ} (hu : Place (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb1 : ‖b‖ < 1) (hb2 : ‖α⁻¹ ^ 3‖ < ‖b‖) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, ArtinGaloisNs846 (IsPrimeAbsPrimeEqPred α i) a ∧ ∀ g, u g ≤ 1 ↔ (primeDef_252 h_step_hyp_9940 CoreArithmeticNs3214 i).u a g ≤ 1 :=
  ⟨(j, none), b, ⟨hb1, Or.inr hb2⟩, (h.val_fld_972 j).only b u t ⟨hb1, Or.inr hb2⟩ hu hs ht hη⟩

theorem polynomial_rings_prop_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {h_step_hyp_9940 : ∀ j : Fin 3, ComplexAnalyticNs64 l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {CoreArithmeticNs3214 : ∀ (j : Fin 3) (q : PrimePrimeStruct6 p), ComplexAnalyticNs64 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : ConvexMeasureNs1988 α v h_step_hyp_9940 CoreArithmeticNs3214) :
    ∀ u, Place (PadicAlgCl p) u → (∃ g, IsPolynomialRingsIffPred48 (u g) ≠ 0) →
      ∃ i a, ArtinGaloisNs846 (IsPrimeAbsPrimeEqPred α i) a ∧ ∀ g, u g ≤ 1 ↔ (primeDef_252 h_step_hyp_9940 CoreArithmeticNs3214 i).u a g ≤ 1 := by
  intro u hu hnt
  obtain ⟨matrixLinearDef_936, hg0⟩ := hnt
  obtain ⟨h_ne_zero_hyp_1852, h_step_hyp_46728⟩ := polynomial_rings_ne_zero_lem_212 hg0
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.matrix_linear_mem_of_mvpoly_poly_lem_134
    rw [norm_zero] at this
    linarith
  have h_step_hyp_58234 : u (algebraMap (PadicAlgCl p) F α) = 1 := polynomial_rings_eq_lem_7090 hu hα0
  by_cases core_arithmetic_eq_lem_7230 : ∀ i, u (v i) ≤ 1
  · have matrix_linear_le_lem_796 : ∀ i, u (v i) = 1 := by
      intro i
      refine le_antisymm (core_arithmetic_eq_lem_7230 i) (not_lt.mp fun hlt => ?_)
      have hp := congrArg u (h.det_eq_lem_342 i).prod
      rw [map_mul, map_mul, map_one] at hp
      have h1 : u (v i) * u (v (i + 1)) * u (v (i + 2)) < 1 :=
        mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hlt (core_arithmetic_eq_lem_7230 _)) (core_arithmetic_eq_lem_7230 _)
      rw [hp] at h1
      exact lt_irrefl _ h1
    have h_step_hyp_1396 : ∀ j : Fin 3, ∃ b : PadicAlgCl p,
        u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1 := by
      intro j
      have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl p) {v j / v (j + 1)}) F :=
        Module.finite_of_finrank_pos (by rw [(h.det_eq_lem_342 j).deg]; norm_num)
      exact polynomial_rings_lt_lem_126 hu h_ne_zero_hyp_1852 h_step_hyp_46728 hfin (by rw [map_div₀, matrix_linear_le_lem_796, matrix_linear_le_lem_796, div_one])
    choose bs hbs using h_step_hyp_1396
    have hres : ∀ i : Fin 3, ∃ x : PadicAlgCl p, u (v i - algebraMap (PadicAlgCl p) F x) < 1 := by
      intro i
      have core_arithmetic_eq_lem_15176 : v i ^ 3 = (v i / v (i + 1)) / (v (i + 2) / v (i + 2 + 1)) := by
        have hp := (h.det_eq_lem_342 i).prod
        have h1 : v i ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2 : v (i + 1) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2' : v (i + 2) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        rw [h3]
        field_simp
        linear_combination hp
      have h_step_hyp_36490 : u (v i ^ 3 - algebraMap (PadicAlgCl p) F (bs i / bs (i + 2))) < 1 := by
        rw [core_arithmetic_eq_lem_15176]
        refine polynomial_rings_lt_lem_230 hu (hbs i) (hbs (i + 2)) ?_
        rw [map_div₀, matrix_linear_le_lem_796, matrix_linear_le_lem_796, div_one]
      refine polynomial_rings_lt_of_poly_nat_deg_lem hu (matrix_linear_le_lem_796 i).le 3
        (Polynomial.X ^ 3 - Polynomial.C (bs i / bs (i + 2))) Polynomial.natDegree_X_pow_sub_C
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _) ?_
      simpa using h_step_hyp_36490
    choose r hr using hres
    have h_sum_hyp_94 : ∀ j : Fin 3, r j + r (j + 1) + r (j + 2) = α := by
      intro j
      have e : algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α) =
          -((v j - algebraMap (PadicAlgCl p) F (r j)) +
            (v (j + 1) - algebraMap (PadicAlgCl p) F (r (j + 1))) +
            (v (j + 2) - algebraMap (PadicAlgCl p) F (r (j + 2)))) := by
        rw [map_sub, map_add, map_add, ← (h.det_eq_lem_342 j).sum]
        ring
      have hlt : u (algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α)) < 1 := by
        rw [e, Valuation.map_neg]
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hr j) (hr _)) (hr _)
      exact sub_eq_zero.mp (polynomial_rings_eq_zero_lem_238 hu hlt)
    have h_step_hyp_39072 : ∀ j : Fin 3, r j * r (j + 1) * r (j + 2) = 1 := by
      intro j
      have h2 := polynomial_rings_lt_lem_76 hu
        (polynomial_rings_lt_lem_76 hu (hr j) (hr (j + 1)) (core_arithmetic_eq_lem_7230 _)) (hr (j + 2)) (core_arithmetic_eq_lem_7230 _)
      rw [(h.det_eq_lem_342 j).prod] at h2
      have hlt : u (algebraMap (PadicAlgCl p) F (1 - r j * r (j + 1) * r (j + 2))) < 1 := by
        rw [map_sub, map_one]
        exact h2
      exact (sub_eq_zero.mp (polynomial_rings_eq_zero_lem_238 hu hlt)).symm
    have hr0 : ∀ j, r j ≠ 0 := fun j hj => by
      have := h_step_hyp_39072 j
      rw [hj] at this
      simp at this
    have hsj : ∀ j : Fin 3, u (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (r j / r (j + 1))) < 1 :=
      fun j => polynomial_rings_lt_lem_230 hu (hr j) (hr (j + 1)) (matrix_linear_le_lem_796 _)
    have h_step_hyp_8838 : ∀ j : Fin 3, u (v (j + 2) / algebraMap (PadicAlgCl p) F α -
        algebraMap (PadicAlgCl p) F (r (j + 2) / α)) < 1 :=
      fun j => polynomial_rings_lt_lem_230 hu (hr (j + 2))
        (by rw [sub_self, map_zero]; exact zero_lt_one) h_step_hyp_58234
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖r i‖)
    have hpos : ∀ j, 0 < ‖r j‖ := fun j => norm_pos_iff.mpr (hr0 j)
    have hA : 0 < ‖α‖ := lt_trans zero_lt_one h.matrix_linear_mem_of_mvpoly_poly_lem_134
    have hn : ‖r m‖ * ‖r (m + 1)‖ * ‖r (m + 2)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, h_step_hyp_39072 m, norm_one]
    rcases norm_le_of_prime_lem_86 h.matrix_linear_mem_of_mvpoly_poly_lem_134 (h_sum_hyp_94 m) (h_step_hyp_39072 m) (hm _) (hm _) with
      ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩
    · refine polynomial_rings_prop_of_prime_lem_16 h hu (m + 2) _ _ ?_ ?_ ?_ (hsj _) (h_step_hyp_8838 _)
      · rw [norm_div, h3, div_lt_one (hpos _), ha]
        exact hc
      · rw [ha] at hn
        have hinv : ‖α‖⁻¹ = ‖r (m + 1)‖ * ‖r (m + 2)‖ :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hn)
        rw [norm_div, h3, norm_pow, norm_inv, ha, div_eq_mul_inv,
          show ‖α‖⁻¹ ^ 3 = ‖α‖⁻¹ ^ 2 * ‖α‖⁻¹ by ring]
        apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hA)
        rw [hinv]
        have h1 := hpos (m + 1)
        have h2 := hpos (m + 2)
        nlinarith [mul_pos (mul_pos (mul_pos h2 h2) h1) (sub_pos.mpr hb),
          congrArg (· * ‖r (m + 2)‖) hn]
      · rw [norm_div, h4, div_lt_one hA]
        exact hb
    · refine polynomial_rings_prop_of_prime_lem_44 h hu m _ _ ?_ ?_ (hsj _) (h_step_hyp_8838 _)
      · rw [norm_div, ha, div_self (hpos _).ne']
      · rw [norm_div, div_lt_one hA]
        exact hc
    · refine polynomial_rings_prop_of_prime_lem_44 h hu (m + 2) _ _ ?_ ?_ (hsj _) (h_step_hyp_8838 _)
      · rw [norm_div, h3, ha, div_self (hpos _).ne']
      · rw [norm_div, h4, div_lt_one hA]
        exact hc
  · rw [not_forall] at core_arithmetic_eq_lem_7230
    obtain ⟨m, hm⟩ := core_arithmetic_eq_lem_7230
    rw [not_le] at hm
    have h_eq_hyp_6070 : ∃ j : Fin 3, 1 < u (v j) ∧ 1 < u (v (j + 1)) ∧ u (v (j + 2)) < 1 := by
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 := (h.det_eq_lem_342 m).sum
      have matrix_linear_eq_lem_7668 := congrArg u (h.det_eq_lem_342 m).prod
      rw [map_mul, map_mul, map_one] at matrix_linear_eq_lem_7668
      by_cases h1 : 1 < u (v (m + 1))
      · refine ⟨m, hm, h1, not_le.mp fun hle => ?_⟩
        have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm h1.le) hle
        rw [matrix_linear_eq_lem_7668] at h5
        exact lt_irrefl _ h5
      · by_cases h2 : 1 < u (v (m + 2))
        · refine ⟨m + 2, h2, by rw [h3]; exact hm, ?_⟩
          rw [h4]
          refine not_le.mp fun hle => ?_
          have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm hle) h2.le
          rw [matrix_linear_eq_lem_7668] at h5
          exact lt_irrefl _ h5
        · exfalso
          rw [not_lt] at h1 h2
          have e : v m = algebraMap (PadicAlgCl p) F α - v (m + 1) - v (m + 2) := by
            rw [← polynomial_rings_eq_of_mvpoly_poly_lem_560]; ring
          have hle : u (v m) ≤ 1 := by
            rw [e]
            exact (Valuation.map_sub _ _ _).trans
              (max_le ((Valuation.map_sub _ _ _).trans (max_le h_step_hyp_58234.le h1)) h2)
          exact absurd hm (not_lt.mpr hle)
    obtain ⟨j, hj1, hj2, h_step_hyp_19028⟩ := h_eq_hyp_6070
    refine polynomial_rings_prop_of_prime_lem_44 h hu j (-1) 0 (by simp) (by simp) ?_ ?_
    · have hv1 : v (j + 1) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hj2
        exact absurd hj2 (not_lt.mpr zero_le)
      have e : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (-1) =
          (algebraMap (PadicAlgCl p) F α - v (j + 2)) / v (j + 1) := by
        rw [← (h.det_eq_lem_342 j).sum]
        field_simp
        simp
      rw [e, map_div₀, div_lt_one₀ (lt_trans zero_lt_one hj2)]
      exact lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le h_step_hyp_58234.le h_step_hyp_19028.le)) hj2
    · rw [map_zero, sub_zero, map_div₀, h_step_hyp_58234, div_one]
      exact h_step_hyp_19028

end PolynomialRingsNs2254

theorem polynomial_rings_eq_lem_940 : IsCoreArithmeticEqPred2200 := by
  intro hC hG hU h_finite_hyp_214 p _ F _ _ D l α x y hl hd hα
  classical
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  set v := PolynomialRingsNs2254.primeDef_176 x y with core_arithmetic_eq_lem_15176
  have hT := PolynomialRingsNs2254.polynomial_rings_prop_of_prime_norm_lem hd hα
  have hE := fun j => PolynomialRingsNs2254.norm_ne_zero_of_prime_lem_12 (hT j) hα
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have h_eq_hyp_3496 : α ^ 3 ≠ 27 := by
    intro h
    have h1 : ‖α ^ 3‖ = ‖(27 : PadicAlgCl p)‖ := by rw [h]
    have h2 : ‖(27 : PadicAlgCl p)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      simpa using this
    rw [norm_pow] at h1
    have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ hα (by norm_num)
    linarith
  have h_step_hyp_62800 : IsDerivNormExistsPred D := h_finite_hyp_214 p F D α x y hd h_eq_hyp_3496
  have h_le_hyp_4726 : ∀ j : Fin 3, ∃ H : ComplexAnalyticNs64 l D (v j / v (j + 1)) (α⁻¹ ^ 3),
      H.toCoreArithmeticNs228.MatrixLinearNs364 (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      MatrixLinearNs1334 (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j => hC p F D l _ _ _ _ hl (hE j).1 (hE j).2.2
  choose h_step_hyp_9940 hAF h_eq_hyp_2550 using h_le_hyp_4726
  have h_step_hyp_53560 : ∀ (j : Fin 3) (q : PolynomialRingsNs2254.PrimePrimeStruct6 p),
      ∃ H : ComplexAnalyticNs64 l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (PolynomialRingsNs2254.rep (p := p) q)) 0,
      H.toCoreArithmeticNs228.MatrixLinearNs364 (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      MatrixLinearNs1334 (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (PolynomialRingsNs2254.rep (p := p) q)) (0 : PadicAlgCl p)
        (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j q => hC p F D l _ _ _ _ hl ((hE j).2.1 _ (PolynomialRingsNs2254.prime_norm_eq_lem_2 q))
      (by rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact (hE j).2.2)
  choose CoreArithmeticNs3214 hDF h_eq_hyp_7458 using h_step_hyp_53560
  have hW : ∀ (i : Fin 3 × Option (PolynomialRingsNs2254.PrimePrimeStruct6 p)) (b : Bool), ∃ w : Valuation F Γ,
      (b = false → PolynomialRingsNs2254.IsPrimeAbsPrimeEqPred α i ≠ 0) → PolynomialRingsNs2254.IsPrimePropPred16 (PolynomialRingsNs2254.primeDef_252 h_step_hyp_9940 CoreArithmeticNs3214 i) b w := by
    intro i b
    by_cases hb : b = false → PolynomialRingsNs2254.IsPrimeAbsPrimeEqPred α i ≠ 0
    · obtain ⟨w, hw⟩ := hG p F D l _ _ (PolynomialRingsNs2254.primeDef_252 h_step_hyp_9940 CoreArithmeticNs3214 i) b hb
      exact ⟨w, fun _ => hw⟩
    · exact ⟨(hG p F D l _ _ (PolynomialRingsNs2254.primeDef_252 h_step_hyp_9940 CoreArithmeticNs3214 i) true (by simp)).choose, fun h => absurd h hb⟩
  choose W hW using hW
  let polynomialRingsDef_892 : Fin 3 → Option (Option (PolynomialRingsNs2254.PrimePrimeStruct6 p)) → Valuation F Γ :=
    fun j d => W (PolynomialRingsNs2254.polyPrimeDef_4 j d).1 (PolynomialRingsNs2254.polyPrimeDef_4 j d).2
  have h_step_hyp_28524 : ∀ j : Fin 3, PolynomialRingsNs2254.IsWittSubspaceLePred52 α (v j) (v (j + 1)) (v (j + 2)) (v (j + 2) / v (j + 2 + 1))
      (h_step_hyp_9940 j) (h_step_hyp_9940 (j + 2)) (CoreArithmeticNs3214 j) (polynomialRingsDef_892 j) := by
    intro j
    have h_prime_mem_hyp_6 : PolynomialRingsNs2254.CoreArithmeticNs1322 D α (v (j + 2)) (v j) (v (j + 1)) := by
      have := hT (j + 2); rwa [h3, h4] at this
    exact
      { coeffAbsSumDef := hl, flow := h_step_hyp_62800, matrix_linear_mem_of_mvpoly_poly_lem_134 := hα, det_eq_lem_342 := hT j, val_fld_5314 := h_prime_mem_hyp_6
        abs_eq_lem_1152 := by rw [h3]
        val_fld_972 := hAF j, val_fld_1212 := h_eq_hyp_2550 j
        val_fld_3564 := by have := hAF (j + 2); rwa [h4] at this
        h_step_hyp_2748 := by have := h_eq_hyp_2550 (j + 2); rwa [h4] at this
        prop_fld_2114 := hDF j, prop_fld_2024 := h_eq_hyp_7458 j
        matrix_linear_prop_of_analytic_matrix_lem := hW (j, none) true (by simp)
        val_fld_2962 := hW (j + 2, none) false (fun _ => hc0)
        prop_fld_1200 := fun q => hW (j, some q) true (by simp) }
  let S : Fin 3 → CoreArithmeticNs212 p (PadicAlgCl p) F D := fun j =>
    { polynomial_rings_lt_lem_158 := PolynomialRingsNs2254.polynomial_rings_lt_lem_158 (polynomialRingsDef_892 j)
      δ0 := (CoreArithmeticNs3214 j (PolynomialRingsNs2254.mvpoly_poly_eq_lem p)).δ 0
      Dir := Option (Option (PolynomialRingsNs2254.PrimePrimeStruct6 p))
      w := polynomialRingsDef_892 j
      δ := PolynomialRingsNs2254.primeDef_24 (h_step_hyp_9940 j) (h_step_hyp_9940 (j + 2)) (CoreArithmeticNs3214 j)
      small := (PolynomialRingsNs2254.polynomial_rings_prop_of_prime_lem (h_step_hyp_28524 j)).1
      prop_fld_810 := (PolynomialRingsNs2254.polynomial_rings_prop_of_prime_lem (h_step_hyp_28524 j)).2.1
      size := PolynomialRingsNs2254.polynomial_rings_prop_of_prime_lem_58 (h_step_hyp_28524 j)
      const := (PolynomialRingsNs2254.polynomial_rings_prop_of_prime_lem (h_step_hyp_28524 j)).2.2.2.2
      scale := (PolynomialRingsNs2254.polynomial_rings_prop_of_prime_lem (h_step_hyp_28524 j)).2.2.1
      value := by
        rintro (_ | _ | q)
        · exact (h_step_hyp_28524 j).matrix_linear_prop_of_analytic_matrix_lem.2.2.2
        · exact (h_step_hyp_28524 j).val_fld_2962.2.2.2
        · exact ((h_step_hyp_28524 j).prop_fld_1200 q).2.2.2
      fin := (PolynomialRingsNs2254.abs_prop_of_prime_lem (h_step_hyp_28524 j)).1
      sum := (PolynomialRingsNs2254.abs_prop_of_prime_lem (h_step_hyp_28524 j)).2.1
      regular := (PolynomialRingsNs2254.abs_prop_of_prime_lem (h_step_hyp_28524 j)).2.2
      matrix_linear_eq_lem_1908 := (PolynomialRingsNs2254.polynomial_rings_prop_of_prime_lem (h_step_hyp_28524 j)).2.2.2.1
      ap := by
        rintro (_ | _ | q)
        · exact (h_step_hyp_28524 j).matrix_linear_prop_of_analytic_matrix_lem.2.1
        · exact (h_step_hyp_28524 j).val_fld_2962.2.1
        · exact ((h_step_hyp_28524 j).prop_fld_1200 q).2.1
      compat := PolynomialRingsNs2254.polynomial_rings_prop_of_prime_lem_30 (h_step_hyp_28524 j) hU }
  have matrix_linear_le_lem_2438 : PolynomialRingsNs2254.ConvexMeasureNs1988 α v h_step_hyp_9940 CoreArithmeticNs3214 :=
    { coeffAbsSumDef := hl, flow := h_step_hyp_62800, matrix_linear_mem_of_mvpoly_poly_lem_134 := hα, det_eq_lem_342 := hT, val_fld_972 := hAF, val_fld_1212 := h_eq_hyp_2550, prop_fld_2114 := hDF, prop_fld_2024 := h_eq_hyp_7458 }
  let A : MatrixLinearNs52 l D :=
    { V := Fin 3
      finite := inferInstance
      root := 0
      S := S
      I := Fin 3 × Option (PolynomialRingsNs2254.PrimePrimeStruct6 p)
      z := PolynomialRingsNs2254.mvpolyPolyDef_626 v
      c := PolynomialRingsNs2254.IsPrimeAbsPrimeEqPred α
      H := PolynomialRingsNs2254.primeDef_252 h_step_hyp_9940 CoreArithmeticNs3214
      core_arithmetic_eq_lem_4396 := fun e => PolynomialRingsNs2254.polyPrimeDef_4 e.1 e.2
      inj := by
        rintro ⟨j, d⟩ ⟨j', d'⟩ h
        rcases d with _ | _ | q <;> rcases d' with _ | _ | q' <;>
          simp only [PolynomialRingsNs2254.polyPrimeDef_4, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
            Option.some.injEq, add_left_inj] at h
        · subst h; rfl
        · subst h; rfl
        · obtain ⟨rfl, rfl⟩ := h; rfl
      combinatorics_graph_eq_lem_462 := by
        rintro ⟨j, _ | q⟩ (_ | _) hb
        · exact ⟨⟨j + 1, some none⟩, by simp [PolynomialRingsNs2254.polyPrimeDef_4, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        · exact ⟨⟨j, none⟩, rfl⟩
        · exact absurd rfl (hb rfl)
        · exact ⟨⟨j, some (some q)⟩, rfl⟩
      germ := by
        rintro ⟨j, _ | _ | q⟩
        · exact ⟨(h_step_hyp_28524 j).matrix_linear_prop_of_analytic_matrix_lem.1, rfl⟩
        · exact ⟨(h_step_hyp_28524 j).val_fld_2962.1, rfl⟩
        · exact ⟨((h_step_hyp_28524 j).prop_fld_1200 q).1, rfl⟩
      prop_fld_1790 := by
        rintro ⟨j, _ | q⟩
        · exact (PolynomialRingsNs2254.polynomial_rings_prop_of_prime_norm_lem_8 (l := l) (hT j) hα).1 _ (hAF j)
        · exact (PolynomialRingsNs2254.polynomial_rings_prop_of_prime_norm_lem_8 (l := l) (hT j) hα).2 _ (PolynomialRingsNs2254.prime_norm_eq_lem_2 q) _ (hDF j q)
      two := by
        intro j
        refine ⟨fun b => if b then none else some none, ?_⟩
        rintro (_ | _ | q) h
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
        · exact absurd rfl h
      conn := by
        have step : ∀ j : Fin 3, ∃ d d', (PolynomialRingsNs2254.polyPrimeDef_4 (p := p) j d).1 = (PolynomialRingsNs2254.polyPrimeDef_4 (p := p) (j + 1) d').1 :=
          fun j => ⟨none, some none, by simp [PolynomialRingsNs2254.polyPrimeDef_4, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        intro k
        fin_cases k
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (step 0)
        · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (step 0)) (step 1)
      abs_sum_le_of_matrix_det_lem := PolynomialRingsNs2254.polynomial_rings_prop_of_prime_lem_48 matrix_linear_le_lem_2438
      all := PolynomialRingsNs2254.polynomial_rings_prop_of_prime_lem_6 matrix_linear_le_lem_2438 }
  refine ⟨A, ?_⟩
  rintro ⟨j, _ | q⟩
  · exact ⟨_, _, (hE j).1, hAF j, h_eq_hyp_2550 j⟩
  · exact ⟨_, _, (hE j).2.1 _ (PolynomialRingsNs2254.prime_norm_eq_lem_2 q), hDF j q, h_eq_hyp_7458 j q⟩

end Arithmetic2.ArtinGaloisNs304
