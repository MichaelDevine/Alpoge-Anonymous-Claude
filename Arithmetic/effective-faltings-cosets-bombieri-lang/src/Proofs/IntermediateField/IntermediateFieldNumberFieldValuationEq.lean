module
public import Proofs.NumberField.NumberFieldPlaceMvpoly32
public import Proofs.NumberField.NumberFieldPlacePolyLe
public import Proofs.Derivation.DerivationPolySubmoduleEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.AuxNs6103.AuxNs155
open aux_sym_4157 NumberField Height IsDedekindDomain Module
open scoped Polynomial

theorem aeval_eq_lem_41 {L : Type} [CommRing L] (y : Fin 2 → L) :
    MvPolynomial.aeval y (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
      MvPolynomial (Fin 2) ℤ) = y 0 * y 1 * (y 1 - y 0) := by
  simp

theorem aux_eq_lem_1443 :
    IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) = ⊤ := by
  have hX : RatFunc.X ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) :=
    IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hp : ∀ p : ℚ[X],
      algebraMap ℚ[X] (RatFunc ℚ) p ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, poly_alg_hom_eq_lem_10]
      exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hX n)
  rw [eq_top_iff]
  intro f _
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hp _) (hp _)

def mvpolyMatrixAlgHomDef : Pair where
  K := RatFunc ℚ
  charZero := charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  intermediate_field_fld_3 := aux_eq_lem_1443
  n := 1
  aux_sym_1508 := derivationSubmoduleDef_3
  r := 1
  g _ := MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)
  deg _ := 3
  homogeneous _ := ((MvPolynomial.isHomogeneous_X ℤ 0).mul (MvPolynomial.isHomogeneous_X ℤ 1)).mul
    ((MvPolynomial.isHomogeneous_X ℤ 1).sub (MvPolynomial.isHomogeneous_X ℤ 0))
  proper := ⟨0, by
    rw [aeval_eq_lem_41]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact mul_ne_zero RatFunc.X_ne_zero aux_ne_zero_lem_558⟩

def aux_sym_10197 : mvpolyMatrixAlgHomDef.K := RatFunc.X

theorem aux_ne_zero_lem_753 : aux_sym_10197 ≠ 0 := RatFunc.X_ne_zero

theorem aux_ne_zero_lem_546 : aux_sym_10197 - 1 ≠ 0 := aux_ne_zero_lem_558

theorem aux_eq_lem_11478 : mvpolyMatrixAlgHomDef.aux_sym_1508 ⟨0, Nat.one_pos⟩ = aux_sym_1376 := aux_eq_lem_2586 _

theorem aux_eq_lem_2347 : mvpolyMatrixAlgHomDef.aux_sym_1508 ⟨0, Nat.one_pos⟩ aux_sym_10197 = (1 : mvpolyMatrixAlgHomDef.K) := by
  rw [aux_eq_lem_11478]
  exact aux_eq_lem_13118

theorem aux_eq_lem_13337 :
    mvpolyMatrixAlgHomDef.aux_sym_1508 ⟨0, Nat.one_pos⟩ (aux_sym_10197 - 1) = (1 : mvpolyMatrixAlgHomDef.K) := by
  rw [map_sub, aux_eq_lem_2347, Derivation.map_one_eq_zero, sub_zero]

def aux_sym_4174 : Fin 2 → mvpolyMatrixAlgHomDef.K := ![(aux_sym_10197 - 1)⁻¹, (aux_sym_10197 * (aux_sym_10197 - 1))⁻¹]

theorem aux_lem_13811 (P : Pair) {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.aux_sym_7565 b)} {y : P.K}
    (hy : y ∈ P.aux_sym_7565 b) : P.AuxNs2595 b q y :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hy⟩

theorem aux_sym_1556 (b : Fin (mvpolyMatrixAlgHomDef.M + 1)) (j : Fin mvpolyMatrixAlgHomDef.r) :
    MvPolynomial.aeval (fun i => mvpolyMatrixAlgHomDef.x i / mvpolyMatrixAlgHomDef.x b) (mvpolyMatrixAlgHomDef.g j) =
      1 / mvpolyMatrixAlgHomDef.x b * (aux_sym_10197 / mvpolyMatrixAlgHomDef.x b) *
        (aux_sym_10197 / mvpolyMatrixAlgHomDef.x b - 1 / mvpolyMatrixAlgHomDef.x b) :=
  aeval_eq_lem_41 _

theorem aux_mem_lem_620 (b : Fin (mvpolyMatrixAlgHomDef.M + 1)) :
    1 / mvpolyMatrixAlgHomDef.x b ∈ mvpolyMatrixAlgHomDef.aux_sym_7565 b :=
  Algebra.subset_adjoin ⟨0, rfl⟩

theorem aux_mem_lem_2539 (b : Fin (mvpolyMatrixAlgHomDef.M + 1)) :
    aux_sym_10197 / mvpolyMatrixAlgHomDef.x b ∈ mvpolyMatrixAlgHomDef.aux_sym_7565 b :=
  Algebra.subset_adjoin ⟨1, rfl⟩

theorem aux_lem_23011 (b : Fin (mvpolyMatrixAlgHomDef.M + 1)) (q : PrimeSpectrum (mvpolyMatrixAlgHomDef.aux_sym_7565 b)) :
    mvpolyMatrixAlgHomDef.aevalDef_2 b q aux_sym_10197 := by
  have hb : mvpolyMatrixAlgHomDef.x b ≠ 0 := mvpolyMatrixAlgHomDef.x_ne b
  have hX : aux_sym_10197 ≠ 0 := aux_ne_zero_lem_753
  have h0 := aux_mem_lem_620 b
  have h1 := aux_mem_lem_2539 b
  refine ⟨hX, fun j => ⟨1, aux_lem_13811 _ ?_, aux_lem_13811 _ ?_⟩⟩ <;> rw [pow_one, aux_sym_1556]
  · convert mul_mem (mul_mem h1 h1) (sub_mem h1 h0) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) (sub_mem h1 h0) using 1
    field_simp

theorem aux_lem_17276 (b : Fin (mvpolyMatrixAlgHomDef.M + 1)) (q : PrimeSpectrum (mvpolyMatrixAlgHomDef.aux_sym_7565 b)) :
    mvpolyMatrixAlgHomDef.aevalDef_2 b q (aux_sym_10197 - 1) := by
  have hb : mvpolyMatrixAlgHomDef.x b ≠ 0 := mvpolyMatrixAlgHomDef.x_ne b
  have hX : aux_sym_10197 ≠ 0 := aux_ne_zero_lem_753
  have hX1 : aux_sym_10197 - 1 ≠ 0 := aux_ne_zero_lem_546
  have h0 := aux_mem_lem_620 b
  have h1 := aux_mem_lem_2539 b
  refine ⟨hX1, fun j => ⟨1, aux_lem_13811 _ ?_, aux_lem_13811 _ ?_⟩⟩ <;> rw [pow_one, aux_sym_1556]
  · convert mul_mem h1 (mul_mem (sub_mem h1 h0) (sub_mem h1 h0)) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) h1 using 1
    field_simp

theorem aux_lem_19218 (v : Fin mvpolyMatrixAlgHomDef.n → mvpolyMatrixAlgHomDef.K) :
    mvpolyMatrixAlgHomDef.aux_sym_10671 v =
      mvpolyMatrixAlgHomDef.aux_sym_1508 ⟨0, Nat.one_pos⟩ (v ⟨0, Nat.one_pos⟩) / v ⟨0, Nat.one_pos⟩ :=
  Matrix.det_fin_one _

theorem aux_lem_2685 (i : Fin 2) : mvpolyMatrixAlgHomDef.prodDef_20 1 0 (aux_sym_4174 i) := by
  intro b q
  refine ⟨2, ![1, if i = 0 then 0 else -1], fun a _ _ => ![aux_sym_10197 - 1, aux_sym_10197] a, ?_, ?_, ?_⟩
  · intro a
    apply aux_lem_13811
    fin_cases a <;> fin_cases i <;> simp
  · intro a e k
    fin_cases a
    exacts [aux_lem_17276 b q, aux_lem_23011 b q]
  · have hX : aux_sym_10197 ≠ 0 := aux_ne_zero_lem_753
    have hX1 : aux_sym_10197 - 1 ≠ 0 := aux_ne_zero_lem_546
    rw [pow_zero, div_one, Fin.sum_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, aux_lem_19218,
      aux_lem_19218]
    fin_cases i <;> simp [aux_sym_4174, aux_eq_lem_2347, aux_eq_lem_13337]
    field_simp
    ring

def polyAlgHomSubalgebraDef {F : Type} [Field F] [Algebra ℚ F] (x : F) : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0}
  mul_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a * b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  add_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a + b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_add_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  algebraMap_mem' r := by
    show Polynomial.eval₂ (algebraMap ℚ F) x (RatFunc.denom _) ≠ 0
    rw [← poly_alg_hom_eq_lem_10, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero

def aux_sym_636 {F : Type} [Field F] [Algebra ℚ F] (x : F) : polyAlgHomSubalgebraDef x →ₐ[ℚ] F where
  toFun f := RatFunc.eval (algebraMap ℚ F) x f
  map_one' := by
    show RatFunc.eval (algebraMap ℚ F) x 1 = 1
    simp
  map_mul' f g := RatFunc.eval_mul _ _ f.2 g.2
  map_zero' := by
    show RatFunc.eval (algebraMap ℚ F) x 0 = 0
    simp
  map_add' f g := RatFunc.eval_add _ _ f.2 g.2
  commutes' r := by
    show RatFunc.eval (algebraMap ℚ F) x (algebraMap ℚ (RatFunc ℚ) r) = algebraMap ℚ F r
    rw [← poly_alg_hom_eq_lem_10, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_C]

theorem number_field_poly_ne_zero_lem (U : mvpolyMatrixAlgHomDef.AuxNs5284 aux_sym_4174) :
    ∃ h : ℚ[X], h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F), Polynomial.aeval x h ≠ 0 →
      ∃ φ : U.A →ₐ[ℚ] F, φ ⟨RatFunc.X, U.aux_sym_6316 1⟩ = x := by
  classical
  obtain ⟨s, hs⟩ := U.fg
  change Finset (RatFunc ℚ) at s
  refine ⟨∏ f ∈ s, f.denom, Finset.prod_ne_zero_iff.mpr fun f _ => RatFunc.denom_ne_zero f, ?_⟩
  intro F _ _ x hx
  have hle : U.A ≤ polyAlgHomSubalgebraDef x := by
    rw [← hs]
    refine Algebra.adjoin_le fun f hf => ?_
    show Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_finsetProd] at hx
    exact Finset.prod_ne_zero_iff.mp hx f hf
  refine ⟨(aux_sym_636 x).comp (Subalgebra.inclusion hle), ?_⟩
  show RatFunc.eval (algebraMap ℚ F) x RatFunc.X = x
  exact RatFunc.eval_X _ _

variable {F : Type} [Field F] [NumberField F]

theorem aux_lt_lem_295 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

theorem aux_ne_lem_177 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v aux_sym_6589
  simp only [Set.mem_ofPred_eq] at aux_sym_6589
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne aux_sym_6589 with h | h
  · exact Or.inr (aux_lt_lem_295 hx h)
  · exact Or.inl h

theorem sum_le_lem_323 {α : Type} {p q : α → Prop} {g : α → ℝ} (hq : {a | q a}.Finite)
    (hpq : ∀ a, p a → q a) (hg : ∀ a, 0 ≤ g a) : (∑ᶠ (a) (_ : p a), g a) ≤ ∑ᶠ (a) (_ : q a), g a := by
  have hp : {a | p a}.Finite := hq.subset hpq
  change (∑ᶠ a ∈ {a | p a}, g a) ≤ ∑ᶠ a ∈ {a | q a}, g a
  rw [finsum_mem_eq_finite_toFinset_sum _ hp, finsum_mem_eq_finite_toFinset_sum _ hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => by simpa using hpq a (by simpa using ha)) (fun a _ _ => hg a)

theorem aux_le_lem_8320 {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (y : Fin (mvpolyMatrixAlgHomDef.M + 1) → F)
    (hy0 : y 0 = 1) (hy1 : y 1 = x) : mvpolyMatrixAlgHomDef.logSumDef_13 y ≤ finrankIdealLogDef_6 x := by
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    ((aux_ne_lem_177 hx0).union (aux_ne_lem_177 (sub_ne_zero.mpr hx1))).subset
      (fun v aux_sym_6589 => aux_sym_6589)
  have hg : MvPolynomial.aeval y (mvpolyMatrixAlgHomDef.g ⟨0, Nat.one_pos⟩) = y 0 * y 1 * (y 1 - y 0) :=
    aeval_eq_lem_41 _
  unfold Pair.logSumDef_13 finrankIdealLogDef_6
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast Module.finrank_pos)]
  refine sum_le_lem_323 hS ?_ (fun v => Real.log_natCast_nonneg _)
  intro v aux_sym_6589
  by_contra aux_sym_8036
  simp only [ne_eq, not_or, not_not] at aux_sym_8036
  have hyb : ∀ b : Fin (mvpolyMatrixAlgHomDef.M + 1), v.valuation F (y b) = 1 := by
    intro b
    have hM : mvpolyMatrixAlgHomDef.M = 1 := rfl
    rcases b with ⟨_ | _ | k, hk⟩
    · have e : y ⟨0, hk⟩ = 1 := hy0
      rw [e, map_one]
    · have e : y ⟨1, hk⟩ = x := hy1
      rw [e, aux_sym_8036.1]
    · omega
  obtain ⟨b, hb⟩ := aux_sym_6589 ⟨0, Nat.one_pos⟩
  rw [hg, hy0, hy1, hyb b] at hb
  simp [aux_sym_8036.1, aux_sym_8036.2] at hb

end aux_sym_5167.V.AuxNs6103.AuxNs155

namespace aux_sym_5167.V.AuxNs6103
open aux_sym_4157 NumberField Height Module AuxNs155

theorem aux_lem_7001 : numberFieldFinrankLogDef_82 := by
  refine ⟨mvpolyMatrixAlgHomDef, aux_sym_4174, aux_lem_2685, fun U => ?_⟩
  obtain ⟨h, hh, hφ⟩ := number_field_poly_ne_zero_lem U
  obtain ⟨B, hB⟩ := number_field_aeval_eq_zero_of_poly_lem hh
  refine ⟨B, ?_⟩
  intro d ε err hU F _ _ hd x hx0 hx1
  by_cases hxh : Polynomial.aeval x h = 0
  · exact Or.inl (hB F x hxh)
  right
  obtain ⟨φ, h_step_46656⟩ := hφ F x hxh
  have h_step_7377 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hX : aux_sym_10197 ≠ 0 := aux_ne_zero_lem_753
  have hX1 : aux_sym_10197 - 1 ≠ 0 := aux_ne_zero_lem_546
  have h_step_1004 : φ ⟨mvpolyMatrixAlgHomDef.x 0, U.aux_sym_6316 0⟩ = 1 := by
    have e : (⟨mvpolyMatrixAlgHomDef.x 0, U.aux_sym_6316 0⟩ : U.A) = 1 := Subtype.ext rfl
    rw [e, map_one]
  have hφ1 : φ ⟨mvpolyMatrixAlgHomDef.x 1, U.aux_sym_6316 1⟩ = x := h_step_46656
  have aux_sym_706 : φ ⟨aux_sym_4174 0, U.aux_sym_4011 0⟩ = (x - 1)⁻¹ := by
    have e : (⟨aux_sym_4174 0, U.aux_sym_4011 0⟩ : U.A) * (⟨mvpolyMatrixAlgHomDef.x 1, U.aux_sym_6316 1⟩ - 1) = 1 :=
      Subtype.ext (show (aux_sym_10197 - 1)⁻¹ * (aux_sym_10197 - 1) = (1 : mvpolyMatrixAlgHomDef.K) from inv_mul_cancel₀ hX1)
    have e' := congrArg φ e
    rw [map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have hf1 : φ ⟨aux_sym_4174 1, U.aux_sym_4011 1⟩ = (x * (x - 1))⁻¹ := by
    have e : (⟨aux_sym_4174 1, U.aux_sym_4011 1⟩ : U.A) *
        (⟨mvpolyMatrixAlgHomDef.x 1, U.aux_sym_6316 1⟩ * (⟨mvpolyMatrixAlgHomDef.x 1, U.aux_sym_6316 1⟩ - 1)) = 1 :=
      Subtype.ext (show (aux_sym_10197 * (aux_sym_10197 - 1))⁻¹ * (aux_sym_10197 * (aux_sym_10197 - 1)) = (1 : mvpolyMatrixAlgHomDef.K) from
        inv_mul_cancel₀ (mul_ne_zero hX hX1))
    have e' := congrArg φ e
    rw [map_mul, map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have aux_sym_2202 : (fun i => φ ⟨mvpolyMatrixAlgHomDef.x i, U.aux_sym_6316 i⟩) = (![1, x] : Fin 2 → F) := by
    funext i
    change Fin 2 at i
    fin_cases i
    exacts [h_step_1004, hφ1]
  have aux_sym_1515 : (fun i => φ ⟨aux_sym_4174 i, U.aux_sym_4011 i⟩) = (x * (x - 1))⁻¹ • ![x, 1] := by
    funext i
    fin_cases i
    · show φ ⟨aux_sym_4174 0, U.aux_sym_4011 0⟩ = (x * (x - 1))⁻¹ * x
      rw [aux_sym_706]
      field_simp
    · show φ ⟨aux_sym_4174 1, U.aux_sym_4011 1⟩ = (x * (x - 1))⁻¹ * 1
      rw [hf1, mul_one]
  have h_step_32494 : ![1, x] = x • ![x⁻¹, 1] := by
    funext i
    fin_cases i
    · show (1 : F) = x * x⁻¹
      rw [mul_inv_cancel₀ hx0]
    · show x = x * 1
      rw [mul_one]
  have aux_sym_9303 : logHeight ((x * (x - 1))⁻¹ • ![x, 1]) = logHeight₁ x := by
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (mul_ne_zero hx0 h_step_7377)), logHeight₁_eq_logHeight]
  have hL2 : logHeight ![1, x] = logHeight₁ x := by
    rw [h_step_32494, logHeight_smul_eq_logHeight _ hx0, ← logHeight₁_eq_logHeight, logHeight₁_inv]
  have h_step_27117 : logHeight (fun i => φ ⟨mvpolyMatrixAlgHomDef.x i, U.aux_sym_6316 i⟩) = logHeight₁ x := by
    rw [aux_sym_2202]
    exact hL2
  have key := hU F hd φ
  rw [aux_sym_1515, aux_sym_9303, h_step_27117] at key
  have hT := aux_le_lem_8320 hx0 hx1 (fun i => φ ⟨mvpolyMatrixAlgHomDef.x i, U.aux_sym_6316 i⟩) h_step_1004 hφ1
  have h_step_43670 : ht x = logHeight₁ x / d := by rw [ht, hd]
  rw [h_step_43670]
  push_cast at key
  have e : (1 - ε) * (logHeight₁ x / d) = logHeight₁ x / d - ε * (logHeight₁ x / d) := by ring
  rw [e]
  linarith

end aux_sym_5167.V.AuxNs6103
