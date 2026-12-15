module
public import Proofs.MatrixLinear.CurveReductionMvpolyPolyInf
public import Proofs.CoreArithmetic.CurveReductionCardProdNe
public import Proofs.ArtinGalois.CurveReductionArtinGalois828
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2106

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {φ k : Type} [Field k] [IsAlgClosed k]

def CoreArithmeticNs3926.artinGaloisDef_1042 (c : CoreArithmeticNs3926 s φ) (p : ℕ) (f : φ) (l : Fin (coreArithmeticDef_1262 s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (coreArithmeticDef_1262 s.σ.g 4)) (i : CoreArithmeticStruct508 s.σ.g) : CoreArithmeticStruct444 s.σ.g → ℕ :=
  ∑ n, Pi.single (s.coreArithmeticDef_560 (τ n)) 1 + Pi.single (.inl i) 1 + Pi.single (.inr true) (p - 1) +
    fun j => p * c.polynomialRingsDef_1234 f l j

theorem CoreArithmeticNs3926.card_sum_le_lem_2 (c : CoreArithmeticNs3926 s φ) (p : ℕ) (f : φ) (l : Fin (coreArithmeticDef_1262 s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (coreArithmeticDef_1262 s.σ.g 4)) (i : CoreArithmeticStruct508 s.σ.g) :
    ∑ j, c.artinGaloisDef_1042 p f l τ i j ≤ m + 1 + p + p * (Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822) := by
  have h_prod_hyp_2 : ∀ (a : CoreArithmeticStruct444 s.σ.g) (v : ℕ), ∑ j, (Pi.single a v : CoreArithmeticStruct444 s.σ.g → ℕ) j = v :=
    fun a v => by simp [Pi.single_apply]
  have h_inj_hyp_258 : ∑ j, p * (c.polynomialRingsDef_1234 f l j : ℕ) ≤ p * (Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822) := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun j _ => (c.polynomialRingsDef_1234 f l j).isLt.le).trans ?_)
    simp
  simp only [CoreArithmeticNs3926.artinGaloisDef_1042, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [h_prod_hyp_2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have : p - 1 ≤ p := Nat.sub_le p 1
  linarith

private theorem prod_eq_lem_286 {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (u : ι → M) (a : ι)
    (n : ℕ) : ∏ j, u j ^ (Pi.single a n : ι → ℕ) j = u a ^ n := by
  simp [Pi.single_apply, pow_ite]

omit [IsAlgClosed k] in
private theorem mvpoly_poly_eq_lem_116 {K : Type} [Field K] [Algebra k K] {T w : K} {Q : k[X]}
    (hQ : Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) Q) (a : k) :
    Algebra.trace k⟮T⟯ K (algebraMap k K a * w) = aeval (AdjoinSimple.gen k T) (a • Q) := by
  rw [← Algebra.smul_def, LinearMap.map_smul_of_tower, hQ, map_smul]

namespace CoreArithmeticNs970

variable (t : CoreArithmeticNs970 s φ k) (c : CoreArithmeticNs3926 s φ) (C : IsMvpolyPolyInfPlaceExistsPred4 t.base.core)

abbrev artinGaloisDef_674 (a : Fin (coreArithmeticDef_1262 s.σ.g 4)) : C.K :=
  t.base.matrixLinearDef_150 C ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩

def matrixLinearDef_1522 (f : φ) : CoreArithmeticNs226 k C.K → C.K :=
  ∑ l, (t.base.prop_fld_1488 * t.base.abs_eq_lem_636 ^ (8 * c.ε f) * t.M f l) •
    artinGaloisDef_828 k C.ξ 4 (t.base.schemesCurvesDef_380 C (c.line f l))
      (t.base.IsAbsLtPred36 C (c.line f l) ^ 4 *
        ∏ j, t.base.artin_galois_prop_lem_426 C (t.classes.scale f) (c.line f l) j ^ (c.polynomialRingsDef_1234 f l j : ℕ)) (c.index f l)

variable {t c} (h : t.ArtinGaloisNs2492 c)
include h

omit [IsAlgClosed k] in
private theorem ArtinGaloisNs2492.artin_galois_ne_zero_lem_754 : t.base.abs_eq_lem_636 ≠ 0 :=
  right_ne_zero_of_mul_eq_one h.base.prop_fld_1588

omit [IsAlgClosed k] in
private theorem ArtinGaloisNs2492.artin_galois_ne_zero_lem_820 (n : ℕ) : t.base.q ^ n * t.base.abs_eq_lem_636 ^ n = 1 := by
  rw [← mul_pow, h.base.prop_fld_1588, one_pow]

omit [IsAlgClosed k] in
private theorem ArtinGaloisNs2492.artin_galois_ne_zero_lem_542 (f : φ) (a : Fin (coreArithmeticDef_1262 s.σ.g 4)) :
    t.classes.scale f (s.coreArithmeticDef_560 a) ≠ 0 := fun h0 =>
  pow_ne_zero (8 * c.ε f) h.artin_galois_ne_zero_lem_754 (by rw [← h.prop_fld_794 f a, h0, mul_zero])

private theorem ArtinGaloisNs2492.coeff_prod_eq_lem_2 (f : φ) (l a : Fin (coreArithmeticDef_1262 s.σ.g 4)) :
    sumDef_82 k C.ξ (t.artinGaloisDef_674 C a • artinGaloisDef_828 k C.ξ 4 (t.base.schemesCurvesDef_380 C (c.line f l))
      (t.base.IsAbsLtPred36 C (c.line f l) ^ 4 *
        ∏ j, t.base.artin_galois_prop_lem_426 C (t.classes.scale f) (c.line f l) j ^ (c.polynomialRingsDef_1234 f l j : ℕ)) (c.index f l)) =
      (t.classes.scale f (s.coreArithmeticDef_560 a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.deriv_supp_norm_eq_zero_lem f l a)).coeff (c.index f l) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.artin_galois_prop_lem_426 C sc η
  set T := t.base.schemesCurvesDef_380 C η
  set μ := t.base.IsAbsLtPred36 C η
  have hx := t.base.artin_galois_eq_lem_6484 C
  have hT : IsDerivCoeffExistsPred2 k T := h.base.matrix_linear_eq_lem_9330 C η
  have hD : matrixLinearDef_196 k C.ξ T ≠ 0 := (artin_galois_iff_lem_552 hx).1 hT
  have mvpoly_poly_supp_mem_lem_114 := h.artin_galois_ne_zero_lem_542 f a
  have hu : u (s.coreArithmeticDef_560 a) * matrixLinearDef_196 k C.ξ T ^ 4 =
      algebraMap k C.K (sc (s.coreArithmeticDef_560 a)) * t.artinGaloisDef_674 C a * μ ^ 4 :=
    h.base.matrix_linear_eq_lem_11538 C sc η _
  have hH : Algebra.trace k⟮T⟯ C.K (∏ j, u j ^ (c.deriv_supp_norm_eq_zero_lem f l a j : ℕ)) =
      aeval (AdjoinSimple.gen k T) ((t.classes.table f η).τ (c.deriv_supp_norm_eq_zero_lem f l a)) :=
    (h.base.matrix_linear_prop_lem_1154 C (h.classes f η (c.core_arithmetic_eq_lem_3954 f l))).trace (c.deriv_supp_norm_eq_zero_lem f l a)
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, u j ^ (c.deriv_supp_norm_eq_zero_lem f l a j : ℕ) = u (s.coreArithmeticDef_560 a) * ∏ j, u j ^ (c.polynomialRingsDef_1234 f l j : ℕ) := by
    simp_rw [c.prop_fld_1144, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mul_comm]
  have he : t.artinGaloisDef_674 C a / matrixLinearDef_196 k C.ξ T ^ 4 * (μ ^ 4 * ∏ j, u j ^ (c.polynomialRingsDef_1234 f l j : ℕ)) =
      algebraMap k C.K (sc (s.coreArithmeticDef_560 a))⁻¹ * ∏ j, u j ^ (c.deriv_supp_norm_eq_zero_lem f l a j : ℕ) := by
    rw [mvpoly_poly_tot_deg_le_lem_206, map_inv₀]
    have h_step_hyp_35390 : algebraMap k C.K (sc (s.coreArithmeticDef_560 a)) ≠ 0 := (_root_.map_ne_zero _).2 mvpoly_poly_supp_mem_lem_114
    field_simp
    linear_combination (-(∏ j, u j ^ (c.polynomialRingsDef_1234 f l j : ℕ))) * hu
  rw [coeff_eq_lem_1016 hx hT (h' := t.artinGaloisDef_674 C a / matrixLinearDef_196 k C.ξ T ^ 4)
    (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm (by rw [he]; exact mvpoly_poly_eq_lem_116 hH _),
    coeff_smul, smul_eq_mul]

theorem ArtinGaloisNs2492.artin_galois_eq_lem_196 (f : φ) :
    ArtinGaloisNs2106 k C.ξ (t.artinGaloisDef_674 C) (fun a => if a = c.pivot then 1 else 0) (t.matrixLinearDef_1522 c C f) := by
  have hx := t.base.artin_galois_eq_lem_6484 C
  refine ⟨Submodule.sum_mem _ fun l _ => artin_galois_mem_lem_166 (coeff_mem_lem_68 _ _ _ _ _) _, fun a => ?_⟩
  rw [CoreArithmeticNs970.matrixLinearDef_1522, sum_eq_lem_896 hx (fun l => coeff_mem_lem_68 _ _ _ _ _)]
  simp_rw [h.coeff_prod_eq_lem_2 C f]
  have mvpoly_poly_supp_mem_lem_114 := h.artin_galois_ne_zero_lem_542 f a
  have e : ∀ l, t.base.prop_fld_1488 * t.base.abs_eq_lem_636 ^ (8 * c.ε f) * t.M f l *
      ((t.classes.scale f (s.coreArithmeticDef_560 a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.deriv_supp_norm_eq_zero_lem f l a)).coeff (c.index f l)) =
      t.base.prop_fld_1488 * t.base.abs_eq_lem_636 ^ (8 * c.ε f) * (t.classes.scale f (s.coreArithmeticDef_560 a))⁻¹ *
        (t.M f l * ((t.classes.table f (c.line f l)).τ (c.deriv_supp_norm_eq_zero_lem f l a)).coeff (c.index f l)) := fun l => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, h.dual f a]
  split_ifs
  · calc _ = (t.base.U * t.base.prop_fld_1488) * (t.base.q ^ (8 * c.ε f) * t.base.abs_eq_lem_636 ^ (8 * c.ε f)) *
          (t.classes.scale f (s.coreArithmeticDef_560 a) * (t.classes.scale f (s.coreArithmeticDef_560 a))⁻¹) := by ring
      _ = 1 := by rw [h.base.prop_fld_1530, h.artin_galois_ne_zero_lem_820, mul_inv_cancel₀ mvpoly_poly_supp_mem_lem_114, one_mul, one_mul]
  · rw [mul_zero]

private theorem ArtinGaloisNs2492.artin_galois_prop_of_prime_prod_lem_2 {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ)
    (l : Fin (coreArithmeticDef_1262 s.σ.g 4)) {m : ℕ} (τ : Fin m → Fin (coreArithmeticDef_1262 s.σ.g 4)) (i : CoreArithmeticStruct508 s.σ.g)
    (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9) (hm : 4 * m + i.1.1 + p = p * 4 + 1) {Q : k[X]}
    (hQ : Algebra.trace k⟮t.base.schemesCurvesDef_380 C (c.line f l)⟯ C.K
        (∏ j, t.base.artin_galois_prop_lem_426 C (t.classes.scale f) (c.line f l) j ^ c.artinGaloisDef_1042 p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.schemesCurvesDef_380 C (c.line f l))) Q) :
    sumDef_82 k C.ξ (((∏ n, t.artinGaloisDef_674 C (τ n)) * t.base.matrixLinearDef_150 C i) •
        artinGaloisDef_828 k C.ξ 4 (t.base.schemesCurvesDef_380 C (c.line f l))
          (t.base.IsAbsLtPred36 C (c.line f l) ^ 4 *
            ∏ j, t.base.artin_galois_prop_lem_426 C (t.classes.scale f) (c.line f l) j ^ (c.polynomialRingsDef_1234 f l j : ℕ)) (c.index f l) ^ p) =
      (∏ n, t.θ f (τ n)) * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) *
        Q.coeff (p * (c.index f l + 1) - 1) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.artin_galois_prop_lem_426 C sc η
  set T := t.base.schemesCurvesDef_380 C η
  set μ := t.base.IsAbsLtPred36 C η
  set E := ∏ j, u j ^ (c.polynomialRingsDef_1234 f l j : ℕ)
  set a := algebraMap k C.K
  have hx := t.base.artin_galois_eq_lem_6484 C
  have hT : IsDerivCoeffExistsPred2 k T := h.base.matrix_linear_eq_lem_9330 C η
  have hD : matrixLinearDef_196 k C.ξ T ≠ 0 := (artin_galois_iff_lem_552 hx).1 hT
  have hμ0 : μ ≠ 0 := h.base.abs_ne_zero_lem_324 C η
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_eq_hyp_914 : ∀ b, t.artinGaloisDef_674 C b * μ ^ 4 =
      a (t.θ f b * t.base.q ^ (8 * c.ε f)) * u (s.coreArithmeticDef_560 b) * matrixLinearDef_196 k C.ξ T ^ 4 := by
    intro b
    have hb : u (s.coreArithmeticDef_560 b) * matrixLinearDef_196 k C.ξ T ^ 4 = a (sc (s.coreArithmeticDef_560 b)) * t.artinGaloisDef_674 C b * μ ^ 4 :=
      h.base.matrix_linear_eq_lem_11538 C sc η _
    have key : t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.coreArithmeticDef_560 b) = 1 := by
      have h2 : t.θ f b * sc (s.coreArithmeticDef_560 b) = t.base.abs_eq_lem_636 ^ (8 * c.ε f) := h.prop_fld_794 f b
      rw [mul_right_comm, h2, mul_comm, h.artin_galois_ne_zero_lem_820]
    calc t.artinGaloisDef_674 C b * μ ^ 4 =
          a (t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.coreArithmeticDef_560 b)) * t.artinGaloisDef_674 C b * μ ^ 4 := by
          rw [key, map_one, one_mul]
      _ = a (t.θ f b * t.base.q ^ (8 * c.ε f)) * (a (sc (s.coreArithmeticDef_560 b)) * t.artinGaloisDef_674 C b * μ ^ 4) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have haux : t.base.matrixLinearDef_150 C i * μ ^ i.1.1 =
      a (t.base.q ^ (c.A * c.ε f)) * u (.inl i) * matrixLinearDef_196 k C.ξ T ^ i.1.1 := by
    have hb : u (.inl i) * matrixLinearDef_196 k C.ξ T ^ i.1.1 = a (sc (.inl i)) * t.base.matrixLinearDef_150 C i * μ ^ i.1.1 :=
      h.base.matrix_linear_eq_lem_11538 C sc η i
    have key : t.base.q ^ (c.A * c.ε f) * sc (.inl i) = 1 := by
      have h2 : sc (.inl i) = t.base.abs_eq_lem_636 ^ (c.A * c.ε f) := h.prop_fld_1216 f i hi hi'
      rw [h2, h.artin_galois_ne_zero_lem_820]
    calc t.base.matrixLinearDef_150 C i * μ ^ i.1.1 =
          a (t.base.q ^ (c.A * c.ε f) * sc (.inl i)) * t.base.matrixLinearDef_150 C i * μ ^ i.1.1 := by
          rw [key, map_one, one_mul]
      _ = a (t.base.q ^ (c.A * c.ε f)) * (a (sc (.inl i)) * t.base.matrixLinearDef_150 C i * μ ^ i.1.1) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ n, t.artinGaloisDef_674 C (τ n)) * μ ^ (4 * m) =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * (∏ n, u (s.coreArithmeticDef_560 (τ n))) *
        matrixLinearDef_196 k C.ξ T ^ (4 * m) := by
    have e : ∀ z : C.K, z ^ (4 * m) = ∏ _n : Fin m, z ^ 4 := fun z => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have eq : (t.base.q ^ (8 * c.ε f)) ^ m = ∏ _n : Fin m, t.base.q ^ (8 * c.ε f) := by simp
    rw [e, e, eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ => by rw [h_eq_hyp_914, map_mul]
  have h_eq_hyp_9392 : u (.inr true) = μ := by
    have h1 : u (.inr true) = a (sc (.inr true)) * μ := t.base.matrix_linear_eq_lem_12142 C sc η
    have h2 : sc (.inr true) = 1 := h.prop_fld_1154 f
    rw [h1, h2, map_one, one_mul]
  have hW : ∏ j, u j ^ c.artinGaloisDef_1042 p f l τ i j =
      (∏ n, u (s.coreArithmeticDef_560 (τ n))) * u (.inl i) * μ ^ (p - 1) * E ^ p := by
    simp only [CoreArithmeticNs3926.artinGaloisDef_1042, Pi.add_apply, pow_add, Finset.prod_mul_distrib, Finset.sum_apply]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    simp_rw [prod_eq_lem_286, pow_one, h_eq_hyp_9392, pow_mul', Finset.prod_pow]
    rfl
  have h_eq_hyp_1326 : (∏ n, t.artinGaloisDef_674 C (τ n)) * t.base.matrixLinearDef_150 C i * (μ ^ 4 * E) ^ p =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * a (t.base.q ^ (c.A * c.ε f)) *
        (∏ j, u j ^ c.artinGaloisDef_1042 p f l τ i j) * matrixLinearDef_196 k C.ξ T ^ (4 * m + i.1.1) := by
    apply mul_right_cancel₀ (pow_ne_zero (4 * m + i.1.1) hμ0)
    have hμp : (μ ^ 4) ^ p = μ ^ (p - 1) * μ ^ (4 * m + i.1.1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have core_arithmetic_le_lem_5014 : ∀ z : C.K, z ^ (4 * m + i.1.1) = z ^ (4 * m) * z ^ i.1.1 := fun z => pow_add _ _ _
    rw [hW, mul_pow, hμp, core_arithmetic_le_lem_5014 μ, core_arithmetic_le_lem_5014 (matrixLinearDef_196 k C.ξ T)]
    linear_combination (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * t.base.matrixLinearDef_150 C i * μ ^ i.1.1) *
        mvpoly_poly_tot_deg_le_lem_206 +
      (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) *
        (∏ n, u (s.coreArithmeticDef_560 (τ n))) * matrixLinearDef_196 k C.ξ T ^ (4 * m)) * haux
  have hQ' : Algebra.trace k⟮T⟯ C.K ((∏ n, t.artinGaloisDef_674 C (τ n)) * t.base.matrixLinearDef_150 C i /
      matrixLinearDef_196 k C.ξ T ^ (4 * m + i.1.1) * (μ ^ 4 * E) ^ p) =
      aeval (AdjoinSimple.gen k T)
        (((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) • Q) := by
    rw [div_mul_eq_mul_div, h_eq_hyp_1326, mul_div_cancel_right₀ _ (pow_ne_zero _ hD), ← map_mul]
    exact mvpoly_poly_eq_lem_116 hQ _
  rw [coeff_eq_lem_514 p hx hT hm (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm hQ', coeff_smul,
    smul_eq_mul]
  ring

theorem ArtinGaloisNs2492.artin_galois_prop_of_prime_prod_lem {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ) {m r : ℕ}
    (τ : Fin m → Fin (coreArithmeticDef_1262 s.σ.g 4)) (i : CoreArithmeticStruct508 s.σ.g) (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9)
    (hm : 4 * m + i.1.1 + p = p * 4 + 1) (hr : 8 * p = 8 * m + c.A + p + r)
    {Q : Fin (coreArithmeticDef_1262 s.σ.g 4) → k[X]}
    (hQ : ∀ l, Algebra.trace k⟮t.base.schemesCurvesDef_380 C (c.line f l)⟯ C.K
        (∏ j, t.base.artin_galois_prop_lem_426 C (t.classes.scale f) (c.line f l) j ^ c.artinGaloisDef_1042 p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.schemesCurvesDef_380 C (c.line f l))) (Q l)) :
    sumDef_82 k C.ξ (((∏ n, t.artinGaloisDef_674 C (τ n)) * t.base.matrixLinearDef_150 C i) • t.matrixLinearDef_1522 c C f ^ p) =
      t.sumDef_10 c f ^ p * ((t.base.abs_eq_lem_636 ^ c.ε f) ^ r * (∏ n, t.θ f (τ n)) *
        ∑ l, t.M f l ^ p * (Q l).coeff (p * (c.index f l + 1) - 1)) := by
  have hx := t.base.artin_galois_eq_lem_6484 C
  have key : (t.base.abs_eq_lem_636 ^ (8 * c.ε f)) ^ p * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) =
      (t.base.abs_eq_lem_636 ^ c.ε f) ^ p * (t.base.abs_eq_lem_636 ^ c.ε f) ^ r := by
    have e1 : (t.base.abs_eq_lem_636 ^ (8 * c.ε f)) ^ p =
        t.base.abs_eq_lem_636 ^ (c.ε f * (8 * m + c.A)) * ((t.base.abs_eq_lem_636 ^ c.ε f) ^ p * (t.base.abs_eq_lem_636 ^ c.ε f) ^ r) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      calc 8 * c.ε f * p = c.ε f * (8 * p) := by ring
        _ = _ := by rw [hr]; ring
    have e2 : (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f) = t.base.q ^ (c.ε f * (8 * m + c.A)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e1, e2]
    linear_combination ((t.base.abs_eq_lem_636 ^ c.ε f) ^ p * (t.base.abs_eq_lem_636 ^ c.ε f) ^ r) *
      h.artin_galois_ne_zero_lem_820 (c.ε f * (8 * m + c.A))
  rw [CoreArithmeticNs970.matrixLinearDef_1522, sum_eq_lem_1262 p hx (fun l => coeff_mem_lem_68 _ _ _ _ _), CoreArithmeticNs970.sumDef_10,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.artin_galois_prop_of_prime_prod_lem_2 C f l τ i hi hi' hm (hQ l)]
  linear_combination (t.base.prop_fld_1488 ^ p * t.M f l ^ p * (∏ n, t.θ f (τ n)) *
    (Q l).coeff (p * (c.index f l + 1) - 1)) * key

end CoreArithmeticNs970

end Arithmetic2.CurveReduction
