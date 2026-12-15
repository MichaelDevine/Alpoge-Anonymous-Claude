import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section h_step_hyp_23192

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem artin_galois_eq_lem_1880 (e : Basis (Fin 2) K W) (w : W) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 e w = C (e.repr w 0) * X 0 + C (e.repr w 1) * X 1 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Basis.constr_apply_fintype, Fin.sum_univ_two, smul_eq_C_mul]

theorem artin_galois_eq_lem_9536 (e : Basis (Fin 2) K W) (p : Fin 2 → K) (w : W) :
    eval p (matrix_linear_prop_of_mvpoly_poly_lem_16 e w) = e.repr w 0 * p 0 + e.repr w 1 * p 1 := by
  simp [artin_galois_eq_lem_1880]

theorem artin_galois_mem_lem_1192 (e : Basis (Fin 2) K W) (w : W) : (matrix_linear_prop_of_mvpoly_poly_lem_16 e w).IsHomogeneous 1 := by
  rw [artin_galois_eq_lem_1880]
  exact ((isHomogeneous_X K 0).C_mul _).add ((isHomogeneous_X K 1).C_mul _)

theorem artin_galois_mem_lem_1356 (e : Basis (Fin 2) K W) (S : Set W) :
    ∀ n, ∀ g ∈ (matrix_linear_prop_of_mvpoly_poly_lem_16 e '' S) ^ n, g.IsHomogeneous n := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    exact isHomogeneous_one _ _
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨w, -, rfl⟩ := hb
    exact (ih a ha).mul (artin_galois_mem_lem_1192 e w)

theorem val_le_lem_118 (e : Basis (Fin 2) K W) (S : Set W) (V : ValuationSubring K) (p : Fin 2 → K)
    (h : ∀ g ∈ S, V.valuation (eval p (matrix_linear_prop_of_mvpoly_poly_lem_16 e g)) ≤ 1) :
    ∀ n, ∀ g ∈ (matrix_linear_prop_of_mvpoly_poly_lem_16 e '' S) ^ n, V.valuation (eval p g) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    simp
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨w, hw, rfl⟩ := hb
    rw [map_mul, map_mul]
    exact mul_le_one' (ih a ha) (h w hw)

theorem poly_nat_deg_le_of_mvpoly_lem_4 {φ : MvPolynomial (Fin 2) K} {n : ℕ} (h : φ.IsHomogeneous n) :
    (aeval ![(Polynomial.X : Polynomial K), 1] φ).natDegree ≤ n := by
  rw [φ.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem poly_nat_deg_prod_exists_lem_2 [IsAlgClosed K] (e : Basis (Fin 2) K W) :
    ∀ (n : ℕ) (p : Polynomial K), p ≠ 0 →
    p.natDegree ≤ n → ∃ (a : K) (w : Fin n → W), a ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
      p.homogenize n = C a * ∏ i, matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i) := by
  intro n
  induction n with
  | zero =>
    intro p hp hd
    refine ⟨p.coeff 0, Fin.elim0, fun h => hp ?_, fun i => i.elim0, ?_⟩
    · rw [Polynomial.eq_C_of_natDegree_le_zero hd, h, map_zero]
    · conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hd]
      simp
  | succ n ih =>
    intro p hp hd
    by_cases hn : p.natDegree ≤ n
    · obtain ⟨a, w, ha, hw, h⟩ := ih p hp hn
      refine ⟨a, Fin.snoc (α := fun _ => W) w (e 1), ha, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using e.ne_zero 1
        · simpa using hw j
      · have := Polynomial.homogenize_mul p 1 hn (n := 1) (by simp)
        rw [mul_one] at this
        rw [this, h, Fin.prod_univ_castSucc]
        simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mul_assoc]
    · have IsPolyCoeffNatDegLePred6 : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp]
        exact_mod_cast (show p.natDegree ≠ 0 by omega)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p IsPolyCoeffNatDegLePred6
      have hpq : (Polynomial.X - Polynomial.C r) * (p /ₘ (Polynomial.X - Polynomial.C r)) = p :=
        Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
      set q := p /ₘ (Polynomial.X - Polynomial.C r)
      have hq : q ≠ 0 := by
        rintro h
        rw [h, mul_zero] at hpq
        exact hp hpq.symm
      have h_step_hyp_9328 : q.natDegree = n := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq
        rw [hpq, Polynomial.natDegree_X_sub_C] at this
        omega
      obtain ⟨a, w, ha, hw, h⟩ := ih q hq h_step_hyp_9328.le
      refine ⟨a, Fin.snoc (α := fun _ => W) w (e 0 - r • e 1), ha, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          intro h0
          have := congrArg (fun v => e.repr v 0) h0
          simp at this
        · simpa using hw j
      · have := Polynomial.homogenize_mul q (Polynomial.X - Polynomial.C r) h_step_hyp_9328.le (n := 1)
          (by rw [Polynomial.natDegree_X_sub_C])
        rw [mul_comm q, hpq] at this
        rw [this, h, Fin.prod_univ_castSucc]
        simp [matrix_linear_prop_of_mvpoly_poly_lem_16, mul_assoc, smul_eq_C_mul, sub_eq_add_neg]

theorem prod_exists_of_mvpoly_poly_lem [IsAlgClosed K] (e : Basis (Fin 2) K W) {φ : MvPolynomial (Fin 2) K} {n : ℕ}
    (h : φ.IsHomogeneous n) (h0 : φ ≠ 0) : ∃ (a : K) (w : Fin n → W), a ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
      φ = C a * ∏ i, matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i) := by
  have hh := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have hp : aeval ![(Polynomial.X : Polynomial K), 1] φ ≠ 0 := by
    intro hz
    rw [hz, Polynomial.homogenize_zero] at hh
    exact h0 hh.symm
  obtain ⟨a, w, ha, hw, e'⟩ := poly_nat_deg_prod_exists_lem_2 e n _ hp (poly_nat_deg_le_of_mvpoly_lem_4 h)
  exact ⟨a, w, ha, hw, hh ▸ e'⟩

theorem artin_galois_ne_zero_lem_176 (o : artinGaloisDef_192 (Fin 2)) (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hz : ∀ i j, ArtinGaloisNormNs2 o i j → e.repr (F i) j = 0) (hd : ∀ i, e.repr (F i) i ≠ 0) :
    e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0 := by
  rcases ArtinGaloisNormNs2.matrix_linear_eq_lem_60 o (show (0 : Fin 2) ≠ 1 by decide) with h | h
  · rw [hz 0 1 h, zero_mul, sub_zero]
    exact mul_ne_zero (hd 0) (hd 1)
  · rw [hz 1 0 h, mul_zero, sub_zero]
    exact mul_ne_zero (hd 0) (hd 1)

theorem artin_galois_eq_lem_5328 {a b c d x y : K} (h : a * d - b * c ≠ 0) :
    x = (x * d - y * c) / (a * d - b * c) * a + (y * a - x * b) / (a * d - b * c) * c ∧
      y = (x * d - y * c) / (a * d - b * c) * b + (y * a - x * b) / (a * d - b * c) * d := by
  constructor <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    ring

theorem artin_galois_eq_lem_1728 {a b c d : K} (h : a * d - b * c ≠ 0) (γ : K) :
    a * ((d - γ * b) / (a * d - b * c)) + b * ((γ * a - c) / (a * d - b * c)) = 1 ∧
      c * ((d - γ * b) / (a * d - b * c)) + d * ((γ * a - c) / (a * d - b * c)) = γ := by
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq h]
    ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
    ring

theorem artin_galois_eq_lem_3150 (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hΔ : e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0) (w : W) :
    w = ((e.repr w 0 * e.repr (F 1) 1 - e.repr w 1 * e.repr (F 1) 0) /
        (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)) • F 0 +
      ((e.repr w 1 * e.repr (F 0) 0 - e.repr w 0 * e.repr (F 0) 1) /
        (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)) • F 1 := by
  have h := artin_galois_eq_lem_5328 (x := e.repr w 0) (y := e.repr w 1) hΔ
  refine e.ext_elem (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  · exact h.1
  · exact h.2

theorem artin_galois_eq_lem_4762 (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hΔ : e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0) (γ : K) :
    ∃ p : Fin 2 → K, eval p (matrix_linear_prop_of_mvpoly_poly_lem_16 e (F 0)) = 1 ∧ eval p (matrix_linear_prop_of_mvpoly_poly_lem_16 e (F 1)) = γ := by
  have h := artin_galois_eq_lem_1728 hΔ γ
  refine ⟨![(e.repr (F 1) 1 - γ * e.repr (F 0) 1) /
      (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0),
    (γ * e.repr (F 0) 0 - e.repr (F 1) 0) /
      (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)], ?_, ?_⟩ <;>
    simp only [artin_galois_eq_lem_9536, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact h.1
  · exact h.2

end h_step_hyp_23192

theorem val_eq_lem_186 {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    {V : ValuationSubring K} (hV : Over L Ω V) {l : L} (hl : l ≠ 0) :
    V.valuation (IsAbelianHeightsLePred24 Ω l : K) = 1 := by
  have hu : IsUnit (⟨IsAbelianHeightsLePred24 Ω l, hV l⟩ : V) :=
    IsUnit.of_mul_eq_one ⟨IsAbelianHeightsLePred24 Ω l⁻¹, hV l⁻¹⟩ (Subtype.ext (by simp [IsAbelianHeightsLePred24, hl]))
  exact (V.valuation_eq_one_iff _).mp hu

theorem core_arithmetic_eq_lem_5598 : IsMatrixLinearEqPred1060 := by
  intro val_fld_5846 h_step_hyp_39358 L Ω K _ _ _ _ _ t x ht hx W _ _ o G e M hC m D φ hφ hS
  have := hx.closed
  have : Module.Finite K W := Module.Finite.of_basis e
  by_cases hV : ∃ V : ValuationSubring K, Over L Ω V
  swap
  · push Not at hV
    exact ⟨fun _ => e 0, fun _ => 0,
      fun _ => ⟨by simpa using e.ne_zero 0, fun V hV' => absurd hV' (hV V)⟩,
      ⟨1, one_ne_zero, fun V hV' => absurd hV' (hV V)⟩⟩
  obtain ⟨V₀, h_step_hyp_53970⟩ := hV
  have hframe : ∀ V, Over L Ω V → ∃ F : Fin 2 → W, (∀ i, F i ∈ convex_measure_mem_lem_12 V 1 (G : Set W)) ∧
      (∀ i j, ArtinGaloisNormNs2 o i j → e.repr (F i) j = 0) ∧ (∀ i, e.repr (F i) i ≠ 0) ∧
      ∀ g ∈ convex_measure_mem_lem_12 V 1 (G : Set W), ∃ c : Fin 2 → K, (∀ i, c i ∈ V) ∧ g = ∑ i, c i • F i := by
    intro V hV
    obtain ⟨F, hF, hc⟩ := h_step_hyp_39358 L Ω K t x ht hx W (Fin 2) o G e M hC V hV
    refine ⟨F, fun i => (hF i).1, fun i j h => (hF i).2.1 j h, fun i h0 => artin_galois_ne_zero_lem_692 (M i) V ?_, hc⟩
    rw [← (hF i).2.2, h0, map_zero]
  have h_mem_hyp_2074 : Submodule.span K (G : Set W) = ⊤ := by
    obtain ⟨F, hF, hz, hd, -⟩ := hframe V₀ h_step_hyp_53970
    have hΔ := artin_galois_ne_zero_lem_176 o e F hz hd
    rw [eq_top_iff]
    intro w _
    rw [artin_galois_eq_lem_3150 e F hΔ w]
    exact add_mem (Submodule.smul_mem _ _ (submodule_mem_lem_4 (hF 0)))
      (Submodule.smul_mem _ _ (submodule_mem_lem_4 (hF 1)))
  have hhom : φ.IsHomogeneous m := by
    rw [← mem_homogeneousSubmodule]
    refine artin_galois_le_of_val_lem_6 (H := (homogeneousSubmodule (Fin 2) K m).toAddSubgroup) (fun c g hg _ => ?_)
      (show φ ∈ convex_measure_mem_lem_12 V₀ (matrix_linear_le_lem_4 D V₀) ((matrix_linear_prop_of_mvpoly_poly_lem_16 e '' (G : Set W)) ^ m) from hS V₀ h_step_hyp_53970)
    exact Submodule.smul_mem _ c ((mem_homogeneousSubmodule _ _).2 (artin_galois_mem_lem_1356 e _ m g hg))
  obtain ⟨a, w, ha, hw, hφa⟩ := prod_exists_of_mvpoly_poly_lem e hhom hφ
  have core_arithmetic_exists_lem_630 : ∀ i, ∃ N, CoreArithmeticNs24 L Ω G ⊥ (w i) N := fun i =>
    (val_fld_5846 L Ω K t x ht hx W G ⊥ (w i)).1 h_mem_hyp_2074 (by simpa using hw i)
  choose N hN using core_arithmetic_exists_lem_630
  refine ⟨w, N, hN, val_ne_zero_lem_58.mpr ⟨a, ha, fun V hV => ?_⟩⟩
  rw [core_arithmetic_le_lem_6606, card_sum_prod_exists_lem]
  obtain ⟨F, hF, hz, hd, hc⟩ := hframe V hV
  choose c hc0 h_exp_le_hyp_16 using fun i => val_ne_zero_lem_98 (N i) V
  have hu : ∀ i, c i • w i ∈ convex_measure_mem_lem_12 V 1 (G : Set W) := fun i => by
    obtain ⟨z, hz', hm⟩ := ((hN i).2 V hV (c i)).mpr (h_exp_le_hyp_16 i).le
    rw [Submodule.mem_bot] at hz'
    rwa [hz', add_zero] at hm
  choose co h_step_hyp_30834 hcoe using fun i => hc _ (hu i)
  have hprim : ∀ i, ¬(V.valuation (co i 0) < 1 ∧ V.valuation (co i 1) < 1) := by
    rintro i ⟨hα, hβ⟩
    obtain ⟨δ, h_step_hyp_51192, h_le_hyp_7222, hδ1⟩ : ∃ δ : K, V.valuation (co i 0) ≤ V.valuation δ ∧
        V.valuation (co i 1) ≤ V.valuation δ ∧ V.valuation δ < 1 := by
      rcases le_total (V.valuation (co i 0)) (V.valuation (co i 1)) with h | h
      · exact ⟨co i 1, h, le_rfl, hβ⟩
      · exact ⟨co i 0, le_rfl, h, hα⟩
    have prop_fld_1244 : δ ≠ 0 := by
      rintro rfl
      have h0 : co i 0 = 0 := by simpa using h_step_hyp_51192
      have h1 : co i 1 = 0 := by simpa using h_le_hyp_7222
      have := hcoe i
      rw [Fin.sum_univ_two, h0, h1, zero_smul, zero_smul, add_zero] at this
      exact smul_ne_zero (hc0 i) (hw i) this
    have h_lt_hyp_178 : 0 < V.valuation δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr prop_fld_1244)
    have heq : (δ⁻¹ * c i) • w i = (δ⁻¹ * co i 0) • F 0 + (δ⁻¹ * co i 1) • F 1 := by
      rw [← smul_smul, hcoe i, Fin.sum_univ_two, smul_add, smul_smul, smul_smul]
    have hmem : (δ⁻¹ * c i) • w i ∈ convex_measure_mem_lem_12 V 1 (G : Set W) := by
      rw [heq]
      refine add_mem (witt_subspace_iff_lem_2 _ ?_ (hF 0)) (witt_subspace_iff_lem_2 _ ?_ (hF 1)) <;>
        rw [mul_one, map_mul, map_inv₀, inv_mul_le_iff₀ h_lt_hyp_178, mul_one] <;> assumption
    have hle := ((hN i).2 V hV (δ⁻¹ * c i)).mp ⟨0, zero_mem _, by rwa [add_zero]⟩
    rw [← h_exp_le_hyp_16 i, map_mul, map_inv₀, inv_mul_le_iff₀ h_lt_hyp_178] at hle
    have hcpos : 0 < V.valuation (c i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 i))
    have hlt : V.valuation δ * V.valuation (c i) < 1 * V.valuation (c i) :=
      mul_lt_mul_of_pos_right hδ1 hcpos
    rw [one_mul] at hlt
    exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
  have := ht.char
  have := CharZero.infinite L
  have h_step_hyp_23802 : ∀ i, {l : L | V.valuation (co i 0 + co i 1 * IsAbelianHeightsLePred24 Ω l) < 1}.Subsingleton := by
    intro i l hl l' hl'
    by_contra coeff_ne_zero_of_val_lem
    have hu1 : V.valuation (IsAbelianHeightsLePred24 Ω (l - l') : K) = 1 := val_eq_lem_186 hV (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)
    have hβ : V.valuation (co i 1) < 1 := by
      have heq : co i 1 * IsAbelianHeightsLePred24 Ω (l - l') =
          (co i 0 + co i 1 * IsAbelianHeightsLePred24 Ω l) - (co i 0 + co i 1 * IsAbelianHeightsLePred24 Ω l') := by
        simp only [IsAbelianHeightsLePred24, map_sub]
        ring
      have h2 := V.valuation.map_sub (co i 0 + co i 1 * IsAbelianHeightsLePred24 Ω l) (co i 0 + co i 1 * IsAbelianHeightsLePred24 Ω l')
      rw [← heq, map_mul, hu1, mul_one] at h2
      exact lt_of_le_of_lt h2 (max_lt hl hl')
    have hα : V.valuation (co i 0) < 1 := by
      have heq : co i 0 = (co i 0 + co i 1 * IsAbelianHeightsLePred24 Ω l) - co i 1 * IsAbelianHeightsLePred24 Ω l := by ring
      rw [heq]
      refine lt_of_le_of_lt (V.valuation.map_sub _ _) (max_lt hl ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr (hV l))) hβ
    exact hprim i ⟨hα, hβ⟩
  obtain ⟨l, hl⟩ := ((Set.finite_iUnion fun i => (h_step_hyp_23802 i).finite).infinite_compl).nonempty
  have h_step_hyp_58940 : ∀ i, V.valuation (co i 0 + co i 1 * IsAbelianHeightsLePred24 Ω l) = 1 := fun i => by
    refine le_antisymm ((V.valuation_le_one_iff _).mpr
      (add_mem (h_step_hyp_30834 i 0) (mul_mem (h_step_hyp_30834 i 1) (hV l)))) (not_lt.mp fun h => hl ?_)
    exact Set.mem_iUnion.mpr ⟨i, h⟩
  obtain ⟨p, hp0, hp1⟩ := artin_galois_eq_lem_4762 e F (artin_galois_ne_zero_lem_176 o e F hz hd) (IsAbelianHeightsLePred24 Ω l)
  have h_step_hyp_30094 : ∀ d : Fin 2 → K, eval p (matrix_linear_prop_of_mvpoly_poly_lem_16 e (∑ j, d j • F j)) = d 0 + d 1 * IsAbelianHeightsLePred24 Ω l := by
    intro d
    simp only [Fin.sum_univ_two, map_add, map_smul, smul_eval, hp0, hp1, mul_one]
  have h_mem_hyp_4346 : ∀ g ∈ (G : Set W), V.valuation (eval p (matrix_linear_prop_of_mvpoly_poly_lem_16 e g)) ≤ 1 := by
    intro g hg
    obtain ⟨d, h_mem_hyp_2414, rfl⟩ := hc g (artin_galois_mem_lem_82 hg)
    rw [h_step_hyp_30094]
    exact (V.valuation_le_one_iff _).mpr (add_mem (h_mem_hyp_2414 0) (mul_mem (h_mem_hyp_2414 1) (hV l)))
  have h_step_hyp_6570 : V.valuation (eval p φ) ≤ matrix_linear_le_lem_4 D V := by
    have h1 := polynomial_rings_iff_lem_6 (aeval p).toLinearMap
      (show φ ∈ convex_measure_mem_lem_12 V (matrix_linear_le_lem_4 D V) ((matrix_linear_prop_of_mvpoly_poly_lem_16 e '' (G : Set W)) ^ m) from hS V hV)
    have h2 : V.valuation ((aeval p).toLinearMap φ) ≤ matrix_linear_le_lem_4 D V * 1 := val_le_lem (fun s hs => by
      obtain ⟨g, hg, rfl⟩ := hs
      simpa [coe_aeval_eq_eval] using val_le_lem_118 e _ V p h_mem_hyp_4346 m g hg) h1
    simpa [coe_aeval_eq_eval] using h2
  have hwi : ∀ i, c i * eval p (matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i)) = co i 0 + co i 1 * IsAbelianHeightsLePred24 Ω l := fun i => by
    rw [← h_step_hyp_30094, ← hcoe i, map_smul, smul_eval]
  have key : V.valuation a = V.valuation (eval p φ) * ∏ i, matrix_linear_le_lem_4 (N i) V := by
    have h1 : ∏ i, V.valuation (c i * eval p (matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i))) = 1 := by
      simp only [hwi, h_step_hyp_58940, Finset.prod_const_one]
    simp only [map_mul, Finset.prod_mul_distrib, h_exp_le_hyp_16] at h1
    rw [hφa, eval_mul, eval_C, map_prod, map_mul, map_prod]
    calc V.valuation a = V.valuation a *
        ((∏ i, matrix_linear_le_lem_4 (N i) V) * ∏ i, V.valuation (eval p (matrix_linear_prop_of_mvpoly_poly_lem_16 e (w i)))) := by rw [h1, mul_one]
      _ = _ := by ac_rfl
  rw [key]
  calc _ ≤ matrix_linear_le_lem_4 D V * ∏ i, matrix_linear_le_lem_4 (N i) V := mul_le_mul' h_step_hyp_6570 le_rfl
    _ = _ := mul_comm _ _


end Arithmetic2.Parshin.MatrixLinearNs1896
