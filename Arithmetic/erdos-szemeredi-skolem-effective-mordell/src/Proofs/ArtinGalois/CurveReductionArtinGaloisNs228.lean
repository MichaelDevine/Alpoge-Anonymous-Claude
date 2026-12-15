module
public import Proofs.MatrixLinear.CurveReductionPolynomialRingsNs2156
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p]

structure ArtinGaloisNs228 (M : CoreArithmeticNs3300 p k K A) (E : α → A) where
  x : A
  y : A
  s : A
  G : (WittSubspaceCarryNs p k)[X][Y]
  Q : α → (WittSubspaceCarryNs p k)[X][Y]
  N : ℕ
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  artin_galois_mem_lem_1372 : s ∈ Submodule.span (WittSubspaceCarryNs p k) (Set.range E)
  submodule_mem_fld_2 : x * s ∈ Submodule.span (WittSubspaceCarryNs p k) (Set.range E)
  val_fld_6076 : M.red s ≠ 0
  deriv_eq_lem_790 : ∀ a, E a * aevalAeval x y (derivative G) ^ N = aevalAeval x y (Q a) * s
  artin_galois_eq_lem_5068 : IntermediateField.adjoin k {M.red x, M.red y} = ⊤
  IsMvpolyPolyExistsPred114 : IsDerivCoeffExistsPred2 k (M.red x)

namespace ArtinGaloisNs228
variable {M : CoreArithmeticNs3300 p k K A} {E : α → A} (c : ArtinGaloisNs228 M E) {P : CoreArithmeticNs226 k K}

def CoreArithmeticNs3170 (P : CoreArithmeticNs226 k K) : Prop := ArtinGaloisNs3078 (M.red c.x) (M.red c.y) (coeff_nat_deg_mem_lem c.G) P

omit [CharP K p] in
theorem coeff_iff_lem_18 : aevalAeval (M.red c.x) (M.red c.y) (coeff_nat_deg_mem_lem c.G) = 0 := by
  rw [← M.core_arithmetic_eq_lem_23876, c.aeval_eq_zero, map_zero]

omit [CharP K p] in
private theorem artin_galois_mem_lem_368 {S : Subring A} (hl : ∀ l, algebraMap (WittSubspaceCarryNs p k) A l ∈ S) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) (Q : (WittSubspaceCarryNs p k)[X][Y]) : aevalAeval x y Q ∈ S := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine S.mul_mem ?_ (S.pow_mem hy _)
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | monomial m l =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
      exact S.mul_mem (hl l) (S.pow_mem hx _)

variable {c}

omit [CharP K p] in
theorem CoreArithmeticNs3170.artin_galois_exists_lem_148 (h : c.CoreArithmeticNs3170 P) : P.1 (M.red c.y) ≤ 1 :=
  artin_galois_le_lem_34 P (core_arithmetic_eq_lem_8456 c.monic) c.coeff_iff_lem_18 h.1

omit [CharP K p] in
theorem CoreArithmeticNs3170.artin_galois_exists_lem_692 (h : c.CoreArithmeticNs3170 P) :
    ∃ b, M.PolynomialRingsNs2156 E P b ∧ P.1 (M.red (E b)) = P.1 (M.red c.s) := by
  have hle : ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red c.s) := by
    intro a
    have e := congrArg (fun u => P.1 (M.red u)) (c.deriv_eq_lem_790 a)
    simp only [map_mul, map_pow, M.core_arithmetic_eq_lem_23876, deriv_eq_lem_200] at e
    rw [h.2, one_pow, mul_one] at e
    rw [e]
    exact mul_le_of_le_one_left' (artin_galois_le_lem_358 P h.1 h.artin_galois_exists_lem_148 _)
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.val_fld_6076
  have hex : ∃ b, P.1 (M.red c.s) ≤ P.1 (M.red (E b)) := by
    by_contra core_arithmetic_eq_lem_7230
    simp only [not_exists, not_le] at core_arithmetic_eq_lem_7230
    have key : ∀ u ∈ Submodule.span (WittSubspaceCarryNs p k) (Set.range E), P.1 (M.red u) < P.1 (M.red c.s) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨a, rfl⟩ := hu; exact core_arithmetic_eq_lem_7230 a
      | zero => rw [map_zero, map_zero]; exact zero_lt_iff.2 hs0
      | add u w _ _ hu hw => rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hw)
      | smul l u _ hu =>
        rw [Algebra.smul_def, map_mul, map_mul, M.artin_galois_eq_lem_5758]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (abs_le_lem_1042 P _)) hu
    exact lt_irrefl _ (key _ c.artin_galois_mem_lem_1372)
  obtain ⟨b, hb⟩ := hex
  have heq := le_antisymm (hle b) hb
  refine ⟨b, ⟨fun h0 => hs0 ?_, fun a => (hle a).trans heq.ge⟩, heq⟩
  rw [← heq, h0, map_zero]

theorem CoreArithmeticNs3170.artin_galois_le_lem_1492 (h : c.CoreArithmeticNs3170 P) {φ : M.Lift} (hφ : P.1 (φ.IsAbsPropPred c.x) ≤ 1) : P.1 (φ.IsAbsPropPred c.y) ≤ 1 := by
  have hx : φ.hom c.x ∈ coreArithmeticDef_74 p P.1.integer :=
    core_arithmetic_iff_lem_190.2 ⟨by rw [φ.prop_fld_722]; exact h.1, hφ⟩
  have hF : ∀ i j, ((coreArithmeticDef_1288 (algebraMap k K) c.G).coeff i).coeff j ∈ coreArithmeticDef_74 p P.1.integer := by
    intro i j
    simp only [coreArithmeticDef_1288, coeff_map, coe_mapRingHom]
    exact core_arithmetic_mem_lem_1100 (fun a => abs_le_lem_1042 P a) _
  have hQ : ∀ i, ((coreArithmeticDef_1288 (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).coeff i ∈
      coreArithmeticDef_74 p P.1.integer := by
    intro i
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hF i j) (Subring.pow_mem _ hx _)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ H : (WittSubspaceCarryNs p k)[X][Y], ((coreArithmeticDef_1288 (algebraMap k K) H).map (evalRingHom (φ.hom c.x))).eval
      (φ.hom c.y) = φ.hom (aevalAeval c.x c.y H) := fun H => by
    rw [map_evalRingHom_eval, φ.core_arithmetic_eq_lem_24336]
  have h0 : ((coreArithmeticDef_1288 (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).eval (φ.hom c.y) = 0 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, c.aeval_eq_zero, map_zero]
  have hy0 : wittSubspaceDef_76 (φ.hom c.y) ∈ P.1.integer := by
    rw [φ.prop_fld_722]; exact h.artin_galois_exists_lem_148
  have hd : wittSubspaceDef_76 ((derivative ((coreArithmeticDef_1288 (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x)))).eval
      (φ.hom c.y)) = aevalAeval (M.red c.x) (M.red c.y) (derivative (coeff_nat_deg_mem_lem c.G)) := by
    rw [derivative_map, ← deriv_eq_lem_762, matrix_linear_eq_of_mvpoly_poly_lem_12, φ.prop_fld_722, M.core_arithmetic_eq_lem_23876, deriv_eq_lem_200]
  have h2 : P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (coeff_nat_deg_mem_lem c.G))) = 1 := h.2
  have coeff_ne_zero_of_val_lem : aevalAeval (M.red c.x) (M.red c.y) (derivative (coeff_nat_deg_mem_lem c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2; exact zero_ne_one h2
  have hc : (aevalAeval (M.red c.x) (M.red c.y) (derivative (coeff_nat_deg_mem_lem c.G)))⁻¹ ∈ P.1.integer := by
    change P.1 _ ≤ 1
    rw [map_inv₀, h2, inv_one]
  have hmem := core_arithmetic_mem_of_deriv_coeff_lem hQ h0 hy0 hc (by rw [hd]; exact inv_mul_cancel₀ coeff_ne_zero_of_val_lem)
  exact (core_arithmetic_iff_lem_190.1 hmem).2

omit [CharP K p] in
private theorem CoreArithmeticNs3170.matrix_linear_mem_lem_1930 (h : c.CoreArithmeticNs3170 P) {φ : M.Lift} (hφ : P.1 (φ.IsAbsPropPred c.x) ≤ 1)
    (hy : P.1 (φ.IsAbsPropPred c.y) ≤ 1) (Q : (WittSubspaceCarryNs p k)[X][Y]) :
    φ.hom (aevalAeval c.x c.y Q) ∈ coreArithmeticDef_74 p P.1.integer :=
  artin_galois_mem_lem_368 (S := (coreArithmeticDef_74 p P.1.integer).comap φ.hom)
    (fun l => by
      rw [Subring.mem_comap, φ.prop_fld_900]
      exact core_arithmetic_mem_lem_1100 (fun a => abs_le_lem_1042 P a) l)
    (core_arithmetic_iff_lem_190.2 ⟨by rw [φ.prop_fld_722]; exact h.1, hφ⟩)
    (core_arithmetic_iff_lem_190.2 ⟨by rw [φ.prop_fld_722]; exact h.artin_galois_exists_lem_148, hy⟩) Q

theorem CoreArithmeticNs3170.core_arithmetic_prop_lem_50 (h : c.CoreArithmeticNs3170 P) {φ : M.Lift} (hφ : P.1 (φ.IsAbsPropPred c.x) ≤ 1) : M.LinearRecurrenceNs E P φ := by
  have hm := h.matrix_linear_mem_lem_1930 hφ (h.artin_galois_le_lem_1492 hφ)
  have artin_galois_eq_lem_9628 : IsUnit c.s := M.prop_fld_2280 _ c.val_fld_6076
  have hg1 : P.1 (M.red (aevalAeval c.x c.y (derivative c.G))) = 1 := by
    rw [M.core_arithmetic_eq_lem_23876, deriv_eq_lem_200]; exact h.2
  have hg0 : M.red (aevalAeval c.x c.y (derivative c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  have hgu := M.prop_fld_2280 _ hg0
  have hgi : φ.hom (Ring.inverse (aevalAeval c.x c.y (derivative c.G))) ∈ coreArithmeticDef_74 p P.1.integer := by
    refine core_arithmetic_mem_lem_1076 (hm (derivative c.G)) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hgu, map_one]
    · rw [φ.prop_fld_722, M.core_arithmetic_eq_zero_lem_890]
      change P.1 _ ≤ 1
      rw [map_inv₀, hg1, inv_one]
  have hr : ∀ a, φ.hom (E a * Ring.inverse c.s) ∈ coreArithmeticDef_74 p P.1.integer := by
    intro a
    have e2 : aevalAeval c.x c.y (derivative c.G) ^ c.N * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N
        = 1 := by
      rw [← mul_pow, Ring.mul_inverse_cancel _ hgu, one_pow]
    have matrix_linear_eq_lem_9940 := Ring.mul_inverse_cancel _ artin_galois_eq_lem_9628
    have e : E a * Ring.inverse c.s =
        aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N := by
      linear_combination (Ring.inverse c.s * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) *
        c.deriv_eq_lem_790 a - (E a * Ring.inverse c.s) * e2 +
        (aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) * matrix_linear_eq_lem_9940
    rw [e, map_mul, map_pow]
    exact Subring.mul_mem _ (hm _) (Subring.pow_mem _ hgi _)
  obtain ⟨b, hb, hbs⟩ := h.artin_galois_exists_lem_692
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.val_fld_6076
  have hw1 : P.1 (M.red (E b * Ring.inverse c.s)) = 1 := by
    rw [map_mul, M.core_arithmetic_eq_zero_lem_890, map_mul, map_inv₀, hbs, mul_inv_cancel₀ hs0]
  have hw0 : M.red (E b * Ring.inverse c.s) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  have hwu := M.prop_fld_2280 _ hw0
  have hwi : φ.hom (Ring.inverse (E b * Ring.inverse c.s)) ∈ coreArithmeticDef_74 p P.1.integer := by
    refine core_arithmetic_mem_lem_1076 (hr b) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hwu, map_one]
    · rw [φ.prop_fld_722, M.core_arithmetic_eq_zero_lem_890]
      change P.1 _ ≤ 1
      rw [map_inv₀, hw1, inv_one]
  have hbu := M.prop_fld_2280 _ hb.1
  refine CoreArithmeticNs3300.matrix_linear_prop_lem_544 hb fun a => ?_
  have primeSpectrumIdealPrimeSpectrumDef_10 := Ring.mul_inverse_cancel _ hwu
  have artin_galois_le_lem_2990 := Ring.mul_inverse_cancel _ hbu
  have e : E a * Ring.inverse (E b) = E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s) := by
    linear_combination (-(E a * Ring.inverse (E b))) * primeSpectrumIdealPrimeSpectrumDef_10 +
      (E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s)) * artin_galois_le_lem_2990
  rw [e]
  have hmem := Subring.mul_mem _ (hr a) hwi
  rw [← map_mul] at hmem
  exact (core_arithmetic_iff_lem_190.1 hmem).2

theorem CoreArithmeticNs3170.matrix_linear_mem_lem_1556 (h : c.CoreArithmeticNs3170 P) : c.x ∈ M.artinGaloisDef_962 E P := by
  obtain ⟨b, hb, hbs⟩ := h.artin_galois_exists_lem_692
  have core_arithmetic_eq_lem_15176 : P.1 (M.red (c.s * Ring.inverse (E b))) = 1 := by
    rw [map_mul, M.core_arithmetic_eq_zero_lem_890, map_mul, map_inv₀, hbs,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 c.val_fld_6076)]
  exact CoreArithmeticNs3300.matrix_linear_mem_lem_1126 (CoreArithmeticNs3300.matrix_linear_mem_of_submodule_lem_26 hb c.artin_galois_mem_lem_1372) core_arithmetic_eq_lem_15176
    (CoreArithmeticNs3300.matrix_linear_mem_of_submodule_lem_26 hb c.submodule_mem_fld_2) (mul_assoc _ _ _).symm

theorem CoreArithmeticNs3170.artin_galois_mem_lem_666 (h : c.CoreArithmeticNs3170 P) : c.y ∈ M.artinGaloisDef_962 E P :=
  CoreArithmeticNs3300.artin_galois_le_lem_1960.2 fun φ hφ =>
    ⟨h.artin_galois_exists_lem_148, h.artin_galois_le_lem_1492 (CoreArithmeticNs3300.artin_galois_le_lem_1960.1 h.matrix_linear_mem_lem_1556 φ hφ).2⟩

theorem CoreArithmeticNs3170.artin_galois_mem_lem_1024 (h : c.CoreArithmeticNs3170 P) (Q : (WittSubspaceCarryNs p k)[X][Y]) :
    aevalAeval c.x c.y Q ∈ M.artinGaloisDef_962 E P :=
  artin_galois_mem_lem_368 (S := (M.artinGaloisDef_962 E P).toSubring) (fun l => (M.artinGaloisDef_962 E P).algebraMap_mem l)
    h.matrix_linear_mem_lem_1556 h.artin_galois_mem_lem_666 Q

end ArtinGaloisNs228
end Arithmetic2.CurveReduction
