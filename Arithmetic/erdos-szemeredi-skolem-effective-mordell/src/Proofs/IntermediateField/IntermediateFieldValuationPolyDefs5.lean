module
public import Proofs.Valuation.ValuationMvpolyPoly7
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_6463.V AuxNs4718 Polynomial AuxNs2295
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p]

structure AuxNs759 (M : AuxNs5611 p k K A) (E : α → A) where
  x : A
  y : A
  s : A
  G : (AuxNs2295 p k)[X][Y]
  Q : α → (AuxNs2295 p k)[X][Y]
  N : ℕ
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  aux_sym_10755 : s ∈ Submodule.span (AuxNs2295 p k) (Set.range E)
  submodule_fld_3 : x * s ∈ Submodule.span (AuxNs2295 p k) (Set.range E)
  fld_2694 : M.red s ≠ 0
  aux_sym_9804 : ∀ a, E a * aevalAeval x y (derivative G) ^ N = aevalAeval x y (Q a) * s
  aux_sym_5582 : IntermediateField.adjoin k {M.red x, M.red y} = ⊤
  aux_sym_4098 : auxDef_12956 k (M.red x)

namespace AuxNs759
variable {M : AuxNs5611 p k K A} {E : α → A} (c : AuxNs759 M E) {P : aux_sym_360 k K}

def aux_sym_8606 (P : aux_sym_360 k K) : Prop := AuxNs6688 (M.red c.x) (M.red c.y) (aux_decl_642 c.G) P

omit [CharP K p] in
theorem aux_lem_5454 : aevalAeval (M.red c.x) (M.red c.y) (aux_decl_642 c.G) = 0 := by
  rw [← M.aux_eq_lem_15389, c.aeval_eq_zero, map_zero]

omit [CharP K p] in
private theorem mem_of_alg_hom_subring_lem {S : Subring A} (hl : ∀ l, algebraMap (AuxNs2295 p k) A l ∈ S) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) (Q : (AuxNs2295 p k)[X][Y]) : aevalAeval x y Q ∈ S := by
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
theorem aux_sym_8606.aux_le_lem_1554 (h : c.aux_sym_8606 P) : P.1 (M.red c.y) ≤ 1 :=
  le_of_poly_lem_2 P (poly_lem_53 c.monic) c.aux_lem_5454 h.1

omit [CharP K p] in
theorem aux_sym_8606.aux_eq_lem_11306 (h : c.aux_sym_8606 P) :
    ∃ b, M.AuxNs6403 E P b ∧ P.1 (M.red (E b)) = P.1 (M.red c.s) := by
  have hle : ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red c.s) := by
    intro a
    have e := congrArg (fun u => P.1 (M.red u)) (c.aux_sym_9804 a)
    simp only [map_mul, map_pow, M.aux_eq_lem_15389, aux_eq_lem_3447] at e
    rw [h.2, one_pow, mul_one] at e
    rw [e]
    exact mul_le_of_le_one_left' (le_of_poly_lem_13 P h.1 h.aux_le_lem_1554 _)
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.fld_2694
  have hex : ∃ b, P.1 (M.red c.s) ≤ P.1 (M.red (E b)) := by
    by_contra aux_sym_3246
    simp only [not_exists, not_le] at aux_sym_3246
    have key : ∀ u ∈ Submodule.span (AuxNs2295 p k) (Set.range E), P.1 (M.red u) < P.1 (M.red c.s) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨a, rfl⟩ := hu; exact aux_sym_3246 a
      | zero => rw [map_zero, map_zero]; exact zero_lt_iff.2 hs0
      | add u w _ _ hu hw => rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hw)
      | smul l u _ hu =>
        rw [Algebra.smul_def, map_mul, map_mul, M.aux_sym_6228]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (alg_hom_le_lem_19 P _)) hu
    exact lt_irrefl _ (key _ c.aux_sym_10755)
  obtain ⟨b, hb⟩ := hex
  have heq := le_antisymm (hle b) hb
  refine ⟨b, ⟨fun h0 => hs0 ?_, fun a => (hle a).trans heq.ge⟩, heq⟩
  rw [← heq, h0, map_zero]

theorem aux_sym_8606.aux_le_lem_4342 (h : c.aux_sym_8606 P) {φ : M.Lift} (hφ : P.1 (φ.aux_decl_293 c.x) ≤ 1) : P.1 (φ.aux_decl_293 c.y) ≤ 1 := by
  have hx : φ.hom c.x ∈ subringDef_2 p P.1.integer :=
    iff_of_subring_lem.2 ⟨by rw [φ.fld_985]; exact h.1, hφ⟩
  have hF : ∀ i j, ((ringHomDef_71 (algebraMap k K) c.G).coeff i).coeff j ∈ subringDef_2 p P.1.integer := by
    intro i j
    simp only [ringHomDef_71, coeff_map, coe_mapRingHom]
    exact mem_of_ring_hom_subring_lem_5 (fun a => alg_hom_le_lem_19 P a) _
  have hQ : ∀ i, ((ringHomDef_71 (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).coeff i ∈
      subringDef_2 p P.1.integer := by
    intro i
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hF i j) (Subring.pow_mem _ hx _)
  have aux_sym_398 : ∀ H : (AuxNs2295 p k)[X][Y], ((ringHomDef_71 (algebraMap k K) H).map (evalRingHom (φ.hom c.x))).eval
      (φ.hom c.y) = φ.hom (aevalAeval c.x c.y H) := fun H => by
    rw [map_evalRingHom_eval, φ.alg_hom_eq_lem_390]
  have h0 : ((ringHomDef_71 (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).eval (φ.hom c.y) = 0 := by
    rw [aux_sym_398, c.aeval_eq_zero, map_zero]
  have hy0 : wittRingHomCoeffDef (φ.hom c.y) ∈ P.1.integer := by
    rw [φ.fld_985]; exact h.aux_le_lem_1554
  have hd : wittRingHomCoeffDef ((derivative ((ringHomDef_71 (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x)))).eval
      (φ.hom c.y)) = aevalAeval (M.red c.x) (M.red c.y) (derivative (aux_decl_642 c.G)) := by
    rw [derivative_map, ← eq_of_ring_hom_lem_382, aux_sym_398, φ.fld_985, M.aux_eq_lem_15389, aux_eq_lem_3447]
  have h2 : P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (aux_decl_642 c.G))) = 1 := h.2
  have aux_sym_8036 : aevalAeval (M.red c.x) (M.red c.y) (derivative (aux_decl_642 c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2; exact zero_ne_one h2
  have hc : (aevalAeval (M.red c.x) (M.red c.y) (derivative (aux_decl_642 c.G)))⁻¹ ∈ P.1.integer := by
    change P.1 _ ≤ 1
    rw [map_inv₀, h2, inv_one]
  have hmem := mem_of_subring_coeff_lem hQ h0 hy0 hc (by rw [hd]; exact inv_mul_cancel₀ aux_sym_8036)
  exact (iff_of_subring_lem.1 hmem).2

omit [CharP K p] in
private theorem aux_sym_8606.aux_lem_22980 (h : c.aux_sym_8606 P) {φ : M.Lift} (hφ : P.1 (φ.aux_decl_293 c.x) ≤ 1)
    (hy : P.1 (φ.aux_decl_293 c.y) ≤ 1) (Q : (AuxNs2295 p k)[X][Y]) :
    φ.hom (aevalAeval c.x c.y Q) ∈ subringDef_2 p P.1.integer :=
  mem_of_alg_hom_subring_lem (S := (subringDef_2 p P.1.integer).comap φ.hom)
    (fun l => by
      rw [Subring.mem_comap, φ.alg_hom_fld_17]
      exact mem_of_ring_hom_subring_lem_5 (fun a => alg_hom_le_lem_19 P a) l)
    (iff_of_subring_lem.2 ⟨by rw [φ.fld_985]; exact h.1, hφ⟩)
    (iff_of_subring_lem.2 ⟨by rw [φ.fld_985]; exact h.aux_le_lem_1554, hy⟩) Q

theorem aux_sym_8606.aux_lem_561 (h : c.aux_sym_8606 P) {φ : M.Lift} (hφ : P.1 (φ.aux_decl_293 c.x) ≤ 1) : M.AuxNs19 E P φ := by
  have hm := h.aux_lem_22980 hφ (h.aux_le_lem_4342 hφ)
  have aux_sym_10045 : IsUnit c.s := M.fld_2841 _ c.fld_2694
  have hg1 : P.1 (M.red (aevalAeval c.x c.y (derivative c.G))) = 1 := by
    rw [M.aux_eq_lem_15389, aux_eq_lem_3447]; exact h.2
  have hg0 : M.red (aevalAeval c.x c.y (derivative c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  have hgu := M.fld_2841 _ hg0
  have hgi : φ.hom (Ring.inverse (aevalAeval c.x c.y (derivative c.G))) ∈ subringDef_2 p P.1.integer := by
    refine mem_of_subring_lem_25 (hm (derivative c.G)) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hgu, map_one]
    · rw [φ.fld_985, M.aux_eq_lem_13743]
      change P.1 _ ≤ 1
      rw [map_inv₀, hg1, inv_one]
  have hr : ∀ a, φ.hom (E a * Ring.inverse c.s) ∈ subringDef_2 p P.1.integer := by
    intro a
    have e2 : aevalAeval c.x c.y (derivative c.G) ^ c.N * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N
        = 1 := by
      rw [← mul_pow, Ring.mul_inverse_cancel _ hgu, one_pow]
    have aux_sym_7858 := Ring.mul_inverse_cancel _ aux_sym_10045
    have e : E a * Ring.inverse c.s =
        aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N := by
      linear_combination (Ring.inverse c.s * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) *
        c.aux_sym_9804 a - (E a * Ring.inverse c.s) * e2 +
        (aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) * aux_sym_7858
    rw [e, map_mul, map_pow]
    exact Subring.mul_mem _ (hm _) (Subring.pow_mem _ hgi _)
  obtain ⟨b, hb, hbs⟩ := h.aux_eq_lem_11306
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.fld_2694
  have hw1 : P.1 (M.red (E b * Ring.inverse c.s)) = 1 := by
    rw [map_mul, M.aux_eq_lem_13743, map_mul, map_inv₀, hbs, mul_inv_cancel₀ hs0]
  have hw0 : M.red (E b * Ring.inverse c.s) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  have hwu := M.fld_2841 _ hw0
  have hwi : φ.hom (Ring.inverse (E b * Ring.inverse c.s)) ∈ subringDef_2 p P.1.integer := by
    refine mem_of_subring_lem_25 (hr b) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hwu, map_one]
    · rw [φ.fld_985, M.aux_eq_lem_13743]
      change P.1 _ ≤ 1
      rw [map_inv₀, hw1, inv_one]
  have hbu := M.fld_2841 _ hb.1
  refine AuxNs5611.aux_lem_7607 hb fun a => ?_
  have aux_sym_8790 := Ring.mul_inverse_cancel _ hwu
  have aux_sym_8738 := Ring.mul_inverse_cancel _ hbu
  have e : E a * Ring.inverse (E b) = E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s) := by
    linear_combination (-(E a * Ring.inverse (E b))) * aux_sym_8790 +
      (E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s)) * aux_sym_8738
  rw [e]
  have hmem := Subring.mul_mem _ (hr a) hwi
  rw [← map_mul] at hmem
  exact (iff_of_subring_lem.1 hmem).2

theorem aux_sym_8606.aux_sym_6316 (h : c.aux_sym_8606 P) : c.x ∈ M.valuationSubalgebraDef E P := by
  obtain ⟨b, hb, hbs⟩ := h.aux_eq_lem_11306
  have aux_sym_6589 : P.1 (M.red (c.s * Ring.inverse (E b))) = 1 := by
    rw [map_mul, M.aux_eq_lem_13743, map_mul, map_inv₀, hbs,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 c.fld_2694)]
  exact AuxNs5611.aux_mem_lem_1121 (AuxNs5611.mem_of_submodule_lem_12 hb c.aux_sym_10755) aux_sym_6589
    (AuxNs5611.mem_of_submodule_lem_12 hb c.submodule_fld_3) (mul_assoc _ _ _).symm

theorem aux_sym_8606.aux_sym_5524 (h : c.aux_sym_8606 P) : c.y ∈ M.valuationSubalgebraDef E P :=
  AuxNs5611.aux_iff_lem_1147.2 fun φ hφ =>
    ⟨h.aux_le_lem_1554, h.aux_le_lem_4342 (AuxNs5611.aux_iff_lem_1147.1 h.aux_sym_6316 φ hφ).2⟩

theorem aux_sym_8606.aux_mem_lem_2049 (h : c.aux_sym_8606 P) (Q : (AuxNs2295 p k)[X][Y]) :
    aevalAeval c.x c.y Q ∈ M.valuationSubalgebraDef E P :=
  mem_of_alg_hom_subring_lem (S := (M.valuationSubalgebraDef E P).toSubring) (fun l => (M.valuationSubalgebraDef E P).algebraMap_mem l)
    h.aux_sym_6316 h.aux_sym_5524 Q

end AuxNs759
end aux_sym_5167.aux_sym_3096
