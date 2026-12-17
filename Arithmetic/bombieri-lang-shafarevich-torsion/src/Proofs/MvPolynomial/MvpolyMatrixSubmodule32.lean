import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11
import Proofs.Matrix.MatrixComplexFinset11
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEqZero2
import Proofs.Matrix.MatrixSubmoduleSubgroupEq3
import Proofs.Valuation.ValuationMatrixLinearMap
import Proofs.Matrix.MatrixRingHomComplexEq5

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix SchemeGaloisNs MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : aux_sym_4014 →+* ℂ}

def auxDef_1591 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ V (Fin g) := .mk' aux_sym_5846 aux_lem_8507

noncomputable def auxDef_6744 (h : aux_sym_4990 Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : aux_sym_280 g k (V (Fin g) ⧸ L.map (auxDef_1591 g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  aux_sym_5808 := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (auxDef_1591 g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨aux_sym_4578 Ω, h.aux_sym_5811, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.complex_eq_lem_402 _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem AuxNs6166.eq_zero_of_complex_lem_162 {F : V (Fin g) → ℂ} (hF : AuxNs6166 N Ω r F) (h : aux_sym_4990 Ω) (hN : Even N) (M₀ : M ≠ 0)
    (hM : N * r ∣ M) (z : ∀ l : aux_sym_6119 (Fin g) (N * M), F (aux_decl_185 M (up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.aux_ne_zero_lem_225 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨s, hs⟩ := aux_sym_27 (m := N * M) l
  obtain ⟨q, hq⟩ := hs 0
  rw [show up (0 : aux_sym_6119 (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have e : aux_decl_185 M l = aux_decl_185 M (up s) + (N : ℝ) • aux_sym_5846 q := by
    rw [hq, aux_decl_185, aux_decl_185, aux_lem_8507, aux_eq_lem_10001]
    push_cast
    match_scalars <;> field_simp
  exact mul_ne_zero (aux_ne_zero_lem_866 _) (e ▸ hl) ((congrFun (hF.period q) _).trans (z s))

theorem aux_lem_19532 (h : aux_sym_4990 Ω) (aux_sym_6518 : κ ≠ 0) (alg : ∀ b, IsAlgebraic ℚ (aux_sym_1156 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : aux_sym_6119 (Fin g) N) : IsAlgebraic ℚ (aux_sym_296 N Ω (aux_decl_185 M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := eq_of_matrix_complex_lem_154 h M₀ hM l b
  rw [q, mul_div_assoc, ← eq_of_complex_lem_414]
  refine IsAlgebraic.mul (by simpa using aux_lem_23223 (n * (1 / M ^ (2 : ℕ))))
    (of_complex_sum_lem_4 (α := aux_sym_6119 (Fin g) 2) (y := fun s => aux_sym_1156 M Ω s / κ) (fun s => ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := complex_sum_eq_lem_29 h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (aux_sym_3115 Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (aux_ne_zero_lem_866 _)).2 (sum_eq_lem_25 h (t d)), mul_div_assoc]
    exact (aux_lem_23223 _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (aux_sym_1156 M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace aux_sym_280
variable {C : Type} [AddCommGroup C] {X : aux_sym_280 g k C ⊥}

theorem AuxNs431.aux_sym_2455 {F : V (Fin g) → ℂ} (h : X.AuxNs431 F) (σ) : X.AuxNs2408 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := aux_eq_lem_3360 e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.aux_eq_lem_5051 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [aux_eq_lem_1436] at hz
  rw [aux_eq_lem_2505, aux_eq_lem_1436]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem complex_ne_zero_of_submodule_lem (aux_sym_6518 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (aux_sym_1156 8 X.Ω b / κ)) {w : aux_sym_6119 (Fin g) (16 * k * M) → aux_sym_6119 (Fin g) (16 * k) → aux_sym_4014}
    (hw : ∀ l b, aux_sym_296 (16 * k) X.Ω (aux_decl_185 M (up l)) b = κ * e (w l b)) {v : Fin m → _ → aux_sym_4014}
    (span : Submodule.span aux_sym_4014 (Set.range v) =
      Submodule.span aux_sym_4014 ((fun b l => w l b) '' {b | AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 b)})) :
    ∃ ψ : Fin m → V (Fin g) → ℂ, X.AuxNs3886 ψ ∧ (∀ i l, ψ i (aux_decl_185 M (up l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.AuxNs431 F) (h' : X.AuxNs431 G) : X.AuxNs431 (F + G) := ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.AuxNs431 0 := by simpa using (aux_lem_26013 (X := X)).smul 0
  have value {b} (hb : AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 b)) (x) : X.aux_decl_183 b x = aux_sym_296 (16 * k) X.Ω x b := by
    rw [aux_decl_183, ite_eq_left hb, aux_eq_lem_13289 X.aux_sym_5808]
  have lift : ∀ u ∈ Submodule.span aux_sym_4014 (Set.range v), ∃ F, X.AuxNs431 F ∧ (∀ l, F (aux_decl_185 M (up l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (aux_lem_14317 b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ aux_sym_6518]
      · obtain ⟨l, hl⟩ := X.integral _ (aux_eq_zero_lem_683 hx (dvd_mul_left n M))
        obtain rfl : x = aux_decl_185 (M * n) l := by
          rw [aux_decl_185, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact aux_lem_19532 X.aux_sym_5808 aux_sym_6518 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).aux_sym_2455 σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : AuxNs1177 X.map.ker ((16 : ℝ) • aux_sym_283 b)
  swap
  · rw [aux_decl_183, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_4014).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (aux_lem_14317 b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ => add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).aux_lem_157.eq_zero_of_complex_lem_162 X.aux_sym_5808 (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum, mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem AuxNs6188.aux_iff_lem_1772 {ψ : Fin m → V (Fin g) → ℂ} {f Λ} (h : X.AuxNs6188 ψ f Λ) (s : X.AuxNs3886 ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * auxDef_1742 g (16 * k) ∣ M) {v : Fin m → aux_sym_6119 (Fin g) (16 * k * M) → aux_sym_4014}
    (val : ∀ i l, ψ i (aux_decl_185 M (up l)) = e (v i l)) {S : Set ((Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_4014)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span aux_sym_4014 S) {y : Fin m → ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (auxDef_1742 g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := AuxNs6166.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).aux_lem_157) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.eq_zero_of_complex_lem_162 X.aux_sym_5808 (Even.mul_right (by decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.aux_sym_3218 s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := AuxNs401.complex_sum_lem_15 _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize auxDef_1742 g (16 * k) = d at *
    refine ne ((aux_sym_4240.K.aux_sym_7618.of_ring_hom_lem e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j, v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end aux_sym_280

end AuxNs4304
