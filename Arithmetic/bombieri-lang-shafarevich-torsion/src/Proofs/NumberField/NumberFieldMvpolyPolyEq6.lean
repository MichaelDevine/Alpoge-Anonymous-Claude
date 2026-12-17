import Proofs.NumberField.NumberFieldMvpolyPolyDefs3

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

namespace NumberFieldMvpolyNs11

open MvPolynomial

section AuxNs5246

variable {σ ν : Type}

theorem eval_eq_lem_43 {H : MvPolynomial σ ℂ} {D : ℕ} (hH : H.IsHomogeneous D)
    (t : ℂ) (y : σ → ℂ) : eval (t • y) H = t ^ D * eval y H := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = D := by
    have := hH (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

def aux_sym_172 : Option ν → Option (Option ν) := fun o => o.elim none fun k => some (some k)

theorem aux_injective_lem_167 : Function.Injective (aux_sym_172 (ν := ν)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [aux_sym_172]

noncomputable def aux_sym_3584 :
    MvPolynomial (Option (Option ν)) ℂ →ₐ[ℂ] MvPolynomial (Option ν) ℂ :=
  aeval fun o => o.elim (X none) fun o' => o'.elim 1 fun k => X (some k)

noncomputable def aux_sym_45 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    MvPolynomial (Option (Option ν)) ℂ :=
  ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename aux_sym_172 B) * X (some none) ^ (D - j)

theorem aux_sym_301 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (aux_sym_45 D B).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have := (homogeneousComponent_isHomogeneous j (rename aux_sym_172 B)).mul
    ((isHomogeneous_X ℂ (some none : Option (Option ν))).pow (D - j))
  convert this using 1
  rw [Finset.mem_range] at hj
  omega

theorem eq_of_mvpoly_complex_lem_41 (B : MvPolynomial (Option ν) ℂ) :
    aux_sym_3584 (rename aux_sym_172 B) = B := by
  rw [aux_sym_3584, aeval_rename]
  convert aeval_X_left_apply B
  funext o
  rcases o with _ | _ <;> rfl

theorem aux_eq_lem_4173 {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) :
    aux_sym_3584 (aux_sym_45 D B) = B := by
  have e : ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename aux_sym_172 B) =
      rename aux_sym_172 B := by
    conv_rhs => rw [← sum_homogeneousComponent (rename aux_sym_172 B)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun j _ hj => ?_).symm
    · have := totalDegree_rename_le aux_sym_172 B
      omega
    · refine homogeneousComponent_eq_zero _ _ ?_
      rw [Finset.mem_range] at hj
      omega
  have one : aux_sym_3584 (X (some none) : MvPolynomial (Option (Option ν)) ℂ) = 1 := by
    simp [aux_sym_3584]
  simp only [aux_sym_45, map_sum, map_mul, map_pow, one, one_pow, mul_one]
  rw [← map_sum, e, eq_of_mvpoly_complex_lem_41]

theorem le_of_mvpoly_complex_lem_2 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (aux_sym_45 D B).degreeOf none ≤ B.degreeOf none := by
  classical
  refine (degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun j _ => (degreeOf_mul_le _ _ _).trans ?_)
  have h1 : (homogeneousComponent j (rename aux_sym_172 B)).degreeOf none ≤ B.degreeOf none := by
    rw [degreeOf_le_iff]
    intro m hm
    rw [← degreeOf_rename_of_injective aux_injective_lem_167 none]
    refine monomial_le_degreeOf _ ?_
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    rw [MvPolynomial.mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  have h2 : (X (some none) ^ (D - j) : MvPolynomial (Option (Option ν)) ℂ).degreeOf none = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
    simp [degreeOf_X]
  omega

theorem eval_eq_lem_105 (y : Option (Option ν) → ℂ) (hy : y (some none) = 1)
    (H : MvPolynomial (Option (Option ν)) ℂ) : eval (y ∘ aux_sym_172) (aux_sym_3584 H) = eval y H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [aux_sym_3584]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases o with _ | _ | k <;> simp [aux_sym_3584, aux_sym_172, hy]

theorem eval_of_mvpoly_complex_lem_10 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (y : Option (Option ν) → ℂ) (hy : y (some none) ≠ 0) :
    eval y H =
      y (some none) ^ D * eval (fun o => y (aux_sym_172 o) / y (some none)) (aux_sym_3584 H) := by
  have e : y = y (some none) • fun o => y o / y (some none) := funext fun o => by
    simp [mul_div_cancel₀ _ hy]
  conv_lhs => rw [e]
  rw [eval_eq_lem_43 hH]
  congr 1
  exact (eval_eq_lem_105 _ (div_self hy) H).symm

theorem eq_zero_of_mvpoly_complex_lem {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (h : aux_sym_3584 H = 0) : H = 0 := by
  have : H * X (some none) = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y (some none) = 0
    · rw [hy, mul_zero]
    · rw [eval_of_mvpoly_complex_lem_10 hH y hy, h, map_zero, mul_zero, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right (X_ne_zero _)

end AuxNs5246

section AuxNs4048

variable {ν A : Type} (q : A → Option (Option ν) → ℂ)

noncomputable def optionDef_35 (a : A) (o : Option ν) : ℂ := q a (aux_sym_172 o) / q a (some none)

def auxDef_2247 (B : MvPolynomial (Option ν) ℂ) : Prop :=
  ∀ a, q a (some none) ≠ 0 → eval (optionDef_35 q a) B = 0

def mvpolyComplexOptionDef_3 (D k : ℕ) : Prop := ∃ Q : MvPolynomial (Option (Option ν)) ℂ,
  Q ≠ 0 ∧ Q.IsHomogeneous D ∧ Q.degreeOf none ≤ k ∧ ∀ a, eval (q a) Q = 0

variable {q}

theorem eval_eq_of_mvpoly_lem {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) {a : A}
    (ha : q a (some none) ≠ 0) :
    eval (q a) (aux_sym_45 D B) = q a (some none) ^ D * eval (optionDef_35 q a) B := by
  rw [eval_of_mvpoly_complex_lem_10 (aux_sym_301 D B) _ ha, aux_eq_lem_4173 hB]
  rfl

theorem eval_eq_of_mvpoly_complex_lem_8 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) {a : A} (ha : q a (some none) ≠ 0) :
    eval (q a) H = q a (some none) ^ D * eval (optionDef_35 q a) (aux_sym_3584 H) :=
  eval_of_mvpoly_complex_lem_10 hH _ ha

theorem aux_lem_23001 (common : AuxNs401.mvpolyComplexEvalDef_22 q) {B₁ B₂ : MvPolynomial (Option ν) ℂ}
    (h : auxDef_2247 q (B₁ * B₂)) : auxDef_2247 q B₁ ∨ auxDef_2247 q B₂ := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨n₁, n₂⟩ := hn
  simp only [auxDef_2247, not_forall, exists_prop] at n₁ n₂
  obtain ⟨a₁, h₁, e₁⟩ := n₁
  obtain ⟨a₂, h₂, e₂⟩ := n₂
  let H : Option Bool → MvPolynomial (Option (Option ν)) ℂ := fun t => t.elim (X (some none))
    fun b => cond b (aux_sym_45 B₁.totalDegree B₁) (aux_sym_45 B₂.totalDegree B₂)
  obtain ⟨a, ha⟩ := common (Option Bool) H <| by
    rintro (_ | _ | _)
    · exact ⟨⟨1, isHomogeneous_X _ _⟩, a₁, by simpa [H] using h₁⟩
    · refine ⟨⟨_, aux_sym_301 _ _⟩, a₂, ?_⟩
      simp only [H, Option.elim, Bool.cond_false]
      rw [eval_eq_of_mvpoly_lem le_rfl h₂]
      exact mul_ne_zero (pow_ne_zero _ h₂) e₂
    · refine ⟨⟨_, aux_sym_301 _ _⟩, a₁, ?_⟩
      simp only [H, Option.elim, Bool.cond_true]
      rw [eval_eq_of_mvpoly_lem le_rfl h₁]
      exact mul_ne_zero (pow_ne_zero _ h₁) e₁
  have h0 : q a (some none) ≠ 0 := by simpa [H] using ha none
  have n1 := ha (some true)
  have aux_sym_6544 := ha (some false)
  simp only [H, Option.elim, Bool.cond_true, Bool.cond_false] at n1 aux_sym_6544
  rw [eval_eq_of_mvpoly_lem le_rfl h0] at n1 aux_sym_6544
  have := h a h0
  rw [map_mul] at this
  exact mul_ne_zero (right_ne_zero_of_mul n1) (right_ne_zero_of_mul aux_sym_6544) this

variable (free : ∀ (Q : MvPolynomial (Option ν) ℂ) n, Q.IsHomogeneous n →
  (∀ a, eval (q a ∘ some) Q = 0) → Q = 0)
include free

theorem aux_ne_zero_lem_11 : ∃ a, q a (some none) ≠ 0 := by
  by_contra! h
  exact X_ne_zero (R := ℂ) (none : Option ν)
    (free _ 1 (isHomogeneous_X _ _) fun a => by simpa using h a)

theorem eval_eq_zero_of_mvpoly_complex_lem_27 (common : AuxNs401.mvpolyComplexEvalDef_22 q) {D : ℕ}
    {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) (aux_sym_6589 : auxDef_2247 q B) (a : A) :
    eval (q a) (aux_sym_45 D B) = 0 := by
  by_contra h
  obtain ⟨a', ha'⟩ := common Bool (fun t => cond t (aux_sym_45 D B) (X (some none))) <| by
    rintro (_ | _)
    · obtain ⟨a₀, h₀⟩ := aux_ne_zero_lem_11 free
      exact ⟨⟨1, isHomogeneous_X _ _⟩, a₀, by simpa using h₀⟩
    · exact ⟨⟨D, aux_sym_301 D B⟩, a, h⟩
  have h0 : q a' (some none) ≠ 0 := by simpa using ha' false
  have := ha' true
  simp only [Bool.cond_true] at this
  rw [eval_eq_of_mvpoly_lem hB h0, aux_sym_6589 a' h0, mul_zero] at this
  exact this rfl

theorem aux_lem_28110 (D : ℕ) : ¬mvpolyComplexOptionDef_3 q D 0 := by
  rintro ⟨Q, aux_sym_9284, hQ, d0, aux_sym_6589⟩
  obtain ⟨R, rfl⟩ := exists_rename_eq_of_vars_subset_range Q some (Option.some_injective _)
    fun o ho => by
      rcases o with _ | o
      · exact absurd (Nat.le_zero.1 d0) (mem_vars_iff_degreeOf_ne_zero.1 (Finset.mem_coe.1 ho))
      · exact ⟨o, rfl⟩
  refine aux_sym_9284 ?_
  rw [free R D ((IsHomogeneous.rename_isHomogeneous_iff (Option.some_injective _)).1 hQ)
    fun a => by simpa only [eval_rename] using aux_sym_6589 a, map_zero]

theorem le_of_mvpoly_complex_lem_11 (common : AuxNs401.mvpolyComplexEvalDef_22 q) {D k : ℕ}
    (hk : ∀ j < k, ¬mvpolyComplexOptionDef_3 q D j) {B : MvPolynomial (Option ν) ℂ} (aux_sym_9577 : B ≠ 0)
    (hB : B.totalDegree ≤ D) (aux_sym_6589 : auxDef_2247 q B) : k ≤ B.degreeOf none := by
  by_contra! h
  exact hk _ h ⟨aux_sym_45 D B, fun e => aux_sym_9577 (by rw [← aux_eq_lem_4173 hB, e, map_zero]),
    aux_sym_301 D B, le_of_mvpoly_complex_lem_2 D B,
    eval_eq_zero_of_mvpoly_complex_lem_27 free common hB aux_sym_6589⟩

end AuxNs4048

theorem complex_sum_lem_15 {κ : Type} [Fintype κ] (d : ℕ) : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous d →
    ∃ ρ : (Fin d → κ) → ℂ, Q = ∑ m, C (ρ m) * ∏ j, X (m j) ∧
      ∀ m, ρ m ≠ 0 → (∑ j, Finsupp.single (m j) 1) ∈ Q.support := by
  classical
  induction d with
  | zero =>
    intro Q hQ
    obtain ⟨c, rfl⟩ : ∃ c, Q = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hQ)⟩
    refine ⟨fun _ => c, by simp, fun m hm => ?_⟩
    simpa [MvPolynomial.mem_support_iff] using hm
  | succ d ih =>
    intro Q hQ
    choose ρ hρ hs using fun i => ih (pderiv i Q) hQ.pderiv
    refine ⟨fun m => ((d + 1 : ℕ) : ℂ)⁻¹ * ρ (m 0) (Fin.tail m), ?_, fun m hm => ?_⟩
    · have e : Q = C ((d + 1 : ℕ) : ℂ)⁻¹ * ∑ i, X i * pderiv i Q := by
        rw [hQ.sum_X_mul_pderiv, nsmul_eq_mul, ← mul_assoc,
          ← map_natCast (C : ℂ →+* MvPolynomial κ ℂ), ← C_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero), C_1, one_mul]
      rw [e, ← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hρ i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, C_mul]
      change _ = C _ * C (ρ i m) * _
      ring
    · have h := hs (m 0) (Fin.tail m) (right_ne_zero_of_mul hm)
      rw [MvPolynomial.mem_support_iff, coeff_pderiv] at h
      rw [MvPolynomial.mem_support_iff]
      convert left_ne_zero_of_mul h using 2
      rw [Fin.sum_univ_succ, add_comm]
      rfl

open Polynomial in
theorem poly_alg_hom_lt_lem {R K : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field K]
    [CharZero K] [Algebra R K] [IsFractionRing R K] (V : R[X] → Prop) (t : R[X] → ℕ) {D k : ℕ}
    (aux_sym_5270 : 0 < k) (hV : ∀ A B, V (A * B) → V A ∨ V B)
    (ht : ∀ A B, A ≠ 0 → B ≠ 0 → t (A * B) = t A + t B)
    (least : ∀ A, A ≠ 0 → t A ≤ D → V A → k ≤ A.natDegree) {P : R[X]} (P0 : P ≠ 0)
    (aux_sym_8983 : t P ≤ D) (aux_sym_2303 : V P) (hk : P.natDegree ≤ k) :
    0 < P.natDegree ∧ (P.map (algebraMap R K)).Separable := by
  let _ := Classical.arbitrary (NormalizedGCDMonoid R)
  have e := P.eq_C_content_mul_primPart
  have c0 : P.content ≠ 0 := Polynomial.content_eq_zero_iff.not.2 P0
  have C0 : Polynomial.C P.content ≠ 0 := Polynomial.C_ne_zero.2 c0
  have p0 := P.primPart_ne_zero
  have aux_sym_6077 := ht _ _ C0 p0
  rw [← e] at aux_sym_6077
  have prim := P.isPrimitive_primPart
  have hd := P.natDegree_primPart
  have aux_sym_1615 := least P P0 aux_sym_8983 aux_sym_2303
  have h_step_50808 : V P.primPart := (hV _ _ (e ▸ aux_sym_2303)).resolve_left fun h => by
    have := least _ C0 (by omega) h
    rw [Polynomial.natDegree_C] at this
    omega
  have aux_sym_4779 : Irreducible P.primPart := by
    refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      omega
    · have aux_sym_2105 : A ≠ 0 := by rintro rfl; rw [zero_mul] at hAB; exact p0 hAB
      have aux_sym_9577 : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact p0 hAB
      have h_step_30150 := ht _ _ aux_sym_2105 aux_sym_9577
      have h_step_20516 := natDegree_mul aux_sym_2105 aux_sym_9577
      rw [← hAB] at h_step_30150 h_step_20516
      have unit : ∀ E F : R[X], P.primPart = E * F → F.natDegree = 0 → IsUnit F :=
        fun E F h hF => by
          have aux_sym_8653 := Polynomial.eq_C_of_natDegree_eq_zero hF
          rw [aux_sym_8653]
          refine Polynomial.isUnit_C.2 (prim _ ?_)
          rw [h]
          exact dvd_mul_of_dvd_right ⟨1, by rw [mul_one]; exact aux_sym_8653⟩ E
      rcases hV _ _ (hAB ▸ h_step_50808) with h | h
      · have := least A aux_sym_2105 (by omega) h
        exact Or.inr (unit A B hAB (by omega))
      · have := least B aux_sym_9577 (by omega) h
        exact Or.inl (unit B A (hAB.trans (mul_comm A B)) (by omega))
  refine ⟨aux_sym_5270.trans_le aux_sym_1615, ?_⟩
  have sep := ((prim.irreducible_iff_irreducible_map_fraction_map (K := K)).1 aux_sym_4779).separable
  rw [e, Polynomial.map_mul, Polynomial.map_C]
  refine sep.of_dvd ((Polynomial.isUnit_C.2 ?_).mul_left_dvd.2 dvd_rfl)
  exact ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 c0).isUnit

theorem aeval_eval_of_mvpoly_lem_8 {ν R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : ν → S)
    (t : S) (B : MvPolynomial (Option ν) R) :
    (optionEquivLeft R ν B).eval₂ (aeval x).toRingHom t = aeval (fun o => o.elim t x) B := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p r hp hr => simp only [map_add, Polynomial.eval₂_add, hp, hr]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

end NumberFieldMvpolyNs11

open NumberFieldMvpolyNs11 MvPolynomial in
theorem aux_sym_9235 : mvpolyFinrankOptionDef := by
  intro _ G M L _ z hz M₀ hM f i hf δ
  classical
  let e : Option (Option (Fin G)) → aux_sym_6119 (Fin G) 4 := fun o => o.elim i f
  let q : V (Fin G) → Option (Option (Fin G)) → ℂ := fun a => aux_sym_296 4 z.Ω a ∘ e
  have even : Even 4 := by decide
  have common : AuxNs401.mvpolyComplexEvalDef_22 q := AuxNs401.aux_lem_1606 z.aux_sym_5808 even e
  have free : ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (q a ∘ some) Q = 0) → Q = 0 := hf
  have aux_sym_3218 : ∃ k, mvpolyComplexOptionDef_3 q δ k := by
    obtain ⟨Q, aux_sym_9284, hQ, aux_sym_6589⟩ := AuxNs401.aux_sym_3218 z.aux_sym_5808 even four_ne_zero e
    exact ⟨δ, Q, aux_sym_9284, hQ, (degreeOf_le_totalDegree _ _).trans hQ.totalDegree_le, aux_sym_6589⟩
  set k := Nat.find aux_sym_3218
  obtain ⟨Q₀, h_step_33957, h_step_38679, h_step_27129, h_step_11429⟩ := Nat.find_spec aux_sym_3218
  have aux_sym_5270 : 0 < k := Nat.pos_of_ne_zero fun h =>
    aux_lem_28110 free δ (h ▸ Nat.find_spec aux_sym_3218)
  have least : ∀ B : MvPolynomial (Option (Fin G)) ℂ, B ≠ 0 → B.totalDegree ≤ δ →
      auxDef_2247 q B → k ≤ B.degreeOf none := fun B aux_sym_9577 hB aux_sym_6589 =>
    le_of_mvpoly_complex_lem_11 free common (fun j hj => Nat.find_min aux_sym_3218 hj) aux_sym_9577 hB aux_sym_6589
  obtain ⟨ρ, h_step_54755, h_step_24769⟩ := complex_sum_lem_15 δ Q₀ h_step_38679
  obtain ⟨y₀, hy₀⟩ : ∃ y, eval y Q₀ ≠ 0 := by
    by_contra! h
    exact h_step_33957 (MvPolynomial.funext fun y => by simp [h y])
  choose x hx hh using aux_lem_23505 G 4 M L z M₀ (dvd_trans (dvd_mul_right 4 _) hM)
  let aux_sym_4293 : (Fin δ → Option (Option (Fin G))) → ℕ := fun m => ∑ j, Finsupp.single (m j) 1 none
  let r : ((Fin G → ℤ) × (Fin G → ℤ)) ⊕ {m // k < aux_sym_4293 m} → (Fin δ → Option (Option (Fin G))) → L :=
    Sum.elim (fun l m => ∏ j, x l (e (m j))) fun m' m => if m = m'.1 then 1 else 0
  have scale : ∀ l, ∃ c : ℂ, c ≠ 0 ∧ ∀ m : Fin δ → Option (Option (Fin G)),
      ∏ j, q (aux_decl_185 M l) (m j) = c ^ δ * z.i (∏ j, x l (e (m j))) := fun l => by
    obtain ⟨c, c0, hc⟩ := hx l
    refine ⟨c, c0, fun m => ?_⟩
    simp only [q, Function.comp_apply, hc, Pi.smul_apply, smul_eq_mul, map_prod,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨v, v1, v2, -, aux_sym_5719⟩ := AuxNs401.finrank_card_ne_zero_of_ring_hom_lem z.i r (h := δ * logHeight z.y)
    (mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (by
      rintro (l | ⟨m', hm'⟩)
      · refine (AuxNs401.sum_prod_le_lem_4 fun _ : Fin δ => x l ∘ e).trans ?_
        refine (Finset.sum_le_sum fun _ _ => (logHeight_comp_le e (x l)).trans (hh l)).trans ?_
        simp
      · have aux_sym_7858 : (r (Sum.inr ⟨m', hm'⟩)) ^ 3 = r (Sum.inr ⟨m', hm'⟩) := funext fun m => by
          simp only [r, Sum.elim_inr, Pi.pow_apply]
          split_ifs <;> norm_num
        have := logHeight_pow (r (Sum.inr ⟨m', hm'⟩)) 3
        rw [aux_sym_7858, Nat.cast_ofNat] at this
        have : logHeight (r (Sum.inr ⟨m', hm'⟩)) = 0 := by linarith
        rw [this]
        exact mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (fun m => ∏ j, y₀ (m j)) ρ
    (by
      rintro (l | ⟨m', hm'⟩)
      · obtain ⟨c, c0, hc⟩ := scale l
        have h := h_step_11429 (aux_decl_185 M l)
        rw [h_step_54755] at h
        simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at h
        simp_rw [hc] at h
        refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero δ c0)
        rw [Finset.mul_sum, ← h]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [r, Sum.elim_inl]
        ring
      · simp only [r, Sum.elim_inr, apply_ite z.i, map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_contra hρ
        have := (monomial_le_degreeOf none (h_step_24769 m' hρ)).trans h_step_27129
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at this
        exact absurd this (not_le.2 hm'))
    (by
      rw [h_step_54755] at hy₀
      simpa using hy₀)
  have h_step_31867 : ∀ m, k < aux_sym_4293 m → v m = 0 := fun m hm => by
    simpa [r] using v1 (Sum.inr ⟨m, hm⟩)
  have hzi : ∀ c : L, z.i c = algebraMap aux_sym_4014 ℂ (c : aux_sym_4014) := fun c => by rw [hz]; rfl
  let aux_sym_4709 : MvPolynomial (Option (Option (Fin G))) ℂ := ∑ m, C (z.i (v m)) * ∏ j, X (m j)
  have h_step_40344 : aux_sym_4709.IsHomogeneous δ := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul
    (by simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ (m j)) _
  have h_step_31515 : aux_sym_4709 ≠ 0 := fun h => v2 (by simpa [aux_sym_4709] using congrArg (eval y₀) h)
  have h_step_29452 : ∀ a, eval (q a) aux_sym_4709 = 0 := fun a => by
    have := AuxNs401.sum_prod_eq_zero_of_complex_lem aux_lem_4284 z.aux_sym_5808 even M₀ hM e
      (fun m => z.i (v m)) (fun l => by
        obtain ⟨c, c0, hc⟩ := scale l
        have h := congrArg z.i (v1 (Sum.inl l))
        simp only [r, Sum.elim_inl, map_sum, map_mul, map_zero] at h
        have hc' : ∀ m : Fin δ → Option (Option (Fin G)),
            ∏ j, aux_sym_296 4 z.Ω (aux_decl_185 M l) (e (m j)) = c ^ δ * z.i (∏ j, x l (e (m j))) := hc
        change ∑ m, z.i (v m) * ∏ j, aux_sym_296 4 z.Ω (aux_decl_185 M l) (e (m j)) = 0
        simp_rw [hc', mul_left_comm _ (c ^ δ), ← Finset.mul_sum, h, mul_zero]) a
    simpa [aux_sym_4709, q] using this
  let aux_sym_3574 : MvPolynomial (Option (Fin G)) aux_sym_4014 :=
    ∑ m, C (v m : aux_sym_4014) * ∏ j, (m j).elim (X none) fun o => o.elim 1 fun k => X (some k)
  have h_step_34262 : optionEquivLeft aux_sym_4014 (Fin G) aux_sym_3574 = aux_sym_282 v := by
    simp only [aux_sym_3574, aux_sym_282, map_sum, map_mul, map_prod, optionEquivLeft_C]
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  have h_step_20524 : map (algebraMap aux_sym_4014 ℂ) aux_sym_3574 = aux_sym_3584 aux_sym_4709 := by
    simp only [aux_sym_3574, aux_sym_4709, map_sum, map_mul, map_C, map_prod, hzi]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aux_sym_3584, aeval_C]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp
  have h_step_8578 : auxDef_2247 q (map (algebraMap aux_sym_4014 ℂ) aux_sym_3574) := fun a ha => by
    have := h_step_29452 a
    rw [eval_eq_of_mvpoly_complex_lem_8 h_step_40344 ha, ← h_step_20524] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ha)
  have h_step_2598 : aux_sym_3574 ≠ 0 := fun h =>
    h_step_31515 (eq_zero_of_mvpoly_complex_lem h_step_40344 (by rw [← h_step_20524, h, map_zero]))
  have h_step_20050 : aux_sym_3574.totalDegree ≤ δ := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun j _ => (?_ : _ ≤ 1)).trans (by simp))
    rcases m j with _ | _ | k <;> simp [totalDegree_X]
  have aux_sym_2935 : (aux_sym_282 v).natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    by_cases hm : v m = 0
    · simp [hm]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun j _ => (?_ : _ ≤ Finsupp.single (m j) 1 none)) ?_
    · rcases m j with _ | _ | k <;> simp
    · exact not_lt.1 (mt (h_step_31867 m) hm)
  have inj := (algebraMap aux_sym_4014 ℂ).injective
  let back := (optionEquivLeft aux_sym_4014 (Fin G)).symm
  have h_step_3916 : ∀ A : (MvPolynomial (Fin G) aux_sym_4014)[X], A ≠ 0 → (back A).totalDegree ≤ δ →
      auxDef_2247 q (map (algebraMap aux_sym_4014 ℂ) (back A)) → k ≤ A.natDegree := by
    intro A aux_sym_2105 aux_sym_6470 aux_sym_6589
    have aux_sym_9577 : map (algebraMap aux_sym_4014 ℂ) (back A) ≠ 0 := by
      rw [Ne, ← map_zero (map (algebraMap aux_sym_4014 ℂ)), (map_injective _ inj).eq_iff]
      simpa [back] using aux_sym_2105
    have t : (map (algebraMap aux_sym_4014 ℂ) (back A)).totalDegree ≤ δ :=
      le_trans (Finset.sup_mono (support_map_subset _ _)) aux_sym_6470
    have d : (map (algebraMap aux_sym_4014 ℂ) (back A)).degreeOf none ≤ (back A).degreeOf none :=
      degreeOf_le_iff.2 fun m hm => monomial_le_degreeOf _ (support_map_subset _ _ hm)
    have := (least _ aux_sym_9577 t aux_sym_6589).trans d
    rwa [← natDegree_optionEquivLeft, AlgEquiv.apply_symm_apply] at this
  have sep := poly_alg_hom_lt_lem (K := FractionRing (MvPolynomial (Fin G) aux_sym_4014))
    (fun A => auxDef_2247 q (map (algebraMap aux_sym_4014 ℂ) (back A))) (fun A => (back A).totalDegree) aux_sym_5270
    (fun A B h => aux_lem_23001 common (by simpa only [map_mul] using h))
    (fun A B aux_sym_2105 aux_sym_9577 => by
      simp only [map_mul]
      exact totalDegree_mul_of_isDomain (by simpa [back] using aux_sym_2105) (by simpa [back] using aux_sym_9577))
    h_step_3916 (P := aux_sym_282 v) (by rw [← h_step_34262]; simpa using h_step_2598)
    (by rw [← h_step_34262, AlgEquiv.symm_apply_apply]; exact h_step_20050)
    (by rw [← h_step_34262, AlgEquiv.symm_apply_apply]; exact h_step_8578) aux_sym_2935
  refine ⟨v, sep, ?_, fun b hb => ?_⟩
  · refine aux_sym_5719.trans (le_of_eq ?_)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  · rw [← h_step_34262, aeval_eval_of_mvpoly_lem_8, aeval_def, eval₂_eq_eval_map]
    convert h_step_8578 (((4 : ℕ) : ℝ) • b) hb using 2
    congr 1
    funext o
    rcases o with _ | k <;> rfl

end AuxNs4304.AuxNs108
