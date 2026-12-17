import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly2

noncomputable section

open WeierstrassCurve WeierstrassCurve.Projective MvPolynomial

namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs1102

section Points

variable {F : Type*} [Field F] {W : Projective F} (x : W.Point → Fin 3 → F)
  (hx : ∀ P, P.point = ⟦x P⟧)
include hx

theorem aux_ne_zero_lem_579 {P : W.Point} {v : Fin 3 → F} (h : P.point = ⟦v⟧) :
    ∃ c : F, c ≠ 0 ∧ v = c • x P := by
  obtain ⟨u, hu⟩ := Quotient.exact (h.symm.trans (hx P))
  beta_reduce at hu
  exact ⟨u, u.ne_zero, by rw [← hu, Units.smul_def]⟩

theorem aux_ne_zero_lem_208 (P : W.Point) : x P ≠ 0 := by
  have h := P.nonsingular
  rw [hx, nonsingularLift_iff] at h
  intro h0
  rw [h0] at h
  exact Y_ne_zero_of_Z_eq_zero h rfl rfl

theorem aux_ne_zero_lem_966 (P Q : W.Point) (a b : F) :
    ∃ c : F, W.addXYZ (a • x P) (b • x Q) = c • x (P + Q) ∧ (a ≠ 0 → b ≠ 0 → P ≠ Q → c ≠ 0) := by
  rw [addXYZ_smul]
  by_cases h : P = Q
  · refine ⟨0, ?_, fun _ _ h' => absurd h h'⟩
    rw [h, addXYZ_self, zero_smul]
    ext i
    fin_cases i <;> simp
  · have aux_sym_8036 : ¬ x P ≈ x Q := fun e => h (Point.ext (by rw [hx, hx]; exact Quotient.sound e))
    have e : (⟦W.add (x P) (x Q)⟧ : PointClass F) = ⟦x (P + Q)⟧ := by
      rw [← hx, Point.add_point, hx, hx, addMap_eq]
    obtain ⟨u, hu⟩ := Quotient.exact e
    beta_reduce at hu
    refine ⟨(a * b) ^ 2 * u, ?_, fun ha hb _ => mul_ne_zero (pow_ne_zero _ (mul_ne_zero ha hb)) u.ne_zero⟩
    rw [← add_of_not_equiv aux_sym_8036, ← hu, Units.smul_def, smul_smul]

theorem aux_ne_zero_lem_535 (P : W.Point) (a : F) :
    ∃ c : F, W.neg (a • x P) = c • x (-P) ∧ (a ≠ 0 → c ≠ 0) := by
  have e : (⟦W.neg (x P)⟧ : PointClass F) = ⟦x (-P)⟧ := by
    rw [← hx, Point.neg_point, hx, negMap_eq]
  obtain ⟨u, hu⟩ := Quotient.exact e
  beta_reduce at hu
  exact ⟨a * u, by rw [Projective.neg_smul, ← hu, Units.smul_def, smul_smul],
    fun ha => mul_ne_zero ha u.ne_zero⟩

theorem aux_eq_lem_10725 {P : W.Point} {v : Fin 3 → F} (aux_sym_6589 : v 2 = 1) (h : P.point = ⟦v⟧) :
    v 0 = x P 0 / x P 2 := by
  obtain ⟨c, -, hc⟩ := aux_ne_zero_lem_579 x hx h
  have e2 := congrFun hc 2
  have e0 := congrFun hc 0
  simp only [Pi.smul_apply, smul_eq_mul] at e0 e2
  rw [aux_sym_6589] at e2
  have h2 : x P 2 ≠ 0 := fun h => by simp [h] at e2
  rw [eq_div_iff h2, e0]
  linear_combination -(x P 0) * e2

theorem aux_ne_zero_lem_822 (P Q : W.Point) :
    ∃ c : F, W.addXYZ (x P) (W.neg (x Q)) = c • x (P - Q) ∧ (P ≠ -Q → c ≠ 0) := by
  obtain ⟨c₁, e₁, n₁⟩ := aux_ne_zero_lem_535 x hx Q 1
  obtain ⟨c₂, e₂, n₂⟩ := aux_ne_zero_lem_966 x hx P (-Q) 1 c₁
  rw [one_smul] at e₁ e₂
  exact ⟨c₂, by rw [e₁, e₂, sub_eq_add_neg], fun h => n₂ one_ne_zero (n₁ one_ne_zero) h⟩

theorem aux_ne_zero_lem_72 (P Q T : W.Point) {t : Fin 3 → F} (hT : T.point = ⟦t⟧) :
    ∃ c : F, W.addXYZ (W.addXYZ (x P) t) (W.neg (W.addXYZ (x Q) t)) = c • x (P - Q) ∧
      (P ≠ T → Q ≠ T → P + T ≠ -(Q + T) → c ≠ 0) := by
  obtain ⟨c, hc, rfl⟩ := aux_ne_zero_lem_579 x hx hT
  obtain ⟨c₁, e₁, n₁⟩ := aux_ne_zero_lem_966 x hx P T 1 c
  obtain ⟨c₂, e₂, n₂⟩ := aux_ne_zero_lem_966 x hx Q T 1 c
  obtain ⟨c₃, e₃, n₃⟩ := aux_ne_zero_lem_535 x hx (Q + T) c₂
  obtain ⟨c₄, e₄, n₄⟩ := aux_ne_zero_lem_966 x hx (P + T) (-(Q + T)) c₁ c₃
  rw [one_smul] at e₁ e₂
  refine ⟨c₄, ?_, fun hP hQ hPQ => n₄ (n₁ one_ne_zero hc hP) (n₃ (n₂ one_ne_zero hc hQ)) hPQ⟩
  rw [e₁, e₂, e₃, e₄, show P + T + -(Q + T) = P - Q by abel]

end Points

theorem aux_ne_zero_lem_407 {F : Type*} [Field F] [IsAlgClosed F] [CharZero F] (W : Projective F) (r : F) :
    ∃ ξ η : F, W.toAffine.Equation ξ η ∧ ξ ≠ r ∧ 2 * η + W.a₁ * ξ + W.a₃ ≠ 0 := by
  classical
  set ψ : Polynomial F := Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C (W.a₁ ^ 2 + 4 * W.a₂) * Polynomial.X ^ 2
    + Polynomial.C (2 * W.a₁ * W.a₃ + 4 * W.a₄) * Polynomial.X + Polynomial.C (W.a₃ ^ 2 + 4 * W.a₆) with hψ
  have h_step_43690 : ψ ≠ 0 := by
    intro h
    have h3 := congrArg (Polynomial.coeff · 3) h
    simp only [hψ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at h3
    norm_num at h3
  obtain ⟨ξ, hξ⟩ := (insert r ψ.roots.toFinset).exists_notMem
  rw [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots h_step_43690, not_or] at hξ
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self
    (discrim 1 (W.a₁ * ξ + W.a₃) (-(ξ ^ 3 + W.a₂ * ξ ^ 2 + W.a₄ * ξ + W.a₆)))
  obtain ⟨η, hη⟩ := exists_quadratic_eq_zero one_ne_zero ⟨s, hs⟩
  refine ⟨ξ, η, ?_, hξ.1, fun h => hξ.2 ?_⟩
  · rw [Affine.equation_iff]
    linear_combination hη
  · simp only [Polynomial.IsRoot, hψ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (2 * η + W.a₁ * ξ + W.a₃) * h - 4 * hη

section Homogeneous

variable {F τ M : Type*} [CommRing F] [AddCommMonoid M] {w : τ → M}

theorem of_mvpoly_lem_405 {φ ψ : MvPolynomial τ F} {a b d : M}
    (hφ : IsWeightedHomogeneous w φ a) (hψ : IsWeightedHomogeneous w ψ b) (h : a + b = d) :
    IsWeightedHomogeneous w (φ * ψ) d :=
  h ▸ hφ.mul hψ

variable (W : Projective F)

theorem mvpoly_ring_hom_lem_5 {A : Fin 3 → MvPolynomial τ F} {m : M}
    (hA : ∀ i, IsWeightedHomogeneous w (A i) m) :
    IsWeightedHomogeneous w ((W.map (C : F →+* MvPolynomial τ F)).negY A) m := by
  unfold negY
  exact ((hA 1).neg.sub (of_mvpoly_lem_405 (isWeightedHomogeneous_C w W.a₁) (hA 0)
    (zero_add m))).sub (of_mvpoly_lem_405 (isWeightedHomogeneous_C w W.a₃) (hA 2) (zero_add m))

theorem of_mvpoly_lem_134 {A : Fin 3 → MvPolynomial τ F} {m : M}
    (hA : ∀ i, IsWeightedHomogeneous w (A i) m) (i : Fin 3) :
    IsWeightedHomogeneous w ((W.map (C : F →+* MvPolynomial τ F)).neg A i) m := by
  fin_cases i
  exacts [hA 0, mvpoly_ring_hom_lem_5 W hA, hA 2]

theorem mvpoly_ring_hom_lem_16 {A B : Fin 3 → MvPolynomial τ F} {m n : M}
    (hA : ∀ i, IsWeightedHomogeneous w (A i) m) (hB : ∀ i, IsWeightedHomogeneous w (B i) n) (i : Fin 3) :
    IsWeightedHomogeneous w ((W.map (C : F →+* MvPolynomial τ F)).addXYZ A B i) (2 • m + 2 • n) := by
  have h₁ : IsWeightedHomogeneous w (W.map (C : F →+* MvPolynomial τ F)).a₁ 0 := isWeightedHomogeneous_C w W.a₁
  have h₂ : IsWeightedHomogeneous w (W.map (C : F →+* MvPolynomial τ F)).a₂ 0 := isWeightedHomogeneous_C w W.a₂
  have h₃ : IsWeightedHomogeneous w (W.map (C : F →+* MvPolynomial τ F)).a₃ 0 := isWeightedHomogeneous_C w W.a₃
  have h₄ : IsWeightedHomogeneous w (W.map (C : F →+* MvPolynomial τ F)).a₄ 0 := isWeightedHomogeneous_C w W.a₄
  have h₆ : IsWeightedHomogeneous w (W.map (C : F →+* MvPolynomial τ F)).a₆ 0 := isWeightedHomogeneous_C w W.a₆
  have k₂ : IsWeightedHomogeneous w (2 : MvPolynomial τ F) 0 := by
    have h := isWeightedHomogeneous_C (σ := τ) w (2 : F)
    rwa [map_ofNat] at h
  have k₃ : IsWeightedHomogeneous w (3 : MvPolynomial τ F) 0 := by
    have h := isWeightedHomogeneous_C (σ := τ) w (3 : F)
    rwa [map_ofNat] at h
  generalize hd : 2 • m + 2 • n = d
  have hX : IsWeightedHomogeneous w ((W.map (C : F →+* MvPolynomial τ F)).addX A B) d := by
    unfold addX
    repeat' (with_reducible first
      | exact hA _ | exact hB _ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₆ | exact k₂ | exact k₃
      | apply IsWeightedHomogeneous.add | apply IsWeightedHomogeneous.sub | apply IsWeightedHomogeneous.neg
      | apply IsWeightedHomogeneous.mul | apply IsWeightedHomogeneous.pow
      | apply of_mvpoly_lem_405)
    all_goals (subst hd; abel)
  have hN : IsWeightedHomogeneous w ((W.map (C : F →+* MvPolynomial τ F)).negAddY A B) d := by
    unfold negAddY
    repeat' (with_reducible first
      | exact hA _ | exact hB _ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₆ | exact k₂ | exact k₃
      | apply IsWeightedHomogeneous.add | apply IsWeightedHomogeneous.sub | apply IsWeightedHomogeneous.neg
      | apply IsWeightedHomogeneous.mul | apply IsWeightedHomogeneous.pow
      | apply of_mvpoly_lem_405)
    all_goals (subst hd; abel)
  have aux_sym_5944 : IsWeightedHomogeneous w ((W.map (C : F →+* MvPolynomial τ F)).addZ A B) d := by
    unfold addZ
    repeat' (with_reducible first
      | exact hA _ | exact hB _ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₆ | exact k₂ | exact k₃
      | apply IsWeightedHomogeneous.add | apply IsWeightedHomogeneous.sub | apply IsWeightedHomogeneous.neg
      | apply IsWeightedHomogeneous.mul | apply IsWeightedHomogeneous.pow
      | apply of_mvpoly_lem_405)
    all_goals (subst hd; abel)
  fin_cases i
  · exact hX
  · exact mvpoly_ring_hom_lem_5 W (fun j => by fin_cases j; exacts [hX, hN, aux_sym_5944])
  · exact aux_sym_5944

end Homogeneous

section AuxNs5246

variable {F : Type*} [Field F]

def auxDef_4054 (F : Type*) [Field F] (j : Fin 2) : Fin 3 → MvPolynomial (Σ _ : Fin 2, Fin 3) F :=
  fun i => X ⟨j, i⟩

theorem finsupp_lem_40 (j : Fin 2) (i : Fin 3) :
    IsWeightedHomogeneous (fun s : Σ _ : Fin 2, Fin 3 => Finsupp.single s.1 1) (auxDef_4054 F j i)
      (Finsupp.single j 1) :=
  isWeightedHomogeneous_X (R := F) _ _

def mvpolyRingHomDef_2 (W : Projective F) : Fin 3 → MvPolynomial (Σ _ : Fin 2, Fin 3) F :=
  (W.map (C : F →+* MvPolynomial (Σ _ : Fin 2, Fin 3) F)).addXYZ (auxDef_4054 F 0)
    ((W.map (C : F →+* MvPolynomial (Σ _ : Fin 2, Fin 3) F)).neg (auxDef_4054 F 1))

def mvpolyRingHomDef_18 (W : Projective F) (t : Fin 3 → F) : Fin 3 → MvPolynomial (Σ _ : Fin 2, Fin 3) F :=
  (W.map (C : F →+* MvPolynomial (Σ _ : Fin 2, Fin 3) F)).addXYZ
    ((W.map (C : F →+* MvPolynomial (Σ _ : Fin 2, Fin 3) F)).addXYZ (auxDef_4054 F 0) (C ∘ t))
    ((W.map (C : F →+* MvPolynomial (Σ _ : Fin 2, Fin 3) F)).neg
      ((W.map (C : F →+* MvPolynomial (Σ _ : Fin 2, Fin 3) F)).addXYZ (auxDef_4054 F 1) (C ∘ t)))

theorem eval_lem_14 {τ : Type*} (W : Projective F) (v : τ → F) :
    (W.map (C : F →+* MvPolynomial τ F)).map (eval v) = W := by
  ext <;> simp [Projective.map]

theorem mvpoly_ring_hom_eq_lem_3 {τ : Type*} (W : Projective F) (v : τ → F) (A B : Fin 3 → MvPolynomial τ F) :
    eval v ∘ (W.map (C : F →+* MvPolynomial τ F)).addXYZ A B = W.addXYZ (eval v ∘ A) (eval v ∘ B) := by
  rw [← map_addXYZ, eval_lem_14]

theorem mvpoly_ring_hom_eq_lem_5 {τ : Type*} (W : Projective F) (v : τ → F) (A : Fin 3 → MvPolynomial τ F) :
    eval v ∘ (W.map (C : F →+* MvPolynomial τ F)).neg A = W.neg (eval v ∘ A) := by
  rw [← Projective.map_neg, eval_lem_14]

theorem mvpoly_eval_eq_lem_19 {τ : Type*} (v : τ → F) (t : Fin 3 → F) :
    eval v ∘ (C ∘ t : Fin 3 → MvPolynomial τ F) = t :=
  funext fun _ => eval_C _

theorem eval_eq_lem_34 (W : Projective F) (v : (Σ _ : Fin 2, Fin 3) → F) :
    eval v ∘ mvpolyRingHomDef_2 W = W.addXYZ (eval v ∘ auxDef_4054 F 0) (W.neg (eval v ∘ auxDef_4054 F 1)) := by
  simp only [mvpolyRingHomDef_2, mvpoly_ring_hom_eq_lem_3, mvpoly_ring_hom_eq_lem_5]

theorem eval_lem_9 (W : Projective F) (t : Fin 3 → F) (v : (Σ _ : Fin 2, Fin 3) → F) :
    eval v ∘ mvpolyRingHomDef_18 W t =
      W.addXYZ (W.addXYZ (eval v ∘ auxDef_4054 F 0) t) (W.neg (W.addXYZ (eval v ∘ auxDef_4054 F 1) t)) := by
  simp only [mvpolyRingHomDef_18, mvpoly_ring_hom_eq_lem_3, mvpoly_ring_hom_eq_lem_5, mvpoly_eval_eq_lem_19]

end AuxNs5246

end aux_sym_5167.aux_sym_6953.Dual.AuxNs1102

namespace aux_sym_5167.aux_sym_6953.Dual

open AuxNs1102

theorem aux_lem_17192 : AuxNs1102 := by
  intro W _ x hx a₀
  have hv₀ : ∀ a : W.Point × W.Point,
      eval (fun s : Σ _ : Fin 2, Fin 3 => x (![a.1, a.2] s.1) s.2) ∘ auxDef_4054 AuxNs1944.aux_sym_4014 0 = x a.1 :=
    fun a => funext fun i => by simp [auxDef_4054]
  have hv₁ : ∀ a : W.Point × W.Point,
      eval (fun s : Σ _ : Fin 2, Fin 3 => x (![a.1, a.2] s.1) s.2) ∘ auxDef_4054 AuxNs1944.aux_sym_4014 1 = x a.2 :=
    fun a => funext fun i => by simp [auxDef_4054]
  have hom := finsupp_lem_40 (F := AuxNs1944.aux_sym_4014)
  by_cases h₀ : a₀.1 = -a₀.2
  · obtain ⟨ξ, η, hE, hξ, hη⟩ := aux_ne_zero_lem_407 W (x a₀.1 0 / x a₀.1 2)
    have ht : W.NonsingularLift ⟦![ξ, η, 1]⟧ :=
      (nonsingularLift_iff _).mpr ((nonsingular_some ξ η).mpr (Affine.equation_iff_nonsingular.mp hE))
    obtain ⟨T, hT⟩ : ∃ T : W.Point, T.point = ⟦![ξ, η, 1]⟧ := ⟨⟨ht⟩, rfl⟩
    have h₁ : a₀.1 ≠ T := fun h => hξ (aux_eq_lem_10725 x hx (v := ![ξ, η, 1]) rfl (by rw [h, hT]))
    have h₂ : a₀.2 ≠ T := fun h => hξ (aux_eq_lem_10725 x hx (v := W.neg ![ξ, η, 1]) rfl
      (by rw [h₀, h, Point.neg_point, hT, negMap_eq]))
    have h₃ : a₀.1 + T ≠ -(a₀.2 + T) := by
      intro h
      rw [h₀, neg_add] at h
      have h_step_23329 : T = -T := add_left_cancel h
      have e : (⟦![ξ, η, 1]⟧ : PointClass AuxNs1944.aux_sym_4014) = ⟦W.neg ![ξ, η, 1]⟧ := by
        rw [← negMap_eq, ← hT, ← Point.neg_point, ← h_step_23329]
      have e' := (equiv_iff_eq_of_Z_eq (P := ![ξ, η, 1]) (Q := W.neg ![ξ, η, 1]) rfl one_ne_zero).mp
        (Quotient.exact e)
      have e₁ := congrFun e' 1
      rw [neg_Y, negY_eq] at e₁
      have e₂ : η = -η - W.a₁ * ξ - W.a₃ * 1 := e₁
      exact hη (by linear_combination e₂)
    refine ⟨mvpolyRingHomDef_18 W ![ξ, η, 1], _, fun k => mvpoly_ring_hom_lem_16 W
      (mvpoly_ring_hom_lem_16 W (hom 0) (fun i => isWeightedHomogeneous_C _ _))
      (of_mvpoly_lem_134 W (mvpoly_ring_hom_lem_16 W (hom 1)
        (fun i => isWeightedHomogeneous_C _ _))) k, ?_, fun a => ?_⟩
    · obtain ⟨c, e, n⟩ := aux_ne_zero_lem_72 x hx a₀.1 a₀.2 T hT
      change eval (fun s : Σ _ : Fin 2, Fin 3 => x (![a₀.1, a₀.2] s.1) s.2) ∘
        mvpolyRingHomDef_18 W ![ξ, η, 1] ≠ 0
      rw [eval_lem_9, hv₀, hv₁, e]
      exact smul_ne_zero (n h₁ h₂ h₃) (aux_ne_zero_lem_208 x hx _)
    · obtain ⟨c, e, -⟩ := aux_ne_zero_lem_72 x hx a.1 a.2 T hT
      refine ⟨c, ?_⟩
      change eval (fun s : Σ _ : Fin 2, Fin 3 => x (![a.1, a.2] s.1) s.2) ∘
        mvpolyRingHomDef_18 W ![ξ, η, 1] = c • x (a.1 - a.2)
      rw [eval_lem_9, hv₀, hv₁, e]
  · refine ⟨mvpolyRingHomDef_2 W, _, fun k => mvpoly_ring_hom_lem_16 W (hom 0)
      (of_mvpoly_lem_134 W (hom 1)) k, ?_, fun a => ?_⟩
    · obtain ⟨c, e, n⟩ := aux_ne_zero_lem_822 x hx a₀.1 a₀.2
      change eval (fun s : Σ _ : Fin 2, Fin 3 => x (![a₀.1, a₀.2] s.1) s.2) ∘ mvpolyRingHomDef_2 W ≠ 0
      rw [eval_eq_lem_34, hv₀, hv₁, e]
      exact smul_ne_zero (n h₀) (aux_ne_zero_lem_208 x hx _)
    · obtain ⟨c, e, -⟩ := aux_ne_zero_lem_822 x hx a.1 a.2
      refine ⟨c, ?_⟩
      change eval (fun s : Σ _ : Fin 2, Fin 3 => x (![a.1, a.2] s.1) s.2) ∘ mvpolyRingHomDef_2 W = c • x (a.1 - a.2)
      rw [eval_eq_lem_34, hv₀, hv₁, e]

end aux_sym_5167.aux_sym_6953.Dual
