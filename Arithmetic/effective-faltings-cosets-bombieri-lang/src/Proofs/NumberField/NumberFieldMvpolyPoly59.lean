module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3816.AuxNs100
open NumberField Height Module MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_27466 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem coeff_sum_eq_of_mvpoly_lem_51 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem coeff_sum_le_of_mvpoly_lem_29 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← coeff_sum_eq_of_mvpoly_lem_51 (support_sub σ P Q),
    ← coeff_sum_eq_of_mvpoly_lem_51 (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← coeff_sum_eq_of_mvpoly_lem_51 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem coeff_sum_mem_of_mvpoly_lem_8 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem mvpoly_option_lem {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    aux_sym_388 (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (coeff_sum_le_of_mvpoly_lem_29 _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [coeff_sum_mem_of_mvpoly_lem_8 (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem mvpoly_option_ne_zero_lem_2 {σ : Type} (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private theorem aeval_of_mvpoly_lem_77 {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : aux_sym_388 g P) : aux_sym_9536 (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, mvpoly_option_ne_zero_lem_2 P, mvpoly_option_lem hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) (a : τ) : aux_sym_9536 1 y (y a) := by
  have aux_sym_8036 : (X none - X (some a) : MvPolynomial (Option τ) ℤ) ≠ 0 := sub_ne_zero.mpr fun h => by
    have := X_injective (R := ℤ) h
    simp at this
  have hb : aux_sym_388 1 (X none - X (some a) : MvPolynomial (Option τ) ℤ) := by
    refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le), ?_⟩
    refine (coeff_sum_le_of_mvpoly_lem_29 _ _).trans ?_
    simp [support_X, coeff_X]
  refine ⟨_, aux_sym_8036, hb, ?_⟩
  simp

private theorem of_mvpoly_option_lem_19 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : aux_sym_388 g R) : AuxNs4315 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ σ g g 0 0
  exact h R hR

private theorem aeval_eval_of_mvpoly_lem_13 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_ne_zero_lem_28 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem aeval_eq_of_mvpoly_lem_144 {ι K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, AuxStruct13.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [AuxStruct13.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [AuxStruct13.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

theorem finrank_sum_le_of_number_field_lem_4 {G : ℕ → ℕ} (hR : AuxNs5666.AuxNs1919 G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {v : τ → K} (aux_sym_6589 : AlgebraicIndependent ℚ v) {m m' : ℕ} (hm : m + 1 ≤ m') {x : K}
    (hx : aux_sym_9536 m v x) {F : Type} [Field F] [NumberField F] (z : AuxStruct13 K F) (hz : auxDef_6647 m' v z) :
    logHeight₁ (z.val x) ≤ G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by
  classical
  obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hx
  have h_step_3190 : ∀ a, v a ∈ z.A := fun a =>
    (hz (v a) (let ⟨P, hP0, hPb, h_step_22719⟩ := aux_lem_12297 v a; ⟨P, hP0, aux_lem_27466 (by omega) hPb, h_step_22719⟩)).1
  have hxA : x ∈ z.A := (hz x ⟨H, h_step_8519, aux_lem_27466 (by omega) h_step_53716, h_step_39941⟩).1
  have hRb : AuxNs4315 m (optionEquivLeft ℤ τ H) := of_mvpoly_option_lem_19 h_step_53716
  have h_step_12408 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    h_step_8519 ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  have hq : (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_step_12408
  have hc : aeval v (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := aeval_ne_zero_lem_28 aux_sym_6589 hq
  have h_step_54585 : aux_sym_9536 m' v (aeval v (optionEquivLeft ℤ τ H).leadingCoeff) :=
    let ⟨P, hP0, hPb, h_step_22719⟩ := aeval_of_mvpoly_lem_77 v (hRb.2 (optionEquivLeft ℤ τ H).natDegree)
    ⟨P, hP0, aux_lem_27466 hm hPb, h_step_22719⟩
  have hcz := (hz _ h_step_54585).2 hc
  rw [(aeval_eq_of_mvpoly_lem_144 z v h_step_3190 _).2] at hcz
  have hw : ∀ o, (fun o : Option τ => o.elim x v) o ∈ z.A := fun o => by cases o <;> simp [hxA, h_step_3190]
  have h_step_49496 := (aeval_eq_of_mvpoly_lem_144 z _ hw H).2
  rw [h_step_39941, aux_sym_290] at h_step_49496
  have hcomp : (z.val ∘ fun o : Option τ => o.elim x v) = fun o => o.elim (z.val x) (z.val ∘ v) := by
    funext o
    cases o <;> rfl
  rw [hcomp, aeval_eval_of_mvpoly_lem_13] at h_step_49496
  have key := hR m F τ (z.val ∘ v) (z.val x) _ hRb ⟨_, hcz⟩ h_step_49496.symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have e : ∀ y : F, aux_sym_4157.ht y = logHeight₁ y / finrank ℚ F := fun y => rfl
  simp only [e, Function.comp_apply, ← Finset.sum_div] at key
  rw [div_le_iff₀ hF] at key
  calc logHeight₁ (z.val x) ≤ G m * (1 + (∑ a, logHeight₁ (z.val (v a))) / finrank ℚ F) * finrank ℚ F := key
    _ = G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by field_simp

end AuxNs3019.AuxNs3294.AuxNs3816.AuxNs100
