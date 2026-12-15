import Mathlib
import Proofs.MatrixLinear.ZDerivMemPred4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z MvPolynomial

noncomputable section

section Graded

variable {σ : Type}

def PolynomialRingsNs712 (A : Set σ) (g : σ → ℕ) (N : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {s | (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N}

variable {A : Set σ} {g : σ → ℕ}

theorem matrix_linear_mem_of_mvpoly_poly_lem_184 {N N' : ℕ} (h : N ≤ N') {p : MvPolynomial σ ℂ} (hp : p ∈ PolynomialRingsNs712 A g N) :
    p ∈ PolynomialRingsNs712 A g N' := by
  rw [PolynomialRingsNs712, mem_restrictSupport_iff] at hp ⊢
  intro s hs
  exact ⟨(hp hs).1, (hp hs).2.trans h⟩

theorem matrix_linear_mem_of_mvpoly_poly_lem_34 {N N' : ℕ} {p q : MvPolynomial σ ℂ} (hp : p ∈ PolynomialRingsNs712 A g N) (hq : q ∈ PolynomialRingsNs712 A g N') :
    p * q ∈ PolynomialRingsNs712 A g (N + N') := by
  classical
  rw [PolynomialRingsNs712, mem_restrictSupport_iff] at hp hq ⊢
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp [(hp ha).1 x hx, (hq hb).1 x hx]
  · rw [map_add]
    exact Nat.add_le_add (hp ha).2 (hq hb).2

theorem mvpoly_poly_mem_lem_106 (c : ℂ) : (C c : MvPolynomial σ ℂ) ∈ PolynomialRingsNs712 A g 0 := by
  classical
  rw [PolynomialRingsNs712, mem_restrictSupport_iff]
  intro s hs
  rw [C_apply] at hs
  have := support_monomial_subset hs
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem mvpoly_poly_supp_lt_lem_10 {x : σ} (hx : x ∈ A) : (X x : MvPolynomial σ ℂ) ∈ PolynomialRingsNs712 A g (g x) := by
  classical
  rw [PolynomialRingsNs712, mem_restrictSupport_iff]
  intro s hs
  rw [support_X, Finset.coe_singleton, Set.mem_singleton_iff] at hs
  subst hs
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hy hx
  · rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

theorem matrix_linear_mem_of_mvpoly_poly_lem_226 {N : ℕ} {p : MvPolynomial σ ℂ} (hp : p ∈ PolynomialRingsNs712 A g N) (n : ℕ) :
    p ^ n ∈ PolynomialRingsNs712 A g (n * N) := by
  induction n with
  | zero => simpa using mvpoly_poly_mem_lem_106 (A := A) (g := g) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact matrix_linear_mem_of_mvpoly_poly_lem_34 ih hp

theorem sum_prod_mem_of_mvpoly_poly_lem_24 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℂ) (a : ι → ℕ)
    (h : ∀ i ∈ t, f i ∈ PolynomialRingsNs712 A g (a i)) : (∏ i ∈ t, f i) ∈ PolynomialRingsNs712 A g (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using mvpoly_poly_mem_lem_106 (A := A) (g := g) 1
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact matrix_linear_mem_of_mvpoly_poly_lem_34 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem matrix_linear_mem_of_mvpoly_poly_lem_200 {τ : Type} {B : Set τ} {g' : τ → ℕ} {N N' : ℕ}
    (φ : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (h : ∀ (s : σ →₀ ℕ) (c : ℂ), (∀ x, x ∉ A → s x = 0) → Finsupp.weight g s ≤ N →
      φ (monomial s c) ∈ PolynomialRingsNs712 B g' N') {p : MvPolynomial σ ℂ} (hp : p ∈ PolynomialRingsNs712 A g N) :
    φ p ∈ PolynomialRingsNs712 B g' N' := by
  rw [PolynomialRingsNs712, mem_restrictSupport_iff] at hp
  rw [p.as_sum, map_sum]
  exact Submodule.sum_mem _ fun s hs => h s _ (hp hs).1 (hp hs).2

theorem deriv_mem_of_mvpoly_poly_lem_2 {N : ℕ} (x : σ) {p : MvPolynomial σ ℂ} (hp : p ∈ PolynomialRingsNs712 A g N) :
    pderiv x p ∈ PolynomialRingsNs712 A g N := by
  classical
  refine matrix_linear_mem_of_mvpoly_poly_lem_200 (B := A) (g' := g) (pderiv x).toLinearMap (fun s c hA hw => ?_) hp
  show pderiv x (monomial s c) ∈ _
  rw [pderiv_monomial, PolynomialRingsNs712, mem_restrictSupport_iff]
  intro t ht
  have ht' := support_monomial_subset ht
  rw [Finset.mem_singleton] at ht'
  subst ht'
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [hA y hy]
  · refine le_trans ?_ hw
    have hle : s - Finsupp.single x 1 ≤ s := tsub_le_self
    have := congrArg (Finsupp.weight g) (add_tsub_cancel_of_le hle)
    rw [map_add] at this
    omega

theorem poly_mem_of_mvpoly_lem_2 {N : ℕ} (P : Polynomial ℂ) {q : MvPolynomial σ ℂ} (hq : q ∈ PolynomialRingsNs712 A g 0) :
    Polynomial.aeval q P ∈ PolynomialRingsNs712 A g N := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact matrix_linear_mem_of_mvpoly_poly_lem_184 (Nat.zero_le _) (by simpa using matrix_linear_mem_of_mvpoly_poly_lem_226 hq i)

theorem supp_iff_of_mvpoly_poly_lem_2 {N : ℕ} {p : MvPolynomial σ ℂ} :
    p ∈ PolynomialRingsNs712 A g N ↔ ∀ s ∈ p.support, (∀ x, x ∉ A → s x = 0) ∧ Finsupp.weight g s ≤ N := by
  rw [PolynomialRingsNs712, mem_restrictSupport_iff]
  rfl

end Graded

def IsAbsMemPred58 (J : Finset (Fin 4)) : Set (Fin 8 ⊕ Fin 8) := {x | ∀ k, x = Sum.inl k → k ∈ IsAbsExistsPred380 J}

def matrixLinearDef_1298 : Fin 8 ⊕ Fin 8 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem matrix_linear_mem_lem_2456 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.castAdd 4 i ∈ IsAbsExistsPred380 J :=
  ⟨i, hi, Or.inl rfl⟩

theorem matrix_linear_mem_lem_454 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : Fin.natAdd 4 i ∈ IsAbsExistsPred380 J :=
  ⟨i, hi, Or.inr rfl⟩

theorem matrix_linear_mem_lem_2568 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : mvpolyPolyDef_502 i ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 1 :=
  mvpoly_poly_supp_lt_lem_10 (g := matrixLinearDef_1298) (fun k hk => by cases hk; exact matrix_linear_mem_lem_2456 hi)

theorem matrix_linear_mem_lem_2024 {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) : mvpolyPolyDef_312 i ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 1 :=
  mvpoly_poly_supp_lt_lem_10 (g := matrixLinearDef_1298) (fun k hk => by cases hk; exact matrix_linear_mem_lem_454 hi)

theorem matrix_linear_mem_lem_1964 {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : mvpolyPolyDef_596 i ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N :=
  matrix_linear_mem_of_mvpoly_poly_lem_184 (Nat.zero_le _) (mvpoly_poly_supp_lt_lem_10 (g := matrixLinearDef_1298) (fun k hk => by cases hk))

theorem matrix_linear_mem_lem_2198 {J : Finset (Fin 4)} (i : Fin 4) {N : ℕ} : IsAbsLePred194 i ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N :=
  matrix_linear_mem_of_mvpoly_poly_lem_184 (Nat.zero_le _) (mvpoly_poly_supp_lt_lem_10 (g := matrixLinearDef_1298) (fun k hk => by cases hk))

theorem matrix_linear_mem_lem_1644 (l : ℂ) {J : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ J) :
    mvpolyPolyDef_1084 l i ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 3 := by
  have h1 : mvpolyPolyDef_312 i - IsAbsLePred194 i ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 1 := Submodule.sub_mem _ (matrix_linear_mem_lem_2024 hi) (matrix_linear_mem_lem_2198 i)
  have h2 : mvpolyPolyDef_502 i - mvpolyPolyDef_596 i ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 1 := Submodule.sub_mem _ (matrix_linear_mem_lem_2568 hi) (matrix_linear_mem_lem_1964 i)
  have h3 : MvPolynomial.C (polynomial_rings_le_lem_2 l) + mvpolyPolyDef_502 i + mvpolyPolyDef_596 i ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (matrix_linear_mem_of_mvpoly_poly_lem_184 (Nat.zero_le _) (mvpoly_poly_mem_lem_106 _)) (matrix_linear_mem_lem_2568 hi))
      (matrix_linear_mem_lem_1964 i)
  have := matrix_linear_mem_of_mvpoly_poly_lem_34 h3 (matrix_linear_mem_of_mvpoly_poly_lem_226 h2 2)
  exact Submodule.sub_mem _ (matrix_linear_mem_of_mvpoly_poly_lem_184 (by norm_num) (matrix_linear_mem_of_mvpoly_poly_lem_226 h1 2)) this

theorem matrix_linear_mem_of_mvpoly_poly_lem_32 (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ)
    (hF : ∀ i, F.degreeOf i < D) : CombinatoricsGraphNs l J D F ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 (12 * D) := by
  refine Submodule.sum_mem _ fun m hm => ?_
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (if i ∈ J then (mvpolyPolyDef_502 i - mvpolyPolyDef_596 i) ^ (2 * D - 2 * m i) * mvpolyPolyDef_1084 l i ^ m i else mvpolyPolyDef_596 i ^ m i) ∈
        PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 (3 * D) := by
    intro i _
    have hmi : m i < D := lt_of_le_of_lt (monomial_le_degreeOf i hm) (hF i)
    split_ifs with hi
    · have h2 : mvpolyPolyDef_502 i - mvpolyPolyDef_596 i ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 1 := Submodule.sub_mem _ (matrix_linear_mem_lem_2568 hi) (matrix_linear_mem_lem_1964 i)
      refine matrix_linear_mem_of_mvpoly_poly_lem_184 ?_ (matrix_linear_mem_of_mvpoly_poly_lem_34 (matrix_linear_mem_of_mvpoly_poly_lem_226 h2 _) (matrix_linear_mem_of_mvpoly_poly_lem_226 (matrix_linear_mem_lem_1644 l hi) _))
      omega
    · exact matrix_linear_mem_of_mvpoly_poly_lem_184 (Nat.zero_le _) (by simpa using matrix_linear_mem_of_mvpoly_poly_lem_226 (matrix_linear_mem_lem_1964 (J := J) (N := 0) i) (m i))
  have := sum_prod_mem_of_mvpoly_poly_lem_24 Finset.univ _ (fun _ => 3 * D) hfac
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  have h12 : 4 * (3 * D) = 12 * D := by ring
  rw [h12] at this
  simpa using matrix_linear_mem_of_mvpoly_poly_lem_34 (mvpoly_poly_mem_lem_106 (A := IsAbsMemPred58 J) (g := matrixLinearDef_1298) (F.coeff m)) this

theorem matrix_linear_mem_lem_1926 {l : ℂ} (Λ : AbelianHeightsNs22 l) {J : Finset (Fin 4)} {N : ℕ} (i : Fin 4) {q : MvpolyPolyStruct244}
    (hq : q ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N) : mvpolyPolyDerivDef_44 Λ i q ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N := by
  simp only [mvpolyPolyDerivDef_44, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · rw [two_mul, add_mul]
    have := matrix_linear_mem_of_mvpoly_poly_lem_34 (matrix_linear_mem_lem_2198 (J := J) (N := 0) i) (deriv_mem_of_mvpoly_poly_lem_2 (Sum.inr (Fin.castAdd 4 i)) hq)
    rw [zero_add] at this
    exact Submodule.add_mem _ this this
  · have := matrix_linear_mem_of_mvpoly_poly_lem_34 (poly_mem_of_mvpoly_lem_2 (N := 0) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) (matrix_linear_mem_lem_1964 (J := J) (N := 0) i))
      (deriv_mem_of_mvpoly_poly_lem_2 (Sum.inr (Fin.natAdd 4 i)) hq)
    rwa [zero_add] at this

theorem matrix_linear_mem_lem_2490 {l : ℂ} (Λ : AbelianHeightsNs22 l) {J : Finset (Fin 4)} {N : ℕ} (v : Fin 4 → ℂ) {q : MvpolyPolyStruct244}
    (hq : q ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N) : sumDef_220 Λ v q ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N := by
  have key : ∀ t : Finset (Fin 4), (∑ i ∈ t, v i • mvpolyPolyDerivDef_44 Λ i) q ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (matrix_linear_mem_lem_1926 Λ j hq)) ih
  exact key Finset.univ

theorem matrix_linear_mem_lem_290 {l : ℂ} (Λ : AbelianHeightsNs22 l) {J : Finset (Fin 4)} {N : ℕ} (κ : Fin 2 → ℕ) {q : MvpolyPolyStruct244}
    (hq : q ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N) : mvpolyPolyDef_198 Λ κ q ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N := by
  have it : ∀ (v : Fin 4 → ℂ) (k : ℕ) (r : MvpolyPolyStruct244), r ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N →
      (⇑(sumDef_220 Λ v))^[k] r ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N := by
    intro v k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      rw [Function.iterate_succ_apply']
      exact matrix_linear_mem_lem_2490 Λ v (ih r hr)
  exact it _ _ _ (it _ _ _ hq)

theorem matrix_linear_eq_lem_1062 (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inl k)) = X k := by
  simp [spec]

theorem matrix_linear_mem_lem_1792 (a : Fin 8 → ℂ) (k : Fin 8) : spec a (X (Sum.inr k)) = C (a k) := by
  simp [spec]

theorem matrix_linear_mem_lem_2150 {J : Finset (Fin 4)} {N : ℕ} (a : Fin 8 → ℂ) {q : MvpolyPolyStruct244}
    (hq : q ∈ PolynomialRingsNs712 (IsAbsMemPred58 J) matrixLinearDef_1298 N) : spec a q ∈ PolynomialRingsNs712 (IsAbsExistsPred380 J) (fun _ => 1) N := by
  classical
  refine matrix_linear_mem_of_mvpoly_poly_lem_200 (spec a).toLinearMap (fun s c hA hw => ?_) hq
  show spec a (monomial s c) ∈ _
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hfac : ∀ x ∈ s.support, spec a (X x ^ s x) ∈ PolynomialRingsNs712 (IsAbsExistsPred380 J) (fun _ => 1) (s x * matrixLinearDef_1298 x) := by
    intro x _
    rw [map_pow]
    rcases x with k | k
    · rw [matrix_linear_eq_lem_1062]
      by_cases hk : k ∈ IsAbsExistsPred380 J
      · have := matrix_linear_mem_of_mvpoly_poly_lem_226 (mvpoly_poly_supp_lt_lem_10 (A := IsAbsExistsPred380 J) (g := fun _ => 1) hk) (s (Sum.inl k))
        simpa only [matrixLinearDef_1298, Sum.elim_inl] using this
      · have h0 : s (Sum.inl k) = 0 := hA _ (fun h => hk (h k rfl))
        rw [h0, pow_zero, zero_mul]
        simpa using mvpoly_poly_mem_lem_106 (A := IsAbsExistsPred380 J) (g := fun _ => 1) (1 : ℂ)
    · rw [matrix_linear_mem_lem_1792]
      have := matrix_linear_mem_of_mvpoly_poly_lem_226 (mvpoly_poly_mem_lem_106 (A := IsAbsExistsPred380 J) (g := fun _ => 1) (a k)) (s (Sum.inr k))
      simpa only [matrixLinearDef_1298, Sum.elim_inr, mul_zero] using this
  have := sum_prod_mem_of_mvpoly_poly_lem_24 s.support _ _ hfac
  have hw' : ∑ x ∈ s.support, s x * matrixLinearDef_1298 x = Finsupp.weight matrixLinearDef_1298 s := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hw'] at this
  have hC : spec a (C c) = C c := by rw [spec, aeval_C, algebraMap_eq]
  rw [hC]
  have h2 := matrix_linear_mem_of_mvpoly_poly_lem_34 (mvpoly_poly_mem_lem_106 (A := IsAbsExistsPred380 J) (g := fun _ => 1) c) this
  rw [zero_add] at h2
  exact matrix_linear_mem_of_mvpoly_poly_lem_184 hw h2

theorem mvpoly_poly_supp_le_lem_94 {J : Finset (Fin 4)} {N : ℕ} {b : MatrixLinearNs2040} (hb : b ∈ PolynomialRingsNs712 (IsAbsExistsPred380 J) (fun _ => 1) N) :
    b ∈ MvPolynomial.supported ℂ (IsAbsExistsPred380 J) ∧ b.totalDegree ≤ N := by
  rw [supp_iff_of_mvpoly_poly_lem_2] at hb
  constructor
  · rw [mem_supported]
    intro k hk
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hk
    obtain ⟨d, hd, abs_exists_lem_270⟩ := hk
    by_contra hn
    exact (Finsupp.mem_support_iff.mp abs_exists_lem_270) ((hb d hd).1 k hn)
  · rw [totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have := (hb d hd).2
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

theorem matrix_linear_eq_lem_5060 : Z.IsMvpolyPolyIdealLePred8 := by
  intro l Λ F D n p J Γ p1 hF b hb
  obtain ⟨κ, z, _, _, rfl⟩ := hb
  exact mvpoly_poly_supp_le_lem_94 (matrix_linear_mem_lem_2150 _ (matrix_linear_mem_lem_290 Λ κ (matrix_linear_mem_of_mvpoly_poly_lem_32 l J D F hF)))

end AbelianHeightsNs446.MatrixLinearNs1640

