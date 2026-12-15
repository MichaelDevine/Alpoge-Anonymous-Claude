import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 Lift Bounded2 Exceptional Tangent2 matrixDetDef_4 IsSumLePred28)
open Fintype (card)

private def mvpolyPolySuppDef_64 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_mem_of_mvpoly_poly_lem_74 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyPolySuppDef_64 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (P + Q) ≤ mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (support_add (p := P) (q := Q)),
    coeff_sum_mem_of_mvpoly_poly_lem_74 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_mem_of_mvpoly_poly_lem_74 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    simp only [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem mvpoly_poly_supp_eq_lem_42 {σ : Type} (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (-P) = mvpolyPolySuppDef_64 P := by
  simp [mvpolyPolySuppDef_64, support_neg, Int.natAbs_neg]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_102 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) : mvpolyPolySuppDef_64 (P * X i) = mvpolyPolySuppDef_64 P := by
  unfold mvpolyPolySuppDef_64
  rw [support_mul_X, Finset.sum_map]
  simp only [addRightEmbedding_apply, coeff_mul_X]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : mvpolyPolySuppDef_64 (rename f P) = mvpolyPolySuppDef_64 P := by
    unfold mvpolyPolySuppDef_64
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  exact (le_of_eq h).trans hP.2

private theorem abelian_heights_prop_of_mvpoly_poly_lem_82 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (i : σ) (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) : Bounded2 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (Nat.le_succ g))), ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · calc mvpolyPolySuppDef_64 (Q * X i - P) ≤ mvpolyPolySuppDef_64 (Q * X i) + mvpolyPolySuppDef_64 (-P) := by
          rw [sub_eq_add_neg]; exact abelian_heights_le_of_mvpoly_poly_lem_14 _ _
      _ = mvpolyPolySuppDef_64 Q + mvpolyPolySuppDef_64 P := by rw [supp_coeff_mem_of_mvpoly_poly_lem_102, mvpoly_poly_supp_eq_lem_42]
      _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hQ.2 hP.2
      _ = 2 ^ (g + 1) := by ring

private theorem witt_subspace_le_lem_236 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  ((Nat.pow_one (b + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

private theorem abelian_heights_le_lem_48 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private theorem core_arithmetic_le_lem_2330 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (by have := witt_subspace_le_lem_236 hG b; omega) h

private theorem matrix_linear_le_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g N : ℕ} (h : g ≤ N) :
    (g + 1) * (1 + g * G g) + N ≤ G (G N) := by
  have h_le_hyp_15442 : G g ≤ G N := hG.1 h
  have hNM : N + 2 ≤ G N := witt_subspace_le_lem_236 hG N
  have h3 : (G N + 2) ^ 3 ≤ G (G N) :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ G N + 2)).trans (hG.2 (G N))
  have matrix_linear_eq_lem_5150 : (G N + 2) ^ 3 = (G N + 1) * (1 + G N * G N) + G N + (5 * G N * G N + 10 * G N + 7) := by ring
  have hm : (g + 1) * (1 + g * G g) ≤ (G N + 1) * (1 + G N * G N) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul (by omega) h_le_hyp_15442) 1)
  omega

private theorem abelian_heights_le_lem_954 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * G ((g + 1) * (1 + g * G g)) ≤ G' g := by
  have h1 : G ((g + 1) * (1 + g * G g)) ≤ G^[3] g := hL.1.1 (by have := matrix_linear_le_lem_2 hL.1 (le_refl g); omega)
  have h2 : 2 * G^[3] g ≤ G^[4] g := abelian_heights_le_lem_48 hL.1 _ |>.trans_eq (Function.iterate_succ_apply' _ _ _).symm
  have h3 := core_arithmetic_le_lem_2330 hL.1 (by norm_num : 4 ≤ 99) g
  have h4 := hL.2 g
  omega

private theorem artin_galois_le_lem_2866 (hT : FinrankLogStruct6) {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ)
    (F : Type) [Field F] [NumberField F] :
    1 + artinGaloisDef_10 (G ((g + 1) * (1 + g * G g))) F ≤ artinGaloisDef_10 (G' g) F := by
  obtain ⟨-, hmono, IsSumExistsPred28, -, hmul⟩ := hT F
  set B := G ((g + 1) * (1 + g * G g))
  have hB : 1 ≤ B := by have := witt_subspace_le_lem_236 hL.1 ((g + 1) * (1 + g * G g)); omega
  have h1 : (1 : ℝ) ≤ artinGaloisDef_10 B F := (by exact_mod_cast hB : (1 : ℝ) ≤ B).trans (IsSumExistsPred28 B)
  have h2 : ((2 : ℕ) : ℝ) * artinGaloisDef_10 B F ≤ artinGaloisDef_10 (2 * B) F := hmul B 2
  have h3 : artinGaloisDef_10 (2 * B) F ≤ artinGaloisDef_10 (G' g) F := hmono _ _ (abelian_heights_le_lem_954 hL g)
  push_cast at h2
  linarith

section h_step_hyp_7654
variable {σ ν κ : Type}

private def injDef_102 (σ ν κ : Type) : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem inj_sum_eq_lem_2 : Function.Injective (injDef_102 σ ν κ) :=
  Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩

private theorem sum_eq_lem_554 [Fintype σ] [Fintype ν] [Fintype κ] {R : Type} [AddCommMonoid R] (f : σ ⊕ (ν ⊕ κ) → R) :
    ∑ l, f l = ∑ l, f (injDef_102 σ ν κ l) + ∑ k, f (.inr (.inr k)) := by
  simp [Fintype.sum_sum_type, injDef_102, add_assoc]

private def mvpolyPolyMvpolyDef_414 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename (injDef_102 σ ν κ) (ρ i))
    fun k => rename (injDef_102 σ ν κ) (q k) * X (.inr (.inr k)) - rename (injDef_102 σ ν κ) (p k)

private theorem deriv_eq_zero_of_mvpoly_poly_lem_6 (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (injDef_102 σ ν κ) P) = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hm => ?_
  obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ hm
  cases i <;> simp [injDef_102] at hi

private theorem abelian_heights_prop_of_mvpoly_poly_lem_72 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {F : Type} [Field F] {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F}
    (hT : Tangent2 ρ x v) (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (core_arithmetic_eq_lem_15176 : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    Tangent2 (mvpolyPolyMvpolyDef_414 ρ p q) (Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u))
      (fun s => Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) := by
  set y : σ ⊕ (ν ⊕ κ) → F := Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)
  have hyx : y ∘ injDef_102 σ ν κ = x := by
    funext l; cases l <;> rfl
  have h_step_hyp_306 : ∀ k, y (.inr (.inr k)) = u k := fun k => rfl
  have heval : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, aeval y (rename (injDef_102 σ ν κ) P) = aeval x P := fun P => by
    rw [aeval_rename, hyx]
  have tensorLiouvilleDef_128 : ∀ l (P : MvPolynomial (σ ⊕ ν) ℤ),
      pderiv (injDef_102 σ ν κ l) (rename (injDef_102 σ ν κ) P) = rename (injDef_102 σ ν κ) (pderiv l P) :=
    fun l P => pderiv_rename inj_sum_eq_lem_2 l P
  have h_step_hyp_12382 : ∀ (l : σ ⊕ ν) (k : κ),
      pderiv (injDef_102 σ ν κ l) (X (.inr (.inr k)) : MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ) = 0 := fun l k =>
    pderiv_X_of_ne (by cases l <;> simp [injDef_102])
  have hnew : ∀ k k', aeval y (pderiv (.inr (.inr k)) (mvpolyPolyMvpolyDef_414 ρ p q (.inr k'))) =
      if k' = k then aeval x (q k) else 0 := fun k k' => by
    by_cases h : k' = k
    · subst h; simp [mvpolyPolyMvpolyDef_414, deriv_eq_zero_of_mvpoly_poly_lem_6, heval]
    · simp [mvpolyPolyMvpolyDef_414, deriv_eq_zero_of_mvpoly_poly_lem_6, h, pderiv_X_of_ne (fun e => h (Sum.inr_injective (Sum.inr_injective e)))]
  refine ⟨fun i => ?_, ?_, fun s t => hT.2.2.1 s t, fun s i => ?_⟩
  · cases i with
    | inl i => simp [mvpolyPolyMvpolyDef_414, heval, hT.1 i]
    | inr k => simp [mvpolyPolyMvpolyDef_414, heval, h_step_hyp_306, (hu k).2]
  · let C : Matrix κ ν F := Matrix.of fun k j => aeval y (pderiv (.inr (.inl j)) (mvpolyPolyMvpolyDef_414 ρ p q (.inr k)))
    have matrix_eq_zero_lem_168 : (Matrix.of fun i j => aeval y (pderiv (.inr j) (mvpolyPolyMvpolyDef_414 ρ p q i))) =
        Matrix.fromBlocks (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) 0 C
          (Matrix.diagonal fun k => aeval x (q k)) := by
      ext i j
      rcases i with i | k <;> rcases j with j | j
      · exact (congrArg (aeval y) (tensorLiouvilleDef_128 (.inr j) (ρ i))).trans (heval _)
      · simp [mvpolyPolyMvpolyDef_414, deriv_eq_zero_of_mvpoly_poly_lem_6]
      · rfl
      · rw [Matrix.of_apply, hnew, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
        by_cases h : k = j
        · subst h; simp
        · simp [h]
    rw [matrix_eq_zero_lem_168, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.mpr fun k _ => (hu k).1)
  · rw [sum_eq_lem_554]
    cases i with
    | inl i =>
      have h := hT.2.2.2 s i
      simp only [mvpolyPolyMvpolyDef_414, Sum.elim_inl, deriv_eq_zero_of_mvpoly_poly_lem_6, map_zero, mul_zero, Finset.sum_const_zero,
        add_zero, tensorLiouvilleDef_128, heval]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      cases l <;> rfl
    | inr k =>
      have hk := core_arithmetic_eq_lem_15176 s k
      have hsum : ∑ k', (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (.inr (.inr k')) *
          aeval y (pderiv (.inr (.inr k')) (mvpolyPolyMvpolyDef_414 ρ p q (.inr k))) = v' s k * aeval x (q k) := by
        simp only [hnew]
        simp
      rw [hsum]
      have hold' : ∀ l, aeval y (pderiv (injDef_102 σ ν κ l) (mvpolyPolyMvpolyDef_414 ρ p q (.inr k))) =
          aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k)) := fun l => by
        simp [mvpolyPolyMvpolyDef_414, tensorLiouvilleDef_128, heval, h_step_hyp_12382, h_step_hyp_306]
        ring
      simp only [hold']
      have matrix_linear_eq_lem_4296 : ∀ l, (Sum.elim (v s ∘ .inl) (Sum.elim (v s ∘ .inr) (v' s))) (injDef_102 σ ν κ l) = v s l := by
        intro l; cases l <;> rfl
      simp only [matrix_linear_eq_lem_4296]
      have : ∑ l, v s l * (aeval x (pderiv l (q k)) * u k - aeval x (pderiv l (p k))) =
          -∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← hk]
      ring

end h_step_hyp_7654

theorem abelian_heights_eq_lem_2582 : IsWittSubspaceEqPred1148 := by
  intro val_fld_2864 G G' hL hQ hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu core_arithmetic_eq_lem_15176
  classical
  have h_le_hyp_5654 : card κ ≤ g := by omega
  have hgg' : g + 1 ≤ (g + 1) * (1 + g * G g) := Nat.le_mul_of_pos_right _ (by omega)
  have hc : card (σ ⊕ (ν ⊕ κ)) ≤ (g + 1) * (1 + g * G g) := by
    simp only [Fintype.card_sum] at hcard ⊢; omega
  have hb : ∀ i, Bounded2 ((g + 1) * (1 + g * G g)) (mvpolyPolyMvpolyDef_414 ρ p q i) := by
    rintro (i | k)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 inj_sum_eq_lem_2 (hρ i))
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hgg' (abelian_heights_prop_of_mvpoly_poly_lem_82 _ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 inj_sum_eq_lem_2 (hpq k).1)
        (polynomial_rings_prop_of_mvpoly_poly_lem_1020 inj_sum_eq_lem_2 (hpq k).2))
  rcases hF _ σ (ν ⊕ κ) (mvpolyPolyMvpolyDef_414 ρ p q) hc hb F _ _ (abelian_heights_prop_of_mvpoly_poly_lem_72 hT hu core_arithmetic_eq_lem_15176) with hE | hF'
  · exact Or.inl (abelian_heights_prop_lem_178 ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (abelian_heights_le_lem_954 hL g)) hE)
  refine Or.inr fun a b ha hb' => (hF' (fun w t => .inr (.inr (a w t))) (fun w t => .inr (.inr (b w t))) ha hb').trans ?_
  set d := finrank ℚ F with hd
  set S := ∑ l, logHeight₁ (x l) with hS
  have h_lt_hyp_842 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hu1 : ∀ k, logHeight₁ (u k) ≤ G g * (d + S) := fun k => by
    have h := hQ g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [AbcStatement.ht, ← Finset.sum_div] at h
    rw [← hd, ← hS] at h
    have h2 : logHeight₁ (u k) / d * d ≤ G g * (1 + S / d) * d := mul_le_mul_of_nonneg_right h h_lt_hyp_842.le
    rw [div_mul_cancel₀ _ h_lt_hyp_842.ne'] at h2
    calc logHeight₁ (u k) ≤ G g * (1 + S / d) * d := h2
      _ = G g * (d + S) := by field_simp
  have hU : ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      S + card κ * (G g * (d + S)) := by
    rw [sum_eq_lem_554]
    refine add_le_add (le_of_eq ?_) ?_
    · exact Finset.sum_congr rfl fun l _ => by cases l <;> rfl
    · calc ∑ k, logHeight₁ (u k) ≤ ∑ _k : κ, (G g * (d + S) : ℝ) := Finset.sum_le_sum fun k _ => hu1 k
        _ = card κ * (G g * (d + S)) := by simp
  have hm1 : ((1 + card κ * G g : ℕ) : ℝ) * (g + 1) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : (1 + card κ * G g) * (g + 1) ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) h_le_hyp_5654
      nlinarith
    exact_mod_cast this
  have matrix_linear_eq_zero_lem_508 : ((card κ * G g : ℕ) : ℝ) ≤ ((g + 1) * (1 + g * G g) : ℕ) + 1 := by
    have : card κ * G g ≤ (g + 1) * (1 + g * G g) + 1 := by
      have := Nat.mul_le_mul_right (G g) h_le_hyp_5654
      nlinarith
    exact_mod_cast this
  have hθ := mul_le_mul_of_nonneg_left (artin_galois_le_lem_2866 val_fld_2864 hL g F) h_lt_hyp_842.le
  set g' := (g + 1) * (1 + g * G g)
  have hpos : (0 : ℝ) < g' + 1 := by positivity
  have h_eq_hyp_6100 : 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l) ≤
      1 / ((g : ℝ) + 1) * S + d := by
    push_cast at hm1 matrix_linear_eq_zero_lem_508
    have h1 : (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      linarith
    have h2 : ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      exact matrix_linear_eq_zero_lem_508
    calc 1 / ((g' : ℝ) + 1) * ∑ l, logHeight₁ ((Sum.elim (x ∘ .inl) (Sum.elim (x ∘ .inr) u)) l)
        ≤ 1 / ((g' : ℝ) + 1) * ((1 + (card κ : ℝ) * G g) * S + (card κ : ℝ) * G g * d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + (card κ : ℝ) * G g) / ((g' : ℝ) + 1) * S + ((card κ : ℝ) * G g) / ((g' : ℝ) + 1) * d := by
          ring
      _ ≤ 1 / ((g : ℝ) + 1) * S + 1 * d :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hS0) (mul_le_mul_of_nonneg_right h2 h_lt_hyp_842.le)
      _ = 1 / ((g : ℝ) + 1) * S + d := by ring
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
