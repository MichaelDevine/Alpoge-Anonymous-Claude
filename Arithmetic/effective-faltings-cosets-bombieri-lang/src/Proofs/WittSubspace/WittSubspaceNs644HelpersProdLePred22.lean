module
public import Proofs.PolynomialRings.WittSubspaceNs644CoreArithmeticExists
public import Proofs.PolynomialRings.WittSubspaceNs988PolynomialRingsEq
public import Proofs.WittSubspace.WittSubspaceNs418WittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs644
open NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm WittSubspaceNs988

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def IsProdLePred22 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) : ℝ :=
  ∏ j, max 1 (w (c j))

theorem witt_subspace_le_lem_154 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    1 ≤ IsProdLePred22 w c :=
  calc (1 : ℝ) = ∏ _j : γ, (1 : ℝ) := by simp
    _ ≤ IsProdLePred22 w c := by
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => le_max_left _ _

section Helpers

private theorem witt_subspace_exists_lem_168 (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, polynomial_rings_eq_lem_496, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' polynomial_rings_eq_lem_496).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_50 {γ : Type} {c : γ → k} (x : Fin (r + 1) → K)
    (p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) p) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem artin_galois_mem_of_mvpoly_poly_lem_66 {F : Type} [Field F] (z : CoreArithmeticNs62 K F) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (p : MvPolynomial σ ℤ) : aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun i => z.val (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : ℤ) : K) ∈ z.A := intCast_mem z.A a
    simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    refine ⟨ha, ?_⟩
    rw [polynomial_rings_eq_lem_4206 z ha]
    have h : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [h, map_intCast]
  | add p q hp hq =>
    rw [map_add, map_add, artin_galois_mem_lem_22 z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, artin_galois_mem_lem_24 z hp.1 (hx i), hp.2]
    exact ⟨mul_mem hp.1 (hx i), rfl⟩

private theorem coeff_nat_deg_exists_lem_2 {F γ σ : Type} [Field F] [Fintype γ] [Fintype σ] (w : AbsoluteValue F ℝ)
    (y : γ ⊕ σ → F) (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (d : γ ⊕ σ →₀ ℕ)
    (hd : (d.sum fun _ e => e) ≤ g) :
    w (∏ i, y i ^ d i) ≤ IsProdLePred22 w (fun j => y (Sum.inl j)) ^ g := by
  have hdi : ∀ i, d i ≤ g := fun i => by
    by_cases hi : d i = 0
    · rw [hi]
      exact Nat.zero_le _
    · exact (Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)).trans hd
  let M : γ ⊕ σ → ℝ := Sum.elim (fun j => max 1 (w (y (Sum.inl j)))) fun _ => 1
  have hM1 : ∀ i, 1 ≤ M i := by
    rintro (j | l)
    · exact le_max_left _ _
    · exact le_rfl
  have h_step_hyp_10622 : ∀ i, w (y i) ≤ M i := by
    rintro (j | l)
    · exact le_max_right _ _
    · exact hy l
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, M i = IsProdLePred22 w (fun j => y (Sum.inl j)) := by
    rw [Fintype.prod_sum_type]
    simp [M, IsProdLePred22]
  rw [map_prod, ← mvpoly_poly_tot_deg_le_lem_206, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow]
  exact (pow_le_pow_left₀ (apply_nonneg w _) (h_step_hyp_10622 i) _).trans (pow_le_pow_right₀ (hM1 i) (hdi i))

variable {F : Type} [Field F] [NumberField F]

private theorem witt_subspace_le_of_mvpoly_poly_lem_70 {γ σ : Type} [Fintype γ] [Fintype σ] (w : FinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : Bounded2 g p) :
    w (aeval y p) ≤ IsProdLePred22 w.1 (fun j => y (Sum.inl j)) ^ g := by
  rw [aeval_def, eval₂_eq']
  refine WittSubspaceNs418.sum_le_of_fin_place_lem_8 w _ _
    (pow_nonneg (zero_le_one.trans (witt_subspace_le_lem_154 _ _)) _) fun d hd => ?_
  rw [map_mul]
  have hc : w (algebraMap ℤ F (p.coeff d)) ≤ 1 :=
    WittSubspaceNs418.witt_subspace_le_of_fin_place_lem_64 w isIntegral_algebraMap
  calc w (algebraMap ℤ F (p.coeff d)) * w (∏ i, y i ^ d i)
        ≤ 1 * IsProdLePred22 w.1 (fun j => y (Sum.inl j)) ^ g :=
      mul_le_mul hc (coeff_nat_deg_exists_lem_2 w.1 y hy d ((le_totalDegree hd).trans hp.1)) (apply_nonneg w _) zero_le_one
    _ = IsProdLePred22 w.1 (fun j => y (Sum.inl j)) ^ g := one_mul _

private theorem witt_subspace_le_of_mvpoly_poly_lem_30 {γ σ : Type} [Fintype γ] [Fintype σ] (v : InfinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, v (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : Bounded2 g p) :
    v (aeval y p) ≤ 2 ^ g * IsProdLePred22 v.1 (fun j => y (Sum.inl j)) ^ g := by
  have hν : 0 ≤ IsProdLePred22 v.1 (fun j => y (Sum.inl j)) ^ g :=
    pow_nonneg (zero_le_one.trans (witt_subspace_le_lem_154 _ _)) _
  rw [aeval_def, eval₂_eq']
  refine (AbsoluteValue.sum_le v.1 _ _).trans ?_
  calc ∑ d ∈ p.support, v.1 (algebraMap ℤ F (p.coeff d) * ∏ i, y i ^ d i)
        ≤ ∑ d ∈ p.support, ((p.coeff d).natAbs : ℝ) * IsProdLePred22 v.1 (fun j => y (Sum.inl j)) ^ g := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (coeff_nat_deg_exists_lem_2 v.1 y hy d ((le_totalDegree hd).trans hp.1))
          (apply_nonneg _ _) (Nat.cast_nonneg _)
        change v (algebraMap ℤ F (p.coeff d)) = _
        rw [algebraMap_int_eq, eq_intCast, ← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast,
          Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ g * IsProdLePred22 v.1 (fun j => y (Sum.inl j)) ^ g := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2) hν

end Helpers

section Values

variable {F : Type} [Field F]

private theorem witt_subspace_mem_lem_218 {n : ℕ} (s : Fin n → Fin ω.g) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (j : Fin n) (l : Fin (r + 1)) :
    matrixLinearDef_1300 ω (IsCoreArithmeticExistsPred22 s) ξ b β j l =
      aeval (fun i => ξ i / ξ b) (ω.c (s j) b l) * if l ∈ ω.Λ b then 1 else coreArithmeticDef_646 ξ b β l := by
  unfold matrixLinearDef_1300 IsCoreArithmeticExistsPred22
  rw [Finset.sum_eq_single (s j) (fun a _ ha => by simp [ha]) fun h => absurd (Finset.mem_univ _) h]
  simp

private theorem witt_subspace_exists_lem_188 {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (i : Fin (n + 1)) (t : Fin (r + 2)) :
    IsSumMemPred2 ω lam ξ b β i t = 1 ∨ IsSumMemPred2 ω lam ξ b β i t = 0 ∨
      ∃ j l, IsSumMemPred2 ω lam ξ b β i t = matrixLinearDef_1300 ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [IsSumMemPred2])
  · exact Or.inr (Or.inl (by simp [IsSumMemPred2]))
  · exact Or.inr (Or.inl (by simp [IsSumMemPred2]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [IsSumMemPred2]⟩)

private theorem witt_subspace_mem_lem_482 (z : CoreArithmeticNs62 K F) {b : Fin (r + 1)} (h_le_hyp_3174 : ∀ l, ξ l / ξ b ∈ z.A)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    coreArithmeticDef_646 ξ b β l ∈ z.A ∧
      z.val (coreArithmeticDef_646 ξ b β l) = bif β l then 1 + z.val (ξ l / ξ b) else z.val (ξ l / ξ b) := by
  unfold coreArithmeticDef_646
  cases β l
  · exact ⟨h_le_hyp_3174 l, rfl⟩
  · exact ⟨add_mem (one_mem _) (h_le_hyp_3174 l), by rw [cond_true, cond_true, artin_galois_mem_lem_22 z (one_mem _) (h_le_hyp_3174 l), tensor_liouville_eq_zero_lem_2]⟩

private theorem mvpoly_poly_mem_lem_26 {γ : Type} {c : γ → k} {g : ℕ} (hc : ∀ a b l, IsMvpolyPolyMvpolyExistsPred8 g c (ω.c a b l))
    (z : CoreArithmeticNs62 K F) (h_step_hyp_61688 : ∀ j, algebraMap k K (c j) ∈ z.A) {b : Fin (r + 1)} (h_le_hyp_3174 : ∀ l, ξ l / ξ b ∈ z.A)
    (a : Fin ω.g) (l : Fin (r + 1)) :
    ∃ p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded2 g p ∧ aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A ∧
      z.val (aeval (fun i => ξ i / ξ b) (ω.c a b l)) =
        aeval (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) p := by
  obtain ⟨p, hp, hpe⟩ := hc a b l
  have hx : ∀ i, Sum.elim (fun j => algebraMap k K (c j)) (fun i => ξ i / ξ b) i ∈ z.A := by
    rintro (j | i)
    exacts [h_step_hyp_61688 j, h_le_hyp_3174 i]
  obtain ⟨h1, h2⟩ := artin_galois_mem_of_mvpoly_poly_lem_66 z _ hx p
  rw [← hpe, polynomial_rings_eq_of_mvpoly_poly_lem_50]
  refine ⟨p, hp, h1, h2.trans ?_⟩
  congr 2
  funext i
  cases i <;> rfl

private theorem coeff_prop_of_sum_lem_16 (Φ : ω.SchemesCurvesNs168 o ξ) {lam : Fin Φ.n → Fin ω.g → k} (z : CoreArithmeticNs62 K F) {q : K}
    {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
    (hq : MatrixLinearNs450 Φ lam q u₀ J) {b : Fin (r + 1)} (h_mem_hyp_2296 : ξ b ≠ 0) {β : Fin (r + 1) → Bool}
    (hβ : ∀ l ∈ ω.Λ b, β l = false) (h_mem_hyp_1470 : ∀ i t, IsSumMemPred2 ω lam ξ b β i t ∈ z.A)
    (h_mem_hyp_3576 : ∀ τ : Fin Φ.n → Fin (r + 2), matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)) ∈ z.A) :
    z.val q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m))) *
      z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m))) := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ τ : Fin Φ.n → Fin (r + 2), (∏ m, IsSumMemPred2 ω lam ξ b β (J m) (τ m)) ∈ z.A ∧
      z.val (∏ m, IsSumMemPred2 ω lam ξ b β (J m) (τ m)) = ∏ m, z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m)) :=
    fun τ => prod_mem_lem_162 z _ _ fun m _ => h_mem_hyp_1470 _ _
  rw [hq b β h_mem_hyp_2296 hβ, (sum_mem_lem_4 z _ _ fun τ _ => mul_mem (mvpoly_poly_tot_deg_le_lem_206 τ).1 (h_mem_hyp_3576 τ)).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [artin_galois_mem_lem_24 z (mvpoly_poly_tot_deg_le_lem_206 τ).1 (h_mem_hyp_3576 τ), (mvpoly_poly_tot_deg_le_lem_206 τ).2]

private theorem witt_subspace_exists_of_fin_place_sum_lem_2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ : Type}
    [Fintype Θ] [Nonempty Θ] {f : F} (a L : Θ → F) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ θ, w (a θ) ≤ B)
    (hf : f = ∑ θ, a θ * L θ) : ∃ θ, w f ≤ B * w (L θ) := by
  obtain ⟨val_fld_6330, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨val_fld_6330, ?_⟩
  rw [hf]
  refine WittSubspaceNs418.sum_le_of_fin_place_lem_8 w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

end Values

theorem prod_ne_zero_of_fin_place_lem (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, IsMvpolyPolyMvpolyExistsPred8 g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (h_step_hyp_61688 : ∀ j, algebraMap k K (c j) ∈ z.A)
    (h_mem_hyp_3902 : ∀ l, ξ l ∈ z.A) (h_le_hyp_3174 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : MatrixLinearNs450 Φ (IsCoreArithmeticExistsPred22 s) q u₀ J) (h_mem_hyp_18 : q ∈ z.A)
    (h_mem_hyp_3576 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      w (z.val q) ≤ IsProdLePred22 w.1 (fun j => z.val (algebraMap k K (c j))) ^ (g * Φ.n) *
        w (z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (coreArithmeticDef_646 ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have h_coeff_ne_hyp : w (z.val (ξ o)) = 1 := by rw [Φ.mvpolyPolyCardDef_18.2.1, tensor_liouville_eq_zero_lem_2, map_one]
  obtain ⟨b, hb, h_step_hyp_60220⟩ := witt_subspace_exists_lem_168 (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have h_le_hyp_2498 : 1 ≤ w (z.val (ξ b)) := h_coeff_ne_hyp.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_le_hyp_2498; linarith
  have h_mem_hyp_2296 : ξ b ≠ 0 := fun h => hzb (by rw [h, artin_galois_eq_zero_lem_6])
  have core_arithmetic_eq_lem_22782 : ∀ l, ξ l / ξ b ∈ z.A := fun l => h_le_hyp_3174 b l h_mem_hyp_2296
  have hx : ∀ l, w (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [polynomial_rings_mem_lem_6 z (h_mem_hyp_3902 l) (h_mem_hyp_3902 b) (core_arithmetic_eq_lem_22782 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, h_step_hyp_31898⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [h_step_hyp_31898]
    exact decide_eq_false fun h => h.1 hl
  have h_step_hyp_62560 : ∀ l, w (z.val (coreArithmeticDef_646 ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (coreArithmeticDef_646 ξ b β l)) = 1) := by
    intro l
    rw [(witt_subspace_mem_lem_482 z core_arithmetic_eq_lem_22782 β l).2]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1
    · rw [show β l = true by rw [h_step_hyp_31898]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l / ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l / ξ b)) (-z.val (ξ l / ξ b))
      rw [show 1 + z.val (ξ l / ξ b) + -z.val (ξ l / ξ b) = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [h_step_hyp_31898]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  set ν := IsProdLePred22 w.1 (fun j => z.val (algebraMap k K (c j)))
  have h_le_hyp_8874 : 1 ≤ ν ^ g := one_le_pow₀ (witt_subspace_le_lem_154 _ _)
  have sumDef_264 : ∀ j l, matrixLinearDef_1300 ω (IsCoreArithmeticExistsPred22 s) ξ b β j l ∈ z.A ∧
      w (z.val (matrixLinearDef_1300 ω (IsCoreArithmeticExistsPred22 s) ξ b β j l)) ≤ ν ^ g := by
    intro j l
    obtain ⟨p, hp, h_step_hyp_15192, h_step_hyp_25710⟩ := mvpoly_poly_mem_lem_26 hc z h_step_hyp_61688 core_arithmetic_eq_lem_22782 (s j) l
    have h_step_hyp_36432 : (if l ∈ ω.Λ b then (1 : K) else coreArithmeticDef_646 ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (witt_subspace_mem_lem_482 z core_arithmetic_eq_lem_22782 β l).1]
    have hL : w (z.val (if l ∈ ω.Λ b then (1 : K) else coreArithmeticDef_646 ξ b β l)) ≤ 1 := by
      split_ifs
      exacts [by rw [tensor_liouville_eq_zero_lem_2, map_one], (h_step_hyp_62560 l).1]
    rw [witt_subspace_mem_lem_218]
    refine ⟨mul_mem h_step_hyp_15192 h_step_hyp_36432, ?_⟩
    rw [artin_galois_mem_lem_24 z h_step_hyp_15192 h_step_hyp_36432, map_mul, h_step_hyp_25710]
    have hP := witt_subspace_le_of_mvpoly_poly_lem_70 w (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b))
      hx p hp
    calc _ ≤ ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg w _) (zero_le_one.trans h_le_hyp_8874)
      _ = ν ^ g := mul_one _
  have artin_galois_le_lem_3434 : ∀ i t, IsSumMemPred2 ω (IsCoreArithmeticExistsPred22 s) ξ b β i t ∈ z.A ∧
      w (z.val (IsSumMemPred2 ω (IsCoreArithmeticExistsPred22 s) ξ b β i t)) ≤ ν ^ g := by
    intro i t
    rcases witt_subspace_exists_lem_188 (ξ := ξ) (IsCoreArithmeticExistsPred22 s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [tensor_liouville_eq_zero_lem_2, map_one]; exact h_le_hyp_8874⟩
    · exact ⟨zero_mem _, by rw [artin_galois_eq_zero_lem_6, map_zero]; exact zero_le_one.trans h_le_hyp_8874⟩
    · exact sumDef_264 j l
  have matrix_linear_eq_lem_5150 := coeff_prop_of_sum_lem_16 Φ z hq h_mem_hyp_2296 hβ (fun i t => (artin_galois_le_lem_3434 i t).1) fun τ => h_mem_hyp_3576 b β τ h_mem_hyp_2296
  have h_lt_hyp_468 : 0 ≤ ν := zero_le_one.trans (witt_subspace_le_lem_154 _ _)
  obtain ⟨τ, hτ⟩ := witt_subspace_exists_of_fin_place_sum_lem_2 w (fun τ : Fin Φ.n → Fin (r + 2) =>
      ∏ m, z.val (IsSumMemPred2 ω (IsCoreArithmeticExistsPred22 s) ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)))) (B := ν ^ (g * Φ.n))
    (pow_nonneg h_lt_hyp_468 _) (fun τ => by
      rw [map_prod, pow_mul]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg w _) fun m _ => (artin_galois_le_lem_3434 _ _).2).trans (le_of_eq ?_)
      simp) matrix_linear_eq_lem_5150
  exact ⟨b, β, τ, h_mem_hyp_2296, hτ, fun l hl o' ho' => h_step_hyp_60220 (fun h0 => hl ((h_step_hyp_62560 l).2 (by simp [h0]))) o' ho'⟩

theorem card_prod_ne_zero_of_inf_place_lem (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, IsMvpolyPolyMvpolyExistsPred8 g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (h_step_hyp_61688 : ∀ j, algebraMap k K (c j) ∈ z.A)
    (h_mem_hyp_3902 : ∀ l, ξ l ∈ z.A) (h_le_hyp_3174 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : MatrixLinearNs450 Φ (IsCoreArithmeticExistsPred22 s) q u₀ J) (h_mem_hyp_18 : q ∈ z.A)
    (h_mem_hyp_3576 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * IsProdLePred22 v.1 (fun j => z.val (algebraMap k K (c j))) ^ g) ^ Φ.n *
        v (z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)))) := by
  classical
  have h_coeff_ne_hyp : v (z.val (ξ o)) = 1 := by rw [Φ.mvpolyPolyCardDef_18.2.1, tensor_liouville_eq_zero_lem_2, map_one]
  obtain ⟨b, hb, -⟩ := witt_subspace_exists_lem_168 (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have h_le_hyp_2498 : 1 ≤ v (z.val (ξ b)) := h_coeff_ne_hyp.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_le_hyp_2498; linarith
  have h_mem_hyp_2296 : ξ b ≠ 0 := fun h => hzb (by rw [h, artin_galois_eq_zero_lem_6])
  have core_arithmetic_eq_lem_22782 : ∀ l, ξ l / ξ b ∈ z.A := fun l => h_le_hyp_3174 b l h_mem_hyp_2296
  have hx : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [polynomial_rings_mem_lem_6 z (h_mem_hyp_3902 l) (h_mem_hyp_3902 b) (core_arithmetic_eq_lem_22782 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  set ν := IsProdLePred22 v.1 (fun j => z.val (algebraMap k K (c j)))
  have h_le_hyp_8874 : 1 ≤ 2 ^ g * ν ^ g := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_pow₀ (witt_subspace_le_lem_154 _ _))
  have sumDef_264 : ∀ j l, matrixLinearDef_1300 ω (IsCoreArithmeticExistsPred22 s) ξ b β j l ∈ z.A ∧
      v (z.val (matrixLinearDef_1300 ω (IsCoreArithmeticExistsPred22 s) ξ b β j l)) ≤ 2 ^ g * ν ^ g := by
    intro j l
    obtain ⟨p, hp, h_step_hyp_15192, h_step_hyp_25710⟩ := mvpoly_poly_mem_lem_26 hc z h_step_hyp_61688 core_arithmetic_eq_lem_22782 (s j) l
    have h_step_hyp_36432 : (if l ∈ ω.Λ b then (1 : K) else coreArithmeticDef_646 ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (witt_subspace_mem_lem_482 z core_arithmetic_eq_lem_22782 β l).1]
    have hL : v (z.val (if l ∈ ω.Λ b then (1 : K) else coreArithmeticDef_646 ξ b β l)) ≤ 1 := by
      split_ifs
      · rw [tensor_liouville_eq_zero_lem_2, map_one]
      · rw [(witt_subspace_mem_lem_482 z core_arithmetic_eq_lem_22782 β l).2]
        exact hx l
    rw [witt_subspace_mem_lem_218]
    refine ⟨mul_mem h_step_hyp_15192 h_step_hyp_36432, ?_⟩
    rw [artin_galois_mem_lem_24 z h_step_hyp_15192 h_step_hyp_36432, map_mul, h_step_hyp_25710]
    have hP := witt_subspace_le_of_mvpoly_poly_lem_30 v
      (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) hx p hp
    calc _ ≤ 2 ^ g * ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg v _) (zero_le_one.trans h_le_hyp_8874)
      _ = 2 ^ g * ν ^ g := mul_one _
  have artin_galois_le_lem_3434 : ∀ i t, IsSumMemPred2 ω (IsCoreArithmeticExistsPred22 s) ξ b β i t ∈ z.A ∧
      v (z.val (IsSumMemPred2 ω (IsCoreArithmeticExistsPred22 s) ξ b β i t)) ≤ 2 ^ g * ν ^ g := by
    intro i t
    rcases witt_subspace_exists_lem_188 (ξ := ξ) (IsCoreArithmeticExistsPred22 s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [tensor_liouville_eq_zero_lem_2, map_one]; exact h_le_hyp_8874⟩
    · exact ⟨zero_mem _, by rw [artin_galois_eq_zero_lem_6, map_zero]; exact zero_le_one.trans h_le_hyp_8874⟩
    · exact sumDef_264 j l
  have matrix_linear_eq_lem_5150 := coeff_prop_of_sum_lem_16 Φ z hq h_mem_hyp_2296 hβ (fun i t => (artin_galois_le_lem_3434 i t).1) fun τ => h_mem_hyp_3576 b β τ h_mem_hyp_2296
  obtain ⟨τ, hτ⟩ := WittSubspaceNs418.card_exists_of_inf_place_sum_lem (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (IsSumMemPred2 ω (IsCoreArithmeticExistsPred22 s) ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)))) ((2 ^ g * ν ^ g) ^ Φ.n)
    (fun _ τ => by
      rw [map_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => (artin_galois_le_lem_3434 _ _).2).trans (le_of_eq ?_)
      simp) fun _ => matrix_linear_eq_lem_5150
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, h_mem_hyp_2296, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, ← mul_pow, ← mul_assoc]

end Corollaries.LogCotangent.WittSubspaceNs644
