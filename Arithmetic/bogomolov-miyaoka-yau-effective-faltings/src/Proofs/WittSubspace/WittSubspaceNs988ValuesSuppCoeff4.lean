module
public import Proofs.MatrixLinear.WittSubspaceNs988LinIndepSum
public import Proofs.PolynomialRings.WittSubspaceNs988PolynomialRingsEq
public import Proofs.WittSubspace.WittSubspaceNs418WittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs988
open NumberField MvPolynomial Arithmetic2.V

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

open Classical in
def suppCoeffDef_4 {n : ℕ} (ω : PolynomialRingsNs1216 ρ) (lam : Fin n → Fin ω.g → k) : Finset k :=
  Finset.univ.image (fun p : Fin n × Fin ω.g => lam p.1 p.2) ∪
    Finset.univ.biUnion fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
      (ω.c p.1 p.2.1 p.2.2).support.image fun m => (ω.c p.1 p.2.1 p.2.2).coeff m

open Classical in
def wittSubspaceDef_706 {n : ℕ} (ω : PolynomialRingsNs1216 ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) : Finset K :=
  Finset.univ.image ξ ∪ Finset.univ.image (fun p : Fin (r + 1) × Fin (r + 1) => ξ p.1 / ξ p.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) => coreArithmeticDef_646 ξ p.1 p.2.1 p.2.2) ∪
    Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin n × Fin (r + 1) =>
      matrixLinearDef_1300 ω lam ξ p.1 p.2.1 p.2.2.1 p.2.2.2)

def cardSuppSumDef (ω : PolynomialRingsNs1216 ρ) (R : ℕ) : ℝ :=
  1 + 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2

def matrixDetDef_46 (Φ : ω.SchemesCurvesNs168 o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def MatrixLinearNs450 (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, IsSumMemPred2 ω lam ξ b β (J m) (τ m)) *
      matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m))

private theorem witt_subspace_exists_lem_168 (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  classical
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, polynomial_rings_eq_lem_496, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' polynomial_rings_eq_lem_496).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

section ArtinGaloisNs2320

open Classical

variable (ω) (ξ) {n : ℕ} (lam : Fin n → Fin ω.g → k)

private theorem matrix_linear_mem_lem_1166 (l : Fin (r + 1)) : ξ l ∈ wittSubspaceDef_706 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem ξ (Finset.mem_univ l))))

private theorem artin_galois_mem_lem_36 (l b : Fin (r + 1)) : ξ l / ξ b ∈ wittSubspaceDef_706 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(l, b), Finset.mem_univ _, rfl⟩)))

private theorem coeff_mem_lem_180 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    coreArithmeticDef_646 ξ b β l ∈ wittSubspaceDef_706 ω lam ξ :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩))

private theorem witt_subspace_mem_lem_44 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    matrixLinearDef_1300 ω lam ξ b β j l ∈ wittSubspaceDef_706 ω lam ξ :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, β, j, l), Finset.mem_univ _, rfl⟩)

private theorem supp_coeff_mem_lem_16 (j : Fin n) (a : Fin ω.g) : lam j a ∈ suppCoeffDef_4 ω lam :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, a), Finset.mem_univ _, rfl⟩)

private theorem witt_subspace_mem_of_submodule_lem {a : Fin ω.g} {b l : Fin (r + 1)} {m : Fin (r + 1) →₀ ℕ}
    (hm : m ∈ (ω.c a b l).support) :
    (ω.c a b l).coeff m ∈ suppCoeffDef_4 ω lam :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨(a, b, l), Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)

private theorem witt_subspace_exists_lem_188 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    IsSumMemPred2 ω lam ξ b β i t = 1 ∨ IsSumMemPred2 ω lam ξ b β i t = 0 ∨
      ∃ j l, IsSumMemPred2 ω lam ξ b β i t = matrixLinearDef_1300 ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [IsSumMemPred2])
  · exact Or.inr (Or.inl (by simp [IsSumMemPred2]))
  · exact Or.inr (Or.inl (by simp [IsSumMemPred2]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [IsSumMemPred2]⟩)

end ArtinGaloisNs2320

section Values

open Classical

variable {n : ℕ} {lam : Fin n → Fin ω.g → k} {F : Type} [Field F] (z : CoreArithmeticNs62 K F)
  (hG : ∀ g ∈ wittSubspaceDef_706 ω lam ξ, g ∈ z.A)
include hG

private theorem polynomial_rings_eq_lem_5072 {b : Fin (r + 1)} (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (coreArithmeticDef_646 ξ b β l) =
      bif β l then 1 + z.val (ξ l) / z.val (ξ b) else z.val (ξ l) / z.val (ξ b) := by
  have hq := polynomial_rings_mem_lem_6 z (hG _ (matrix_linear_mem_lem_1166 ω ξ lam l)) (hG _ (matrix_linear_mem_lem_1166 ω ξ lam b)) (hG _ (artin_galois_mem_lem_36 ω ξ lam l b)) hb
  unfold coreArithmeticDef_646
  cases β l
  · exact hq
  · rw [cond_true, cond_true, artin_galois_mem_lem_22 z (one_mem _) (hG _ (artin_galois_mem_lem_36 ω ξ lam l b)), tensor_liouville_eq_zero_lem_2, hq]

private theorem witt_subspace_mem_lem_82 (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (i : Fin (n + 1)) (t : Fin (r + 2)) :
    IsSumMemPred2 ω lam ξ b β i t ∈ z.A := by
  rcases witt_subspace_exists_lem_188 ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
  exacts [one_mem _, zero_mem _, hG _ (witt_subspace_mem_lem_44 ω ξ lam b β j l)]

private theorem sum_mem_lem_1394 (hk : ∀ c : k, algebraMap k K c ∈ z.A) {b : Fin (r + 1)}
    (hb : z.val (ξ b) ≠ 0) (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) :
    z.val (matrixLinearDef_1300 ω lam ξ b β j l) = ∑ a, polynomialRingsDef_1218 z hk (lam j a) *
      eval₂ (polynomialRingsDef_1218 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
        (if l ∈ ω.Λ b then 1 else z.val (coreArithmeticDef_646 ξ b β l)) := by
  have hq : ∀ i, ξ i / ξ b ∈ z.A := fun i => hG _ (artin_galois_mem_lem_36 ω ξ lam i b)
  have hqv : (fun i => z.val (ξ i / ξ b)) = fun i => z.val (ξ i) / z.val (ξ b) :=
    funext fun i => polynomial_rings_mem_lem_6 z (hG _ (matrix_linear_mem_lem_1166 ω ξ lam i)) (hG _ (matrix_linear_mem_lem_1166 ω ξ lam b)) (hq i) hb
  have hL : (if l ∈ ω.Λ b then (1 : K) else coreArithmeticDef_646 ξ b β l) ∈ z.A := by
    split_ifs
    exacts [one_mem _, hG _ (coeff_mem_lem_180 ω ξ lam b β l)]
  have h_step_hyp_62280 : z.val (if l ∈ ω.Λ b then (1 : K) else coreArithmeticDef_646 ξ b β l) =
      if l ∈ ω.Λ b then 1 else z.val (coreArithmeticDef_646 ξ b β l) := by
    split_ifs
    exacts [tensor_liouville_eq_zero_lem_2 z, rfl]
  have hP : ∀ a, aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A := fun a => (mvpoly_poly_mem_lem_304 z hk _ hq _).1
  unfold matrixLinearDef_1300
  rw [(sum_mem_lem_4 z _ _ fun a _ => mul_mem (mul_mem (hk _) (hP a)) hL).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [artin_galois_mem_lem_24 z (mul_mem (hk _) (hP a)) hL, artin_galois_mem_lem_24 z (hk _) (hP a), (mvpoly_poly_mem_lem_304 z hk _ hq _).2, ← polynomial_rings_eq_lem_5552,
    hqv, h_step_hyp_62280]

end Values

private theorem coeff_prop_of_sum_lem_16 (Φ : ω.SchemesCurvesNs168 o ξ) {lam : Fin Φ.n → Fin ω.g → k} {F : Type} [Field F]
    (z : CoreArithmeticNs62 K F) {q : K} {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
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

section WittSubspaceNs360

variable {F : Type} [Field F] [NumberField F]

private theorem witt_subspace_le_of_mvpoly_poly_lem_54 {σ : Type} (w : FinitePlace F) (d : F) (f : k →+* F)
    (c : MvPolynomial σ k) (x : σ → F) (hc : ∀ m ∈ c.support, w (d * f (c.coeff m)) ≤ 1)
    (hx : ∀ l, w (x l) ≤ 1) : w (d * eval₂ f x c) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine WittSubspaceNs418.sum_le_of_fin_place_lem_8 w _ _ zero_le_one fun m hm => ?_
  rw [← mul_assoc, map_mul]
  have h_step_hyp_18768 : w (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hx l)
  exact mul_le_one₀ (hc m hm) (apply_nonneg w _) h_step_hyp_18768

private theorem supp_coeff_le_of_mvpoly_poly_lem_10 {σ : Type} (v : InfinitePlace F) (f : k →+* F) (c : MvPolynomial σ k)
    (x : σ → F) (hx : ∀ l, v (x l) ≤ 1) : v (eval₂ f x c) ≤ ∑ m ∈ c.support, v (f (c.coeff m)) := by
  rw [MvPolynomial.eval₂_eq]
  refine (AbsoluteValue.sum_le v.1 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← InfinitePlace.coe_apply, map_mul]
  have h_step_hyp_18768 : v (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg v _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hx l)
  exact mul_le_of_le_one_right (apply_nonneg v _) h_step_hyp_18768

private theorem sum_le_of_inf_place_lem_6 (v : InfinitePlace F) {α : Type} (s : Finset α) (f : α → F) (c : α → ℝ)
    (h : ∀ a ∈ s, v (f a) ≤ c a) : v (∑ a ∈ s, f a) ≤ ∑ a ∈ s, c a :=
  (AbsoluteValue.sum_le v.1 s f).trans (Finset.sum_le_sum h)

private theorem witt_subspace_le_of_fin_place_lem_110 (w : FinitePlace F) {d a p l : F} (ha : w (d * a) ≤ 1)
    (hp : w (d * p) ≤ 1) (hl : w l ≤ 1) : w (d ^ 2 * (a * p * l)) ≤ 1 := by
  rw [show d ^ 2 * (a * p * l) = d * a * (d * p) * l by ring, map_mul, map_mul]
  exact mul_le_one₀ (mul_le_one₀ ha (apply_nonneg w _) hp) (apply_nonneg w _) hl

end WittSubspaceNs360

theorem prod_ne_zero_of_fin_place_lem (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ wittSubspaceDef_706 ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ suppCoeffDef_4 ω lam, ∀ w : FinitePlace F, w ((R : F) * polynomialRingsDef_1218 z hk c) ≤ 1)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : MatrixLinearNs450 Φ lam q u₀ J) (h_mem_hyp_18 : q ∈ z.A)
    (h_mem_hyp_3576 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * z.val q) ≤ w (z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (coreArithmeticDef_646 ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have h_coeff_ne_hyp : w (z.val (ξ o)) = 1 := by rw [Φ.mvpolyPolyCardDef_18.2.1, tensor_liouville_eq_zero_lem_2, map_one]
  obtain ⟨b, hb, h_step_hyp_60220⟩ := witt_subspace_exists_lem_168 (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have h_le_hyp_2498 : 1 ≤ w (z.val (ξ b)) := h_coeff_ne_hyp.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_le_hyp_2498; linarith
  have h_mem_hyp_2296 : ξ b ≠ 0 := fun h => hzb (by rw [h, artin_galois_eq_zero_lem_6])
  have hx : ∀ l, w (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, h_step_hyp_31898⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [h_step_hyp_31898]
    exact decide_eq_false fun h => h.1 hl
  have h_step_hyp_62560 : ∀ l, w (z.val (coreArithmeticDef_646 ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (coreArithmeticDef_646 ξ b β l)) = 1) := by
    intro l
    rw [polynomial_rings_eq_lem_5072 z hG hzb β l]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l) / z.val (ξ b)) < 1
    · rw [show β l = true by rw [h_step_hyp_31898]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l) / z.val (ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l) / z.val (ξ b)) (-(z.val (ξ l) / z.val (ξ b)))
      rw [show 1 + z.val (ξ l) / z.val (ξ b) + -(z.val (ξ l) / z.val (ξ b)) = 1 by ring, map_one,
        map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [h_step_hyp_31898]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  have h_weighted_homog_hyp_12 : w (R : F) ≤ 1 := WittSubspaceNs418.witt_subspace_le_of_fin_place_lem_64 w
    (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
  have sumDef_264 : ∀ j l, w ((R : F) ^ 2 * z.val (matrixLinearDef_1300 ω lam ξ b β j l)) ≤ 1 := by
    intro j l
    rw [sum_mem_lem_1394 z hG hk hzb β j l, Finset.mul_sum]
    refine WittSubspaceNs418.sum_le_of_fin_place_lem_8 w _ _ zero_le_one fun a _ => ?_
    refine witt_subspace_le_of_fin_place_lem_110 w (hR _ (supp_coeff_mem_lem_16 ω lam j a) w)
      (witt_subspace_le_of_mvpoly_poly_lem_54 w _ _ _ _ (fun m hm => hR _ (witt_subspace_mem_of_submodule_lem ω lam hm) w) hx) ?_
    split_ifs
    · exact (map_one w).le
    · exact (h_step_hyp_62560 l).1
  have artin_galois_le_lem_3434 : ∀ i t, w ((R : F) ^ 2 * z.val (IsSumMemPred2 ω lam ξ b β i t)) ≤ 1 := by
    intro i t
    rcases witt_subspace_exists_lem_188 ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [tensor_liouville_eq_zero_lem_2, mul_one, map_pow]
      exact pow_le_one₀ (apply_nonneg w _) h_weighted_homog_hyp_12
    · rw [artin_galois_eq_zero_lem_6, mul_zero, map_zero]
      exact zero_le_one
    · exact sumDef_264 j l
  have matrix_linear_eq_lem_5150 := coeff_prop_of_sum_lem_16 Φ z hq h_mem_hyp_2296 hβ (witt_subspace_mem_lem_82 z hG b β) (h_mem_hyp_3576 b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      w ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m))) ≤ 1 := by
    intro _ τ
    have hsplit : (R : F) ^ (2 * Φ.n) * ∏ m, z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m)) =
        ∏ m, ((R : F) ^ 2 * z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [hsplit, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg w _) fun m _ => artin_galois_le_lem_3434 _ _
  have hf : ∀ _ : Unit, (R : F) ^ (2 * Φ.n) * z.val q = ∑ τ : Fin Φ.n → Fin (r + 2),
      ((R : F) ^ (2 * Φ.n) * ∏ m, z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m))) *
        z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m))) := by
    intro _
    rw [matrix_linear_eq_lem_5150, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  obtain ⟨τ, hτ⟩ := WittSubspaceNs418.witt_subspace_exists_of_fin_place_sum_lem (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) w
    (fun _ => (R : F) ^ (2 * Φ.n) * z.val q)
    (fun _ τ => (R : F) ^ (2 * Φ.n) * ∏ m, z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)))) ha hf
  exact ⟨b, β, τ, hτ (), fun l hl o' ho' => h_step_hyp_60220 (fun h0 => hl ((h_step_hyp_62560 l).2 (by simp [h0]))) o' ho'⟩

theorem card_prod_ne_zero_of_inf_place_lem (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A)
    (hG : ∀ g ∈ wittSubspaceDef_706 ω lam ξ, g ∈ z.A) (R : ℕ)
    (hR : ∀ c ∈ suppCoeffDef_4 ω lam, ∀ v : InfinitePlace F, v (polynomialRingsDef_1218 z hk c) ≤ R)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : MatrixLinearNs450 Φ lam q u₀ J) (h_mem_hyp_18 : q ∈ z.A)
    (h_mem_hyp_3576 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      v (z.val q) ≤ (((r : ℝ) + 2) * cardSuppSumDef ω R) ^ Φ.n *
        v (z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)))) := by
  classical
  have h_coeff_ne_hyp : v (z.val (ξ o)) = 1 := by rw [Φ.mvpolyPolyCardDef_18.2.1, tensor_liouville_eq_zero_lem_2, map_one]
  obtain ⟨b, hb, -⟩ := witt_subspace_exists_lem_168 (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have h_le_hyp_2498 : 1 ≤ v (z.val (ξ b)) := h_coeff_ne_hyp.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_le_hyp_2498; linarith
  have h_mem_hyp_2296 : ξ b ≠ 0 := fun h => hzb (by rw [h, artin_galois_eq_zero_lem_6])
  have hx : ∀ l, v (z.val (ξ l) / z.val (ξ b)) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false with h_step_hyp_31898
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  set S : ℝ := ∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1), ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have sumDef_264 : ∀ j l, v (z.val (matrixLinearDef_1300 ω lam ξ b β j l)) ≤ cardSuppSumDef ω R := by
    intro j l
    have h_abs_hyp_36 : ∀ a, v (polynomialRingsDef_1218 z hk (lam j a) *
        eval₂ (polynomialRingsDef_1218 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l) *
          (if l ∈ ω.Λ b then 1 else z.val (coreArithmeticDef_646 ξ b β l))) ≤ (R : ℝ) * (S * R) := by
      intro a
      rw [map_mul, map_mul]
      have hA : v (polynomialRingsDef_1218 z hk (lam j a)) ≤ R := hR _ (supp_coeff_mem_lem_16 ω lam j a) v
      have hP : v (eval₂ (polynomialRingsDef_1218 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) ≤ S * R := by
        refine (supp_coeff_le_of_mvpoly_poly_lem_10 v _ _ _ hx).trans ?_
        refine (Finset.sum_le_sum fun m hm => hR _ (witt_subspace_mem_of_submodule_lem ω lam hm) v).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ h_step_hyp_14068
        exact Finset.single_le_sum (f := fun p : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
          ((ω.c p.1 p.2.1 p.2.2).support.card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (a, b, l))
      have hL : v (if l ∈ ω.Λ b then 1 else z.val (coreArithmeticDef_646 ξ b β l)) ≤ 1 := by
        split_ifs
        · exact (map_one v).le
        · rw [polynomial_rings_eq_lem_5072 z hG hzb β l]
          exact hx l
      calc v (polynomialRingsDef_1218 z hk (lam j a)) *
            v (eval₂ (polynomialRingsDef_1218 z hk) (fun i => z.val (ξ i) / z.val (ξ b)) (ω.c a b l)) *
            v (if l ∈ ω.Λ b then 1 else z.val (coreArithmeticDef_646 ξ b β l)) ≤ (R : ℝ) * (S * R) * 1 :=
          mul_le_mul (mul_le_mul hA hP (apply_nonneg v _) h_step_hyp_14068) hL (apply_nonneg v _)
            (mul_nonneg h_step_hyp_14068 (mul_nonneg hS0 h_step_hyp_14068))
        _ = (R : ℝ) * (S * R) := mul_one _
    rw [sum_mem_lem_1394 z hG hk hzb β j l]
    refine (sum_le_of_inf_place_lem_6 v Finset.univ _ (fun _ => (R : ℝ) * (S * R)) fun a _ => h_abs_hyp_36 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : 0 ≤ (ω.g : ℝ) * S * (R : ℝ) ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS0) (sq_nonneg _)
    have h1 : (ω.g : ℝ) * ((R : ℝ) * (S * R)) = ω.g * S * (R : ℝ) ^ 2 := by ring
    unfold cardSuppSumDef
    push_cast
    rw [h1, ← hS]
    linarith
  have h1B : 1 ≤ cardSuppSumDef ω R := by
    unfold cardSuppSumDef
    push_cast
    rw [← hS]
    have : 0 ≤ 2 * (ω.g : ℝ) * S * (R : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hS0) (sq_nonneg _)
    linarith
  have artin_galois_le_lem_3434 : ∀ i t, v (z.val (IsSumMemPred2 ω lam ξ b β i t)) ≤ cardSuppSumDef ω R := by
    intro i t
    rcases witt_subspace_exists_lem_188 ω ξ lam b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · rw [tensor_liouville_eq_zero_lem_2, map_one]
      exact h1B
    · rw [artin_galois_eq_zero_lem_6, map_zero]
      linarith
    · exact sumDef_264 j l
  have matrix_linear_eq_lem_5150 := coeff_prop_of_sum_lem_16 Φ z hq h_mem_hyp_2296 hβ (witt_subspace_mem_lem_82 z hG b β) (h_mem_hyp_3576 b β)
  have ha : ∀ (_ : Unit) (τ : Fin Φ.n → Fin (r + 2)),
      v (∏ m, z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m))) ≤ cardSuppSumDef ω R ^ Φ.n := by
    intro _ τ
    rw [map_prod]
    calc ∏ m, v (z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m))) ≤ ∏ _m : Fin Φ.n, cardSuppSumDef ω R :=
          Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => artin_galois_le_lem_3434 _ _
      _ = cardSuppSumDef ω R ^ Φ.n := by simp
  obtain ⟨τ, hτ⟩ := WittSubspaceNs418.card_exists_of_inf_place_sum_lem (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (IsSumMemPred2 ω lam ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m)))) (cardSuppSumDef ω R ^ Φ.n) ha
    (fun _ => matrix_linear_eq_lem_5150)
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, mul_pow]

end Corollaries.LogCotangent.WittSubspaceNs988
