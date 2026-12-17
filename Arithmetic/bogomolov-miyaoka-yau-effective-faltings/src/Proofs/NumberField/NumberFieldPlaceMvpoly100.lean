module
public import Proofs.MvPolynomial.MvpolyMatrixDet138
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq30
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe51

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3816
open NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs5603

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def prodDef_59 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) : ℝ :=
  ∏ j, max 1 (w (c j))

theorem aux_le_lem_1348 {F γ : Type} [Field F] [Fintype γ] (w : AbsoluteValue F ℝ) (c : γ → F) :
    1 ≤ prodDef_59 w c :=
  calc (1 : ℝ) = ∏ _j : γ, (1 : ℝ) := by simp
    _ ≤ prodDef_59 w c := by
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ => le_max_left _ _

section Helpers

private theorem aux_lem_28292 (p : Fin (r + 1) → Prop) (a : Fin (r + 1) → ℝ) :
    ∃ b, (∀ l, a l ≤ a b) ∧ (¬ p b → ∀ o', p o' → ∃ j, a o' < a j) := by
  by_cases h : ∃ b, p b ∧ ∀ l, a l ≤ a b
  · obtain ⟨b, aux_sym_989, hb⟩ := h
    exact ⟨b, hb, fun h' => (h' aux_sym_989).elim⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
    by_contra hc
    push_neg at hc
    exact h ⟨o', ho', hc⟩

private theorem alg_hom_aeval_eq_of_mvpoly_lem {γ : Type} {c : γ → k} (x : Fin (r + 1) → K)
    (p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) p) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem aeval_eq_of_mvpoly_lem_137 {F : Type} [Field F] (z : AuxStruct13 K F) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (p : MvPolynomial σ ℤ) : aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun i => z.val (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : ((a : ℤ) : K) ∈ z.A := intCast_mem z.A a
    simp only [aeval_C, algebraMap_int_eq, eq_intCast, map_intCast]
    refine ⟨ha, ?_⟩
    rw [aux_sym_6400 z ha]
    have h : (⟨(a : K), ha⟩ : z.A) = (a : z.A) := Subtype.ext (by simp)
    rw [h, map_intCast]
  | add p q hp hq =>
    rw [map_add, map_add, aux_lem_530 z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, aux_lem_585 z hp.1 (hx i), hp.2]
    exact ⟨mul_mem hp.1 (hx i), rfl⟩

private theorem aux_sym_8920 {F γ σ : Type} [Field F] [Fintype γ] [Fintype σ] (w : AbsoluteValue F ℝ)
    (y : γ ⊕ σ → F) (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (d : γ ⊕ σ →₀ ℕ)
    (hd : (d.sum fun _ e => e) ≤ g) :
    w (∏ i, y i ^ d i) ≤ prodDef_59 w (fun j => y (Sum.inl j)) ^ g := by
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
  have h_step_9341 : ∀ i, w (y i) ≤ M i := by
    rintro (j | l)
    · exact le_max_right _ _
    · exact hy l
  have aux_sym_8200 : ∏ i, M i = prodDef_59 w (fun j => y (Sum.inl j)) := by
    rw [Fintype.prod_sum_type]
    simp [M, prodDef_59]
  rw [map_prod, ← aux_sym_8200, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg w _) fun i _ => ?_
  rw [map_pow]
  exact (pow_le_pow_left₀ (apply_nonneg w _) (h_step_9341 i) _).trans (pow_le_pow_right₀ (hM1 i) (hdi i))

variable {F : Type} [Field F] [NumberField F]

private theorem aeval_le_of_place_mvpoly_lem_4 {γ σ : Type} [Fintype γ] [Fintype σ] (w : FinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, w (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : aux_sym_388 g p) :
    w (aeval y p) ≤ prodDef_59 w.1 (fun j => y (Sum.inl j)) ^ g := by
  rw [aeval_def, eval₂_eq']
  refine AuxNs2516.sum_le_of_place_finset_lem_3 w _ _
    (pow_nonneg (zero_le_one.trans (aux_le_lem_1348 _ _)) _) fun d hd => ?_
  rw [map_mul]
  have hc : w (algebraMap ℤ F (p.coeff d)) ≤ 1 :=
    AuxNs2516.aux_sym_5174 w isIntegral_algebraMap
  calc w (algebraMap ℤ F (p.coeff d)) * w (∏ i, y i ^ d i)
        ≤ 1 * prodDef_59 w.1 (fun j => y (Sum.inl j)) ^ g :=
      mul_le_mul hc (aux_sym_8920 w.1 y hy d ((le_totalDegree hd).trans hp.1)) (apply_nonneg w _) zero_le_one
    _ = prodDef_59 w.1 (fun j => y (Sum.inl j)) ^ g := one_mul _

private theorem aeval_le_of_place_mvpoly_lem_2 {γ σ : Type} [Fintype γ] [Fintype σ] (v : InfinitePlace F) (y : γ ⊕ σ → F)
    (hy : ∀ l, v (y (Sum.inr l)) ≤ 1) {g : ℕ} (p : MvPolynomial (γ ⊕ σ) ℤ) (hp : aux_sym_388 g p) :
    v (aeval y p) ≤ 2 ^ g * prodDef_59 v.1 (fun j => y (Sum.inl j)) ^ g := by
  have hν : 0 ≤ prodDef_59 v.1 (fun j => y (Sum.inl j)) ^ g :=
    pow_nonneg (zero_le_one.trans (aux_le_lem_1348 _ _)) _
  rw [aeval_def, eval₂_eq']
  refine (AbsoluteValue.sum_le v.1 _ _).trans ?_
  calc ∑ d ∈ p.support, v.1 (algebraMap ℤ F (p.coeff d) * ∏ i, y i ^ d i)
        ≤ ∑ d ∈ p.support, ((p.coeff d).natAbs : ℝ) * prodDef_59 v.1 (fun j => y (Sum.inl j)) ^ g := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (aux_sym_8920 v.1 y hy d ((le_totalDegree hd).trans hp.1))
          (apply_nonneg _ _) (Nat.cast_nonneg _)
        change v (algebraMap ℤ F (p.coeff d)) = _
        rw [algebraMap_int_eq, eq_intCast, ← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast,
          Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ g * prodDef_59 v.1 (fun j => y (Sum.inl j)) ^ g := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2) hν

end Helpers

section Values

variable {F : Type} [Field F]

private theorem aeval_mem_lem_10 {n : ℕ} (s : Fin n → Fin ω.g) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (j : Fin n) (l : Fin (r + 1)) :
    auxDef_11331 ω (aux_sym_357 s) ξ b β j l =
      aeval (fun i => ξ i / ξ b) (ω.c (s j) b l) * if l ∈ ω.Λ b then 1 else aux_sym_2394 ξ b β l := by
  unfold auxDef_11331 aux_sym_357
  rw [Finset.sum_eq_single (s j) (fun a _ ha => by simp [ha]) fun h => absurd (Finset.mem_univ _) h]
  simp

private theorem aux_sym_10574 {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool)
    (i : Fin (n + 1)) (t : Fin (r + 2)) :
    auxDef_1722 ω lam ξ b β i t = 1 ∨ auxDef_1722 ω lam ξ b β i t = 0 ∨
      ∃ j l, auxDef_1722 ω lam ξ b β i t = auxDef_11331 ω lam ξ b β j l := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> obtain rfl | ⟨l, rfl⟩ := Fin.eq_zero_or_eq_succ t
  · exact Or.inl (by simp [auxDef_1722])
  · exact Or.inr (Or.inl (by simp [auxDef_1722]))
  · exact Or.inr (Or.inl (by simp [auxDef_1722]))
  · exact Or.inr (Or.inr ⟨j, l, by simp [auxDef_1722]⟩)

private theorem aux_eq_lem_12275 (z : AuxStruct13 K F) {b : Fin (r + 1)} (h_step_11615 : ∀ l, ξ l / ξ b ∈ z.A)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    aux_sym_2394 ξ b β l ∈ z.A ∧
      z.val (aux_sym_2394 ξ b β l) = bif β l then 1 + z.val (ξ l / ξ b) else z.val (ξ l / ξ b) := by
  unfold aux_sym_2394
  cases β l
  · exact ⟨h_step_11615 l, rfl⟩
  · exact ⟨add_mem (one_mem _) (h_step_11615 l), by rw [cond_true, cond_true, aux_lem_530 z (one_mem _) (h_step_11615 l), aux_lem_319]⟩

private theorem mvpoly_alg_hom_mem_lem_2 {γ : Type} {c : γ → k} {g : ℕ} (hc : ∀ a b l, mvpolyAevalDef_56 g c (ω.c a b l))
    (z : AuxStruct13 K F) (h_step_54585 : ∀ j, algebraMap k K (c j) ∈ z.A) {b : Fin (r + 1)} (h_step_11615 : ∀ l, ξ l / ξ b ∈ z.A)
    (a : Fin ω.g) (l : Fin (r + 1)) :
    ∃ p : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, aux_sym_388 g p ∧ aeval (fun i => ξ i / ξ b) (ω.c a b l) ∈ z.A ∧
      z.val (aeval (fun i => ξ i / ξ b) (ω.c a b l)) =
        aeval (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) p := by
  obtain ⟨p, hp, hpe⟩ := hc a b l
  have hx : ∀ i, Sum.elim (fun j => algebraMap k K (c j)) (fun i => ξ i / ξ b) i ∈ z.A := by
    rintro (j | i)
    exacts [h_step_54585 j, h_step_11615 i]
  obtain ⟨h1, h2⟩ := aeval_eq_of_mvpoly_lem_137 z _ hx p
  rw [← hpe, alg_hom_aeval_eq_of_mvpoly_lem]
  refine ⟨p, hp, h1, h2.trans ?_⟩
  congr 2
  funext i
  cases i <;> rfl

private theorem sum_lem_207 (Φ : ω.AuxNs1344 o ξ) {lam : Fin Φ.n → Fin ω.g → k} (z : AuxStruct13 K F) {q : K}
    {u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K} {J : Fin Φ.n → Fin (Φ.n + 1)}
    (hq : AuxNs1237 Φ lam q u₀ J) {b : Fin (r + 1)} (h_step_29888 : ξ b ≠ 0) {β : Fin (r + 1) → Bool}
    (hβ : ∀ l ∈ ω.Λ b, β l = false) (h_step_18147 : ∀ i t, auxDef_1722 ω lam ξ b β i t ∈ z.A)
    (h_step_46070 : ∀ τ : Fin Φ.n → Fin (r + 2), matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)) ∈ z.A) :
    z.val q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, z.val (auxDef_1722 ω lam ξ b β (J m) (τ m))) *
      z.val (matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m))) := by
  have aux_sym_8200 : ∀ τ : Fin Φ.n → Fin (r + 2), (∏ m, auxDef_1722 ω lam ξ b β (J m) (τ m)) ∈ z.A ∧
      z.val (∏ m, auxDef_1722 ω lam ξ b β (J m) (τ m)) = ∏ m, z.val (auxDef_1722 ω lam ξ b β (J m) (τ m)) :=
    fun τ => aux_lem_14696 z _ _ fun m _ => h_step_18147 _ _
  rw [hq b β h_step_29888 hβ, (sum_lem_4 z _ _ fun τ _ => mul_mem (aux_sym_8200 τ).1 (h_step_46070 τ)).2]
  exact Finset.sum_congr rfl fun τ _ => by rw [aux_lem_585 z (aux_sym_8200 τ).1 (h_step_46070 τ), (aux_sym_8200 τ).2]

private theorem le_of_number_field_place_lem_36 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ : Type}
    [Fintype Θ] [Nonempty Θ] {f : F} (a L : Θ → F) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ θ, w (a θ) ≤ B)
    (hf : f = ∑ θ, a θ * L θ) : ∃ θ, w f ≤ B * w (L θ) := by
  obtain ⟨aux_sym_10320, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨aux_sym_10320, ?_⟩
  rw [hf]
  refine AuxNs2516.sum_le_of_place_finset_lem_3 w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

end Values

theorem of_number_field_place_lem_19 (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, mvpolyAevalDef_56 g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 K F) (h_step_54585 : ∀ j, algebraMap k K (c j) ∈ z.A)
    (h_step_50307 : ∀ l, ξ l ∈ z.A) (h_step_11615 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : AuxNs1237 Φ (aux_sym_357 s) q u₀ J) (h_step_290 : q ∈ z.A)
    (h_step_46070 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (w : FinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      w (z.val q) ≤ prodDef_59 w.1 (fun j => z.val (algebraMap k K (c j))) ^ (g * Φ.n) *
        w (z.val (matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)))) ∧
      ∀ l, w (z.val (aux_sym_2394 ξ b β l)) ≠ 1 → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) := by
  classical
  have h_step_49849 : w (z.val (ξ o)) = 1 := by rw [Φ.aux_sym_9201.2.1, aux_lem_319, map_one]
  obtain ⟨b, hb, h_step_53302⟩ := aux_lem_28292 (fun b => ω.Λ b = ∅) (fun l => w (z.val (ξ l)))
  have h_step_9117 : 1 ≤ w (z.val (ξ b)) := h_step_49849.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_step_9117; linarith
  have h_step_29888 : ξ b ≠ 0 := fun h => hzb (by rw [h, aux_sym_290])
  have aux_sym_9763 : ∀ l, ξ l / ξ b ∈ z.A := fun l => h_step_11615 b l h_step_29888
  have hx : ∀ l, w (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [aux_lem_517 z (h_step_50307 l) (h_step_50307 b) (aux_sym_9763 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  obtain ⟨β, h_step_28129⟩ : ∃ β : Fin (r + 1) → Bool,
      ∀ l, β l = decide (l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1) := ⟨_, fun _ => rfl⟩
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun l hl => by
    rw [h_step_28129]
    exact decide_eq_false fun h => h.1 hl
  have h_step_55390 : ∀ l, w (z.val (aux_sym_2394 ξ b β l)) ≤ 1 ∧ (l ∉ ω.Λ b → w (z.val (aux_sym_2394 ξ b β l)) = 1) := by
    intro l
    rw [(aux_eq_lem_12275 z aux_sym_9763 β l).2]
    by_cases hl : l ∉ ω.Λ b ∧ w (z.val (ξ l / ξ b)) < 1
    · rw [show β l = true by rw [h_step_28129]; exact decide_eq_true hl, cond_true]
      have hle : w (1 + z.val (ξ l / ξ b)) ≤ 1 :=
        (FinitePlace.add_le w _ _).trans (max_le (map_one w).le (hx l))
      refine ⟨hle, fun _ => le_antisymm hle (le_of_not_gt fun hlt => ?_)⟩
      have h1 := FinitePlace.add_le w (1 + z.val (ξ l / ξ b)) (-z.val (ξ l / ξ b))
      rw [show 1 + z.val (ξ l / ξ b) + -z.val (ξ l / ξ b) = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hlt hl.2).not_ge h1
    · rw [show β l = false by rw [h_step_28129]; exact decide_eq_false hl, cond_false]
      exact ⟨hx l, fun hl' => le_antisymm (hx l) (not_lt.1 fun h => hl ⟨hl', h⟩)⟩
  set ν := prodDef_59 w.1 (fun j => z.val (algebraMap k K (c j)))
  have h_step_31800 : 1 ≤ ν ^ g := one_le_pow₀ (aux_le_lem_1348 _ _)
  have aux_sym_4336 : ∀ j l, auxDef_11331 ω (aux_sym_357 s) ξ b β j l ∈ z.A ∧
      w (z.val (auxDef_11331 ω (aux_sym_357 s) ξ b β j l)) ≤ ν ^ g := by
    intro j l
    obtain ⟨p, hp, h_step_13420, h_step_22719⟩ := mvpoly_alg_hom_mem_lem_2 hc z h_step_54585 aux_sym_9763 (s j) l
    have h_step_32148 : (if l ∈ ω.Λ b then (1 : K) else aux_sym_2394 ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (aux_eq_lem_12275 z aux_sym_9763 β l).1]
    have hL : w (z.val (if l ∈ ω.Λ b then (1 : K) else aux_sym_2394 ξ b β l)) ≤ 1 := by
      split_ifs
      exacts [by rw [aux_lem_319, map_one], (h_step_55390 l).1]
    rw [aeval_mem_lem_10]
    refine ⟨mul_mem h_step_13420 h_step_32148, ?_⟩
    rw [aux_lem_585 z h_step_13420 h_step_32148, map_mul, h_step_22719]
    have hP := aeval_le_of_place_mvpoly_lem_4 w (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b))
      hx p hp
    calc _ ≤ ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg w _) (zero_le_one.trans h_step_31800)
      _ = ν ^ g := mul_one _
  have aux_sym_10077 : ∀ i t, auxDef_1722 ω (aux_sym_357 s) ξ b β i t ∈ z.A ∧
      w (z.val (auxDef_1722 ω (aux_sym_357 s) ξ b β i t)) ≤ ν ^ g := by
    intro i t
    rcases aux_sym_10574 (ξ := ξ) (aux_sym_357 s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [aux_lem_319, map_one]; exact h_step_31800⟩
    · exact ⟨zero_mem _, by rw [aux_sym_290, map_zero]; exact zero_le_one.trans h_step_31800⟩
    · exact aux_sym_4336 j l
  have aux_sym_4200 := sum_lem_207 Φ z hq h_step_29888 hβ (fun i t => (aux_sym_10077 i t).1) fun τ => h_step_46070 b β τ h_step_29888
  have h_step_12390 : 0 ≤ ν := zero_le_one.trans (aux_le_lem_1348 _ _)
  obtain ⟨τ, hτ⟩ := le_of_number_field_place_lem_36 w (fun τ : Fin Φ.n → Fin (r + 2) =>
      ∏ m, z.val (auxDef_1722 ω (aux_sym_357 s) ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)))) (B := ν ^ (g * Φ.n))
    (pow_nonneg h_step_12390 _) (fun τ => by
      rw [map_prod, pow_mul]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg w _) fun m _ => (aux_sym_10077 _ _).2).trans (le_of_eq ?_)
      simp) aux_sym_4200
  exact ⟨b, β, τ, h_step_29888, hτ, fun l hl o' ho' => h_step_53302 (fun h0 => hl ((h_step_55390 l).2 (by simp [h0]))) o' ho'⟩

theorem of_number_field_place_lem_14 (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ξ) (s : Fin Φ.n → Fin ω.g)
    {γ : Type} [Fintype γ] (c : γ → k) (g : ℕ) (hc : ∀ a b l, mvpolyAevalDef_56 g c (ω.c a b l))
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 K F) (h_step_54585 : ∀ j, algebraMap k K (c j) ∈ z.A)
    (h_step_50307 : ∀ l, ξ l ∈ z.A) (h_step_11615 : ∀ b l, ξ b ≠ 0 → ξ l / ξ b ∈ z.A)
    (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1))
    (hq : AuxNs1237 Φ (aux_sym_357 s) q u₀ J) (h_step_290 : q ∈ z.A)
    (h_step_46070 : ∀ b β (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 →
      matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)) ∈ z.A)
    (v : InfinitePlace F) :
    ∃ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)), ξ b ≠ 0 ∧
      v (z.val q) ≤ (((r : ℝ) + 2) * 2 ^ g * prodDef_59 v.1 (fun j => z.val (algebraMap k K (c j))) ^ g) ^ Φ.n *
        v (z.val (matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)))) := by
  classical
  have h_step_49849 : v (z.val (ξ o)) = 1 := by rw [Φ.aux_sym_9201.2.1, aux_lem_319, map_one]
  obtain ⟨b, hb, -⟩ := aux_lem_28292 (fun b => ω.Λ b = ∅) (fun l => v (z.val (ξ l)))
  have h_step_9117 : 1 ≤ v (z.val (ξ b)) := h_step_49849.symm.le.trans (hb o)
  have hzb : z.val (ξ b) ≠ 0 := fun h => by rw [h, map_zero] at h_step_9117; linarith
  have h_step_29888 : ξ b ≠ 0 := fun h => hzb (by rw [h, aux_sym_290])
  have aux_sym_9763 : ∀ l, ξ l / ξ b ∈ z.A := fun l => h_step_11615 b l h_step_29888
  have hx : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
    rw [aux_lem_517 z (h_step_50307 l) (h_step_50307 b) (aux_sym_9763 l) hzb, map_div₀, div_le_one (by linarith)]
    exact hb l
  set β : Fin (r + 1) → Bool := fun _ => false
  have hβ : ∀ l ∈ ω.Λ b, β l = false := fun _ _ => rfl
  set ν := prodDef_59 v.1 (fun j => z.val (algebraMap k K (c j)))
  have h_step_31800 : 1 ≤ 2 ^ g * ν ^ g := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_pow₀ (aux_le_lem_1348 _ _))
  have aux_sym_4336 : ∀ j l, auxDef_11331 ω (aux_sym_357 s) ξ b β j l ∈ z.A ∧
      v (z.val (auxDef_11331 ω (aux_sym_357 s) ξ b β j l)) ≤ 2 ^ g * ν ^ g := by
    intro j l
    obtain ⟨p, hp, h_step_13420, h_step_22719⟩ := mvpoly_alg_hom_mem_lem_2 hc z h_step_54585 aux_sym_9763 (s j) l
    have h_step_32148 : (if l ∈ ω.Λ b then (1 : K) else aux_sym_2394 ξ b β l) ∈ z.A := by
      split_ifs
      exacts [one_mem _, (aux_eq_lem_12275 z aux_sym_9763 β l).1]
    have hL : v (z.val (if l ∈ ω.Λ b then (1 : K) else aux_sym_2394 ξ b β l)) ≤ 1 := by
      split_ifs
      · rw [aux_lem_319, map_one]
      · rw [(aux_eq_lem_12275 z aux_sym_9763 β l).2]
        exact hx l
    rw [aeval_mem_lem_10]
    refine ⟨mul_mem h_step_13420 h_step_32148, ?_⟩
    rw [aux_lem_585 z h_step_13420 h_step_32148, map_mul, h_step_22719]
    have hP := aeval_le_of_place_mvpoly_lem_2 v
      (Sum.elim (fun j => z.val (algebraMap k K (c j))) fun i => z.val (ξ i / ξ b)) hx p hp
    calc _ ≤ 2 ^ g * ν ^ g * 1 := mul_le_mul hP hL (apply_nonneg v _) (zero_le_one.trans h_step_31800)
      _ = 2 ^ g * ν ^ g := mul_one _
  have aux_sym_10077 : ∀ i t, auxDef_1722 ω (aux_sym_357 s) ξ b β i t ∈ z.A ∧
      v (z.val (auxDef_1722 ω (aux_sym_357 s) ξ b β i t)) ≤ 2 ^ g * ν ^ g := by
    intro i t
    rcases aux_sym_10574 (ξ := ξ) (aux_sym_357 s) b β i t with h | h | ⟨j, l, h⟩ <;> rw [h]
    · exact ⟨one_mem _, by rw [aux_lem_319, map_one]; exact h_step_31800⟩
    · exact ⟨zero_mem _, by rw [aux_sym_290, map_zero]; exact zero_le_one.trans h_step_31800⟩
    · exact aux_sym_4336 j l
  have aux_sym_4200 := sum_lem_207 Φ z hq h_step_29888 hβ (fun i t => (aux_sym_10077 i t).1) fun τ => h_step_46070 b β τ h_step_29888
  obtain ⟨τ, hτ⟩ := AuxNs2516.card_le_of_place_sum_lem (Θ := Fin Φ.n → Fin (r + 2)) (S := Unit) v
    (fun _ => z.val q) (fun _ τ => ∏ m, z.val (auxDef_1722 ω (aux_sym_357 s) ξ b β (J m) (τ m)))
    (fun τ => z.val (matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)))) ((2 ^ g * ν ^ g) ^ Φ.n)
    (fun _ τ => by
      rw [map_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun m _ => (aux_sym_10077 _ _).2).trans (le_of_eq ?_)
      simp) fun _ => aux_sym_4200
  have hcard : (Fintype.card (Fin Φ.n → Fin (r + 2)) : ℝ) = ((r : ℝ) + 2) ^ Φ.n := by simp
  refine ⟨b, β, τ, h_step_29888, (hτ ()).trans (le_of_eq ?_)⟩
  rw [hcard, ← mul_pow, ← mul_assoc]

end AuxNs3019.AuxNs3294.AuxNs3816
