import Proofs.PolynomialRings.PolynomialRingsNs1370PolynomialRingsEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial hiding funext
open Module MatrixLinearNs184
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
noncomputable section
variable {L I : Type} [Field L]

def CombinatoricsGraphNs544 (ψ : (Fin 2 → L) → Fin 2 → L) (s : Fin 2 → L) : Prop := ∃ (G : MvPolynomial (Fin 2) L) (e : ℕ) (k : ℕ → ℕ),
  G.IsHomogeneous e ∧ G ≠ 0 ∧ StrictMono k ∧ ∀ i, eval (ψ^[k i] s) G = 0
def MatrixLinearNs2716 (R : Finset I) (P : I → MvPolynomial MatrixLinearNs848 L) (y : Fin 3 → L) (s : Fin 2 → L) : Prop :=
  ∀ i ∈ R, eval (Sum.elim y s) (P i) = 0

theorem finrank_card_exists_of_mvpoly_poly_lem_2 (pp : AbelianHeightsNs372.IsFinrankCardLePred2) {d : ℕ} (d2 : 2 ≤ d) : ∃ B k : ℕ, ∀ (E : Type) [Field E] [NumberField E]
    (τ : E →+* ArtinGaloisStruct462) (ψ : Fin 2 → MvPolynomial (Fin 2) ArtinGaloisStruct462), (∀ i, (ψ i).IsHomogeneous d) →
    (∀ s, (∀ i, eval s (ψ i) = 0) → s = 0) → (∀ i α, ∃ a, τ a = (ψ i).coeff α) → ∃ T : Finset (Fin 2 → ArtinGaloisStruct462),
      T.card ≤ B * finrank ℚ E ^ k + 1 ∧ (∀ c ∈ T, c ≠ 0) ∧ ∀ s, (∀ i, ∃ a, τ a = s i) →
        CombinatoricsGraphNs544 (fun s i => eval s (ψ i)) s → ∃ c ∈ T, ∑ i, c i * s i = 0 := by
  obtain ⟨B, k, pp⟩ : ∃ B k : ℕ, ∀ (E : Type) [Field E] [NumberField E] (r : AbelianHeightsNs180 E d) (T : Finset (Option E)),
    (∀ x ∈ T, IsCoreArithmeticExistsPred306 r x) → T.card ≤ B * finrank ℚ E ^ k := ⟨_, _, pp d d2⟩
  refine ⟨B, k, fun E _ _ τ ψ hom nz mem => ?_⟩
  classical
  choose h_eq_hyp_6376 e0 using fun i => (mem_range_map_iff_coeffs_subset (f := τ) (x := ψ i)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact mem i α
  obtain rfl : (fun i => map τ (h_eq_hyp_6376 i)) = ψ := funext e0
  let g : ArtinGaloisNs82 E 1 d := ⟨h_eq_hyp_6376, fun i => (hom i).of_map τ.injective, fun y w => funext fun i => by
    let _ := τ.toAlgebra
    let ρ : AlgebraicClosure E →ₐ[E] ArtinGaloisStruct462 := IsAlgClosed.lift
    refine (map_eq_zero ρ).1 (congrFun (nz (fun i => ρ (y i)) fun i => (eval_map _ _ _).trans ?_) i)
    exact (comp_aeval_apply y ρ _).symm.trans ((congrArg ρ (w i)).trans (map_zero ρ))⟩
  obtain ⟨r, mvpoly_poly_tot_deg_exists_lem_18⟩ : ∃ r : AbelianHeightsNs180 E d, r.arithmeticAction = g.arithmeticAction := ⟨⟨h_eq_hyp_6376 0, h_eq_hyp_6376 1, g.hom 0, g.hom 1, fun v core_arithmetic_eq_lem_15176 => by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact core_arithmetic_eq_lem_15176 (g.matrix_linear_eq_zero_lem_812 v (Fin.forall_fin_two.2 h))⟩, funext fun v => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)⟩
  have fin : {x | IsCoreArithmeticExistsPred306 r x}.Finite := by
    by_contra inf
    obtain ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq inf (B * finrank ℚ E ^ k + 1)
    have := pp E r T fun x hx => a hx
    omega
  refine ⟨insert ![1, 0] (fin.toFinset.image fun x => ![τ (mvpolyPolyMatrixDef_112 x 1), -τ (mvpolyPolyMatrixDef_112 x 0)]),
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans
      (pp E r _ fun x hx => fin.mem_toFinset.1 hx))), fun c hc => ?_, fun s hs ⟨G, e, k, hG, MatrixLinearNs1222, mono, z⟩ => ?_⟩
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · simp
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
      cases x <;> simp [mvpolyPolyMatrixDef_112]
  choose s₀ e1 using hs
  obtain rfl : τ ∘ s₀ = s := funext e1
  rcases eq_or_ne s₀ 0 with rfl | s0
  · exact ⟨_, Finset.mem_insert_self _ _, by simp⟩
  obtain ⟨x, a, a0, rfl⟩ := mvpoly_poly_ne_zero_lem_26 s0
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 (?_ : IsCoreArithmeticExistsPred306 r x))), by
    simp [Fin.sum_univ_two]; ring⟩
  choose p c c0 hp using fun n => mvpoly_poly_ne_zero_lem_26 ((g.abs_le_lem_10 n).polynomial_rings_ne_zero_lem_482 (right_ne_zero_of_smul s0))
  obtain ⟨i, j, lt, q⟩ := (abs_eq_zero_of_mvpoly_poly_lem_20 τ hG MatrixLinearNs1222).exists_lt_map_eq_of_forall_mem (f := fun i => p (k i)) fun i => by
    have := (congrArg (fun v : Fin 2 → ArtinGaloisStruct462 => eval v G) ((polynomial_rings_eq_lem_5626 g τ (k i) (a • mvpolyPolyMatrixDef_112 x)).trans
      ((congrArg (τ ∘ ·) ((g.abs_eq_lem_86 _ _).symm.trans (((g.abs_le_lem_10 _).convex_measure_eq_lem_5700 _ _).trans
        ((congrArg _ (hp _)).trans (smul_smul _ _ _))))).trans (polynomial_rings_eq_lem_5830 τ _ _)))).symm.trans (z i)
    exact (mul_eq_zero.1 ((matrix_linear_eq_lem_136 hG _ _).symm.trans this)).resolve_left
      (pow_ne_zero _ ((map_ne_zero τ).2 (mul_ne_zero (pow_ne_zero _ a0) (c0 _))))
  refine ⟨k i, k j, mono lt, c (k j) / c (k i), div_ne_zero (c0 _) (c0 _), ?_⟩
  have w : ∀ n, r.arithmeticAction^[n] (mvpolyPolyMatrixDef_112 x) = c n • mvpolyPolyMatrixDef_112 (p n) := fun n => by
    rw [mvpoly_poly_tot_deg_exists_lem_18]; exact (g.abs_eq_lem_86 _ _).symm.trans (hp n)
  rw [w, w, show p (k i) = p (k j) from q, smul_smul, div_mul_cancel₀ _ (c0 _)]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_336 {δ m N b l : ℕ} (F : ArtinGaloisNs82 L 2 δ) {ι : Fin 3 → MatrixLinearNs2040 L 1} (hι : ∀ i, (ι i).IsHomogeneous m)
    {Y : Set (ArtinGaloisStruct14 L 1)} (gen : GeneralPosition N Y) (convexMeasureDef_642 : 0 < l)
    (pre : ∀ t ∈ Y, IsConvexMeasureExistsPred2 ι t ≠ 0 ∧ ∃ (a p : ℕ) (c : L), 0 < p ∧ F.arithmeticAction^[a + p] (IsConvexMeasureExistsPred2 ι t) = c • F.arithmeticAction^[a] (IsConvexMeasureExistsPred2 ι t))
    {R : Finset I} {P : I → MvPolynomial MatrixLinearNs848 L} (hP : ∀ i ∈ R, ∃ e : ℕ × ℕ, e.1 ≤ b ∧ PolynomialRingsNs2090 (P i) e)
    {ψ : (Fin 2 → L) → Fin 2 → L} (fwd : ∀ y s, MatrixLinearNs2716 R P y s → MatrixLinearNs2716 R P (F.arithmeticAction^[l] y) (ψ s))
    (base : ∀ y s, (∀ s, MatrixLinearNs2716 R P (F.arithmeticAction^[l] y) s) → MatrixLinearNs2716 R P y s) {A : Fin 2 → MvPolynomial MatrixLinearNs848 L} {e : ℕ × ℕ}
    (hA : ∀ i, PolynomialRingsNs2090 (A i) e) {T : Finset (Fin 2 → L)} (MatrixLinearNs2180 : ∀ c ∈ T, c ≠ 0)
    (hT : ∀ t ∈ Y, (MatrixLinearNs2716 R P (IsConvexMeasureExistsPred2 ι t) fun i => eval (Sum.elim (IsConvexMeasureExistsPred2 ι t) t) (A i)) ∧
      ((CombinatoricsGraphNs544 ψ fun i => eval (Sum.elim (IsConvexMeasureExistsPred2 ι t) t) (A i)) → ∃ c ∈ T, ∑ i, c i * eval (Sum.elim (IsConvexMeasureExistsPred2 ι t) t) (A i) = 0))
    (matrix_linear_mem_of_mvpoly_poly_lem_134 : b * m + T.card * (e.1 * m + e.2) ≤ N) : (∀ t s, MatrixLinearNs2716 R P (IsConvexMeasureExistsPred2 ι t) s) ∨
      ∃ c : Fin 2 → L, c ≠ 0 ∧ ∀ t : Fin 2 → L, ∑ i, c i * eval (Sum.elim (IsConvexMeasureExistsPred2 ι t) t) (A i) = 0 := by
  by_contra h
  simp only [MatrixLinearNs2716] at h
  push Not at h
  obtain ⟨⟨t₀, s₀, i₀, r₀, n₀⟩, h⟩ := h
  obtain ⟨e₀, le, h₀⟩ := hP i₀ r₀
  obtain ⟨G, hG, a1⟩ : ∃ G : MatrixLinearNs70 L 1, G.IsHomogeneous (e₀.1 * m + e₀.2 * 0) ∧
      ∀ t, eval t G = eval (Sum.elim (IsConvexMeasureExistsPred2 ι t) s₀) (P i₀) :=
    ⟨_, h₀.polynomial_rings_eq_lem_4 hι fun i => isHomogeneous_C _ (s₀ i), fun t => by simp only [mvpoly_poly_tot_deg_ne_zero_lem_12, eval_C]; rfl⟩
  obtain ⟨H, hH, a2⟩ : ∃ H : (Fin 2 → L) → MatrixLinearNs70 L 1, (∀ c, (H c).IsHomogeneous (e.1 * m + e.2 * 1)) ∧
      ∀ t c, eval t (H c) = ∑ i, c i * eval (Sum.elim (IsConvexMeasureExistsPred2 ι t) t) (A i) :=
    ⟨fun c => ∑ i, C (c i) * bind₁ (Sum.elim ι X) (A i), fun c => IsHomogeneous.sum _ _ _ fun i _ =>
      ((hA i).polynomial_rings_eq_lem_4 hι (isHomogeneous_X L)).C_mul _, fun t c => by
        simp only [map_sum, map_mul, eval_C]
        exact Finset.sum_congr rfl fun i _ => congrArg _ ((mvpoly_poly_tot_deg_ne_zero_lem_12 ι _ _ t).trans
          (congrArg (fun s : Fin 2 → L => eval (Sum.elim (IsConvexMeasureExistsPred2 ι t) s) (A i)) (funext fun _ => eval_X _)))⟩
  refine mul_ne_zero (fun z => n₀ (by rw [← a1, z, map_zero])) (Finset.prod_ne_zero_iff.2 fun c hc z =>
    (h c (MatrixLinearNs2180 c hc)).elim fun t q => q (by rw [← a2, z, map_zero])) (prime_iff_lem_2.1 gen (G * ∏ c ∈ T, H c) _
      (hG.mul (IsHomogeneous.prod T H _ fun c _ => hH c)) ?_ fun t ht => ?_)
  · rw [Finset.sum_const, smul_eq_mul, mul_zero, add_zero, mul_one]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _).trans matrix_linear_mem_of_mvpoly_poly_lem_134
  rw [map_mul, a1, map_prod, mul_eq_zero, or_iff_not_imp_left]
  intro nb
  refine ((hT t ht).2 ?_).elim fun c z => Finset.prod_eq_zero z.1 ((a2 _ _).trans z.2)
  obtain ⟨sumDef_200, a, p, c, p0, convex_measure_exists_lem_240⟩ := pre t ht
  have on := (hT t ht).1
  generalize (fun i => eval (Sum.elim (IsConvexMeasureExistsPred2 ι t) t) (A i)) = s at on ⊢
  generalize IsConvexMeasureExistsPred2 ι t = y at on sumDef_200 convex_measure_exists_lem_240 nb
  have f1 : ∀ k, MatrixLinearNs2716 R P (F.arithmeticAction^[l * k] y) (ψ^[k] s) := fun k => by
    induction k with
    | zero => exact on
    | succ k ih =>
      rw [Function.iterate_succ_apply', mul_add_one, add_comm, Function.iterate_add_apply]
      exact fwd _ _ ih
  have f2 : ∀ k, ¬ ∀ s, MatrixLinearNs2716 R P (F.arithmeticAction^[l * k] y) s := fun k => by
    induction k with
    | zero => exact fun q => nb (q s₀ i₀ r₀)
    | succ k ih =>
      rw [mul_add_one, add_comm, Function.iterate_add_apply]
      exact fun q => ih fun s => base _ s q
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left a convexMeasureDef_642)
  have linear_recurrence_eq_lem_228 := f2 a
  simp only [MatrixLinearNs2716, hi] at linear_recurrence_eq_lem_228
  push Not at linear_recurrence_eq_lem_228
  obtain ⟨s₁, i₁, r₁, n₁⟩ := linear_recurrence_eq_lem_228
  obtain ⟨e₁, -, h₁⟩ := hP i₁ r₁
  have a3 : ∀ s : Fin 2 → L, eval s (bind₁ (Sum.elim (fun j => C (F.arithmeticAction^[a + i] y j)) X) (P i₁)) =
      eval (Sum.elim (F.arithmeticAction^[a + i] y) s) (P i₁) := fun s => (mvpoly_poly_tot_deg_ne_zero_lem_12 _ _ _ s).trans
    (congrArg₂ (fun (u : Fin 3 → L) (v : Fin 2 → L) => eval (Sum.elim u v) (P i₁)) (funext fun _ => eval_C _)
      (funext fun _ => eval_X _))
  refine ⟨_, _, fun k => a + k * p, h₁.polynomial_rings_eq_lem_4 (fun j => isHomogeneous_C _ (F.arithmeticAction^[a + i] y j)) (isHomogeneous_X L),
    fun z => n₁ ((a3 _).symm.trans (by rw [z, map_zero])),
    fun _ _ lt => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt p0) _, fun k => (a3 _).trans ?_⟩
  obtain ⟨c', q⟩ := polynomial_rings_eq_lem_4578 F convex_measure_exists_lem_240 i (l * k)
  have w := f1 (a + k * p) i₁ r₁
  rw [mul_add, hi, ← mul_assoc, q] at w
  exact (mul_eq_zero.1 ((h₁.smul _ _ _).symm.trans w)).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul
    (((F.abs_eq_lem_86 _ _).symm.trans_ne ((F.abs_le_lem_10 _).polynomial_rings_ne_zero_lem_482 sumDef_200)) ∘ q.trans)))

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
