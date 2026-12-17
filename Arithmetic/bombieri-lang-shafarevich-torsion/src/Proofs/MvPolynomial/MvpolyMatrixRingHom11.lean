import Proofs.NumberField.NumberFieldMvpolyMatrix62

namespace AuxNs4304

open AuxNs2092.K Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : AuxNs852 g q m C Γ} {Y' : AuxNs852 g q m' C' Γ}

noncomputable def aux_sym_280.matrixComplexDef_202 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (q₀ : q ≠ 0) (j : V (Fin g) →+ C)
    (aux_sym_1139 : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l, a = aux_sym_5846 l) (exponent : ∀ l, j (q • aux_sym_5846 l) = 0) :
    aux_sym_280 g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  aux_sym_5808 := h
  ne_zero := q₀
  surjective := aux_sym_1139
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨aux_sym_4578 Ω, h.aux_sym_5811, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • aux_sym_5846 l = aux_sym_5846 (16 • l) from (map_nsmul (auxDef_1591 g) 16 l).symm]
      refine (h.complex_eq_lem_402 _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem aux_iff_lem_1584 {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem eval_of_mvpoly_lem_5 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem mvpoly_complex_eq_lem_16 (w : (Fin d → Fin m) → ℂ) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _, fun x => by simp⟩

theorem AuxNs6881 {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) : ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := AuxNs401.complex_sum_lem_15 _ Q h
  exact ⟨w, fun x => by simp⟩

theorem aux_ne_zero_lem_364 (k₀ : k ≠ 0) : aux_sym_608 g k ≠ 0 := by
  unfold aux_sym_608 auxDef_1742
  positivity

namespace AuxNs852

theorem aux_ne_zero_lem_1044 (a : V (Fin g)) : Y.aux_sym_9165 a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.aux_sym_2293.aux_exists_lem_33
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem complex_iff_lem_5 {a b : V (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.aux_sym_9165 a i = c * Y.aux_sym_9165 b i := by
  obtain ⟨f, Λ, h⟩ := Y.aux_sym_2293.aux_exists_lem_33
  obtain ⟨P, hP⟩ := Y.cover.aux_sym_5808.aux_lem_29120
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i => ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem complex_iff_lem_9 {σ : Γ} {a b : V (Fin g)} : Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.aux_sym_9165 a i) = c * Y.aux_sym_9165 b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => aux_ne_zero_lem_1044 a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (complex_iff_lem_5.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def auxDef_4250 (l : auxDef_13180 g k) : V (Fin g) := (16 : ℝ)⁻¹ • aux_decl_185 (aux_sym_608 g k) (aux_sym_6445.up l)

theorem AuxNs1323.aux_sym_9165 {e : SchemeGaloisNs.aux_sym_4014 →+* ℂ} {c : AuxNs5881 g k m} (h : Y.AuxNs1323 e c) (l i) :
    Y.aux_sym_9165 (auxDef_4250 l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (aux_eq_lem_1453 (n := 16) (by decide) _)).trans (h i l)

theorem aux_eq_lem_3113 (k₀ : k ≠ 0) (hq : q ∣ k) {l : auxDef_13180 g k} {x t}
    (h : aux_sym_6445.up l = x + (16 * k * aux_sym_608 g k) • t) :
    Y.cover.map (auxDef_4250 l) = Y.cover.map (((16 * aux_sym_608 g k : ℕ) : ℝ)⁻¹ • aux_sym_5846 x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (aux_sym_608 g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (aux_ne_zero_lem_364 k₀)
  have e : auxDef_4250 l = ((16 * aux_sym_608 g (q * r) : ℕ) : ℝ)⁻¹ • aux_sym_5846 x + r • q • aux_sym_5846 t := by
    rw [auxDef_4250, aux_decl_185, h, aux_sym_6445.aux_lem_8507, show aux_sym_5846 (_ • t) = _ • aux_sym_5846 t from map_nsmul (auxDef_1591 g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem aux_eq_lem_2657 (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * aux_sym_608 g k) • P = 0) :
    ∃ l : auxDef_13180 g k, Y.cover.map (auxDef_4250 l) = P := by
  have M₀ := aux_ne_zero_lem_364 (g := g) k₀
  have := NeZero.mk (show 16 * k * aux_sym_608 g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := aux_sym_6445.aux_sym_27 (m := 16 * k * aux_sym_608 g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show aux_sym_6445.up (0 : auxDef_13180 g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (aux_eq_lem_3113 k₀ hq (x := x) (t := -t) (by rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end AuxNs852

end AuxNs4304
