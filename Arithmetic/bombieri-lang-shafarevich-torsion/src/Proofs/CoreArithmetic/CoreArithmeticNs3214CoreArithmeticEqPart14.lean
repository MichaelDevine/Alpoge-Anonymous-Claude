import Proofs.TensorLiouville.CoreArithmeticNs3214Det6

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem core_arithmetic_eq_lem_20582 : PolynomialRingsNs32 → IsDetExistsPred36 → IsTensorLiouvilleEqPred62 := by
  intro _ pl n a Z₀ Z Γ₀ Γ Φ p₀ p
  have two : ∀ Γ₀' Γ', IsTensorLiouvilleExistsPred8 a Z₀ Γ₀' → IsTensorLiouvilleExistsPred8 a Z Γ' → IsContDetExistsPred a Γ₀' Γ' Φ → IsContDetExistsPred a Γ₀ Γ Φ := by
    rintro Γ₀' Γ' q₀ q ⟨ρ, h⟩
    have lc : IsLocallyConstant fun x => (Γ (Φ x) / Γ' (Φ x) * (Γ₀' x / Γ₀ x)) ^ (a⁻¹ : ℂ) :=
      (IsLocallyConstant.comp₂ (((pl n a Z Γ' q).2 Γ p).comp_continuous Φ.continuous) ((pl n a Z₀ Γ₀ p₀).2 Γ₀' q₀) fun u v => (u * v) ^ (a⁻¹ : ℂ) :)
    refine ⟨fun x => (Γ (Φ x) / Γ' (Φ x) * (Γ₀' x / Γ₀ x)) ^ (a⁻¹ : ℂ) * ρ x, fun x => ?_⟩
    obtain ⟨e, c₀, c, h₀, h₁, m₀, m, matrix_linear_le_lem_368⟩ := h x
    refine ⟨?_, c₀, c, h₀, h₁, m₀, m, (lc.continuous.continuousAt.mul matrix_linear_le_lem_368).congr (.of_forall fun y => ?_)⟩
    · have z := (p₀.2 x).1
      have z' := (q.2 (Φ x)).1
      rw [mul_pow, Complex.cpow_nat_inv_pow _ p.1.ne']
      calc _ = Γ (Φ x) / Γ' (Φ x) * (ρ x ^ a * Γ₀' x) := by field_simp
        _ = _ := by rw [e, div_mul_cancel₀ _ z']
    · simp only [Pi.mul_apply]
      ring
  refine ⟨fun b => ?_, two⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Z₀.M → ℂ, ∀ x, δ x = (matrix_linear_eq_lem_128 (toP (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x))) (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x)) x))).det := ⟨_, fun _ => rfl⟩
  have ms : ∀ (c : ComplexAnalyticNs64 n Z.M) x, x ∈ (abs_le_of_sum_lem Φ c).source ↔ Φ x ∈ c.source := fun c x => by simp [abs_le_of_sum_lem]
  have nz : ∀ (c : ComplexAnalyticNs64 n Z₀.M) x, IsDiffMemPred c → x ∈ c.source → (matrix_linear_eq_lem_128 (toP c (c x))).det ≠ 0 := fun c x h m z =>
    ((pl n a Z₀ Γ₀ p₀).1 c x h m).2.1 (by rw [detDef_6, z, zero_pow p.1.ne', zero_mul])
  have δ0 : ∀ x, δ x ≠ 0 := fun x => (hδ x).trans_ne (nz _ x (b _) ((ms _ x).2 (mem_chart_source _ _)))
  have key : ∀ (c : ComplexAnalyticNs64 n Z.M) x, IsDiffMemPred (abs_le_of_sum_lem Φ c) → x ∈ (abs_le_of_sum_lem Φ c).source → (matrix_linear_eq_lem_128 (toP (abs_le_of_sum_lem Φ c) (abs_le_of_sum_lem Φ c x))).det = δ x * (matrix_linear_eq_lem_128 (toP c (c (Φ x)))).det := fun c x h m => by
    have e : (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x)) ∘ (abs_le_of_sum_lem Φ c).symm : E n → E n) = chartAt (E n) (Φ x) ∘ c.symm := funext fun y => by simp [abs_le_of_sum_lem]
    have e' : mvpoly_poly_eq_lem_4 (abs_le_of_sum_lem Φ c) (abs_le_of_sum_lem Φ (chartAt (E n) (Φ x))) (abs_le_of_sum_lem Φ c x) = toP c (c (Φ x)) := by
      rw [toP, c.left_inv ((ms c x).1 m), mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, e]
      rfl
    rw [(((pl n a Z₀ Γ₀ p₀).1 _ x h m).2.2.1 _ (b (Φ x)) ((ms _ x).2 (mem_chart_source _ _))).1, ← hδ, e']
  refine two (fun x => Γ (Φ x) / δ x ^ a) Γ ⟨p.1, fun x => ⟨div_ne_zero (p.2 _).1 (pow_ne_zero _ (δ0 x)), _, b (Φ x), (ms _ x).2 (mem_chart_source _ _), ?_⟩⟩ p
    ⟨δ, fun x => ⟨mul_div_cancel₀ _ (pow_ne_zero _ (δ0 x)), _, _, b (Φ x), Z.artin_galois_prop_lem_1672 (Φ x), (ms _ x).2 (mem_chart_source _ _), mem_chart_source _ _, ?_⟩⟩
  · have h := b (Φ x)
    have ho := ((pl n a Z Γ p).1 _ (Φ x) (Z.artin_galois_prop_lem_1672 (Φ x)) (mem_chart_source _ _)).1
    have m := (ms _ x).2 (mem_chart_source (E n) (Φ x))
    generalize chartAt (E n) (Φ x) = c at h ho m
    have e : ∀ᶠ y in 𝓝 (abs_le_of_sum_lem Φ c x), detDef_6 a (fun x => Γ (Φ x) / δ x ^ a) (abs_le_of_sum_lem Φ c) y = detDef_6 a Γ c y :=
      mem_of_superset ((abs_le_of_sum_lem Φ c).open_target.mem_nhds ((abs_le_of_sum_lem Φ c).map_source m)) fun y w => by
        obtain ⟨x', m', rfl⟩ := (abs_le_of_sum_lem Φ c).surjOn w
        have z := pow_ne_zero a (δ0 x')
        show detDef_6 a _ (abs_le_of_sum_lem Φ c) (abs_le_of_sum_lem Φ c x') = detDef_6 a Γ c (c (Φ x'))
        rw [detDef_6, detDef_6, key c x' h m', (abs_le_of_sum_lem Φ c).left_inv m', c.left_inv ((ms c x').1 m'), mul_pow]
        field_simp
    exact (e.eventually_nhds.and ho).mono fun y w => w.2.congr_of_eventuallyEq w.1
  refine (continuousAt_const (y := (1 : ℂ))).congr (mem_of_superset ((abs_le_of_sum_lem Φ _).open_source.mem_nhds ((ms _ x).2 (mem_chart_source (E n) (Φ x)))) fun y w => ?_)
  exact ((div_eq_one_iff_eq (nz _ y (b _) w)).2 ((mul_comm _ _).trans (key _ y (b _) w).symm)).symm
end ProjectiveVarieties.CoreArithmeticNs3214
