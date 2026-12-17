module

public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem norm_iff_lem_33 (z : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ z ↔ ‖(z : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [← PadicInt.norm_def, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

private theorem norm_le_lem_208 {z : ℤ_[p]} {k : ℕ}
    (h : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ z) : (p : ℝ) ^ (-(k : ℤ)) ≤ ‖(z : ℚ_[p])‖ := by
  rw [norm_iff_lem_33, ← PadicInt.norm_def] at h
  rw [← PadicInt.norm_def, ← not_lt, PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one]
  convert h using 3
  push_cast
  ring

private def weierstrassDef_43 (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∃ x y : ℤ_[p], weierstrassDef_12 W x y ∧ x ∈ A ∧ ∃ h, P = .some (x : ℚ_[p]) (y : ℚ_[p]) h}

private theorem exists_of_weierstrass_lem_3 {W : WeierstrassCurve ℤ_[p]}
    (hW : AuxNs631 W 1 1 1 1 1) {x y : ℤ_[p]} (hc : weierstrassDef_12 W x y)
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    weierstrassDef_12 W x (-y - W.a₁ * x - W.a₃) ∧ ∃ h',
      -(.some (x : ℚ_[p]) (y : ℚ_[p]) h : (W.baseChange ℚ_[p]).toAffine.Point) =
        .some (x : ℚ_[p]) ((-y - W.a₁ * x - W.a₃ : ℤ_[p]) : ℚ_[p]) h' := by
  obtain ⟨ha₁, -, ha₃, -, -⟩ := hW
  rw [pow_one] at ha₁ ha₃
  have hy : (W.baseChange ℚ_[p]).toAffine.negY x y = ((-y - W.a₁ * x - W.a₃ : ℤ_[p]) : ℚ_[p]) := by
    simp [Affine.negY, PadicInt.algebraMap_apply]
  refine ⟨⟨(Affine.equation_neg x y).2 hc.1, hc.2.1,
    ((dvd_neg.2 hc.2.2).sub (dvd_mul_of_dvd_left ha₁ _)).sub ha₃⟩,
    hy ▸ (Affine.nonsingular_neg _ _).2 h, ?_⟩
  rw [Affine.Point.neg_some]
  congr 1

open Classical in
theorem aux_lem_4900 : auxDef_12260 := by
  intro h_step_32847 h_step_51424 h_step_18801 p _ W m hW ⟨S, T, hS, hT, hcov, hlen⟩
  have hsub : nonsingularPoints_2 W ⊆ AddSubgroup.closure (nonsingularPoints_2 W) :=
    AddSubgroup.subset_closure
  have hr (k : ℕ) : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hlt {x y : ℤ_[p]} (hc : weierstrassDef_12 W x y) : ‖(x : ℚ_[p])‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd x).2 hc.2.1
  refine (h_step_32847 _ (AddSubgroup.closure (nonsingularPoints_2 W)) (S.map (weierstrassDef_43 W))
    (T.map (weierstrassDef_43 W)) ?_ ?_ ?_).imp_right fun h ↦ h.trans ?_
  · simp only [List.mem_map]
    rintro _ ⟨A, hA, rfl⟩ _ ⟨x₁, y₁, hc₁, hx₁, h₁, rfl⟩ _ ⟨x₂, y₂, hc₂, hx₂, h₂, rfl⟩
    obtain ⟨h_step_22416, h₂', he⟩ := exists_of_weierstrass_lem_3 hW hc₂ h₂
    obtain ⟨k, hD, hN⟩ := hS A hA _ _ _ _ hc₁ h_step_22416 hx₁ hx₂
    rw [sub_eq_add_neg, he]
    refine hsub (h_step_18801 p W _ _ _ _ h₁ h₂' _ hW (hlt hc₁) (hlt hc₂) (hr k) (Or.inr ⟨?_, ?_⟩))
    · exact_mod_cast (norm_iff_lem_33 _ k).1 hD
    · exact_mod_cast norm_le_lem_208 hN
  · simp only [List.mem_map]
    rintro _ ⟨B, hB, rfl⟩ _ ⟨x₁, y₁, hc₁, hx₁, h₁, rfl⟩ _ ⟨x₂, y₂, hc₂, hx₂, h₂, rfl⟩
    obtain ⟨k, hk⟩ := hT B hB
    obtain ⟨-, h₂', he⟩ := exists_of_weierstrass_lem_3 hW hc₂ h₂
    have hx : ‖(x₁ : ℚ_[p]) - x₂‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      exact_mod_cast (norm_iff_lem_33 _ k).1 (dvd_sub (hk x₁ y₁ hc₁ hx₁).1 (hk x₂ y₂ hc₂ hx₂).1)
    by_cases hy : (p : ℤ_[p]) ^ (k + 1) ∣ y₁ - y₂
    · left
      have hy' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := fun h =>
        (hk x₂ y₂ hc₂ hx₂).2 (by convert dvd_sub h hy using 1; ring)
      rw [sub_eq_add_neg, he]
      refine hsub (h_step_18801 p W _ _ _ _ h₁ h₂' _ hW (hlt hc₁) (hlt hc₂) (hr k) (Or.inl ⟨hx, ?_⟩))
      exact_mod_cast norm_le_lem_208 hy'
    · right
      refine hsub (h_step_18801 p W _ _ _ _ h₁ h₂ _ hW (hlt hc₁) (hlt hc₂) (hr k) (Or.inl ⟨hx, ?_⟩))
      exact_mod_cast norm_le_lem_208 hy
  · intro g
    by_cases hg : g ∈ nonsingularPoints_2 W
    · exact Or.inl (hsub hg)
    right
    obtain _ | ⟨x, y, h⟩ := g
    · exact absurd (mem_of_weierstrass_lem_2 W) hg
    rw [iff_of_weierstrass_lem_3, not_not] at hg
    obtain ⟨hx, hy⟩ := h_step_51424 p W x y hW h.1 hg
    obtain ⟨x, rfl⟩ : ∃ x' : ℤ_[p], (x' : ℚ_[p]) = x := ⟨⟨x, hx.le⟩, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : ℤ_[p], (y' : ℚ_[p]) = y := ⟨⟨y, hy.le⟩, rfl⟩
    have hc : weierstrassDef_12 W x y :=
      ⟨(Affine.map_equation W (f := algebraMap ℤ_[p] ℚ_[p])
        (fun a b hab => Subtype.ext (by simpa [PadicInt.algebraMap_apply] using hab)) x y).1 h.1,
        (PadicInt.norm_lt_one_iff_dvd x).1 hx, (PadicInt.norm_lt_one_iff_dvd y).1 hy⟩
    exact (hcov x y hc).imp (fun ⟨A, hA, hxA⟩ => ⟨_, List.mem_map_of_mem hA, x, y, hc, hxA, h, rfl⟩)
      fun ⟨B, hB, hxB⟩ => ⟨_, List.mem_map_of_mem hB, x, y, hc, hxB, h, rfl⟩
  · simp only [List.length_map]
    omega

end AuxNs3019
