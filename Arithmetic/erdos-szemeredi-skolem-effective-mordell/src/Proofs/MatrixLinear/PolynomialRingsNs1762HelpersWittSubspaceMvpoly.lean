module
public import Proofs.PolynomialRings.PolynomialRingsNs1762LocAbelianHeights36

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped Nat

section Helpers
variable {ι : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem matrix_linear_mem_of_mvpoly_poly_lem_156 {Λ : Type} [Field Λ] {I : Ideal (MvPolynomial ι Λ)} {n : ℕ} (hn : (n : Λ) ≠ 0)
    {y : MvPolynomial ι Λ} (hy : n • y ∈ I) : y ∈ I := by
  have hC : (n : MvPolynomial ι Λ) = C (n : Λ) := (map_natCast C n).symm
  have h : y = C (n : Λ)⁻¹ * (n • y) := by
    rw [nsmul_eq_mul, hC, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [h]
  exact I.mul_mem_left _ hy

theorem matrix_linear_eq_of_mvpoly_poly_lem_518 {K : Type} [Field K] [CharZero K] (w : ι → K) (F : MvPolynomial ι ℤ) :
    aeval w (mvpolyPolyIdealDef_42 ℚ F) = aeval w F := by
  rw [mvpolyPolyIdealDef_42, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]

theorem ideal_eq_of_mvpoly_poly_lem_6 (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ) :
    (Ideal.span (Set.range f)).map (mvpolyPolyIdealDef_42 Λ) = mvpolyPolyIdealDef_16 Λ f := by
  rw [Ideal.map_span, mvpolyPolyIdealDef_16, ← Set.range_comp]
  rfl

theorem matrix_linear_eq_of_mvpoly_poly_lem_272 {Λ κ : Type} [Field Λ] (I : Ideal (MvPolynomial ι ℤ)) (f : κ → MvPolynomial ι ℤ)
    (N : ℕ) (hf : ∀ j, f j ∈ I) (hI : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f))
    (hN : (N : Λ) ≠ 0) : I.map (mvpolyPolyIdealDef_42 Λ) = mvpolyPolyIdealDef_16 Λ f := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    obtain ⟨a, ha⟩ := hI F hF
    have h := Ideal.mem_map_of_mem (mvpolyPolyIdealDef_42 Λ) ha
    rw [ideal_eq_of_mvpoly_poly_lem_6, map_nsmul] at h
    exact Ideal.mem_comap.mpr (matrix_linear_mem_of_mvpoly_poly_lem_156 (by rw [Nat.cast_pow]; exact pow_ne_zero a hN) h)
  · rw [← ideal_eq_of_mvpoly_poly_lem_6]
    exact Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf))

theorem mvpoly_poly_exists_lem_260 (F : MvPolynomial ι ℚ) :
    ∃ (d : ℕ) (F' : MvPolynomial ι ℤ), 0 < d ∧ mvpolyPolyIdealDef_42 ℚ F' = (d : MvPolynomial ι ℚ) * F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m q =>
    refine ⟨q.den, monomial m q.num, q.den_pos, ?_⟩
    rw [mvpolyPolyIdealDef_42, map_monomial, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), C_mul_monomial]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add F₁ F₂ h₁ h₂ =>
    obtain ⟨d₁, F₁', hd₁, e₁⟩ := h₁
    obtain ⟨d₂, F₂', hd₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, (d₂ : MvPolynomial ι ℤ) * F₁' + (d₁ : MvPolynomial ι ℤ) * F₂', Nat.mul_pos hd₁ hd₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

theorem mvpoly_poly_eq_lem_172 {K : Type} [Field K] [CharZero K] (w : ι → K) :
    RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) = (primePrimeDef w).map (mvpolyPolyIdealDef_42 ℚ) := by
  apply le_antisymm
  · intro F hF
    obtain ⟨d, F', hd, e⟩ := mvpoly_poly_exists_lem_260 F
    have hF' : F' ∈ primePrimeDef w := by
      refine RingHom.mem_ker.mpr ?_
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_518, e, map_mul, RingHom.mem_ker.mp hF, mul_zero]
    have h := Ideal.mem_map_of_mem (mvpolyPolyIdealDef_42 ℚ) hF'
    rw [e, ← nsmul_eq_mul] at h
    exact matrix_linear_mem_of_mvpoly_poly_lem_156 (Nat.cast_ne_zero.mpr hd.ne') h
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_518]
    exact RingHom.mem_ker.mp hF

theorem ideal_eq_of_mvpoly_poly_lem_26 (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ)
    (h₀ : MvPolynomial ι ℤ) :
    mvpolyPolyIdealDef_16 Λ (Sum.elim f fun _ : Unit => h₀) = mvpolyPolyIdealDef_16 Λ f ⊔ Ideal.span {mvpolyPolyIdealDef_42 Λ h₀} := by
  have e : (fun j => mvpolyPolyIdealDef_42 Λ (Sum.elim f (fun _ : Unit => h₀) j)) =
      Sum.elim (fun j => mvpolyPolyIdealDef_42 Λ (f j)) (fun _ : Unit => mvpolyPolyIdealDef_42 Λ h₀) := by
    funext j
    cases j <;> rfl
  unfold mvpolyPolyIdealDef_16
  rw [e, Set.Sum.elim_range, Set.range_const, Ideal.span_union]

theorem ideal_mem_of_mvpoly_poly_lem_44 {k : Type} [Field k] (A : Ideal (MvPolynomial ι k)) (U H : MvPolynomial ι k) (ω : k)
    (c : Polynomial k) (hA : ∀ x, H * x ∈ A → x ∈ A) (hcU : Polynomial.aeval U c ∈ A) (h_poly_hyp_82 : c.IsRoot ω)
    (hc' : (Polynomial.derivative c).eval ω ≠ 0) (x : MvPolynomial ι k)
    (hx : H * x ∈ A ⊔ Ideal.span {U - C ω}) : x ∈ A ⊔ Ideal.span {U - C ω} := by
  obtain ⟨r, rfl⟩ : ∃ r, (Polynomial.X - Polynomial.C ω) * r = c :=
    ⟨_, Polynomial.mul_divByMonic_eq_iff_isRoot.mpr h_poly_hyp_82⟩
  have h_ne_zero_hyp_1256 : r.eval ω ≠ 0 := by simpa [Polynomial.derivative_mul] using hc'
  have h_poly_hyp_18 : Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) = (U - C ω) * Polynomial.aeval U r := by
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hdiff : Polynomial.aeval U r - C (r.eval ω) ∈ Ideal.span {U - C ω} := by
    rw [Ideal.mem_span_singleton]
    have h := map_dvd (Polynomial.aeval U) (Polynomial.X_sub_C_dvd_sub_C_eval (a := ω) (p := r))
    simpa [MvPolynomial.algebraMap_eq] using h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hxr : x * Polynomial.aeval U r ∈ A := by
    apply hA
    have e : H * (x * Polynomial.aeval U r) =
        a * Polynomial.aeval U r + y * Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) := by
      linear_combination (-(Polynomial.aeval U r)) * hab - y * h_poly_hyp_18
    rw [e]
    exact A.add_mem (A.mul_mem_right _ ha) (A.mul_mem_left _ hcU)
  have h_eq_hyp_1326 : C (r.eval ω) * x ∈ A ⊔ Ideal.span {U - C ω} := by
    have e : C (r.eval ω) * x = x * Polynomial.aeval U r - x * (Polynomial.aeval U r - C (r.eval ω)) := by
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left hxr) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hdiff))
  have e : x = C (r.eval ω)⁻¹ * (C (r.eval ω) * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h_ne_zero_hyp_1256, map_one, one_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ h_eq_hyp_1326

end Helpers

theorem matrix_linear_prop_of_mvpoly_poly_lem_104 (G : ℕ → ℕ) (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs100 G) (hR : CoreArithmeticNs58 G) (E : ArtinGaloisNs758) (g s : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.ConvexMeasureNs1988 g w) (hs : G g + g + 2 ≤ s) (c : Polynomial ℤ)
    (hc : Polynomial.aeval (aeval w u) c = 0) (h₀ h' : MvPolynomial ι ℤ) (hh₀ : Bounded2 s h₀) (hh' : Bounded2 s h')
    (hreg : ∀ x : MvPolynomial ι ℚ, mvpolyPolyIdealDef_42 ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvpolyPolyIdealDef_42 ℚ h₀} →
      x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvpolyPolyIdealDef_42 ℚ h₀})
    (k : Type) [Field k] (ω : k) (hk : ((G s)! : k) ≠ 0) (h_poly_hyp_82 : Polynomial.aeval ω c = 0)
    (hc' : Polynomial.aeval ω (Polynomial.derivative c) ≠ 0) (x : MvPolynomial ι k)
    (hx : mvpolyPolyIdealDef_42 k h' * x ∈ abs_le_lem_6 w u ω ⊔ Ideal.span {mvpolyPolyIdealDef_42 k h₀}) :
    x ∈ abs_le_lem_6 w u ω ⊔ Ideal.span {mvpolyPolyIdealDef_42 k h₀} := by
  obtain ⟨f, hf, hgen⟩ := hR E g ι w hw
  have hgs : G g ≤ G s := hG.1 (by omega)
  have h_le_hyp_724 : ((G g)! : k) ≠ 0 := by
    intro h0
    apply hk
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hgs
    rw [hm, Nat.cast_mul, h0, zero_mul]
  have hQ : ((G g)! : ℚ) ≠ 0 := by positivity
  have coreArithmeticDef_482 : RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) = mvpolyPolyIdealDef_16 ℚ f := by
    rw [mvpoly_poly_eq_lem_172, matrix_linear_eq_of_mvpoly_poly_lem_272 _ f _ (fun j => (hf j).1) hgen hQ]
  have mvpolyPolyDef_862 : (primePrimeDef w).map (mvpolyPolyIdealDef_42 k) = mvpolyPolyIdealDef_16 k f :=
    matrix_linear_eq_of_mvpoly_poly_lem_272 _ f _ (fun j => (hf j).1) hgen h_le_hyp_724
  have hcard : Fintype.card ι + Fintype.card (Fin (G g) ⊕ Unit) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hw.2.1
    omega
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ j, Bounded2 s (Sum.elim f (fun _ : Unit => h₀) j) := by
    rintro (j | _)
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hf j).2
    · exact hh₀
  have h_eq_hyp_2630 := hL.2.2.2.2.2.2.1 s ι (Fin (G g) ⊕ Unit) (Sum.elim f fun _ : Unit => h₀) h' hcard supp_coeff_le_of_mvpoly_poly_lem_80 hh'
    (by rw [ideal_eq_of_mvpoly_poly_lem_26, ← coreArithmeticDef_482]; exact hreg) k (isUnit_iff_ne_zero.mpr hk)
  rw [ideal_eq_of_mvpoly_poly_lem_26, ← mvpolyPolyDef_862] at h_eq_hyp_2630
  rw [abs_le_lem_6, sup_right_comm] at hx ⊢
  have hrel : Polynomial.aeval u c ∈ primePrimeDef w :=
    RingHom.mem_ker.mpr (by rw [← Polynomial.aeval_algHom_apply]; exact hc)
  have hcU : Polynomial.aeval (mvpolyPolyIdealDef_42 k u) (c.map (algebraMap ℤ k)) ∈
      (primePrimeDef w).map (mvpolyPolyIdealDef_42 k) ⊔ Ideal.span {mvpolyPolyIdealDef_42 k h₀} := by
    apply Ideal.mem_sup_left
    have e : Polynomial.aeval (mvpolyPolyIdealDef_42 k u) (c.map (algebraMap ℤ k)) = mvpolyPolyIdealDef_42 k (Polynomial.aeval u c) := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext_int _ _
    rw [e]
    exact Ideal.mem_map_of_mem _ hrel
  refine ideal_mem_of_mvpoly_poly_lem_44 _ _ _ ω _ h_eq_hyp_2630 hcU ?_ ?_ x hx
  · show Polynomial.eval ω (c.map (algebraMap ℤ k)) = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact h_poly_hyp_82
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hc'

theorem mvpoly_poly_ideal_mem_lem_6 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (h h' : MvPolynomial ι ℤ)
    (hh : aeval w h ≠ 0)
    (H : ∀ x ∈ matrixLinearDef_1596 w, aeval w h' * x / aeval w h ∈ matrixLinearDef_1596 w → x / aeval w h ∈ matrixLinearDef_1596 w)
    (x : MvPolynomial ι ℚ)
    (hx : mvpolyPolyIdealDef_42 ℚ h' * x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {mvpolyPolyIdealDef_42 ℚ h}) :
    x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {mvpolyPolyIdealDef_42 ℚ h} := by
  have key : ∀ F P : MvPolynomial ι ℚ, F ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {P} ↔
      ∃ y : MvPolynomial ι ℚ, aeval w F = aeval w P * aeval w y := by
    intro F P
    constructor
    · intro hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hF
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨y, ?_⟩
      rw [map_add, RingHom.mem_ker.mp ha, map_mul]
      ring
    · rintro ⟨y, hy⟩
      have e : F = (F - P * y) + P * y := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (RingHom.mem_ker.mpr ?_))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      rw [map_sub, map_mul, hy, sub_self]
  have hrange : ∀ z, z ∈ matrixLinearDef_1596 w ↔ ∃ y : MvPolynomial ι ℚ, aeval w y = z := by
    intro z
    rw [matrixLinearDef_1596, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]
  rw [key] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_518, matrix_linear_eq_of_mvpoly_poly_lem_518] at hy
  have hxr : aeval w x ∈ matrixLinearDef_1596 w := (hrange _).mpr ⟨x, rfl⟩
  have h1 : aeval w h' * aeval w x / aeval w h ∈ matrixLinearDef_1596 w := by
    rw [hy, mul_div_cancel_left₀ _ hh]
    exact (hrange _).mpr ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := (hrange _).mp (H _ hxr h1)
  refine ⟨y', ?_⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_518, hy']
  field_simp

end Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
