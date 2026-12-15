import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearNs2206
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' ρ v : Fin l → ℤ} {Λ : ArtinGaloisFramesNs l}

abbrev InjTypeclass (l : ℕ) := Module.End ℤ (Fin l → ℤ)
def norm_le_lem_972 (v ν : Fin l → ℤ) : InjTypeclass l where
  toFun w := w - (w ⬝ᵥ ν) • v
  map_add' a b := by rw [add_dotProduct, add_smul]; abel
  map_smul' c a := by rw [smul_dotProduct, RingHom.id_apply, smul_sub, smul_assoc]
theorem core_arithmetic_eq_lem_6166 (v ν w : Fin l → ℤ) : norm_le_lem_972 v ν w = w - (w ⬝ᵥ ν) • v := rfl
theorem core_arithmetic_eq_lem_22156 (v ν w μ : Fin l → ℤ) : norm_le_lem_972 v ν w ⬝ᵥ μ = w ⬝ᵥ μ - w ⬝ᵥ ν * v ⬝ᵥ μ := by rw [core_arithmetic_eq_lem_6166, sub_dotProduct, smul_dotProduct, smul_eq_mul]
theorem MatrixLinearNs510.core_arithmetic_le_lem_14 (c : MatrixLinearNs510 H i j m ν) (w) : norm_le_lem_972 (H.wt i) ν (norm_le_lem_972 (H.wt i) ν w) = w := by
  rw [core_arithmetic_eq_lem_6166 _ _ (norm_le_lem_972 _ _ _), core_arithmetic_eq_lem_22156, c.two, core_arithmetic_eq_lem_6166]; module
theorem MatrixLinearNs510.core_arithmetic_eq_lem_498 (c : MatrixLinearNs510 H i j m ν) : norm_le_lem_972 (H.wt i) ν * norm_le_lem_972 (H.wt i) ν = 1 := LinearMap.ext c.core_arithmetic_le_lem_14
theorem MatrixLinearNs510.sum_le_lem_556 (c : MatrixLinearNs510 H i j m ν) : norm_le_lem_972 (H.wt i) ν (H.wt i) = -H.wt i := by rw [core_arithmetic_eq_lem_6166, c.two]; module
theorem MatrixLinearNs510.symm (c : MatrixLinearNs510 H i j m ν) : MatrixLinearNs510 H j i m (-ν) :=
  ⟨(add_comm _ _).trans c.matrix_linear_eq_lem_3368, c.ne, by rw [dotProduct_neg, c.core_arithmetic_eq_lem_9840, neg_neg], by
    rw [← neg_sub, smul_neg, c.matrix_linear_le_of_matrix_lem_2, ← smul_neg, diagonal_neg]; simp only [dotProduct_neg],
    fun a => by have := c.IsMvpolyPolyCardExistsPred10 a; rw [dotProduct_neg]; omega, fun k => by
      simp only [dotProduct_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, c.form, neg_sq, c.mvpoly_poly_eq_lem_14, Pi.neg_apply]⟩
theorem MatrixLinearNs510.matrixLinearDef_666 (c : MatrixLinearNs510 H i j m ν) : norm_le_lem_972 (H.wt j) (-ν) = norm_le_lem_972 (H.wt i) ν := LinearMap.ext fun w => by
  rw [core_arithmetic_eq_lem_6166, core_arithmetic_eq_lem_6166, c.mvpoly_poly_eq_lem_14, dotProduct_neg, neg_smul_neg]
theorem core_arithmetic_mem_lem_448 {M : CoreArithmeticNs1920 n R} (h : M ∈ PolynomialRingsNs1658 H R {v}) {b} (e : M *ᵥ Pi.single b 1 ≠ 0) : H.wt b + v ∈ Set.range H.wt := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 e
  exact ⟨a, by_contra fun f => ha (by simpa using h a b fun g => f (sub_eq_iff_eq_add'.1 g))⟩
variable (H Λ ρ) in
def MatrixLinearProductsNs (v : Fin l → ℤ) : Prop := v ∈ Set.range H.wt ∧ v ∈ Λ ∧ 0 < v ⬝ᵥ ρ
variable (H Λ ρ) in
def IsSubmoduleLePred22 (v : Fin l → ℤ) : Prop := MatrixLinearProductsNs H ρ Λ v ∧ ∀ a b, MatrixLinearProductsNs H ρ Λ a → MatrixLinearProductsNs H ρ Λ b → v ≠ a + b
variable (H) in
def IsAbsExistsPred146 (p : (Fin l → ℤ) → Prop) : Set (InjTypeclass l) := {ω | ∃ i j m ν, MatrixLinearNs510 H i j m ν ∧ p (H.wt i) ∧ ω = norm_le_lem_972 (H.wt i) ν}
variable (H Λ) in
def coreArithmeticDef_392 : Submonoid (InjTypeclass l) := .closure (IsAbsExistsPred146 H (· ∈ Λ))
theorem core_arithmetic_le_lem_3198 (c : MatrixLinearNs510 H i j m ν) (h : H.wt i ∈ Λ) : norm_le_lem_972 (H.wt i) ν ∈ coreArithmeticDef_392 H Λ := Submonoid.subset_closure ⟨i, j, m, ν, c, h, rfl⟩
theorem core_arithmetic_le_lem_4800 : coreArithmeticDef_392 H Λ ≤ MatrixLinearNs2386 (coreArithmeticDef_392 H Λ) := Submonoid.closure_le.2 (by rintro _ ⟨i, j, m, ν, c, h, rfl⟩; exact ⟨_, core_arithmetic_le_lem_3198 c h, c.core_arithmetic_eq_lem_498, c.core_arithmetic_eq_lem_498⟩)
theorem MatrixLinearProductsNs.core_arithmetic_eq_lem_174 (h : MatrixLinearProductsNs H ρ Λ v) (h' : MatrixLinearProductsNs H ρ Λ (-v)) : False := by
  have := h.2.2; have := h'.2.2; rw [neg_dotProduct] at this; omega
theorem MatrixLinearProductsNs.matrix_linear_ne_zero_of_matrix_lem_2 (h : MatrixLinearProductsNs H ρ Λ v) : v ≠ 0 := fun e => by simpa [e] using h.2.2
theorem core_arithmetic_prop_lem_1622 {p : (Fin l → ℤ) → Prop} (h : ∀ v, MatrixLinearProductsNs H ρ Λ v → (∀ w, MatrixLinearProductsNs H ρ Λ w → w ⬝ᵥ ρ < v ⬝ᵥ ρ → p w) → p v)
    (core_arithmetic_eq_lem_15176 : MatrixLinearProductsNs H ρ Λ v) : p v := by
  induction e : (v ⬝ᵥ ρ).toNat using Nat.strong_induction_on generalizing v with
  | _ k ih => exact h v core_arithmetic_eq_lem_15176 fun w a b => ih _ (by have := a.2.2; omega) a rfl
theorem cone_2 (h : ∀ a, IsSubmoduleLePred22 H ρ Λ a → a ⬝ᵥ ν ≤ 0) (core_arithmetic_eq_lem_15176 : MatrixLinearProductsNs H ρ Λ v) : v ⬝ᵥ ν ≤ 0 :=
  core_arithmetic_prop_lem_1622 (p := fun v => v ⬝ᵥ ν ≤ 0) (fun v a ih => by_contra fun e => e (h v ⟨a, by
    rintro b c d f rfl
    have := d.2.2; have := f.2.2; have := ih b d; have := ih c f
    rw [add_dotProduct] at *
    omega⟩)) core_arithmetic_eq_lem_15176

variable (σ : Std H) {ω : InjTypeclass l}
include σ
theorem Std.sum_eq_of_mvpoly_poly_lem (c : MatrixLinearNs510 H i j m ν) (core_arithmetic_eq_lem_15176 : v ∈ Set.range H.wt) (h : 0 < v ⬝ᵥ ν) :
    v - H.wt i ∈ Set.range H.wt ∧ norm_le_lem_972 (H.wt i) ν v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := core_arithmetic_eq_lem_15176
  have m0 : (m / 2 : ℝ) ≠ 0 := by simpa using c.ne
  have s := matrix_linear_mem_lem_176 (H := H) (R := ℝ) (ν := ν) b
  have mvpoly_poly_eq_lem_1986 := c.matrix_linear_exists_lem_284 σ.core_arithmetic_exists_lem_1106 (μ := m / 2) (by ring) s
  have polynomial_rings_eq_lem_4406 := c.matrix_linear_exists_lem_284 σ.core_arithmetic_exists_lem_1106 (μ := m / 2) (by ring) (matrix_linear_mem_lem_188 s c.core_arithmetic_eq_lem_9840)
  rw [c.z (matrix_linear_mem_lem_188 s c.two) (by omega), mulVec_zero, zero_add] at mvpoly_poly_eq_lem_1986
  have e := matrix_linear_eq_zero_lem_1540 (H := H) (R := ℝ) (S := {H.wt j}) rfl
  have n1 : ad H.L ℝ (Pi.single j 1) *ᵥ Pi.single b 1 ≠ 0 := fun f => by
    rw [f, mulVec_zero] at mvpoly_poly_eq_lem_1986
    simpa [m0, h.ne'] using congrFun mvpoly_poly_eq_lem_1986 b
  have polynomial_rings_not_lem_24 := core_arithmetic_mem_lem_448 e n1
  rw [c.mvpoly_poly_eq_lem_14, ← sub_eq_add_neg] at polynomial_rings_not_lem_24
  refine ⟨polynomial_rings_not_lem_24, ?_⟩
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.IsMvpolyPolyCardExistsPred10 b; omega
  · rwa [core_arithmetic_eq_lem_6166, f, one_smul]
  · rw [core_arithmetic_eq_lem_6166, f, two_smul, sub_eq_add_neg, neg_add, ← c.mvpoly_poly_eq_lem_14]
    refine core_arithmetic_mem_lem_448 (matrix_abs_lt_lem_56 e e (by rintro _ rfl _ rfl; rfl)) fun g => ?_
    rw [mvpoly_poly_eq_lem_1986, mulVec_mulVec _ (ad H.L ℝ (Pi.single j 1)) (ad H.L ℝ (Pi.single j 1)), g, f, mulVec_smul, mulVec_zero, ← add_smul,
      eq_comm, smul_eq_zero] at polynomial_rings_eq_lem_4406
    exact polynomial_rings_eq_lem_4406.elim (fun t => m0 (by push_cast at t; linarith)) n1
theorem Std.abs_mem_lem_374 (c : MatrixLinearNs510 H i j m ν) (core_arithmetic_eq_lem_15176 : v ∈ Set.range H.wt) : norm_le_lem_972 (H.wt i) ν v ∈ Set.range H.wt := by
  rcases lt_trichotomy 0 (v ⬝ᵥ ν) with h | h | h
  exacts [(σ.sum_eq_of_mvpoly_poly_lem c core_arithmetic_eq_lem_15176 h).2, by rwa [core_arithmetic_eq_lem_6166, ← h, zero_smul, sub_zero], c.matrixLinearDef_666 ▸ (σ.sum_eq_of_mvpoly_poly_lem c.symm core_arithmetic_eq_lem_15176 (by simpa using h)).2]
theorem Std.core_arithmetic_mem_lem_964 (core_arithmetic_eq_lem_15176 : v ∈ Set.range H.wt) : -v ∈ Set.range H.wt := by
  obtain ⟨b, rfl⟩ := core_arithmetic_eq_lem_15176; exact (σ.matrix_linear_eq_lem_3368 b).imp fun _ h => eq_neg_of_add_eq_zero_right h.1
theorem Std.abs_mem_lem_18 (h : ω ∈ coreArithmeticDef_392 H Λ) : (∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) ∧ ∀ v, ω v - v ∈ Λ := by
  induction h using Submonoid.closure_induction with
  | one => exact ⟨fun _ a => a, fun v => by simp⟩
  | mul a b _ _ ha hb => exact ⟨fun v c => ha.1 _ (hb.1 v c), fun v => by simpa using add_mem (ha.2 (b v)) (hb.2 v)⟩
  | mem a h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    exact ⟨fun _ => σ.abs_mem_lem_374 c, fun v => by rw [core_arithmetic_eq_lem_6166, sub_sub_cancel_left]; exact neg_mem (zsmul_mem h _)⟩
theorem Std.core_arithmetic_mem_lem_1036 (h : ω ∈ coreArithmeticDef_392 H Λ) (core_arithmetic_eq_lem_15176 : v ∈ Λ) : ω v ∈ Λ := by simpa using add_mem ((σ.abs_mem_lem_18 h).2 v) core_arithmetic_eq_lem_15176
theorem Std.core_arithmetic_mem_lem_844 (h : ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) (v) : ω v ⬝ᵥ ν' = v ⬝ᵥ ν := by
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_dotProduct, h _ (σ.base.1 k)]
theorem Std.conj' {ω' : InjTypeclass l} (h : ∀ v ∈ Set.range H.wt, ω v ∈ Set.range H.wt) (h' : ∀ v ∈ Set.range H.wt, ω' v ∈ Set.range H.wt)
    (k : ω' * ω = 1) (c : MatrixLinearNs510 H i j m ν) (c' : MatrixLinearNs510 H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * norm_le_lem_972 (H.wt i) ν = norm_le_lem_972 (H.wt i') ν' * ω := by
  have s : ∀ d, ∀ v ∈ Set.range H.wt, ω v ⬝ᵥ ν' - v ⬝ᵥ ν = d → v - d • H.wt i ∈ Set.range H.wt ∧
      ω (v - d • H.wt i) ⬝ᵥ ν' - (v - d • H.wt i) ⬝ᵥ ν = d := fun d v a b => ⟨by
    have := h' _ (σ.abs_mem_lem_374 c' (h _ (σ.abs_mem_lem_374 c a)))
    rwa [show norm_le_lem_972 (H.wt i') ν' (ω (norm_le_lem_972 (H.wt i) ν v)) = ω (v - d • H.wt i) by
      simp only [core_arithmetic_eq_lem_6166, map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c'.two, ← b, smul_eq_mul]
      module, ← Module.End.mul_apply, k] at this, by simp only [map_sub, map_smul, ← e, sub_dotProduct, smul_dotProduct, c.two, c'.two, smul_eq_mul]; omega⟩
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, core_arithmetic_eq_lem_6166, core_arithmetic_eq_lem_6166, map_sub, map_smul, ← e, σ.core_arithmetic_mem_lem_844 (ω := ω) (ν := ν) (ν' := ν') ?_ v]
  rintro _ ⟨b, rfl⟩
  obtain ⟨a1, a2⟩ := s _ _ ⟨b, rfl⟩ rfl
  obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := s _ _ a1 a2
  obtain ⟨⟨a, polynomial_rings_le_lem_1056⟩, -⟩ := s _ _ a3 polynomial_rings_le_lem_1128
  have := c.IsMvpolyPolyCardExistsPred10 b
  have := c.IsMvpolyPolyCardExistsPred10 a
  simp only [polynomial_rings_le_lem_1056, sub_dotProduct, smul_dotProduct, c.two, smul_eq_mul] at this
  omega
theorem Std.conj (h : ω ∈ coreArithmeticDef_392 H Λ) (c : MatrixLinearNs510 H i j m ν) (c' : MatrixLinearNs510 H i' j' m' ν') (e : H.wt i' = ω (H.wt i)) :
    ω * norm_le_lem_972 (H.wt i) ν = norm_le_lem_972 (H.wt i') ν' * ω :=
  let ⟨_, a, _, b⟩ := core_arithmetic_le_lem_4800 h; σ.conj' (σ.abs_mem_lem_18 h).1 (σ.abs_mem_lem_18 a).1 b c c' e
theorem Std.finrank_exists_of_card_abs_lem (core_arithmetic_eq_lem_15176 : MatrixLinearProductsNs H ρ Λ v) : ∃ i j m ν, MatrixLinearNs510 H i j m ν ∧ IsSubmoduleLePred22 H ρ Λ (H.wt i) ∧ 0 < v ⬝ᵥ ν := by
  obtain ⟨b, rfl⟩ := core_arithmetic_eq_lem_15176.1
  obtain ⟨_, _, μ, d⟩ := σ.matrix_linear_exists_lem_1036 core_arithmetic_eq_lem_15176.matrix_linear_ne_zero_of_matrix_lem_2
  by_contra! e
  refine absurd (d.two ▸ cone_2 (ν := μ) ?_ core_arithmetic_eq_lem_15176) (by norm_num)
  rintro a h
  obtain ⟨i, rfl⟩ := h.1.1
  obtain ⟨j, m, ν, c⟩ := σ.matrix_linear_exists_lem_1036 h.1.matrix_linear_ne_zero_of_matrix_lem_2
  have a1 := c.sum_eq_lem_1672 μ
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, d.sum_eq_lem_1672] at a1
  exact nonpos_of_mul_nonpos_right (a1 ▸ mul_nonpos_of_nonneg_of_nonpos d.nat_deg_exists_lem_2.le (e i j m ν c h)) c.nat_deg_exists_lem_2

variable (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i ⬝ᵥ ρ ≠ 0)
include r
theorem Std.det_eq_lem_342 (core_arithmetic_eq_lem_15176 : v ∈ Set.range H.wt) (h : v ∈ Λ) (h0 : v ≠ 0) : MatrixLinearProductsNs H ρ Λ v ∨ MatrixLinearProductsNs H ρ Λ (-v) := by
  obtain ⟨b, rfl⟩ := core_arithmetic_eq_lem_15176
  exact (r b h0 h).lt_or_gt.symm.imp (fun a => ⟨⟨b, rfl⟩, h, a⟩) fun a => ⟨σ.core_arithmetic_mem_lem_964 ⟨b, rfl⟩, neg_mem h, by simpa using a⟩
theorem Std.core_arithmetic_eq_lem_20584 (h : ω ∈ coreArithmeticDef_392 H Λ) (core_arithmetic_eq_lem_15176 : MatrixLinearProductsNs H ρ Λ v) : MatrixLinearProductsNs H ρ Λ (ω v) ∨ MatrixLinearProductsNs H ρ Λ (-ω v) :=
  σ.det_eq_lem_342 r ((σ.abs_mem_lem_18 h).1 v core_arithmetic_eq_lem_15176.1) (σ.core_arithmetic_mem_lem_1036 h core_arithmetic_eq_lem_15176.2.1) fun e => let ⟨ω', _, _, b⟩ := core_arithmetic_le_lem_4800 h
    core_arithmetic_eq_lem_15176.matrix_linear_ne_zero_of_matrix_lem_2 ((LinearMap.congr_fun b v).symm.trans (by rw [Module.End.mul_apply, e, map_zero]))
theorem Std.core_arithmetic_lt_lem_82 (c : MatrixLinearNs510 H i j m ν) (s : IsSubmoduleLePred22 H ρ Λ (H.wt i)) (core_arithmetic_eq_lem_15176 : MatrixLinearProductsNs H ρ Λ v) (e : v ≠ H.wt i) : MatrixLinearProductsNs H ρ Λ (norm_le_lem_972 (H.wt i) ν v) := by
  refine (σ.core_arithmetic_eq_lem_20584 r (core_arithmetic_le_lem_3198 c s.1.2.1) core_arithmetic_eq_lem_15176).resolve_right fun h => ?_
  have d : 0 < v ⬝ᵥ ν := by
    have := h.2.2
    rw [neg_dotProduct, core_arithmetic_eq_lem_22156] at this
    exact pos_of_mul_pos_left (b := H.wt i ⬝ᵥ ρ) (by have := core_arithmetic_eq_lem_15176.2.2; omega) s.1.2.2.le
  have k := (σ.det_eq_lem_342 r (σ.sum_eq_of_mvpoly_poly_lem c core_arithmetic_eq_lem_15176.1 d).1 (sub_mem core_arithmetic_eq_lem_15176.2.1 s.1.2.1) (sub_ne_zero.2 e)).resolve_right fun k => s.2 _ _ core_arithmetic_eq_lem_15176 k (by abel)
  obtain ⟨b, rfl⟩ := core_arithmetic_eq_lem_15176.1
  obtain f | f : H.wt b ⬝ᵥ ν = 1 ∨ H.wt b ⬝ᵥ ν = 2 := by have := c.IsMvpolyPolyCardExistsPred10 b; omega
  · exact k.core_arithmetic_eq_lem_174 (by rwa [core_arithmetic_eq_lem_6166, f, one_smul] at h)
  · exact s.2 _ _ k h (by rw [core_arithmetic_eq_lem_6166, f]; module)
theorem Std.core_arithmetic_prop_lem_2778 {p : (Fin l → ℤ) → Prop} (hs : ∀ v, IsSubmoduleLePred22 H ρ Λ v → p v) (hr : ∀ i j m ν, MatrixLinearNs510 H i j m ν → IsSubmoduleLePred22 H ρ Λ (H.wt i) →
    ∀ v, MatrixLinearProductsNs H ρ Λ v → p v → p (norm_le_lem_972 (H.wt i) ν v)) (core_arithmetic_eq_lem_15176 : MatrixLinearProductsNs H ρ Λ v) : p v := core_arithmetic_prop_lem_1622 (fun v a ih => by
  obtain ⟨i, j, m, ν, c, s, d⟩ := σ.finrank_exists_of_card_abs_lem a
  by_cases e : v = H.wt i
  · exact hs v (e ▸ s)
  · have := σ.core_arithmetic_lt_lem_82 r c s a e
    exact c.core_arithmetic_le_lem_14 v ▸ hr i j m ν c s _ this (ih _ this (by rw [core_arithmetic_eq_lem_22156]; exact sub_lt_self _ (mul_pos d s.1.2.2)))) core_arithmetic_eq_lem_15176
theorem Std.core_arithmetic_eq_lem_24256 : coreArithmeticDef_392 H Λ = .closure (IsAbsExistsPred146 H (IsSubmoduleLePred22 H ρ Λ)) := by
  refine le_antisymm (Submonoid.closure_le.2 ?_) (Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, s.1.2.1, e⟩)
  have k := fun v => σ.core_arithmetic_prop_lem_2778 r (v := v) (p := fun v => ∀ i j m ν, MatrixLinearNs510 H i j m ν → H.wt i = v → norm_le_lem_972 (H.wt i) ν ∈
      Submonoid.closure (IsAbsExistsPred146 H (IsSubmoduleLePred22 H ρ Λ))) (fun v s i j m ν c e => Submonoid.subset_closure ⟨i, j, m, ν, c, e ▸ s, rfl⟩) (by
    intro i j m ν c s v a ih i' j' m' ν' c' e
    obtain ⟨b, rfl⟩ := a.1
    obtain ⟨_, _, _, d⟩ := σ.matrix_linear_exists_lem_1036 a.matrix_linear_ne_zero_of_matrix_lem_2
    have t : _ ∈ Submonoid.closure (IsAbsExistsPred146 H (IsSubmoduleLePred22 H ρ Λ)) := Submonoid.subset_closure ⟨i, j, m, ν, c, s, rfl⟩
    have := mul_mem (mul_mem t (ih _ _ _ _ d rfl)) t
    rwa [σ.conj (core_arithmetic_le_lem_3198 c s.1.2.1) d c' e, mul_assoc, c.core_arithmetic_eq_lem_498, mul_one] at this)
  rintro _ ⟨i, j, m, ν, c, h, rfl⟩
  exact (σ.det_eq_lem_342 r ⟨i, rfl⟩ h c.polynomial_rings_prop_lem_12).elim (fun a => k _ a _ _ _ _ c rfl) fun a => c.matrixLinearDef_666 ▸ k _ a _ _ _ _ c.symm c.mvpoly_poly_eq_lem_14
theorem Std.matrix_linear_eq_zero_lem_982 {L : List (InjTypeclass l)} (h : ∀ s ∈ L, s ∈ IsAbsExistsPred146 H (IsSubmoduleLePred22 H ρ Λ)) : L.prod ∈ coreArithmeticDef_392 H Λ :=
  σ.core_arithmetic_eq_lem_24256 r ▸ list_prod_mem fun s a => Submonoid.subset_closure (h s a)
theorem Std.convex_measure_eq_lem_6174 (c : MatrixLinearNs510 H i j m ν) (s : IsSubmoduleLePred22 H ρ Λ (H.wt i)) (L : List (InjTypeclass l)) (h : ∀ s ∈ L, s ∈ IsAbsExistsPred146 H (IsSubmoduleLePred22 H ρ Λ))
    (e : MatrixLinearProductsNs H ρ Λ (-L.prod (H.wt i))) :
    ∃ L' : List (InjTypeclass l), (∀ s ∈ L', s ∈ IsAbsExistsPred146 H (IsSubmoduleLePred22 H ρ Λ)) ∧ L'.length < L.length ∧ L'.prod = L.prod * norm_le_lem_972 (H.wt i) ν := by
  induction L with
  | nil => exact (s.1.core_arithmetic_eq_lem_174 e).elim
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    rcases σ.core_arithmetic_eq_lem_20584 r (σ.matrix_linear_eq_zero_lem_982 r h2) s.1 with a | a
    · obtain ⟨i', j', m', ν', c', s', rfl⟩ := h1
      exact ⟨L, h2, by simp, by rw [List.prod_cons, mul_assoc, σ.conj (σ.matrix_linear_eq_zero_lem_982 r h2) c c'
        (by_contra fun f => (σ.core_arithmetic_lt_lem_82 r c' s' a (Ne.symm f)).core_arithmetic_eq_lem_174 e), ← mul_assoc, c'.core_arithmetic_eq_lem_498, one_mul]⟩
    · obtain ⟨L', a1, a2, a3⟩ := ih h2 a
      exact ⟨t :: L', List.forall_mem_cons.2 ⟨h1, a1⟩, by simpa, by simp [a3, mul_assoc]⟩
theorem Std.core_arithmetic_prop_lem_3972 {p : InjTypeclass l → Prop} (h1 : p 1) (hs : ∀ ω ∈ coreArithmeticDef_392 H Λ, ∀ i j m ν, MatrixLinearNs510 H i j m ν → IsSubmoduleLePred22 H ρ Λ (H.wt i) →
    MatrixLinearProductsNs H ρ Λ (ω (H.wt i)) → p ω → p (ω * norm_le_lem_972 (H.wt i) ν)) (h : ω ∈ coreArithmeticDef_392 H Λ) : p ω := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure ((σ.core_arithmetic_eq_lem_24256 r).le h)
  clear h
  induction e : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    obtain rfl | ⟨L, t, rfl⟩ := L.eq_nil_or_concat'
    · exact h1
    obtain ⟨i, j, m, ν, c, s, rfl⟩ := a t (by simp)
    have b := fun s h => a s (List.mem_append_left _ h)
    rw [List.prod_append, List.prod_singleton]
    rw [List.length_append, List.length_singleton] at e
    rcases σ.core_arithmetic_eq_lem_20584 r (σ.matrix_linear_eq_zero_lem_982 r b) s.1 with d | d
    · exact hs _ (σ.matrix_linear_eq_zero_lem_982 r b) i j m ν c s d (ih _ (by omega) L b rfl)
    · obtain ⟨L', a1, a2, a3⟩ := σ.convex_measure_eq_lem_6174 r c s L b d
      exact a3 ▸ ih _ (by omega) L' a1 rfl
theorem Std.core_arithmetic_le_lem_3140 (d : ∀ v, MatrixLinearProductsNs H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (h : ω ∈ coreArithmeticDef_392 H Λ) :
    (∀ v, MatrixLinearProductsNs H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ coreArithmeticDef_392 H (polynomial_rings_eq_lem_776 Λ ν) :=
  σ.core_arithmetic_prop_lem_3972 r (p := fun ω => (∀ v, MatrixLinearProductsNs H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν) → ω ∈ coreArithmeticDef_392 H (polynomial_rings_eq_lem_776 Λ ν))
    (fun _ => one_mem _) (fun ω a i j m μ c s b ih k => by
      obtain ⟨i', e⟩ := b.1
      obtain ⟨_, _, _, c'⟩ := σ.matrix_linear_exists_lem_1036 (i := i') (e ▸ b.matrix_linear_ne_zero_of_matrix_lem_2)
      have z : H.wt i' ⬝ᵥ ν = 0 := by
        have := d _ b; have := k _ s.1
        rw [Module.End.mul_apply, c.sum_le_lem_556, map_neg, neg_dotProduct] at this
        rw [e]; omega
      rw [σ.conj a c c' e] at k ⊢
      exact mul_mem (core_arithmetic_le_lem_3198 c' ⟨e ▸ b.2.1, z⟩) (ih fun v f => by simpa [core_arithmetic_eq_lem_22156, z] using k v f)) h
theorem Std.core_arithmetic_eq_lem_11292 (d : ∀ v, MatrixLinearProductsNs H ρ Λ v → 0 ≤ v ⬝ᵥ ν) (d' : ∀ v, MatrixLinearProductsNs H ρ Λ v → 0 ≤ v ⬝ᵥ ν') (h : ω ∈ coreArithmeticDef_392 H Λ) :
    (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν :=
  σ.core_arithmetic_prop_lem_3972 r (p := fun ω => (∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν) → ν' = ν) (fun k => funext fun s => by simpa using k (Pi.single s 1))
    (fun ω a i j m μ c s b ih k => ih fun v => by
      have h1 := d' _ b; have h2 := d _ s.1; have h3 := k (H.wt i); have h4 := k (norm_le_lem_972 (H.wt i) μ v)
      rw [Module.End.mul_apply, c.sum_le_lem_556, map_neg, neg_dotProduct] at h3
      rw [Module.End.mul_apply, c.core_arithmetic_le_lem_14, core_arithmetic_eq_lem_22156, show H.wt i ⬝ᵥ ν = 0 by omega] at h4
      omega) h
theorem Std.core_arithmetic_eq_lem_12296 (h : ω ∈ coreArithmeticDef_392 H Λ) : (∀ v, MatrixLinearProductsNs H ρ Λ v → MatrixLinearProductsNs H ρ Λ (ω v)) → ω = 1 :=
  σ.core_arithmetic_prop_lem_3972 r (p := fun ω => (∀ v, MatrixLinearProductsNs H ρ Λ v → MatrixLinearProductsNs H ρ Λ (ω v)) → ω = 1) (fun _ => rfl)
    (fun ω _ i j m μ c s b _ k => (b.core_arithmetic_eq_lem_174 (by simpa [c.sum_le_lem_556] using k _ s.1)).elim) h

end PureShimura.MatrixLinearNs1452
