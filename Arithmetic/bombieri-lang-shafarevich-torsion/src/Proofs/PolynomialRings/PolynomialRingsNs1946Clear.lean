module
public import Proofs.ArtinGalois.PolynomialRingsNs1946CardAbsSum

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

open MvPolynomial Arithmetic2.V.EffectiveForm

def clear {σ : Type} {m : ℕ} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) : Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ a ∈ f.support, ((f.coeff a : ℤ) : Polynomial (MvPolynomial (Fin m) ℤ)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

def mvpolyPolyMvpolyDef_78 {m : ℕ} (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) :
    Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff i) * g ^ i * Polynomial.C Δ ^ (d - i)

section Clear
variable {S : Type} [CommRing S] {m : ℕ}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_940 {σ : Type} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ} (hd : f.totalDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (D : Sˣ) (hD : ψ Δ = D) :
    (clear f p Δ d).eval₂ ψ y = D ^ d * aeval (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [clear, Polynomial.eval₂_finset_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  have hc : ∀ c : ℤ, (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := fun c => by
    rw [← Polynomial.coe_eval₂RingHom, map_intCast]
  simp only [Polynomial.eval₂_mul, hc, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, hD, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_int_eq,
    eq_intCast]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-((f.coeff a : S) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

theorem polynomial_rings_eq_of_mvpoly_poly_lem_32 (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ}
    (hd : Q.natDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (mvpolyPolyMvpolyDef_78 Q g Δ d).eval₂ ψ y = D ^ d * Q.eval₂ ψ ((D⁻¹ : Sˣ).1 * g.eval₂ ψ y) := by
  rw [mvpolyPolyMvpolyDef_78, Polynomial.eval₂_finset_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ i = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD]
  rw [he, Nat.add_sub_cancel_left, pow_add, mul_pow]
  linear_combination (-(ψ (Q.coeff i) * g.eval₂ ψ y ^ i * (D : S) ^ e)) * hu

end Clear

theorem polynomial_rings_eq_of_mvpoly_poly_lem_276 {ι α β : Type} {m : ℕ} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι)
    (p : Option ι → Polynomial (MvPolynomial (Fin m) ℤ)) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (q : β × α × α) : (schemesCurvesDef_318 ρ θ u p q).eval₂ ψ y = schemesCurvesDef_318 ρ θ u (fun o => (p o).eval₂ ψ y) q := by
  simp [schemesCurvesDef_318, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem polynomial_rings_eq_lem_4810 {ι α β : Type} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι) (c : S)
    (x : Option ι → S) (q : β × α × α) : schemesCurvesDef_318 ρ θ u (fun o => c * x o) q = c ^ (ρ + 3) * schemesCurvesDef_318 ρ θ u x q := by
  simp only [schemesCurvesDef_318]; ring

section Model
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : PolynomialRingsNs1488 g P)
    (hg : g ≤ g') : PolynomialRingsNs1488 g' P :=
  ⟨h.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 k) hg⟩

theorem ArtinGaloisNs80.mvpoly_poly_ne_zero_lem_46 (M : ArtinGaloisNs80 s ρ w θ u v T n) : aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w)) M.Δ ≠ 0 := by
  intro h0
  apply M.ne_zero.2.2.1
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_zero]
  apply M.indep
  rw [map_zero, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, h0]

theorem ArtinGaloisNs80.polynomial_rings_eq_zero_of_mvpoly_poly_lem_102 (M : ArtinGaloisNs80 s ρ w θ u v T n) {P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)}
    (hP : P.eval₂ (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y = 0) {S : Type} [CommRing S]
    (t : Fin (n + 2) → S) (y : S) (hF : M.F.eval₂ (aeval t).toRingHom y = 0) :
    P.eval₂ (aeval t).toRingHom y = 0 := by
  obtain ⟨Q, rfl⟩ := (M.minimal P).1 hP
  rw [Polynomial.eval₂_mul, hF, zero_mul]

theorem mvpoly_poly_eq_lem_1222 {S : Type} [CommRing S] {m : ℕ} (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (c : ℤ) :
    (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := by
  rw [← Polynomial.coe_eval₂RingHom, map_intCast]

theorem ArtinGaloisNs80.polynomial_rings_nonempty_of_coeff_tot_deg_lem (M : ArtinGaloisNs80 s ρ w θ u v T n)
    (hΔ : M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0) {s₁ s' : ℕ} (c : ArtinGaloisNs2698 s₁ M) (hs : s ≤ s') (hs₁ : s₁ ≤ s') :
    Nonempty (PolynomialRingsNs82 s' ρ w θ u v n) := by
  classical
  let absDef_460 : Lˣ := Units.mk0 _ M.mvpoly_poly_ne_zero_lem_46
  have hDL : (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.Δ = absDef_460 := rfl
  have hinv : ∀ a : L, (absDef_460⁻¹ : Lˣ).1 * (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w)) M.Δ * a) = a := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ M.mvpoly_poly_ne_zero_lem_46]
  have log_height_le_lem_26 : ∀ a : L, (absDef_460⁻¹ : Lˣ).1 * a = a / aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w)) M.Δ := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
  have hnum : ∀ o, (absDef_460⁻¹ : Lˣ).1 * (M.num o).eval₂ (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y = IsCardAbsSumLePred2 T w o := fun o => by
    rw [M.abs_sum_eq_lem_12, hinv]
  obtain ⟨hs1, hF, h_tot_deg_le_hyp_72, h_eq_hyp_6874, hℓ, hoff, -, -, -, -⟩ := M.size
  refine ⟨{
    wt := M.wt
    F := M.F
    Δ := M.Δ
    num := M.num
    ℓ := M.ℓ
    lead := M.lead
    N := M.N
    complex_analytic_eq_lem_98 := M.complex_analytic_eq_lem_98
    eqn := M.eqn
    base := M.base
    product := M.product
    rel := c.rel
    res := c.res
    off := M.off
    size := ⟨hs1.trans hs, witt_subspace_prop_of_mvpoly_poly_lem_18 hF hs, witt_subspace_prop_of_mvpoly_poly_lem_190 h_tot_deg_le_hyp_72 hs, fun o => witt_subspace_prop_of_mvpoly_poly_lem_18 (h_eq_hyp_6874 o) hs,
      fun j q => (hℓ j q).trans hs, witt_subspace_prop_of_mvpoly_poly_lem_190 c.size hs₁, witt_subspace_prop_of_mvpoly_poly_lem_190 hoff hs⟩
    ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1, hΔ, c.ne_zero, M.ne_zero.2.2.2⟩
    monic := M.monic
    homogeneous := M.homogeneous
    separable := M.separable
    point := ?_
    smooth := c.smooth
    combinatorics_graph_eq_lem_462 := M.combinatorics_graph_eq_lem_462 }⟩
  obtain ⟨i, j, a, k, ha⟩ := M.unit
  refine ⟨i, j, fun S _ t y D hD h_lt_hyp_644 => ?_⟩
  intro x z
  have h_mem_hyp_3828 : (aeval t).toRingHom M.Δ = D := hD
  have hu : (D : S) * (D⁻¹ : Sˣ).1 = 1 := Units.mul_inv D
  have hX : ∀ combinatoricsGraphDef_306, (aeval t).toRingHom (X combinatoricsGraphDef_306 : MvPolynomial (Fin (n + 2)) ℤ) = t combinatoricsGraphDef_306 := fun combinatoricsGraphDef_306 => aeval_X t combinatoricsGraphDef_306
  have h_step_hyp_27468 : ∀ combinatoricsGraphDef_306, (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom (X combinatoricsGraphDef_306 : MvPolynomial (Fin (n + 2)) ℤ) = forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w) combinatoricsGraphDef_306 := fun combinatoricsGraphDef_306 => aeval_X _ combinatoricsGraphDef_306
  have h_witt_ne_zero_hyp : (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.Δ = aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w)) M.Δ := rfl
  have tr : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), P.eval₂ (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y = 0 →
      P.eval₂ (aeval t).toRingHom y = 0 := fun P hP => M.polynomial_rings_eq_zero_of_mvpoly_poly_lem_102 hP t y h_lt_hyp_644
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hL := polynomial_rings_eq_of_mvpoly_poly_lem_940 f (fun i => M.num (some i)) M.Δ le_rfl (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y absDef_460 hDL
    have hx : (fun i => (absDef_460⁻¹ : Lˣ).1 * (M.num (some i)).eval₂ (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y) =
        algebraMap K L ∘ w := funext fun i => hnum _
    rw [hx, MvPolynomial.aeval_algebraMap_apply, hf, map_zero, mul_zero] at hL
    have hS := polynomial_rings_eq_of_mvpoly_poly_lem_940 f (fun i => M.num (some i)) M.Δ le_rfl (aeval t).toRingHom y D h_mem_hyp_3828
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · have hL : (a * M.num none * M.num (some (u i)) * M.num (some (v j)) -
        Polynomial.C M.Δ ^ (k + 3)).eval₂ (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, M.abs_sum_eq_lem_12, h_witt_ne_zero_hyp]
      linear_combination (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w)) M.Δ) ^ 3 * ha
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, h_mem_hyp_3828] at hS
    have hu' : ((D : S) * (D⁻¹ : Sˣ).1) ^ (k + 3) = 1 := by rw [hu, one_pow]
    have h1 : x none * x (some (u i)) * x (some (v j)) * (a.eval₂ (aeval t).toRingHom y * (D⁻¹ : Sˣ).1 ^ k) = 1 := by
      simp only [x]
      linear_combination (D⁻¹ : Sˣ).1 ^ (k + 3) * hS + hu'
    exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · intro combinatoricsGraphDef_306
    have hL : ((∑ q, ((M.ℓ combinatoricsGraphDef_306 q : ℤ) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * schemesCurvesDef_318 ρ θ u M.num q) -
        Polynomial.C (M.Δ ^ (ρ + 3) * X combinatoricsGraphDef_306)).eval₂ (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, mvpoly_poly_eq_lem_1222,
        Polynomial.eval₂_C, polynomial_rings_eq_of_mvpoly_poly_lem_276, M.abs_sum_eq_lem_12, polynomial_rings_eq_lem_4810]
      simp only [map_mul, map_pow, h_witt_ne_zero_hyp, h_step_hyp_27468]
      simp only [forms]
      rw [sub_eq_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, mvpoly_poly_eq_lem_1222,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, polynomial_rings_eq_of_mvpoly_poly_lem_276, map_mul, map_pow, h_mem_hyp_3828, hX] at hS
    have hsum : (∑ q, (M.ℓ combinatoricsGraphDef_306 q : S) * schemesCurvesDef_318 ρ θ u x q) = (D⁻¹ : Sˣ).1 ^ (ρ + 3) *
        ∑ q, (M.ℓ combinatoricsGraphDef_306 q : S) * schemesCurvesDef_318 ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q := by
      simp only [x, polynomial_rings_eq_lem_4810, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : (∑ q, (M.ℓ combinatoricsGraphDef_306 q : S) * schemesCurvesDef_318 ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q) =
        (D : S) ^ (ρ + 3) * t combinatoricsGraphDef_306 := sub_eq_zero.mp hS
    rw [hsum, h2, ← mul_assoc, ← mul_pow, mul_comm ((D⁻¹ : Sˣ).1), hu, one_pow, one_mul]
  · funext combinatoricsGraphDef_306
    have hL : (M.complex_analytic_eq_lem_98 (M.base combinatoricsGraphDef_306) - Polynomial.C (M.Δ * X combinatoricsGraphDef_306)).eval₂ (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y = 0 := by
      rw [Polynomial.eval₂_sub, M.val_fld_6554.1 combinatoricsGraphDef_306, Polynomial.eval₂_C]
      simp only [map_mul, h_witt_ne_zero_hyp, h_step_hyp_27468, sub_self]
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, h_mem_hyp_3828, hX] at hS
    show (D⁻¹ : Sˣ).1 * _ = t combinatoricsGraphDef_306
    linear_combination (D⁻¹ : Sˣ).1 * hS + t combinatoricsGraphDef_306 * hu
  · intro q
    have hL : (Polynomial.C (M.Δ ^ (ρ + 2)) * M.complex_analytic_eq_lem_98 (M.product q) -
        (M.lead : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * schemesCurvesDef_318 ρ θ u M.num q).eval₂
          (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, M.val_fld_6554.2 q,
        Polynomial.eval₂_natCast, polynomial_rings_eq_of_mvpoly_poly_lem_276, M.abs_sum_eq_lem_12, polynomial_rings_eq_lem_4810]
      simp only [map_pow, h_witt_ne_zero_hyp]
      ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_natCast,
      Polynomial.eval₂_pow, polynomial_rings_eq_of_mvpoly_poly_lem_276, map_pow, h_mem_hyp_3828] at hS
    have hu' : ((D⁻¹ : Sˣ).1 * (D : S)) ^ (ρ + 2) = 1 := by rw [Units.inv_mul, one_pow]
    simp only [z, x, polynomial_rings_eq_lem_4810]
    linear_combination (-((D⁻¹ : Sˣ).1 * (M.complex_analytic_eq_lem_98 (M.product q)).eval₂ (aeval t).toRingHom y)) * hu' +
      (D⁻¹ : Sˣ).1 ^ (ρ + 3) * hS
  · intro r
    have hL := polynomial_rings_eq_of_mvpoly_poly_lem_940 (c.rel r) M.complex_analytic_eq_lem_98 M.Δ le_rfl (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y absDef_460 hDL
    have core_arithmetic_eq_lem_15176 : (fun k => (absDef_460⁻¹ : Lˣ).1 * (M.complex_analytic_eq_lem_98 k).eval₂ (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y) = M.value_2 :=
      funext fun k => log_height_le_lem_26 _
    rw [core_arithmetic_eq_lem_15176, c.polynomial_rings_le_lem_78 r, mul_zero] at hL
    have hS := polynomial_rings_eq_of_mvpoly_poly_lem_940 (c.rel r) M.complex_analytic_eq_lem_98 M.Δ le_rfl (aeval t).toRingHom y D h_mem_hyp_3828
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · intro IsCoreArithmeticLePred110
    have hL := polynomial_rings_eq_of_mvpoly_poly_lem_32 (M.eqn IsCoreArithmeticLePred110) (M.complex_analytic_eq_lem_98 IsCoreArithmeticLePred110) M.Δ le_rfl (aeval (forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y absDef_460 hDL
    rw [log_height_le_lem_26, M.mvpoly_poly_mem_fld IsCoreArithmeticLePred110, mul_zero] at hL
    have hS := polynomial_rings_eq_of_mvpoly_poly_lem_32 (M.eqn IsCoreArithmeticLePred110) (M.complex_analytic_eq_lem_98 IsCoreArithmeticLePred110) M.Δ le_rfl (aeval t).toRingHom y D h_mem_hyp_3828
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm

theorem artin_galois_prop_lem_1888 {E : ArtinGaloisNs758} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.ConvexMeasureNs1988 g w) (hg : g ≤ g') :
    E.ConvexMeasureNs1988 g' w := by
  refine ⟨h.1.trans hg, h.2.1.trans hg, fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h.2.2 l
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, hz⟩

theorem polynomial_rings_prop_lem_1042 (cone : ArtinGaloisNs716) (model : PolynomialRingsBezoutNs2) (shape : PolynomialRingsFieldNs2)
    (cert : MatrixLinearNs882) : PolynomialRingsNs1946 := by
  intro h_step_hyp_55644 G G' matrix_eq_zero_lem_168 hT E s ρ ι α β γ _ _ _ _ w θ u v T matrix_linear_le_lem_2438 hcard hy ha hu core_arithmetic_eq_lem_15176
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  obtain ⟨L, _, _, _, X, n, hX, ⟨C⟩⟩ := cone G hG hT E s ρ ι α β w θ u T matrix_linear_le_lem_2438 hcard hy ha hu
  have hs₀ : s ≤ G^[99 ^ 2] s := hG.core_arithmetic_le_lem_262 _ _
  obtain ⟨M⟩ := model G hG hT E (G^[99 ^ 2] s) ρ n ι α β γ L w θ u v X (artin_galois_prop_lem_1888 matrix_linear_le_lem_2438 hs₀)
    (hcard.trans hs₀) hu core_arithmetic_eq_lem_15176 hX C
  obtain ⟨M', h_step_hyp_22504⟩ := shape G hG _ ρ n ι α β γ E.K L w θ u v X M
  obtain ⟨c⟩ := cert h_step_hyp_55644 G hG hT _ ρ n ι α β γ E.K L w θ u v X M' h_step_hyp_22504
  have hb : ∀ m ≤ 4 * 99 ^ 2, G^[m] s ≤ G' s := fun m hm =>
    (hG.core_arithmetic_le_lem_2330 hm le_rfl).trans ((hG.core_arithmetic_le_lem_3712 (le_trans (by norm_num)
      ((hG.core_arithmetic_le_lem_134 s).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)))).trans (by simpa using matrix_eq_zero_lem_168.2 s))
  have h4 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s))) = G^[4 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  have h3 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s)) = G^[3 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  exact ⟨n, M'.polynomial_rings_nonempty_of_coeff_tot_deg_lem h_step_hyp_22504 c (h3.trans_le (hb _ (by norm_num))) (h4.trans_le (hb _ le_rfl))⟩

end Model

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946
