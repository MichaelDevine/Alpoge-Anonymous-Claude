module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly74

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803

open MvPolynomial aux_sym_5167.V.aux_sym_7037

def clear {σ : Type} {m : ℕ} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
    (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) : Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ a ∈ f.support, ((f.coeff a : ℤ) : Polynomial (MvPolynomial (Fin m) ℤ)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

def mvpolyPolyFinsetDef_7 {m : ℕ} (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) (d : ℕ) :
    Polynomial (MvPolynomial (Fin m) ℤ) :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff i) * g ^ i * Polynomial.C Δ ^ (d - i)

section Clear
variable {S : Type} [CommRing S] {m : ℕ}

theorem aeval_eval_eq_of_mvpoly_lem_55 {σ : Type} (f : MvPolynomial σ ℤ) (p : σ → Polynomial (MvPolynomial (Fin m) ℤ))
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

theorem eval_eq_of_mvpoly_poly_lem_3 (Q g : Polynomial (MvPolynomial (Fin m) ℤ)) (Δ : MvPolynomial (Fin m) ℤ) {d : ℕ}
    (hd : Q.natDegree ≤ d) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (mvpolyPolyFinsetDef_7 Q g Δ d).eval₂ ψ y = D ^ d * Q.eval₂ ψ ((D⁻¹ : Sˣ).1 * g.eval₂ ψ y) := by
  rw [mvpolyPolyFinsetDef_7, Polynomial.eval₂_finset_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ i = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD]
  rw [he, Nat.add_sub_cancel_left, pow_add, mul_pow]
  linear_combination (-(ψ (Q.coeff i) * g.eval₂ ψ y ^ i * (D : S) ^ e)) * hu

end Clear

theorem eval_eq_of_mvpoly_poly_lem_4 {ι α β : Type} {m : ℕ} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι)
    (p : Option ι → Polynomial (MvPolynomial (Fin m) ℤ)) (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S)
    (q : β × α × α) : (aux_sym_3969 ρ θ u p q).eval₂ ψ y = aux_sym_3969 ρ θ u (fun o => (p o).eval₂ ψ y) q := by
  simp [aux_sym_3969, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem eq_of_option_lem_61 {ι α β : Type} {S : Type} [CommRing S] (ρ : ℕ) (θ : α → ι) (u : β → ι) (c : S)
    (x : Option ι → S) (q : β × α × α) : aux_sym_3969 ρ θ u (fun o => c * x o) q = c ^ (ρ + 3) * aux_sym_3969 ρ θ u x q := by
  simp only [aux_sym_3969]; ring

section Model
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem of_mvpoly_poly_lem_7 {σ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs4315 g P)
    (hg : g ≤ g') : AuxNs4315 g' P :=
  ⟨h.1.trans hg, fun k => aux_sym_6714 (h.2 k) hg⟩

theorem AuxNs400.aeval_ne_zero_lem_3 (M : AuxNs400 s ρ w θ u v T n) : aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w)) M.Δ ≠ 0 := by
  intro h0
  apply M.ne_zero.2.2.1
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [map_zero]
  apply M.indep
  rw [map_zero, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, h0]

theorem AuxNs400.aeval_eval_eq_zero_of_mvpoly_lem_4 (M : AuxNs400 s ρ w θ u v T n) {P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)}
    (hP : P.eval₂ (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y = 0) {S : Type} [CommRing S]
    (t : Fin (n + 2) → S) (y : S) (hF : M.F.eval₂ (aeval t).toRingHom y = 0) :
    P.eval₂ (aeval t).toRingHom y = 0 := by
  obtain ⟨Q, rfl⟩ := (M.minimal P).1 hP
  rw [Polynomial.eval₂_mul, hF, zero_mul]

theorem mvpoly_poly_eq_of_ring_hom_lem {S : Type} [CommRing S] {m : ℕ} (ψ : MvPolynomial (Fin m) ℤ →+* S) (y : S) (c : ℤ) :
    (c : Polynomial (MvPolynomial (Fin m) ℤ)).eval₂ ψ y = c := by
  rw [← Polynomial.coe_eval₂RingHom, map_intCast]

theorem AuxNs400.nonempty_of_mvpoly_coeff_lem (M : AuxNs400 s ρ w θ u v T n)
    (hΔ : M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0) {s₁ s' : ℕ} (c : AuxNs5881 s₁ M) (hs : s ≤ s') (hs₁ : s₁ ≤ s') :
    Nonempty (AuxNs318 s' ρ w θ u v n) := by
  classical
  let aux_sym_8582 : Lˣ := Units.mk0 _ M.aeval_ne_zero_lem_3
  have hDL : (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.Δ = aux_sym_8582 := rfl
  have hinv : ∀ a : L, (aux_sym_8582⁻¹ : Lˣ).1 * (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w)) M.Δ * a) = a := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ M.aeval_ne_zero_lem_3]
  have aux_sym_2075 : ∀ a : L, (aux_sym_8582⁻¹ : Lˣ).1 * a = a / aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w)) M.Δ := fun a => by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
  have hnum : ∀ o, (aux_sym_8582⁻¹ : Lˣ).1 * (M.num o).eval₂ (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y = aux_sym_2772 T w o := fun o => by
    rw [M.aux_sym_5693, hinv]
  obtain ⟨hs1, hF, h_step_43856, h_step_39464, hℓ, hoff, -, -, -, -⟩ := M.size
  refine ⟨{
    wt := M.wt
    F := M.F
    Δ := M.Δ
    num := M.num
    ℓ := M.ℓ
    lead := M.lead
    N := M.N
    aux_sym_1281 := M.aux_sym_1281
    eqn := M.eqn
    base := M.base
    product := M.product
    rel := c.rel
    res := c.res
    off := M.off
    size := ⟨hs1.trans hs, of_mvpoly_poly_lem_7 hF hs, aux_sym_6714 h_step_43856 hs, fun o => of_mvpoly_poly_lem_7 (h_step_39464 o) hs,
      fun j q => (hℓ j q).trans hs, aux_sym_6714 c.size hs₁, aux_sym_6714 hoff hs⟩
    ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1, hΔ, c.ne_zero, M.ne_zero.2.2.2⟩
    monic := M.monic
    homogeneous := M.homogeneous
    separable := M.separable
    point := ?_
    smooth := c.smooth
    aux_sym_1139 := M.aux_sym_1139 }⟩
  obtain ⟨i, j, a, k, ha⟩ := M.unit
  refine ⟨i, j, fun S _ t y D hD h_step_16711 => ?_⟩
  intro x z
  have h_step_48966 : (aeval t).toRingHom M.Δ = D := hD
  have hu : (D : S) * (D⁻¹ : Sˣ).1 = 1 := Units.mul_inv D
  have hX : ∀ aux_sym_4775, (aeval t).toRingHom (X aux_sym_4775 : MvPolynomial (Fin (n + 2)) ℤ) = t aux_sym_4775 := fun aux_sym_4775 => aeval_X t aux_sym_4775
  have h_step_24291 : ∀ aux_sym_4775, (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom (X aux_sym_4775 : MvPolynomial (Fin (n + 2)) ℤ) = aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w) aux_sym_4775 := fun aux_sym_4775 => aeval_X _ aux_sym_4775
  have h_step_39509 : (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.Δ = aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w)) M.Δ := rfl
  have tr : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), P.eval₂ (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y = 0 →
      P.eval₂ (aeval t).toRingHom y = 0 := fun P hP => M.aeval_eval_eq_zero_of_mvpoly_lem_4 hP t y h_step_16711
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hL := aeval_eval_eq_of_mvpoly_lem_55 f (fun i => M.num (some i)) M.Δ le_rfl (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y aux_sym_8582 hDL
    have hx : (fun i => (aux_sym_8582⁻¹ : Lˣ).1 * (M.num (some i)).eval₂ (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y) =
        algebraMap K L ∘ w := funext fun i => hnum _
    rw [hx, MvPolynomial.aeval_algebraMap_apply, hf, map_zero, mul_zero] at hL
    have hS := aeval_eval_eq_of_mvpoly_lem_55 f (fun i => M.num (some i)) M.Δ le_rfl (aeval t).toRingHom y D h_step_48966
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · have hL : (a * M.num none * M.num (some (u i)) * M.num (some (v j)) -
        Polynomial.C M.Δ ^ (k + 3)).eval₂ (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, M.aux_sym_5693, h_step_39509]
      linear_combination (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w)) M.Δ) ^ 3 * ha
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, h_step_48966] at hS
    have hu' : ((D : S) * (D⁻¹ : Sˣ).1) ^ (k + 3) = 1 := by rw [hu, one_pow]
    have h1 : x none * x (some (u i)) * x (some (v j)) * (a.eval₂ (aeval t).toRingHom y * (D⁻¹ : Sˣ).1 ^ k) = 1 := by
      simp only [x]
      linear_combination (D⁻¹ : Sˣ).1 ^ (k + 3) * hS + hu'
    exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · intro aux_sym_4775
    have hL : ((∑ q, ((M.ℓ aux_sym_4775 q : ℤ) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * aux_sym_3969 ρ θ u M.num q) -
        Polynomial.C (M.Δ ^ (ρ + 3) * X aux_sym_4775)).eval₂ (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, mvpoly_poly_eq_of_ring_hom_lem,
        Polynomial.eval₂_C, eval_eq_of_mvpoly_poly_lem_4, M.aux_sym_5693, eq_of_option_lem_61]
      simp only [map_mul, map_pow, h_step_39509, h_step_24291]
      simp only [aux_sym_4531]
      rw [sub_eq_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, mvpoly_poly_eq_of_ring_hom_lem,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, eval_eq_of_mvpoly_poly_lem_4, map_mul, map_pow, h_step_48966, hX] at hS
    have hsum : (∑ q, (M.ℓ aux_sym_4775 q : S) * aux_sym_3969 ρ θ u x q) = (D⁻¹ : Sˣ).1 ^ (ρ + 3) *
        ∑ q, (M.ℓ aux_sym_4775 q : S) * aux_sym_3969 ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q := by
      simp only [x, eq_of_option_lem_61, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : (∑ q, (M.ℓ aux_sym_4775 q : S) * aux_sym_3969 ρ θ u (fun o => (M.num o).eval₂ (aeval t).toRingHom y) q) =
        (D : S) ^ (ρ + 3) * t aux_sym_4775 := sub_eq_zero.mp hS
    rw [hsum, h2, ← mul_assoc, ← mul_pow, mul_comm ((D⁻¹ : Sˣ).1), hu, one_pow, one_mul]
  · funext aux_sym_4775
    have hL : (M.aux_sym_1281 (M.base aux_sym_4775) - Polynomial.C (M.Δ * X aux_sym_4775)).eval₂ (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y = 0 := by
      rw [Polynomial.eval₂_sub, M.aeval_eval_fld_4.1 aux_sym_4775, Polynomial.eval₂_C]
      simp only [map_mul, h_step_39509, h_step_24291, sub_self]
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul, h_step_48966, hX] at hS
    show (D⁻¹ : Sˣ).1 * _ = t aux_sym_4775
    linear_combination (D⁻¹ : Sˣ).1 * hS + t aux_sym_4775 * hu
  · intro q
    have hL : (Polynomial.C (M.Δ ^ (ρ + 2)) * M.aux_sym_1281 (M.product q) -
        (M.lead : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) * aux_sym_3969 ρ θ u M.num q).eval₂
          (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y = 0 := by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, M.aeval_eval_fld_4.2 q,
        Polynomial.eval₂_natCast, eval_eq_of_mvpoly_poly_lem_4, M.aux_sym_5693, eq_of_option_lem_61]
      simp only [map_pow, h_step_39509]
      ring
    have hS := tr _ hL
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_natCast,
      Polynomial.eval₂_pow, eval_eq_of_mvpoly_poly_lem_4, map_pow, h_step_48966] at hS
    have hu' : ((D⁻¹ : Sˣ).1 * (D : S)) ^ (ρ + 2) = 1 := by rw [Units.inv_mul, one_pow]
    simp only [z, x, eq_of_option_lem_61]
    linear_combination (-((D⁻¹ : Sˣ).1 * (M.aux_sym_1281 (M.product q)).eval₂ (aeval t).toRingHom y)) * hu' +
      (D⁻¹ : Sˣ).1 ^ (ρ + 3) * hS
  · intro r
    have hL := aeval_eval_eq_of_mvpoly_lem_55 (c.rel r) M.aux_sym_1281 M.Δ le_rfl (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y aux_sym_8582 hDL
    have aux_sym_6589 : (fun k => (aux_sym_8582⁻¹ : Lˣ).1 * (M.aux_sym_1281 k).eval₂ (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y) = M.aux_sym_42 :=
      funext fun k => aux_sym_2075 _
    rw [aux_sym_6589, c.aux_sym_597 r, mul_zero] at hL
    have hS := aeval_eval_eq_of_mvpoly_lem_55 (c.rel r) M.aux_sym_1281 M.Δ le_rfl (aeval t).toRingHom y D h_step_48966
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm
  · intro aux_sym_2730
    have hL := eval_eq_of_mvpoly_poly_lem_3 (M.eqn aux_sym_2730) (M.aux_sym_1281 aux_sym_2730) M.Δ le_rfl (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y aux_sym_8582 hDL
    rw [aux_sym_2075, M.aeval_eval_fld_3 aux_sym_2730, mul_zero] at hL
    have hS := eval_eq_of_mvpoly_poly_lem_3 (M.eqn aux_sym_2730) (M.aux_sym_1281 aux_sym_2730) M.Δ le_rfl (aeval t).toRingHom y D h_step_48966
    rw [tr _ hL] at hS
    exact ((D.isUnit.pow _).mul_right_eq_zero).mp hS.symm

theorem aux_sym_6756 {E : AuxNs1828} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.AuxStruct302 g w) (hg : g ≤ g') :
    E.AuxStruct302 g' w := by
  refine ⟨h.1.trans hg, h.2.1.trans hg, fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h.2.2 l
  exact ⟨H, hH, aux_sym_6714 hb hg, hz⟩

theorem aux_lem_16870 (cone : AuxNs1734) (model : AuxNs5618) (shape : AuxNs6193)
    (cert : AuxNs2236) : AuxNs5803 := by
  intro h_step_49277 G G' aux_sym_5952 hT E s ρ ι α β γ _ _ _ _ w θ u v T aux_sym_10797 hcard hy ha hu aux_sym_6589
  have hG : aux_sym_8606 G := aux_sym_5952.1
  obtain ⟨L, _, _, _, X, n, hX, ⟨C⟩⟩ := cone G hG hT E s ρ ι α β w θ u T aux_sym_10797 hcard hy ha hu
  have hs₀ : s ≤ G^[99 ^ 2] s := hG.aux_sym_582 _ _
  obtain ⟨M⟩ := model G hG hT E (G^[99 ^ 2] s) ρ n ι α β γ L w θ u v X (aux_sym_6756 aux_sym_10797 hs₀)
    (hcard.trans hs₀) hu aux_sym_6589 hX C
  obtain ⟨M', h_step_19888⟩ := shape G hG _ ρ n ι α β γ E.K L w θ u v X M
  obtain ⟨c⟩ := cert h_step_49277 G hG hT _ ρ n ι α β γ E.K L w θ u v X M' h_step_19888
  have hb : ∀ m ≤ 4 * 99 ^ 2, G^[m] s ≤ G' s := fun m hm =>
    (hG.aux_sym_3857 hm le_rfl).trans ((hG.aux_le_lem_5661 (le_trans (by norm_num)
      ((hG.aux_le_lem_152 s).trans (hG.aux_sym_3857 (by norm_num) le_rfl)))).trans (by simpa using aux_sym_5952.2 s))
  have h4 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s))) = G^[4 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  have h3 : G^[99 ^ 2] (G^[99 ^ 2] (G^[99 ^ 2] s)) = G^[3 * 99 ^ 2] s := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    ring_nf
  exact ⟨n, M'.nonempty_of_mvpoly_coeff_lem h_step_19888 c (h3.trans_le (hb _ (by norm_num))) (h4.trans_le (hb _ le_rfl))⟩

end Model

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803
