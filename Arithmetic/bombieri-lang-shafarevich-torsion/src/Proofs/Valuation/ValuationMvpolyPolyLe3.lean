import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly26
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.AuxNs2418
open aux_sym_9078.aux_sym_3096 MvPolynomial

section
variable {σ F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
theorem mvpoly_le_lem_76 (t : σ → F) {γ : Γ} (h1 : 1 ≤ γ) (ht : ∀ i, v (t i) ≤ γ) (f : MvPolynomial σ ℤ) :
    v (aux_sym_1037 t f) ≤ γ ^ f.totalDegree := by
  change v (aeval t f) ≤ _
  rw [aeval_def, eval₂_eq]
  refine v.map_sum_le fun μ hμ => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' (intCast_mem v.integer (f.coeff μ))).trans ?_
  refine (Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (ht i) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' h1 (le_totalDegree hμ)
theorem aux_sym_2040 {R : Type} [CommRing R] (j : R →+* F) {p : Polynomial R} (hp : p.Monic) {x : F} (e : p.eval₂ j x = 0)
    {δ : Γ} (hc : ∀ k, v (j (p.coeff k)) ≤ δ ^ (p.natDegree - k)) : v x ≤ δ := by
  by_contra! h
  have x0 : 0 < v x := zero_le.trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at e
  have := v.map_sum_lt (s := Finset.range p.natDegree) (f := fun k => j (p.coeff k) * x ^ k)
    (pow_pos x0 p.natDegree).ne' fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [map_mul, map_pow, ← pow_sub_mul_pow (v x) hk.le]
      exact mul_lt_mul_of_pos_right ((hc k).trans_lt (pow_lt_pow_left₀ h zero_le (by omega))) (pow_pos x0 k)
  rw [e, Valuation.map_neg, map_pow] at this
  exact this.false
theorem le_of_mvpoly_poly_lem_11 (t : σ → F) {γ : Γ} (h1 : 1 ≤ γ) (ht : ∀ i, v (t i) ≤ γ) {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : p.Monic) {x : F} (e : p.eval₂ (aux_sym_1037 t) x = 0) {D : ℕ}
    (hc : ∀ k, (p.coeff k).totalDegree ≤ (p.natDegree - k) * D) : v x ≤ γ ^ D :=
  aux_sym_2040 v _ hp e fun k => (mvpoly_le_lem_76 v t h1 ht _).trans (by rw [← pow_mul, mul_comm]; exact pow_le_pow_right' h1 (hc k))
end

def valuationNnrealDef_2 {k : Type} [Field k] (ν : AbsoluteValue k ℝ) (h : IsNonarchimedean ν) : Valuation k NNReal where
  toFun x := ⟨ν x, ν.nonneg x⟩
  map_zero' := NNReal.eq ν.map_zero
  map_one' := NNReal.eq ν.map_one
  map_mul' x y := NNReal.eq (ν.map_mul x y)
  map_add_le_max' x y := le_max_iff.2 (le_max_iff.1 (h x y))

theorem eq_of_mvpoly_ring_hom_lem_53 {σ k F : Type} [Field k] [Field F] (e : k →+* F) (t : σ → k) (x : k)
    (p : Polynomial (MvPolynomial σ ℤ)) : e (p.eval₂ (aux_sym_1037 t) x) = p.eval₂ (aux_sym_1037 fun i => e (t i)) (e x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  exact ringHom_ext (fun n => by simp) fun i => by simp [aux_sym_1037]
theorem of_mvpoly_lem_173 {σ L F : Type} [Field L] [Field F] {T : σ → L} (φ : aux_sym_4464 T →+* F) {a : L} (h : a ∈ aux_sym_4464 T)
    {p : Polynomial (MvPolynomial σ ℤ)} (e : p.eval₂ (aux_sym_1037 T) a = 0) :
    p.eval₂ (aux_sym_1037 fun i => val φ (T i)) (val φ a) = 0 := by
  have m : ∀ f, aux_sym_1037 T f ∈ aux_sym_4464 T := aux_sym_8037 _ (aux_sym_1568 T)
  rw [← aux_sym_290 φ, ← e, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
    sum_lem_4 φ _ fun k _ => mul_mem (m _) (pow_mem h k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [aux_lem_585 φ (m _) (pow_mem h k), aux_lem_531 φ h]
  exact congrArg (· * _) (aux_sym_10227 φ (aux_sym_1568 T) _).symm
theorem eval_eq_zero_of_mvpoly_poly_lem_2 {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} {p : Polynomial (MvPolynomial σ ℤ)}
    (h : p.map (aux_sym_1037 T) = (minpoly (AuxNs187 T) a).map (algebraMap (AuxNs187 T) L)) : p.eval₂ (aux_sym_1037 T) a = 0 := by
  rw [← Polynomial.eval_map, h, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]

theorem aux_lem_3487 (h3 : aux_sym_5587) : auxDef_13006 := by
  intro σ L _ _ _ _ T hT F _ ev a D Y n Z ind hs aux_sym_9054 h1 h2 e
  obtain ⟨p, -, -, hm, hc⟩ := h3 σ L T hT a hs.1
  have e1 := of_mvpoly_lem_173 ev hs.aux_sym_6480 (eval_eq_zero_of_mvpoly_poly_lem_2 hm)
  rw [e, Polynomial.eval₂_at_zero] at e1
  have e2 := ind _ ((hc D _ (one_le_pow₀ one_le_two) hs 0).mono ((Nat.mul_le_mul_right D aux_sym_9054).trans h1) (by
    rw [← pow_succ', ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_right _ aux_sym_9054).trans h2))) e1
  have aux_sym_7858 := congrArg (·.coeff 0) hm
  simp only [Polynomial.coeff_map, e2, map_zero] at aux_sym_7858
  exact (minpoly.coeff_zero_eq_zero (hT.isAlgebraic_field.isAlgebraic a).isIntegral).1
    ((map_eq_zero _).1 aux_sym_7858.symm)

theorem aux_lem_11749 (p1 : aux_sym_918) (h0 : auxDef_6) (h3 : aux_sym_5587) : aux_sym_515 := by
  intro σ L _ _ _ _ T hT a D B hB
  have key : aux_sym_4240 T a D B → ∃ p : Polynomial (MvPolynomial σ ℤ), p.Monic ∧
      p.map (aux_sym_1037 T) = (minpoly (AuxNs187 T) a).map (algebraMap (AuxNs187 T) L) ∧
      ∀ k, (p.coeff k).totalDegree ≤ (p.natDegree - k) * D := fun hs =>
    let ⟨p, b, c, d, e⟩ := h3 σ L T hT a hs.1
    ⟨p, b, d, fun k => c ▸ (p1 _ _ _ _ (e D B hB hs k)).1⟩
  refine ⟨fun hs O γ h1 h2 => ?_, fun F k _ _ φ e t x ht hx => ?_⟩
  · obtain ⟨p, b, c, d⟩ := key hs
    exact le_of_mvpoly_poly_lem_11 _ T h1 h2 b (eval_eq_zero_of_mvpoly_poly_lem_2 c) d
  have tr : a ∈ aux_decl_700 T → ∀ p : Polynomial (MvPolynomial σ ℤ), p.eval₂ (aux_sym_1037 T) a = 0 → p.eval₂ (aux_sym_1037 t) x = 0 :=
    fun h p c => (map_eq_zero e).1 (by rw [eq_of_mvpoly_ring_hom_lem_53, hx, funext ht]; exact of_mvpoly_lem_173 φ (aux_mem_lem_2043 h) c)
  refine ⟨fun ν hν => ⟨fun h h1 => ?_, fun hs ρ h1 h2 => ?_⟩, fun hs ψ ρ h1 h2 => ?_⟩
  · obtain ⟨p, b, c⟩ := aux_iff_lem_1957.1 h
    exact aux_sym_2040 (valuationNnrealDef_2 ν hν) _ b (tr h p c) (δ := 1) fun i =>
      (mvpoly_le_lem_76 (valuationNnrealDef_2 ν hν) t le_rfl h1 _).trans (by rw [one_pow, one_pow])
  · obtain ⟨p, b, c, d⟩ := key hs
    exact le_of_mvpoly_poly_lem_11 (valuationNnrealDef_2 ν hν) t (γ := ⟨ρ, zero_le_one.trans h1⟩) h1 h2 b (tr hs.1 p (eval_eq_zero_of_mvpoly_poly_lem_2 c)) d
  · obtain ⟨p, b, c, -⟩ := key hs
    have al : Algebra.IsAlgebraic (AuxNs187 T) L := hT.isAlgebraic_field
    have : IsAlgClosure (AuxNs187 T) L := ⟨inferInstance, al⟩
    obtain ⟨φ', hφ⟩ := (h0 σ L T hT ℂ).1 fun i => ψ (t i)
    obtain ⟨a', -, r, e'⟩ := (h0 σ L T hT ℂ).2 φ' (p.map (aux_sym_1037 T)) (ψ x) (b.map _)
      (fun i => by rw [Polynomial.coeff_map]; exact aux_sym_8037 _ (aux_sym_1568 T) _) (by
        have := eq_of_mvpoly_ring_hom_lem_53 ψ t x p
        rw [tr hs.1 p (eval_eq_zero_of_mvpoly_poly_lem_2 c), map_zero, Polynomial.eval₂_eq_sum_range, ← funext hφ] at this
        rw [this, b.natDegree_map]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Polynomial.coeff_map]; exact congrArg (· * _) (aux_sym_10227 φ' (aux_sym_1568 T) _))
    rw [c, Polynomial.eval_map, ← Polynomial.aeval_def] at r
    obtain ⟨s, rfl⟩ := minpoly.exists_algEquiv_of_root' (al.isAlgebraic a) r
    exact e' ▸ (hs.aux_decl_416 s).2 φ' ρ h1 fun i => by rw [hφ]; exact h2 i

end aux_sym_9078.AuxNs2418
