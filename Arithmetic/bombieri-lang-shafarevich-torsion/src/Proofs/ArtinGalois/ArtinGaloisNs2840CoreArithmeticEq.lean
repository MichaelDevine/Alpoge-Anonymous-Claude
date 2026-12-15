import Proofs.ArtinGalois.ArtinGaloisNs2840MatrixLinearRing
import Proofs.PolynomialRings.ArtinGaloisNs2840PolynomialRingsEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ArtinGaloisNs2890.ArtinGaloisNs2840
open MvPolynomial hiding funext
open IntermediateField Matrix ArtinGaloisNs3042
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι]
  {k₀ : Subfield k}
omit [IsAlgClosed k] [DecidableEq ι] in
theorem core_arithmetic_eq_lem_4634 (hc : ArtinGaloisNs1262 k₀) {q r : MvPolynomial ι k} (hq : Prime q) (abelianHeightsDef_526 : r ≠ 0) (hr : ArtinGaloisNs846 k₀ r) (c : q ∣ r) :
    ∃ c : k, c ≠ 0 ∧ ArtinGaloisNs846 k₀ (c • q) := by
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hq.ne_zero
  obtain ⟨n, s, s1, rfl⟩ := WfDvdMonoid.max_power_factor abelianHeightsDef_526 hq.irreducible
  obtain _ | n := n
  · exact (s1 (by simpa using c)).elim
  refine ⟨_, inv_ne_zero hα, fun β => hc.convex_measure_mem_lem_12 fun D hD => ?_⟩
  have z : diff_deriv_eq_lem D (q ^ (n + 1) * s) = 0 := MvPolynomial.ext _ _ fun α => (mvpoly_poly_coeff_eq_lem_94 D _ α).trans (hD _ (hr α))
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at z
  obtain ⟨t, ht⟩ := (((Ne.isUnit (Nat.cast_ne_zero.2 n.succ_ne_zero : ((n + 1 : ℕ) : k) ≠ 0)).map C).dvd_mul_left).1
    ((hq.dvd_or_dvd (b := C ((n + 1 : ℕ) : k) * diff_deriv_eq_lem D q) ⟨-diff_deriv_eq_lem D s, mul_left_cancel₀ (pow_ne_zero n hq.ne_zero) (by
      rw [map_natCast]; linear_combination z)⟩).resolve_left s1)
  have t0 : t.totalDegree = 0 := by
    by_cases e : t = 0
    · rw [e, totalDegree_zero]
    · have := totalDegree_le_of_support_subset (mvpoly_poly_supp_subset_lem D q)
      rw [ht, totalDegree_mul_of_isDomain hq.ne_zero e] at this
      omega
  have e : ∀ γ, D (q.coeff γ) = t.coeff 0 * q.coeff γ := fun γ => by
    rw [← mvpoly_poly_coeff_eq_lem_94, ← coeff_C_mul, ← totalDegree_eq_zero_iff_eq_C.1 t0, ht, mul_comm]
  show D ((q.coeff α)⁻¹ * q.coeff β) = 0
  rw [D.leibniz, D.leibniz_inv, e, e]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem abs_eq_lem_582 : IsAnalyticExistsPred8 := fun k ι _ _ _ _ k₀ q hc hq h => by
  classical
  obtain ⟨r, abelianHeightsDef_526, r1, r2⟩ | ⟨d, F, hF, f1, f2⟩ := h
  · exact core_arithmetic_eq_lem_4634 hc hq abelianHeightsDef_526 r1 r2
  choose G hG using fun i => (mem_range_map_iff_coeffs_subset (f := k₀.subtype) (x := F i)).2 fun c hc =>
    (mem_coeffs_iff.1 hc).elim fun α e => ⟨⟨_, f1 i α⟩, e.2.symm⟩
  let μ : MvPolynomial ι k₀ →+* MvPolynomial ι k := MvPolynomial.map k₀.subtype
  have inj : Function.Injective μ := MvPolynomial.map_injective _ k₀.subtype_injective
  have coreArithmeticDef_2492 : ∀ a, μ (bind₁ G a) = bind₁ F (μ a) := fun a => (map_bind₁ _ _ _).trans (by rw [funext hG])
  obtain ⟨T, ⟨b⟩⟩ : ∃ T : Type, Nonempty (Module.Basis T k₀ k) := ⟨_, ⟨Module.Basis.ofVectorSpace k₀ k⟩⟩
  obtain ⟨Λ, ev⟩ : ∃ Λ : (T →₀ MvPolynomial ι k₀) →+ MvPolynomial ι k, ∀ (a : T →₀ MvPolynomial ι k₀) (s : Finset T),
      a.support ⊆ s → Λ a = ∑ t ∈ s, C (b t) * μ (a t) :=
    ⟨AddMonoidHom.mk' (fun a => a.sum fun t p => C (b t) * μ p) fun x y => Finsupp.sum_add_index'
      (fun _ => by rw [map_zero, mul_zero]) fun _ _ _ => by rw [map_add, mul_add], fun a s h =>
      Finsupp.sum_of_support_subset a h (fun t p => C (b t) * μ p) fun _ _ => by rw [map_zero, mul_zero]⟩
  have convexMeasureDef_642 : ∀ a, Λ a = 0 → a = 0 := fun a z => Finsupp.ext fun t => by_contra fun n => n (MvPolynomial.ext _ _ fun α =>
    linearIndependent_iff'.1 b.linearIndependent a.support (fun t => (a t).coeff α) (by
      have := congrArg (fun P : MvPolynomial ι k => P.coeff α) ((ev a _ subset_rfl).symm.trans z)
      simp only [μ, coeff_sum, coeff_C_mul, coeff_map, mul_comm (b _)] at this
      exact this) t (Finsupp.mem_support_iff.2 n))
  have l1 : ∀ P, P ∈ Λ.range := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add P Q x y => exact add_mem x y
    | monomial α c =>
      rw [← b.linearCombination_repr c, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine sum_mem fun t _ => ⟨Finsupp.single t (monomial α (b.repr c t)), ?_⟩
      rw [ev _ {t} Finsupp.support_single_subset, Finset.sum_singleton, Finsupp.single_eq_same]
      show C (b t) * MvPolynomial.map k₀.subtype _ = _
      rw [map_monomial, C_mul_monomial, mul_comm]
      rfl
  obtain ⟨a₀, e₀⟩ := AddMonoidHom.mem_range.1 (l1 q)
  obtain ⟨a, ⟨a0, a1⟩, a2⟩ := (InvImage.wf (fun a : T →₀ MvPolynomial ι k₀ => a.support) wellFounded_lt).has_min
    {a | a ≠ 0 ∧ q ∣ Λ a} ⟨a₀, fun z => hq.ne_zero (by rw [← e₀, z, map_zero]), e₀.symm.dvd⟩
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 a0
  have i0 : μ (a i) ≠ 0 := (map_ne_zero_iff μ inj).2 (Finsupp.mem_support_iff.1 hi)
  obtain ⟨a', polynomialRingsDef_692, pa⟩ : ∃ a' : T →₀ MvPolynomial ι k₀, a'.support ⊆ a.support ∧
      ∀ t, a' t = bind₁ G (a i) * a t - a i * bind₁ G (a t) :=
    ⟨Finsupp.onFinset a.support (fun t => bind₁ G (a i) * a t - a i * bind₁ G (a t)) fun t z =>
      Finsupp.mem_support_iff.2 fun e => z (by simp [e]), Finsupp.support_onFinset_subset, fun _ => rfl⟩
  have e0 : Λ a' = bind₁ F (μ (a i)) * Λ a - μ (a i) * bind₁ F (Λ a) := by
    rw [ev a' _ polynomialRingsDef_692, ev a _ subset_rfl, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [pa, map_sub, map_mul, coreArithmeticDef_2492, bind₁_C_right]
    ring
  have z : a' = 0 := by_contra fun n => a2 a' ⟨n, by
      rw [e0]
      exact dvd_sub (a1.mul_left _) ((f2.trans (_root_.map_dvd _ a1)).mul_left _)⟩
    ((Finset.ssubset_iff_of_subset polynomialRingsDef_692).2 ⟨i, hi, fun m => Finsupp.mem_support_iff.1 m (by rw [pa, mul_comm, sub_self])⟩)
  have e : ∀ t, bind₁ F (μ (a i)) * μ (a t) = μ (a i) * bind₁ F (μ (a t)) := fun t => by
    rw [← coreArithmeticDef_2492, ← coreArithmeticDef_2492, ← map_mul, ← map_mul]
    exact congrArg μ (sub_eq_zero.1 ((pa t).symm.trans (DFunLike.congr_fun z t)))
  have val_iff_lem_160 : ∀ t, μ (a i) ∣ μ (a t) := hF.den _ (fun t => μ (a t)) i0 fun s hs t => by
    obtain ⟨w, z⟩ := hs t
    exact ⟨w, mul_left_cancel₀ i0 (by linear_combination bind₁ F (μ (a i)) * z - s * e t)⟩
  choose w hw using val_iff_lem_160
  have e2 : Λ a = μ (a i) * ∑ t ∈ a.support, C (b t) * w t := by
    rw [ev a _ subset_rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hw t, mul_left_comm]
  have polynomial_rings_lt_lem_158 : ∑ t ∈ a.support, C (b t) * w t ≠ 0 := fun z => a0 (convexMeasureDef_642 a (by rw [e2, z, mul_zero]))
  obtain ⟨c, matrix_linear_eq_lem_9940⟩ : ∃ c, ∑ t ∈ a.support, C (b t) * w t = C c := ⟨_, hF.const polynomial_rings_lt_lem_158 (Eq.dvd (by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := e t
    rw [hw t, map_mul, mul_left_comm] at this
    rw [map_mul, bind₁_C_right, ← mul_left_cancel₀ (hF.matrix_linear_ne_zero_of_matrix_lem_2 i0) (mul_left_cancel₀ i0 this)]))⟩
  rw [e2, matrix_linear_eq_lem_9940] at a1
  rw [matrix_linear_eq_lem_9940] at polynomial_rings_lt_lem_158
  refine core_arithmetic_eq_lem_4634 hc hq i0 (fun α => ?_) (((Ne.isUnit (C_ne_zero.1 polynomial_rings_lt_lem_158)).map C).dvd_mul_right.1 a1)
  show (MvPolynomial.map k₀.subtype (a i)).coeff α ∈ k₀
  rw [coeff_map]
  exact ((a i).coeff α).2

end
end ArtinGaloisNs2890.ArtinGaloisNs2840
