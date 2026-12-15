import Proofs.PolynomialRings.ArtinGaloisNs78PolynomialRingsNs96
import Proofs.MatrixLinear.PolynomialRingsNs714PolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix MvPolynomial PureShimura PureShimuraBounds.B.PolynomialRingsNs714
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
variable {Y θ} {b d : ℕ} {u : A → ℂ}
def PolynomialRingsNs1582 (S : Matrix (Fin d) κ ℂ) (Y : Set A) (θ : A → κ → ℂ) (b : ℕ) (u : A → ℂ) (Q : Polynomial (MvPolynomial (Fin d) ℂ)) : Prop :=
  Q.Monic ∧ (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ Y, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
variable {S : Matrix (Fin d) κ ℂ} {Q : Polynomial (MvPolynomial (Fin d) ℂ)}
theorem PolynomialRingsNs1582.matrix_linear_eq_of_mvpoly_poly_lem_4 (h : PolynomialRingsNs1582 S Y θ b u Q) {x} (m : x ∈ Y) (s : ℂ) : Q.eval₂ (eval (S *ᵥ (s • θ x))) (s ^ b * u x) = 0 := by
  rw [← mul_zero (s ^ (Q.natDegree * b)), ← h.2.2 x m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, mulVec_smul]
  refine Finset.sum_congr rfl fun j l => ?_
  rw [submodule_eq_lem_242 (h.2.1 j), ← Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 l)), Nat.add_sub_cancel]
  ring
def mvpolyPolyDef_42 (S : Matrix (Fin d) κ ℂ) : MvPolynomial (Fin d) ℂ →+* MvPolynomial κ ℂ :=
  (aeval fun i => ∑ c, C (S i c) * X c : MvPolynomial (Fin d) ℂ →ₐ[ℂ] _).toRingHom
theorem sum_exists_lem_62 (z : κ → ℂ) : (eval z).comp (mvpolyPolyDef_42 S) = eval (S *ᵥ z) :=
  (abs_mem_lem_212 _ z).trans (congrArg eval (funext fun i => by simp [mulVec, dotProduct]))
theorem polynomial_rings_eq_of_mvpoly_poly_lem_698 (z : κ ⊕ Unit → ℂ) (R : MvPolynomial (κ ⊕ Unit) ℂ) :
    eval z (Q.eval₂ ((rename Sum.inl).toRingHom.comp (mvpolyPolyDef_42 S)) R) = Q.eval₂ (eval (S *ᵥ (z ∘ Sum.inl))) (eval z R) := by
  rw [Polynomial.hom_eval₂, ← sum_exists_lem_62, ← RingHom.comp_assoc]
  exact congrArg (fun f => Q.eval₂ (RingHom.comp f _) _) (RingHom.ext fun p => eval_rename _ _ _)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_816 {B : Type} [CommRing B] [IsDomain B] (φ : MvPolynomial (Fin d) ℂ →+* B) (inj : Function.Injective φ) (hi : φ.IsIntegral)
    (u : B) : ∃ m : Polynomial (MvPolynomial (Fin d) ℂ), m.Monic ∧ m.eval₂ φ u = 0 ∧ (∀ p : Polynomial _, p.eval₂ φ u = 0 → m ∣ p) ∧
      ∀ w t, m.eval₂ (eval w) t = 0 → ∃ ψ : B →+* ℂ, (∀ p, ψ (φ p) = eval w p) ∧ ψ u = t := by
  let _ := φ.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have val_eq_of_prime_lem_22 : IsIntegral (MvPolynomial (Fin d) ℂ) u := hi u
  have val_iff_lem_160 : ∀ p : Polynomial (MvPolynomial (Fin d) ℂ), p.eval₂ φ u = 0 → minpoly _ u ∣ p := fun p z =>
    minpoly.isIntegrallyClosed_dvd val_eq_of_prime_lem_22 z
  refine ⟨_, minpoly.monic val_eq_of_prime_lem_22, minpoly.aeval _ u, val_iff_lem_160, fun w t r => ?_⟩
  have c : (Polynomial.eval₂RingHom φ u).comp Polynomial.C = φ := RingHom.ext fun p => by simp
  obtain ⟨ψ, e⟩ := polynomial_rings_eq_lem_1856 (Polynomial.eval₂RingHom φ u) (RingHom.IsIntegral.tower_top Polynomial.C _ (c.symm ▸ hi))
    (Polynomial.eval₂RingHom (eval w) t) (fun a => ⟨Polynomial.C (C a), by simp⟩) fun p m => by
      obtain ⟨q, rfl⟩ := val_iff_lem_160 p m
      rw [RingHom.mem_ker, map_mul, Polynomial.coe_eval₂RingHom, r, zero_mul]
  exact ⟨ψ, fun p => by simpa using RingHom.congr_fun e (.C p), by simpa using RingHom.congr_fun e .X⟩
theorem submodule_lt_lem (ind : ∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ Y, eval (S *ᵥ θ x) P = 0) → P = 0)
    (pr : (vanishingIdeal ℂ (PolynomialRingsNs96 Y θ b u)).IsPrime) (q : PolynomialRingsNs1582 S Y θ b u Q) (hc : ∀ c, ∃ R, PolynomialRingsNs1582 S Y θ 1 (θ · c) R) :
    ∃ Q', PolynomialRingsNs1582 S Y θ b u Q' ∧ Q'.natDegree ≤ Q.natDegree ∧ ∀ w t, Q'.eval₂ (eval w) t = 0 →
      ∃ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (PolynomialRingsNs96 Y θ b u)), S *ᵥ (z ∘ Sum.inl) = w ∧ z (Sum.inr ()) = t := by
  let π := Ideal.Quotient.mk (vanishingIdeal ℂ (PolynomialRingsNs96 Y θ b u))
  let φ := π.comp ((rename Sum.inl).toRingHom.comp (mvpolyPolyDef_42 S))
  have ev : ∀ (R : Polynomial (MvPolynomial (Fin d) ℂ)) p, R.eval₂ φ (π p) = 0 ↔ ∀ x ∈ Y, ∀ s : ℂ, s ≠ 0 →
      R.eval₂ (eval (S *ᵥ (s • θ x))) (eval (Sum.elim (s • θ x) fun _ => s ^ b * u x) p) = 0 := fun R p => by
    rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun a x m s n => (polynomial_rings_eq_of_mvpoly_poly_lem_698 (Sum.elim (s • θ x) _) p).symm.trans (a _ (polynomial_rings_exists_lem_102.2 ⟨s, n, x, m, rfl⟩)), fun a z m => by
      obtain ⟨s, n, x, m', rfl⟩ := polynomial_rings_exists_lem_102.1 m
      exact (polynomial_rings_eq_of_mvpoly_poly_lem_698 _ p).trans (a x m' s n)⟩
  have iX : ∀ j, φ.IsIntegralElem (π (X j)) := Sum.rec
    (fun c => (hc c).imp fun R r => ⟨r.1, (ev R _).2 fun x m s _ => by simpa using r.matrix_linear_eq_of_mvpoly_poly_lem_4 m s⟩)
    fun _ => ⟨Q, q.1, (ev Q _).2 fun x m s _ => by simpa using q.matrix_linear_eq_of_mvpoly_poly_lem_4 m s⟩
  obtain ⟨m, mvpolyPolyDef_182, m0, val_iff_lem_160, mvpoly_poly_le_of_submodule_lem⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_816 φ ((injective_iff_map_eq_zero φ).2 fun p z => MatrixLinearNs1676.MatrixLinearNs2118.tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 (Y := Y) (z := fun x => S *ᵥ θ x) ind
    fun x m s n => by simpa [mulVec_smul] using (ev (.C p) 0).1 ((Polynomial.eval₂_C _ _).trans z) x m s n) (fun p => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
      change φ.IsIntegralElem (π p)
      induction p using MvPolynomial.induction_on with
      | C a => exact (show φ (C a) = π (C a) by simp [φ, mvpolyPolyDef_42]) ▸ φ.isIntegralElem_map
      | add p q a b => rw [map_add]; exact a.add φ b
      | mul_X p j a => rw [map_mul]; exact a.mul φ (iX j)) (π (X (.inr ())))
  obtain ⟨Q', p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := IsPolyCoeffNatDegLePred6 (Y := Y) (z := fun x => S *ᵥ θ x) (f := u) (k := b) mvpolyPolyDef_182 fun x m s n => by
    simpa [mulVec_smul] using (ev _ _).1 m0 x m s n
  have matrix_linear_prop_lem_322 := fun R (r : PolynomialRingsNs1582 S Y θ b u R) => val_iff_lem_160 R ((ev R _).2 fun x m s _ => by simpa using r.matrix_linear_eq_of_mvpoly_poly_lem_4 m s)
  obtain rfl := Polynomial.eq_of_monic_of_dvd_of_natDegree_le mvpolyPolyDef_182 p1 (matrix_linear_prop_lem_322 _ ⟨p1, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩) p2
  refine ⟨Q', ⟨p1, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩, Polynomial.natDegree_le_of_dvd (matrix_linear_prop_lem_322 Q q) q.1.ne_zero, fun w t r => ?_⟩
  obtain ⟨ψ, e1, e⟩ := mvpoly_poly_le_of_submodule_lem w t r
  have e2 : ψ.comp π = eval fun j => ψ (π (X j)) := ringHom_ext (fun a => by simpa [φ, mvpolyPolyDef_42] using e1 (C a)) fun _ => by simp
  refine ⟨fun j => ψ (π (X j)), fun p m => (RingHom.congr_fun e2 p).symm.trans ((congrArg ψ (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans
    (map_zero _)), funext fun i => ?_, e⟩
  have := (RingHom.congr_fun e2 _).symm.trans (e1 (X i))
  simpa [mvpolyPolyDef_42, mulVec, dotProduct] using this

end MixedShimuraBounds.ArtinGaloisNs78
