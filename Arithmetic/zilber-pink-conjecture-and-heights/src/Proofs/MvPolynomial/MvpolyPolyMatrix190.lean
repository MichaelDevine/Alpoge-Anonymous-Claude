import Proofs.MvPolynomial.MvpolyComplexEval8
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero15

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix MvPolynomial aux_sym_6671 aux_sym_4729.B.AuxNs2238
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
variable {Y θ} {b d : ℕ} {u : A → ℂ}
def AuxNs4661 (S : Matrix (Fin d) κ ℂ) (Y : Set A) (θ : A → κ → ℂ) (b : ℕ) (u : A → ℂ) (Q : Polynomial (MvPolynomial (Fin d) ℂ)) : Prop :=
  Q.Monic ∧ (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ Y, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
variable {S : Matrix (Fin d) κ ℂ} {Q : Polynomial (MvPolynomial (Fin d) ℂ)}
theorem AuxNs4661.aux_sym_43 (h : AuxNs4661 S Y θ b u Q) {x} (m : x ∈ Y) (s : ℂ) : Q.eval₂ (eval (S *ᵥ (s • θ x))) (s ^ b * u x) = 0 := by
  rw [← mul_zero (s ^ (Q.natDegree * b)), ← h.2.2 x m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, mulVec_smul]
  refine Finset.sum_congr rfl fun j l => ?_
  rw [aux_decl_721 (h.2.1 j), ← Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 l)), Nat.add_sub_cancel]
  ring
def aux_decl_292 (S : Matrix (Fin d) κ ℂ) : MvPolynomial (Fin d) ℂ →+* MvPolynomial κ ℂ :=
  (aeval fun i => ∑ c, C (S i c) * X c : MvPolynomial (Fin d) ℂ →ₐ[ℂ] _).toRingHom
theorem eval_eq_lem_35 (z : κ → ℂ) : (eval z).comp (aux_decl_292 S) = eval (S *ᵥ z) :=
  (aux_sym_5536 _ z).trans (congrArg eval (funext fun i => by simp [mulVec, dotProduct]))
theorem eval_eq_of_mvpoly_complex_lem_16 (z : κ ⊕ Unit → ℂ) (R : MvPolynomial (κ ⊕ Unit) ℂ) :
    eval z (Q.eval₂ ((rename Sum.inl).toRingHom.comp (aux_decl_292 S)) R) = Q.eval₂ (eval (S *ᵥ (z ∘ Sum.inl))) (eval z R) := by
  rw [Polynomial.hom_eval₂, ← eval_eq_lem_35, ← RingHom.comp_assoc]
  exact congrArg (fun f => Q.eval₂ (RingHom.comp f _) _) (RingHom.ext fun p => eval_rename _ _ _)
theorem mvpoly_poly_eq_zero_lem_16 {B : Type} [CommRing B] [IsDomain B] (φ : MvPolynomial (Fin d) ℂ →+* B) (inj : Function.Injective φ) (hi : φ.IsIntegral)
    (u : B) : ∃ m : Polynomial (MvPolynomial (Fin d) ℂ), m.Monic ∧ m.eval₂ φ u = 0 ∧ (∀ p : Polynomial _, p.eval₂ φ u = 0 → m ∣ p) ∧
      ∀ w t, m.eval₂ (eval w) t = 0 → ∃ ψ : B →+* ℂ, (∀ p, ψ (φ p) = eval w p) ∧ ψ u = t := by
  let _ := φ.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have aux_sym_6253 : IsIntegral (MvPolynomial (Fin d) ℂ) u := hi u
  have aux_sym_3308 : ∀ p : Polynomial (MvPolynomial (Fin d) ℂ), p.eval₂ φ u = 0 → minpoly _ u ∣ p := fun p z =>
    minpoly.isIntegrallyClosed_dvd aux_sym_6253 z
  refine ⟨_, minpoly.monic aux_sym_6253, minpoly.aeval _ u, aux_sym_3308, fun w t r => ?_⟩
  have c : (Polynomial.eval₂RingHom φ u).comp Polynomial.C = φ := RingHom.ext fun p => by simp
  obtain ⟨ψ, e⟩ := ring_hom_eq_lem_33 (Polynomial.eval₂RingHom φ u) (RingHom.IsIntegral.tower_top Polynomial.C _ (c.symm ▸ hi))
    (Polynomial.eval₂RingHom (eval w) t) (fun a => ⟨Polynomial.C (C a), by simp⟩) fun p m => by
      obtain ⟨q, rfl⟩ := aux_sym_3308 p m
      rw [RingHom.mem_ker, map_mul, Polynomial.coe_eval₂RingHom, r, zero_mul]
  exact ⟨ψ, fun p => by simpa using RingHom.congr_fun e (.C p), by simpa using RingHom.congr_fun e .X⟩
theorem aux_sym_218 (ind : ∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ Y, eval (S *ᵥ θ x) P = 0) → P = 0)
    (pr : (vanishingIdeal ℂ (AuxNs378 Y θ b u)).IsPrime) (q : AuxNs4661 S Y θ b u Q) (hc : ∀ c, ∃ R, AuxNs4661 S Y θ 1 (θ · c) R) :
    ∃ Q', AuxNs4661 S Y θ b u Q' ∧ Q'.natDegree ≤ Q.natDegree ∧ ∀ w t, Q'.eval₂ (eval w) t = 0 →
      ∃ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (AuxNs378 Y θ b u)), S *ᵥ (z ∘ Sum.inl) = w ∧ z (Sum.inr ()) = t := by
  let π := Ideal.Quotient.mk (vanishingIdeal ℂ (AuxNs378 Y θ b u))
  let φ := π.comp ((rename Sum.inl).toRingHom.comp (aux_decl_292 S))
  have ev : ∀ (R : Polynomial (MvPolynomial (Fin d) ℂ)) p, R.eval₂ φ (π p) = 0 ↔ ∀ x ∈ Y, ∀ s : ℂ, s ≠ 0 →
      R.eval₂ (eval (S *ᵥ (s • θ x))) (eval (Sum.elim (s • θ x) fun _ => s ^ b * u x) p) = 0 := fun R p => by
    rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun a x m s n => (eval_eq_of_mvpoly_complex_lem_16 (Sum.elim (s • θ x) _) p).symm.trans (a _ (complex_iff_lem_6.2 ⟨s, n, x, m, rfl⟩)), fun a z m => by
      obtain ⟨s, n, x, m', rfl⟩ := complex_iff_lem_6.1 m
      exact (eval_eq_of_mvpoly_complex_lem_16 _ p).trans (a x m' s n)⟩
  have iX : ∀ j, φ.IsIntegralElem (π (X j)) := Sum.rec
    (fun c => (hc c).imp fun R r => ⟨r.1, (ev R _).2 fun x m s _ => by simpa using r.aux_sym_43 m s⟩)
    fun _ => ⟨Q, q.1, (ev Q _).2 fun x m s _ => by simpa using q.aux_sym_43 m s⟩
  obtain ⟨m, aux_sym_1403, m0, aux_sym_3308, aux_sym_4565⟩ := mvpoly_poly_eq_zero_lem_16 φ ((injective_iff_map_eq_zero φ).2 fun p z => aux_sym_6529.AuxNs5161.aux_sym_5019 (Y := Y) (z := fun x => S *ᵥ θ x) ind
    fun x m s n => by simpa [mulVec_smul] using (ev (.C p) 0).1 ((Polynomial.eval₂_C _ _).trans z) x m s n) (fun p => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
      change φ.IsIntegralElem (π p)
      induction p using MvPolynomial.induction_on with
      | C a => exact (show φ (C a) = π (C a) by simp [φ, aux_decl_292]) ▸ φ.isIntegralElem_map
      | add p q a b => rw [map_add]; exact a.add φ b
      | mul_X p j a => rw [map_mul]; exact a.mul φ (iX j)) (π (X (.inr ())))
  obtain ⟨Q', p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_sym_8921 (Y := Y) (z := fun x => S *ᵥ θ x) (f := u) (k := b) aux_sym_1403 fun x m s n => by
    simpa [mulVec_smul] using (ev _ _).1 m0 x m s n
  have aux_sym_1620 := fun R (r : AuxNs4661 S Y θ b u R) => aux_sym_3308 R ((ev R _).2 fun x m s _ => by simpa using r.aux_sym_43 m s)
  obtain rfl := Polynomial.eq_of_monic_of_dvd_of_natDegree_le aux_sym_1403 p1 (aux_sym_1620 _ ⟨p1, aux_sym_838, aux_sym_2364⟩) p2
  refine ⟨Q', ⟨p1, aux_sym_838, aux_sym_2364⟩, Polynomial.natDegree_le_of_dvd (aux_sym_1620 Q q) q.1.ne_zero, fun w t r => ?_⟩
  obtain ⟨ψ, e1, e⟩ := aux_sym_4565 w t r
  have e2 : ψ.comp π = eval fun j => ψ (π (X j)) := ringHom_ext (fun a => by simpa [φ, aux_decl_292] using e1 (C a)) fun _ => by simp
  refine ⟨fun j => ψ (π (X j)), fun p m => (RingHom.congr_fun e2 p).symm.trans ((congrArg ψ (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans
    (map_zero _)), funext fun i => ?_, e⟩
  have := (RingHom.congr_fun e2 _).symm.trans (e1 (X i))
  simpa [aux_decl_292, mulVec, dotProduct] using this

end AuxNs5875.AuxNs399
