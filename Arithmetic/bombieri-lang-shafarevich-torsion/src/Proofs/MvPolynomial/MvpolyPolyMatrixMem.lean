import Proofs.MvPolynomial.MvpolyMatrixDet128
set_option autoImplicit false

open MvPolynomial

namespace aux_sym_7646.E.AuxNs6235
variable {N : ℕ} {A L J V : Type} [CommRing A] [Field L] {ι : A →+* L} {Z : Set L}

theorem lift (aux_sym_5944 : Z ⊆ Set.range ι) {q : MvPolynomial V L} (h : ∀ α, q.coeff α ∈ Z) : ∃ q₀, map ι q₀ = q := by
  choose a ha using fun α => aux_sym_5944 (h α)
  refine ⟨∑ α ∈ q.support, monomial α (a α), ?_⟩
  simp only [map_sum, map_monomial, ha]
  exact q.as_sum.symm

theorem aux_decl_44 [Fintype J] (i : Function.Injective ι) (aux_sym_5944 : Z ⊆ Set.range ι) {H : J → aux_sym_123 N L} {f : aux_sym_123 N L} {b : ℕ}
    (h : ∃ q : J → aux_sym_123 N L, (∀ j, (q j).totalDegree ≤ b ∧ ∀ α, (q j).coeff α ∈ Z) ∧ f = ∑ j, q j * H j) {H₀ : J → aux_sym_123 N A}
    {f₀ : aux_sym_123 N A} (hH : ∀ j, map ι (H₀ j) = H j) (hf : map ι f₀ = f) : f₀ ∈ gen H₀ := by
  obtain ⟨q, hq, e⟩ := h
  choose q₀ h₀ using fun j => lift aux_sym_5944 (hq j).2
  rw [map_injective ι i (show map ι f₀ = map ι (∑ j, q₀ j * H₀ j) by simp only [map_sum, map_mul, h₀, hH, hf, e])]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem aux_sym_4720 {c : ℕ} (G : J → aux_sym_123 N A) (a : Fin c → J) (κ : Fin c → Fin N) : map ι (aux_sym_14 G a κ) = aux_sym_14 (aux_sym_10091 ι G) a κ := by
  rw [aux_sym_14, aux_sym_14, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map.symm)

theorem aux_sym_7754 {k : Type} [Field k] {φ : A →+* k} {x : Fin N → k} {H : J → aux_sym_123 N A} (h : ∀ j, eval₂ φ x (H j) = 0) :
    ∀ f ∈ gen H, eval₂ φ x f = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (Set.range_subset_iff.2 h)

theorem int [Algebra A L] (aux_sym_5944 : Z ⊆ Set.range (algebraMap A L)) {e : ℕ} {t : L}
    (h : ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ Z) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)) : IsIntegral A t := by
  obtain ⟨a, ha, q⟩ := h
  choose b hb using fun k => aux_sym_5944 (ha k)
  refine ⟨_, Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b), ?_⟩
  simp [Polynomial.eval₂_finsetSum, hb, q]

theorem aux_sym_2770 [Algebra A L] {G : J → aux_sym_123 N A} {P P' : Matrix (Fin N) (Fin N) L} (e : P * P' = 1)
    (h : ∀ i, (∀ j, eval (P i) (aux_sym_10091 (algebraMap A L) G j) = 0) ∧ ∀ j, IsIntegral A (P i j) ∧ IsIntegral A (P' i j))
    {k : Type} [Field k] {φ : A →+* k} (ψ : integralClosure A L →+* k) (hψ : ψ.comp (algebraMap A _) = φ) (l : Fin N → k)
    (hl : ∀ x, aux_sym_7508 (gen G) φ x → ∑ i, l i * x i = 0) : l = 0 := by
  let Q : Matrix (Fin N) (Fin N) (integralClosure A L) := Matrix.of fun i j => ⟨P i j, ((h i).2 j).1⟩
  let Q' : Matrix (Fin N) (Fin N) (integralClosure A L) := Matrix.of fun i j => ⟨P' i j, ((h i).2 j).2⟩
  let s := (integralClosure A L).val.toRingHom
  have e1 : Q * Q' = 1 := Matrix.map_injective (f := s) Subtype.val_injective
    ((map_mul s.mapMatrix Q Q').trans (e.trans (map_one s.mapMatrix).symm))
  have e2 : ψ.mapMatrix Q * ψ.mapMatrix Q' = 1 := by rw [← map_mul, e1, map_one]
  refine Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_ne_zero_of_right_inverse e2) (_root_.funext fun i => ?_)
  refine Eq.trans (dotProduct_comm _ _) (hl (ψ.mapMatrix Q i) ⟨fun z => ?_, aux_sym_7754 fun j => ?_⟩)
  · exact Matrix.det_ne_zero_of_right_inverse e2 (Matrix.det_eq_zero_of_row_eq_zero i (congrFun z))
  · have : eval₂ (algebraMap A _) (Q i) (G j) = 0 := Subtype.val_injective
      ((eval₂_comp_left s _ _ _).trans ((eval_map _ _ _).symm.trans ((h i).1 j)))
    rw [← hψ, ← map_zero ψ, ← this, eval₂_comp_left]
    rfl

end aux_sym_7646.E.AuxNs6235
