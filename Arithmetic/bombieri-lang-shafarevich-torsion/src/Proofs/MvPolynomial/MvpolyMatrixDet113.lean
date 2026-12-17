import Proofs.NumberField.NumberFieldMvpolyMatrixDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
section
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {A B : aux_sym_7951 κ 2}
theorem aux_lem_3786 (h : AuxNs781 A) : AuxNs781 (map (algebraMap κ L) A) := (AuxNs781.mvpoly_eq_lem_164 (h.2.map _)
  ((map_ne_zero_iff _ (map_injective _ (algebraMap κ L).injective)).2 h.1)).1
theorem aux_lem_289 (h : IsRelPrime A B) : IsRelPrime (map (algebraMap κ L) A) (map (algebraMap κ L) B) := by
  rintro D ⟨A', a⟩ ⟨B', b⟩
  have j := (algebraMap κ L).injective
  rcases eq_or_ne A 0 with rfl | n
  · exact isUnit_of_mul_isUnit_left (b ▸ (isRelPrime_zero_left.1 h).map (map (algebraMap κ L)))
  have n' := a.symm.trans_ne ((map_ne_zero_iff _ (map_injective _ j)).2 n)
  obtain ⟨μ, m⟩ := ne_zero_iff.1 (right_ne_zero_of_mul n')
  obtain ⟨φ, Φ, f1, f2, aux_sym_2616⟩ := mvpoly_coeff_ne_zero_of_ring_hom_lem (σ := Fin 3) (algebraMap κ L) m
  have k : ∀ P H, Φ (H * map (algebraMap κ L) P) = Φ H * P := fun P H => MvPolynomial.ext _ _ fun ν => by
    simp only [(aux_sym_2616 _).1, coeff_mul, map_sum, coeff_map, f2]
  have d := totalDegree_le_of_dvd_of_isDomain (h.dvd_of_dvd_mul_right (Dvd.intro_left _ ((k A B').symm.trans
    ((congrArg Φ (by rw [a, b]; ring)).trans (k B A'))))) (ne_zero_iff.2 ⟨μ, ((aux_sym_2616 _).1 μ).trans_ne f1⟩)
  have d1 : (Φ A').totalDegree ≤ A'.totalDegree := Finset.sup_mono fun ν x => mem_support_iff.2 fun z =>
    mem_support_iff.1 x (by rw [(aux_sym_2616 _).1, z, map_zero])
  have d2 : (D * A').totalDegree = A.totalDegree := by rw [← a, totalDegree, support_map_of_injective _ j]; rfl
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul n') (right_ne_zero_of_mul n')] at d2
  have e := totalDegree_eq_zero_iff_eq_C.1 (show D.totalDegree = 0 by omega)
  rw [e]
  exact (IsUnit.mk0 _ fun z => left_ne_zero_of_mul n' (by rw [e, z, map_zero])).map C
theorem aux_lem_33416 [CharZero κ] (s : Squarefree A) : Squarefree (map (algebraMap κ L) A) := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (s.ne_zero rfl).elim
  | h₂ x u => exact (u.map _).squarefree
  | h₃ a p _ hp ih =>
    rw [squarefree_mul_iff] at s
    obtain ⟨c, hc⟩ := AuxNs.mvpoly_lem_4 hp s.2.1 dvd_rfl
    rw [map_mul, squarefree_mul_iff]
    refine ⟨aux_lem_289 s.1, fun D ⟨E, e⟩ => aux_lem_289 (hp.irreducible.isRelPrime_iff_not_dvd.2 hc) ⟨D * E, by rw [e, mul_assoc]⟩ ?_,
      ih s.2.2⟩
    rw [← pderiv_map, e]
    exact ⟨2 * pderiv c D * E + D * pderiv c E, by simp only [pderiv_mul]; ring⟩
end
theorem eq_of_ring_hom_lem_25 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (P : Fin 3 → MvPolynomial (Fin 3) R) :
    map φ (of fun i j => pderiv j (P i)).det = (of fun i j => pderiv j (map φ (P i))).det := by
  rw [RingHom.map_det]; exact congrArg det (Matrix.ext fun i j => pderiv_map.symm)
theorem of_mvpoly_subfield_lem_3 {k τ : Type} [Field k] {k₀ : Subfield k} {F : τ → MvPolynomial τ k} {A : MvPolynomial τ k}
    (h : ∀ i, AuxStruct101 k₀ (F i)) (a : AuxStruct101 k₀ A) : AuxStruct101 k₀ (bind₁ F A) := by
  have e : ∀ {P : MvPolynomial τ k}, AuxStruct101 k₀ P → ∃ P', map k₀.subtype P' = P := fun {P} x =>
    mem_range_map_iff_coeffs_subset.2 fun c m => let ⟨α, _, y⟩ := mem_coeffs_iff.1 m; ⟨⟨_, x α⟩, y.symm⟩
  choose F' hF using fun i => e (h i)
  obtain ⟨A', rfl⟩ := e a
  rw [← funext hF, ← map_bind₁]
  exact fun α => coeff_map k₀.subtype _ α ▸ Subtype.property _

end aux_sym_10004.AuxNs3998.U
