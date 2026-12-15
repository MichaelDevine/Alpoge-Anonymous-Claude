import Proofs.ArtinGalois.ArtinGaloisNs2428CardAbsProd

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.ArtinGaloisNs2428
open MvPolynomial IntermediateField MatrixLinearSysNs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

theorem core_arithmetic_exists_lem_704 {B : Type} [CommRing B] (f : B →+* Ω) (q : Ideal B) [q.IsPrime] (h : RingHom.ker f ≤ q) :
    ∃ V : ValuationSubring Ω, ∀ b, f b ∈ V ∧ (V.valuation (f b) < 1 ↔ b ∈ q) := by
  let g : B →+* AlgebraicClosure q.ResidueField := (algebraMap q.ResidueField _).comp (algebraMap B q.ResidueField)
  have hg : ∀ b, g b = 0 ↔ b ∈ q := fun b =>
    (map_eq_zero (algebraMap q.ResidueField (AlgebraicClosure q.ResidueField))).trans Ideal.algebraMap_residueField_eq_zero
  obtain ⟨s, hs⟩ := f.rangeRestrict_surjective.hasRightInverse
  obtain ⟨V, h1, ξ, h2, h3⟩ := val_iff_lem_320 f.range (f.rangeRestrict.liftOfRightInverse s hs
    ⟨g, fun b hb => (hg b).2 (h (congrArg Subtype.val hb))⟩)
  refine ⟨V, fun b => ⟨h1 ⟨b, rfl⟩, ?_⟩⟩
  have := h2 (f.rangeRestrict b)
  rw [RingHom.liftOfRightInverse_comp_apply] at this
  exact (h3 ⟨f b, h1 ⟨b, rfl⟩⟩).symm.trans ((Eq.congr_left this).trans (hg b))
theorem artin_galois_prop_of_mvpoly_poly_lem_242 (hO : Over k O) (x : ι → Ω) (w : Fin m → MvPolynomial ι k) (h : MvPolynomial ι k)
    (H : ∀ (j : ℕ) (Q : MvPolynomial (Fin m) Ω) (P : MvPolynomial ι Ω), MatrixLinearNs730 Q E → MatrixLinearNs730 Q O → MatrixLinearNs730 P E →
      (∀ α, O.valuation (P.coeff α) < 1) → aeval x h ^ j * eval (fun a => aeval x (w a)) Q = eval x P →
      ∀ α, O.valuation (Q.coeff α) < 1) : SchemesCurvesNs922 E O x m h := by
  let A := O.comap (algebraMap E Ω)
  let c : k →+* A := (algebraMap k E).codRestrict A hO
  let ev : MvPolynomial ι A →+* Ω := eval₂Hom (convexMeasureDef_4 E O) x
  let b : MvPolynomial (Fin m) A →ₐ[A] MvPolynomial ι A := bind₁ fun a => MvPolynomial.map c (w a)
  have e1 : ∀ T, ev (MvPolynomial.map c T) = aeval x T := fun T => eval₂Hom_map_hom _ _ _ _
  have e2 : ∀ Q, ev (b Q) = eval₂Hom (convexMeasureDef_4 E O) (fun a => aeval x (w a)) Q := fun Q => by
    rw [← funext fun a => e1 (w a)]; exact eval₂Hom_bind₁ _ _ _ _
  have matrix_linear_eq_lem_9940 : ∀ {σ : Type} (T : MvPolynomial σ A), MvPolynomial.map (IsLocalRing.residue A) T = 0 ↔
      ∀ α, O.valuation (convexMeasureDef_4 E O (T.coeff α)) < 1 := fun T => by
    rw [MvPolynomial.ext_iff]
    refine forall_congr' fun α => ?_
    rw [coeff_map]
    exact (core_arithmetic_eventually_lem_10 _).trans (val_iff_lem_372 _ _ _)
  let M : Submonoid (MvPolynomial ι A) :=
    { carrier := {T | ∃ (j : ℕ) (Q : _), MvPolynomial.map (IsLocalRing.residue A) Q ≠ 0 ∧
        T = MvPolynomial.map c h ^ j * b Q}
      one_mem' := ⟨0, 1, by simp, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i, P, h1, rfl⟩ ⟨j, Q, h2, rfl⟩
        exact ⟨i + j, P * Q, by rw [map_mul]; exact mul_ne_zero h1 h2, by rw [map_mul]; ring⟩ }
  obtain ⟨q, hq, h1, h2⟩ := (RingHom.ker (MvPolynomial.map (IsLocalRing.residue A)) ⊔
      RingHom.ker ev).exists_le_prime_disjoint M (Set.disjoint_left.2 (by
    rintro _ hT ⟨j, Q, h1, rfl⟩
    obtain ⟨P, hP, T, hT, e⟩ := Submodule.mem_sup.1 hT
    refine h1 ((matrix_linear_eq_lem_9940 Q).2 fun α => ?_)
    rw [← coeff_map]
    refine H j _ (MvPolynomial.map (convexMeasureDef_4 E O) P) (fun α => ?_) (fun α => ?_) (fun α => ?_) (fun α => ?_) ?_ α
    · rw [coeff_map]; exact (Q.coeff α).1.2
    · rw [coeff_map]; exact (Q.coeff α).2
    · rw [coeff_map]; exact (P.coeff α).1.2
    · rw [coeff_map]; exact (matrix_linear_eq_lem_9940 P).1 hP α
    · have := congrArg ev e
      rw [map_add, show ev T = 0 from hT, add_zero, map_mul, map_pow, e1, e2] at this
      rw [eval_map, eval_map]; exact this.symm))
  obtain ⟨V, hV⟩ := core_arithmetic_exists_lem_704 ev q (le_sup_right.trans h1)
  have hC : ∀ a : A, ev (C a) = a := fun a => eval₂Hom_C _ _ _
  have hE : ∀ a ∈ E, a ∈ V ↔ a ∈ O := fun a ha => ⟨fun h => by
    by_contra hn
    have a1 : O.valuation a⁻¹ < 1 := val_iff_lem_476.2 (Or.inr (by rwa [inv_inv]))
    let t : A := ⟨⟨a⁻¹, inv_mem ha⟩, (O.valuation_le_one_iff _).1 a1.le⟩
    have a2 := (hV (C t)).2.2 (h1 (Ideal.mem_sup_left (by
      rw [RingHom.mem_ker, map_C, (core_arithmetic_eventually_lem_10 t).2 ((val_iff_lem_372 _ _ _).2 a1), map_zero])))
    rw [hC] at a2
    rcases val_iff_lem_476.1 (show V.valuation a⁻¹ < 1 from a2) with e | e
    · exact hn (inv_eq_zero.1 e ▸ zero_mem _)
    · exact e (by rwa [inv_inv]), fun h => by have := (hV (C ⟨⟨a, ha⟩, h⟩)).1; rwa [hC] at this⟩
  refine ⟨V, ⟨hE, fun j => ?_, w, fun P mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 α => ?_⟩, ?_⟩
  · have := (hV (X j)).1
    rwa [show ev (X j) = x j from eval₂Hom_X' _ _ _] at this
  · obtain ⟨Q, rfl⟩ := convex_measure_eq_lem_2872 A.subtype P fun α => ⟨⟨_, (hE _ (P.coeff α).2).1 (mvpoly_poly_eq_lem_1986 α)⟩, rfl⟩
    rw [mvpoly_poly_eq_lem_200, ← e2] at polynomial_rings_eq_lem_4406
    rw [coeff_map]
    refine (mvpoly_poly_val_iff_lem hE (Subtype.property _)).2 ((matrix_linear_eq_lem_9940 Q).1 ?_ α)
    by_contra hn
    exact Set.disjoint_left.1 h2 ((hV _).2.1 polynomial_rings_eq_lem_4406) ⟨0, Q, hn, by simp⟩
  · rw [← e1]
    exact tensor_liouville_eq_zero_lem_2 (hV _).1 fun e => Set.disjoint_left.1 h2 ((hV _).2.1 e) ⟨1, 1, by simp, by simp⟩

end
end ArtinGaloisNs3042.ArtinGaloisNs2428
