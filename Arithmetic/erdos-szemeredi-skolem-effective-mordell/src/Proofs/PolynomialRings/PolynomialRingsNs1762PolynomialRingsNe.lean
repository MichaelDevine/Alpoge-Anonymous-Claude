module
public import Proofs.PolynomialRings.PolynomialRingsNs1762LocAbelianHeights36

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped Nat

theorem polynomial_rings_ne_zero_lem_352 {k : Type} [Field k] {a b : ℕ} (hab : a ≤ b) (h : (b ! : k) ≠ 0) :
    (a ! : k) ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hab
  intro ha
  apply h
  rw [hm, Nat.cast_mul, ha, zero_mul]

theorem polynomial_rings_ne_zero_lem_210 {k : Type} [Field k] {n b : ℕ} (hn : 0 < n) (hnb : n ≤ b) (h : (b ! : k) ≠ 0) :
    (n : k) ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hn hnb
  intro ha
  apply h
  rw [hm, Nat.cast_mul, ha, zero_mul]

theorem polynomial_rings_ne_zero_lem_94 {k : Type} [Field k] {z : ℤ} {b : ℕ} (hz : z ≠ 0) (hzb : z.natAbs ≤ b)
    (h : (b ! : k) ≠ 0) : (z : k) ≠ 0 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · have hn : 0 < n := by omega
    have := polynomial_rings_ne_zero_lem_210        hn (by simpa using hzb) h
    exact_mod_cast this
  · have hn : 0 < n := by omega
    have := polynomial_rings_ne_zero_lem_210        hn (by simpa using hzb) h
    rw [Int.cast_neg, neg_ne_zero]
    exact_mod_cast this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_960 {σ ι : Type} (k : Type) [CommRing k] (p : MvPolynomial σ ℤ) (b : σ → MvPolynomial ι ℤ) :
    mvpolyPolyIdealDef_42 k (aeval b p) = aeval (fun j => mvpolyPolyIdealDef_42 k (b j)) (mvpolyPolyIdealDef_42 k p) := by
  have h : (mvpolyPolyIdealDef_42 k).comp (aeval b).toRingHom =
      (aeval fun j => mvpolyPolyIdealDef_42 k (b j)).toRingHom.comp (mvpolyPolyIdealDef_42 k) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  exact congrArg (fun f => f p) h

theorem polynomial_rings_eq_of_mvpoly_poly_lem_994 {σ : Type} (k : Type) [CommRing k] (ω : k) (p : Polynomial (MvPolynomial σ ℤ)) :
    (p.map (rename some).toRingHom).map (spec k ω) = p.map (mvpolyPolyIdealDef_42 k) := by
  rw [Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp

section
variable {K ι : Type} [Field K]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_156 {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (k : Type) [Field k] (ω : k) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (h_eq_hyp_1298 : aeval w F = abelianHeightsDef_36 (aeval w u) (fun j => aeval w (base j)) (aeval w P) Q) :
    mvpolyPolyIdealDef_42 k F - (Q.map (spec k ω)).eval₂ (aeval fun j => mvpolyPolyIdealDef_42 k (base j)).toRingHom (mvpolyPolyIdealDef_42 k P) ∈
      abs_le_lem_6 w u ω := by
  set J := abs_le_lem_6 w u ω
  set F' : MvPolynomial ι ℤ := Q.eval₂ (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom P
  have hcomp : ((aeval w).toRingHom.comp (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom) =
      (aeval fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
    · simp
    · cases o <;> simp
  have hF' : aeval w F' = abelianHeightsDef_36 (aeval w u) (fun j => aeval w (base j)) (aeval w P) Q := by
    change (aeval w).toRingHom F' = _
    rw [Polynomial.hom_eval₂, hcomp]
    rfl
  have h1 : mvpolyPolyIdealDef_42 k F - mvpolyPolyIdealDef_42 k F' ∈ J := by
    rw [← map_sub]
    refine le_sup_left (a := (primePrimeDef w).map (mvpolyPolyIdealDef_42 k)) (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker, map_sub, h_eq_hyp_1298, hF', sub_self]
  have hu : Ideal.Quotient.mk J (mvpolyPolyIdealDef_42 k u) = Ideal.Quotient.mk J (C ω) := by
    rw [Ideal.Quotient.eq]
    exact le_sup_right (a := (primePrimeDef w).map (mvpolyPolyIdealDef_42 k)) (Ideal.subset_span rfl)
  have hφ : (Ideal.Quotient.mk J).comp ((mvpolyPolyIdealDef_42 k).comp (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom) =
      (Ideal.Quotient.mk J).comp ((aeval fun j => mvpolyPolyIdealDef_42 k (base j)).toRingHom.comp (spec k ω)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
    · simp
    · cases o with
      | none => simpa using hu
      | some j => simp
  have h2 : mvpolyPolyIdealDef_42 k F' - (Q.map (spec k ω)).eval₂ (aeval fun j => mvpolyPolyIdealDef_42 k (base j)).toRingHom (mvpolyPolyIdealDef_42 k P) ∈ J := by
    rw [← Ideal.Quotient.eq]
    have e1 := Polynomial.hom_eval₂ Q (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom
      ((Ideal.Quotient.mk J).comp (mvpolyPolyIdealDef_42 k)) P
    have e2 := Polynomial.hom_eval₂ Q ((aeval fun j => mvpolyPolyIdealDef_42 k (base j)).toRingHom.comp (spec k ω))
      (Ideal.Quotient.mk J) (mvpolyPolyIdealDef_42 k P)
    rw [Polynomial.eval₂_map]
    simp only [RingHom.comp_apply] at e1 e2
    rw [e1, e2]
    congr 1
  simpa using J.add_mem h1 h2
end

end Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
