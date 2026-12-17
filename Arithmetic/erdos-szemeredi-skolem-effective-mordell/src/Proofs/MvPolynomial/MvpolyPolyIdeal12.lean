module
public import Proofs.MvPolynomial.MvpolyPolyIdeal5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.AuxNs5268
open MvPolynomial

variable {k ι : Type} [Field k] {d : ℕ} {J : Ideal (MvPolynomial ι k)} {base : Fin d → MvPolynomial ι k}
  {P : MvPolynomial ι k} {den : MvPolynomial (Fin d) k} {num : ι → Polynomial (MvPolynomial (Fin d) k)}
  {W : Polynomial (MvPolynomial (Fin d) k)}

def AuxNs8.mvpolyPolyIdealDef_20 (h : AuxNs8 J base P den num W) :
    Polynomial (MvPolynomial (Fin d) k) ⧸ Ideal.span {W} →+* MvPolynomial ι k ⧸ J :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk J).comp (Polynomial.eval₂RingHom (aeval base).toRingHom P))
    fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.2 h.aeval_eval_fld, mul_zero]

def AuxNs8.auxDef_8499 (h : AuxNs8 J base P den num W) :
    mvpolyPolyIdealDef_15 W den →+* Localization.Away (Ideal.Quotient.mk J (aeval base den)) :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))
    (g := (algebraMap _ _).comp h.mvpolyPolyIdealDef_20) (by
      rw [RingHom.comp_apply, AuxNs8.mvpolyPolyIdealDef_20, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact IsLocalization.Away.algebraMap_isUnit _)

theorem AuxNs8.ideal_alg_hom_eq_of_mvpoly_lem_3 (h : AuxNs8 J base P den num W) (a : Polynomial (MvPolynomial (Fin d) k)) :
    h.auxDef_8499 (mvpolyRingHomAlgHomDef W den a) = algebraMap _ _ (Ideal.Quotient.mk J (a.eval₂ (aeval base).toRingHom P)) := by
  rw [mvpolyRingHomAlgHomDef, RingHom.comp_apply, AuxNs8.auxDef_8499, IsLocalization.Away.lift_eq, RingHom.comp_apply, AuxNs8.mvpolyPolyIdealDef_20,
    Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_eval₂RingHom]

theorem AuxNs8.ideal_alg_hom_eq_of_mvpoly_lem_4 (h : AuxNs8 J base P den num W) (x : MvPolynomial ι k) :
    h.auxDef_8499 (mvpolyIdealRingHomDef_15 W den num x) = algebraMap _ _ (Ideal.Quotient.mk J x) := by
  suffices e : h.auxDef_8499.comp (mvpolyIdealRingHomDef_15 W den num) = (algebraMap _ _).comp (Ideal.Quotient.mk J) from
    congrArg (fun f => f x) e
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, RingHom.comp_apply, mvpolyIdealRingHomDef_15, eval₂Hom_C]
    show h.auxDef_8499 (mvpolyRingHomAlgHomDef W den (Polynomial.C (C c))) = algebraMap _ _ (Ideal.Quotient.mk J (C c))
    rw [h.ideal_alg_hom_eq_of_mvpoly_lem_3, Polynomial.eval₂_C]
    simp
  · intro l
    have aux_sym_6589 : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (aeval base den)))
        (Ideal.Quotient.mk J (aeval base den)) *
        h.auxDef_8499 (IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))) = 1 := by
      have hc := h.ideal_alg_hom_eq_of_mvpoly_lem_3 (Polynomial.C den)
      rw [Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc
      rw [← hc, mvpolyRingHomAlgHomDef, RingHom.comp_apply, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have he : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (aeval base den)))
        (Ideal.Quotient.mk J (aeval base den)) * algebraMap _ _ (Ideal.Quotient.mk J (X l)) =
        algebraMap _ _ (Ideal.Quotient.mk J ((num l).eval₂ (aeval base).toRingHom P)) := by
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq.2 (h.aeval_eval_fld_2 l)]
    rw [RingHom.comp_apply, RingHom.comp_apply, mvpolyIdealRingHomDef_15, eval₂Hom_X', map_mul, h.ideal_alg_hom_eq_of_mvpoly_lem_3]
    linear_combination (-h.auxDef_8499 (IsLocalization.Away.invSelf
      (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den)))) * he +
      algebraMap _ _ (Ideal.Quotient.mk J (X l)) * aux_sym_6589

theorem AuxNs8.aeval_eval_eq_of_mvpoly_lem_42 (h : AuxNs8 J base P den num W) (a : Polynomial (MvPolynomial (Fin d) k)) :
    mvpolyIdealRingHomDef_15 W den num (a.eval₂ (aeval base).toRingHom P) = mvpolyRingHomAlgHomDef W den a := by
  have hR : (mvpolyIdealRingHomDef_15 W den num).comp (aeval base).toRingHom = (mvpolyRingHomAlgHomDef W den).comp Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [mvpolyIdealRingHomDef_15]
    · intro j
      simpa using h.poly_fld_9 j
  conv_rhs => rw [← Polynomial.eval₂_C_X (p := a)]
  rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, hR, h.poly_fld_14]

theorem of_poly_lem_179 (hW : W.Monic) (hirr : Irreducible W) (hden : den ≠ 0) : IsDomain (mvpolyPolyIdealDef_15 W den) := by
  have : (Ideal.span {W}).IsPrime :=
    (Ideal.span_singleton_prime hW.ne_zero).2 (UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr)
  have hc : Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den) ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have aux_sym_8921 := hW.natDegree_le_of_dvd (Polynomial.C_ne_zero.2 hden) h0
    rw [Polynomial.natDegree_C, Nat.le_zero, hW.natDegree_eq_zero] at aux_sym_8921
    exact hirr.not_isUnit (aux_sym_8921 ▸ isUnit_one)
  exact Localization.Away.isDomain hc

theorem AuxNs8.of_mvpoly_poly_lem_5 (h : AuxNs8 J base P den num W) (hW : W.Monic) (hden : den ≠ 0)
    {A B : Polynomial (MvPolynomial (Fin d) k)} (hAB : W = A * B)
    (hA : A.eval₂ (aeval base).toRingHom P ∈ J) : IsUnit B := by
  have h0 : mvpolyRingHomAlgHomDef W den A = 0 := by
    rw [← h.aeval_eval_eq_of_mvpoly_lem_42]
    exact h.fld_944 _ hA
  rw [mvpolyRingHomAlgHomDef, RingHom.comp_apply] at h0
  obtain ⟨⟨m, hm⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))) _ _).1 h0
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  dsimp only at hn
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hAB,
    mul_comm (Polynomial.C den ^ n) A] at hn
  have h_step_37854 : A ≠ 0 := by
    rintro rfl
    exact hW.ne_zero (by rw [hAB, zero_mul])
  have hdvd : B ∣ Polynomial.C den ^ n := (mul_dvd_mul_iff_left h_step_37854).1 hn
  have hB0 : B.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero _ (Polynomial.C_ne_zero.2 hden))
    rw [← Polynomial.C_pow, Polynomial.natDegree_C] at hle
    omega
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB]
    exact hW
  have hcoeff : B.leadingCoeff = B.coeff 0 := by rw [Polynomial.leadingCoeff, hB0]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hB0, Polynomial.isUnit_C, ← hcoeff]
  exact IsUnit.of_mul_eq_one_right _ hlc

theorem AuxNs8.of_poly_aeval_lem_2 (h : AuxNs8 J base P den num W) (hW : W.Monic) (hirr : Irreducible W) (hden : den ≠ 0)
    (hreg : ∀ x, aeval base den * x ∈ J → x ∈ J) : J.IsPrime := by
  have := of_poly_lem_179 hW hirr hden
  have aux_sym_5406 : ∀ (n : ℕ) (y : MvPolynomial ι k), aeval base den ^ n * y ∈ J → y ∈ J := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_assoc] at hy
      exact ih y (hreg _ hy)
  have hmem : ∀ x, mvpolyIdealRingHomDef_15 W den num x = 0 → x ∈ J := by
    intro x hx
    have h1 := h.ideal_alg_hom_eq_of_mvpoly_lem_4 x
    rw [hx, map_zero] at h1
    obtain ⟨⟨m, hm⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (Ideal.Quotient.mk J (aeval base den))) _ _).1 h1.symm
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
    dsimp only at hn
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact aux_sym_5406 n x hn
  refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
  · have h1 := h.fld_944 1 ((Ideal.eq_top_iff_one _).1 htop)
    rw [map_one] at h1
    exact one_ne_zero h1
  · have h1 := h.fld_944 _ hxy
    rw [map_mul, mul_eq_zero] at h1
    exact h1.imp (hmem x) (hmem y)

theorem AuxNs8.irreducible (h : AuxNs8 J base P den num W) (hW : W.Monic) (aux_sym_8921 : 0 < W.natDegree) (hden : den ≠ 0)
    (aux_sym_5952 : J.IsPrime) : Irreducible W := by
  refine ⟨Polynomial.not_isUnit_of_natDegree_pos _ aux_sym_8921, fun A B hAB => ?_⟩
  have aux_sym_398 := h.aeval_eval_fld
  rw [hAB, Polynomial.eval₂_mul] at aux_sym_398
  rcases aux_sym_5952.mem_or_mem aux_sym_398 with hA | hB
  · exact Or.inr (h.of_mvpoly_poly_lem_5 hW hden hAB hA)
  · exact Or.inl (h.of_mvpoly_poly_lem_5 hW hden (hAB.trans (mul_comm A B)) hB)

end aux_sym_5167.AuxNs2876.AuxNs5268
