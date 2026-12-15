module
public import Proofs.ArtinGalois.AbelianHeightsMvpolyPoly572

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {n : ℕ}

private def mvpolyPolyDef_946 (S : Finset (Fin n)) :
    MvPolynomial S ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
  rename fun i : S => (i : Fin n).castSucc

private def mvpolyPolyDef_516 (S : Finset (Fin n)) :
    Polynomial (MvPolynomial S ℤ) →+* MvPolynomial (Fin (n + 1)) ℤ :=
  Polynomial.eval₂RingHom (mvpolyPolyDef_946 S).toRingHom (X (Fin.last n))

private theorem poly_eq_of_mvpoly_lem_2 (S : Finset (Fin n)) (k : ℕ) (a : MvPolynomial S ℤ) :
    mvpolyPolyDef_516 S (Polynomial.monomial k a) =
      mvpolyPolyDef_946 S a * X (Fin.last n) ^ k := by
  simp only [mvpolyPolyDef_516, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

private def mvpolyPolyDef_414 (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] Polynomial (MvPolynomial (Fin n) ℤ) :=
  aeval (Fin.lastCases Polynomial.X fun i => Polynomial.C (X i))

private theorem deg_eq_zero_of_mvpoly_poly_lem_8 {σ : Type*} {i : σ} {f : MvPolynomial σ ℤ}
    (h : i ∉ f.vars) : f.degreeOf i = 0 := by
  apply Nat.le_zero.mp
  rw [degreeOf_le_iff]
  intro m hm
  by_contra coeff_ne_zero_of_val_lem
  exact h ((mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩)

private theorem artin_galois_ne_of_mvpoly_poly_lem (S : Finset (Fin n)) (a : MvPolynomial S ℤ) :
    ∀ v ∈ (mvpolyPolyDef_946 S a).vars,
      v ≠ Fin.last n ∧ ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc := by
  classical
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ a core_arithmetic_eq_lem_15176)
  refine ⟨Fin.castSucc_ne_last _, fun x hx heq => ?_⟩
  have hix : (i : Fin n) = x := Fin.castSucc_injective _ heq
  exact (Finset.mem_sdiff.mp hx).2 (hix ▸ i.2)

private theorem supp_abs_ne_of_mvpoly_poly_lem (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    mvpolyPolyDef_516 S p ∈
      supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} := by
  simp only [mvpolyPolyDef_516, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · exact mem_supported.mpr fun v core_arithmetic_eq_lem_15176 => (artin_galois_ne_of_mvpoly_poly_lem S _ v core_arithmetic_eq_lem_15176).2
  · exact X_mem_supported.mpr fun x _ h => Fin.castSucc_ne_last x h.symm

private theorem deg_nat_deg_le_of_mvpoly_poly_lem (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    (mvpolyPolyDef_516 S p).degreeOf (Fin.last n) ≤ p.natDegree := by
  classical
  simp only [mvpolyPolyDef_516, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [deg_eq_zero_of_mvpoly_poly_lem_8 fun h =>
    (artin_galois_ne_of_mvpoly_poly_lem S _ _ h).1 rfl, zero_add]
  refine (degreeOf_pow_le _ _ _).trans ?_
  simp only [degreeOf_X, ↓reduceIte, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem poly_deriv_eq_of_mvpoly_lem_14 (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    pderiv (Fin.last n) (mvpolyPolyDef_516 S p) =
      mvpolyPolyDef_516 S (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
    have h0 : pderiv (Fin.last n) (mvpolyPolyDef_946 S a) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun h => (artin_galois_ne_of_mvpoly_poly_lem S a _ h).1 rfl
    simp only [mvpolyPolyDef_516, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, pderiv_mul, h0, pderiv_pow, pderiv_X_self,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, map_natCast]
    ring

private theorem sum_eq_lem_204 (lam : Fin n → ℤ) :
    mvpolyPolyDef_572 lam (X (Fin.last n)) = ∑ l, C (lam l) * X l := by
  rw [mvpolyPolyDef_572, aeval_X, Fin.lastCases_last]

private theorem artin_galois_eq_lem_5486 (lam : Fin n → ℤ) (i : Fin n) :
    mvpolyPolyDef_572 lam (X i.castSucc) = X i := by
  rw [mvpolyPolyDef_572, aeval_X, Fin.lastCases_castSucc]

private theorem artin_galois_eq_of_mvpoly_poly_lem_96 (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (a : MvPolynomial S ℤ) :
    mvpolyPolyDef_572 lam (mvpolyPolyDef_946 S a) = rename (fun i : S => (i : Fin n)) a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_946, mvpolyPolyDef_572]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, mvpolyPolyDef_946, rename_X, rename_X,
      artin_galois_eq_lem_5486]

private theorem sum_eq_of_mvpoly_poly_lem_18 (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (p : Polynomial (MvPolynomial S ℤ)) :
    mvpolyPolyDef_572 lam (mvpolyPolyDef_516 S p) =
      p.eval₂ (rename fun i : S => (i : Fin n)).toRingHom (∑ l, C (lam l) * X l) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | monomial k a =>
    simp only [mvpolyPolyDef_516, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      map_mul, map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      artin_galois_eq_of_mvpoly_poly_lem_96, sum_eq_lem_204]

private theorem artin_galois_eq_of_mvpoly_poly_lem_204 (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    mvpolyPolyDef_414 n (mvpolyPolyDef_516 S p) =
      p.map (rename fun i : S => (i : Fin n)).toRingHom := by
  have h_supp_mem_hyp_54 : ∀ a : MvPolynomial S ℤ, mvpolyPolyDef_414 n (mvpolyPolyDef_946 S a) =
      Polynomial.C (rename (fun i : S => (i : Fin n)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp [mvpolyPolyDef_946, mvpolyPolyDef_414]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      simp [mvpolyPolyDef_946, mvpolyPolyDef_414]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | monomial k a =>
    rw [poly_eq_of_mvpoly_lem_2, map_mul, map_pow, h_supp_mem_hyp_54, Polynomial.map_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mvpolyPolyDef_414]

private theorem deg_nat_deg_le_of_mvpoly_poly_lem_6 (f : MvPolynomial (Fin (n + 1)) ℤ) :
    (mvpolyPolyDef_414 n f).natDegree ≤ f.degreeOf (Fin.last n) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine le_trans ?_ (monomial_le_degreeOf _ hm)
  have hsplit : mvpolyPolyDef_414 n (monomial m (f.coeff m)) =
      Polynomial.C (C (f.coeff m) * ∏ i : Fin n, X i ^ m i.castSucc) *
        Polynomial.X ^ m (Fin.last n) := by
    rw [mvpolyPolyDef_414, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
      Fin.prod_univ_castSucc]
    simp [map_prod]
    ring
  rw [hsplit]
  exact Polynomial.natDegree_C_mul_X_pow_le _ _

private theorem deg_nat_deg_le_of_mvpoly_poly_lem_2 (S : Finset (Fin n))
    (p : Polynomial (MvPolynomial S ℤ)) :
    p.natDegree ≤ (mvpolyPolyDef_516 S p).degreeOf (Fin.last n) := by
  calc p.natDegree = (p.map (rename fun i : S => (i : Fin n)).toRingHom).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective
          (rename_injective _ Subtype.val_injective) p).symm
    _ = (mvpolyPolyDef_414 n (mvpolyPolyDef_516 S p)).natDegree := by
        rw [artin_galois_eq_of_mvpoly_poly_lem_204]
    _ ≤ _ := deg_nat_deg_le_of_mvpoly_poly_lem_6 _

private theorem artin_galois_exists_of_mvpoly_poly_lem_52 (S : Finset (Fin n))
    (f : MvPolynomial (Fin (n + 1)) ℤ)
    (hf : ∀ v ∈ f.vars, ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc) :
    ∃ r, mvpolyPolyDef_516 S r = f := by
  have hmem : f ∈ supported ℤ {v : Fin (n + 1) | ∀ x ∈ Finset.univ \ S, v ≠ x.castSucc} :=
    mem_supported.mpr fun v core_arithmetic_eq_lem_15176 => hf v core_arithmetic_eq_lem_15176
  clear hf
  rw [supported_eq_adjoin_X] at hmem
  induction hmem using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hy
    induction v using Fin.lastCases with
    | last => exact ⟨Polynomial.X, by simp [mvpolyPolyDef_516]⟩
    | cast u =>
      have hu : u ∈ S := by
        by_contra hu
        exact core_arithmetic_eq_lem_15176 u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩) rfl
      exact ⟨Polynomial.C (X ⟨u, hu⟩), by simp [mvpolyPolyDef_516, mvpolyPolyDef_946]⟩
  | algebraMap c => exact ⟨Polynomial.C (C c), by simp [mvpolyPolyDef_516, mvpolyPolyDef_946]⟩
  | add y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r + t, by rw [map_add, hr, ht]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨r, hr⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨r * t, by rw [map_mul, hr, ht]⟩

private theorem artin_galois_exists_lem_22 {A L : Type} [CommRing A] [Field L]
    (ι : A →+* L) {c : L} (hc : c ∈ Subfield.closure (Set.range ι)) :
    ∃ d, ι d ≠ 0 ∧ ι d * c ∈ Set.range ι := by
  rw [Subfield.mem_closure_iff] at hc
  obtain ⟨y, hy, z, hz, rfl⟩ := hc
  have hr : Subring.closure (Set.range ι) = ι.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hr] at hy hz
  obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hy
  obtain ⟨d, rfl⟩ := RingHom.mem_range.mp hz
  by_cases hd : ι d = 0
  · exact ⟨1, by simp, 0, by simp [hd]⟩
  · exact ⟨d, hd, a, by field_simp⟩

private theorem poly_ne_zero_of_coeff_lem {A L : Type} [CommRing A] [Field L] (ι : A →+* L)
    (w : L) (p : Polynomial L) (hp : p ≠ 0) (hw : p.eval w = 0)
    (hc : ∀ i, ∃ d, ι d ≠ 0 ∧ ι d * p.coeff i ∈ Set.range ι) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.eval₂ ι w = 0 := by
  classical
  choose d core_arithmetic_exists_lem_828 hdc using hc
  have he : ι (∏ i ∈ p.support, d i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => core_arithmetic_exists_lem_828 i
  have hlift : Polynomial.C (ι (∏ i ∈ p.support, d i)) * p ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_C_mul]
    by_cases hi : i ∈ p.support
    · obtain ⟨a, ha⟩ := hdc i
      refine ⟨(∏ j ∈ p.support.erase i, d j) * a, ?_⟩
      rw [map_mul, ha, ← Finset.mul_prod_erase p.support d hi, map_mul]
      ring
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    rcases mul_eq_zero.mp hq.symm with h | h
    · exact he (Polynomial.C_eq_zero.mp h)
    · exact hp h
  · rw [← Polynomial.eval_map, hq, Polynomial.eval_mul, Polynomial.eval_C, hw, mul_zero]

private theorem artin_galois_prop_of_mvpoly_poly_lem_136 {L : Type} [Field L]
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) (S : Finset (Fin n)) (lam : Fin n → ℤ)
    (ι : MvPolynomial S ℤ →+* L)
    (hι : ι = ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
    (hinj : Function.Injective ι) (w : L) (hw : ψ (∑ l, C (lam l) * X l) = w)
    (g : Polynomial (MvPolynomial S ℤ)) (hg : 0 < g.natDegree) (h_step_hyp_46626 : g.eval₂ ι w = 0)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ r : Polynomial (MvPolynomial S ℤ), r.eval₂ ι w = 0 →
      r.natDegree < g.natDegree → r = 0)
    (δ : MvPolynomial S ℤ) (h : Fin n → Polynomial (MvPolynomial S ℤ)) (hδ : δ ≠ 0)
    (hh : ∀ i, ι δ * ψ (X i) = (h i).eval₂ ι w) (D : MvPolynomial S ℤ)
    (U B : Polynomial (MvPolynomial S ℤ)) (hD : D ≠ 0)
    (h_step_hyp_6948 : U * g + B * Polynomial.derivative g = Polynomial.C D) :
    ∃ s : PolynomialRingsNs2026 n, s.WittSubspaceNs8 P := by
  subst hι hw
  have h_eq_hyp_322 : ∀ p, ψ (mvpolyPolyDef_572 lam (mvpolyPolyDef_516 S p)) =
      p.eval₂ (ψ.comp (rename fun i : S => (i : Fin n)).toRingHom)
        (ψ (∑ l, C (lam l) * X l)) := by
    intro p
    rw [sum_eq_of_mvpoly_poly_lem_18, Polynomial.hom_eval₂]
  have coeff_ne_zero_of_val_lem : ∀ a, a ≠ 0 → mvpolyPolyDef_572 lam (mvpolyPolyDef_946 S a) ∉ P := by
    intro a ha hmem
    apply ha
    apply hinj
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_zero]
    rw [← artin_galois_eq_of_mvpoly_poly_lem_96 S lam]
    exact (hψ _).mpr hmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h_zmod_eq_hyp_14 : mvpolyPolyDef_946 S g.leadingCoeff * X (Fin.last n) ^ g.natDegree +
      mvpolyPolyDef_516 S g.eraseLead = mvpolyPolyDef_516 S g := by
    conv_rhs => rw [← g.eraseLead_add_C_mul_X_pow]
    simp only [mvpolyPolyDef_516, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
    ring
  refine ⟨PolynomialRingsNs2026.mk lam (Finset.univ \ S) g.natDegree (mvpolyPolyDef_946 S g.leadingCoeff)
    (mvpolyPolyDef_516 S g.eraseLead) (mvpolyPolyDef_946 S δ)
    (fun i => mvpolyPolyDef_516 S (h i)) (mvpolyPolyDef_946 S D) (mvpolyPolyDef_516 S U)
    (mvpolyPolyDef_516 S B), ?_⟩
  unfold PolynomialRingsNs2026.WittSubspaceNs8 PolynomialRingsNs2026.PolynomialRingsNs232 PolynomialRingsNs2026.degDef_2
    PolynomialRingsNs2026.mvpolyPolyDef_740 PolynomialRingsNs2026.IsArtinGaloisNePred16 PolynomialRingsNs2026.IsMvpolyPolyNePred
  dsimp only
  rw [h_zmod_eq_hyp_14]
  refine ⟨⟨hg, fun v core_arithmetic_eq_lem_15176 => artin_galois_ne_of_mvpoly_poly_lem S _ v core_arithmetic_eq_lem_15176,
    fun v core_arithmetic_eq_lem_15176 => mem_supported.mp (supp_abs_ne_of_mvpoly_poly_lem S _) core_arithmetic_eq_lem_15176, ?_,
    fun v core_arithmetic_eq_lem_15176 => artin_galois_ne_of_mvpoly_poly_lem S _ v core_arithmetic_eq_lem_15176,
    fun x _ v core_arithmetic_eq_lem_15176 => mem_supported.mp (supp_abs_ne_of_mvpoly_poly_lem S _) core_arithmetic_eq_lem_15176,
    fun v core_arithmetic_eq_lem_15176 => artin_galois_ne_of_mvpoly_poly_lem S _ v core_arithmetic_eq_lem_15176, ?_⟩, ?_, ?_,
    coeff_ne_zero_of_val_lem _ (Polynomial.leadingCoeff_ne_zero.mpr hg0), coeff_ne_zero_of_val_lem _ hδ, coeff_ne_zero_of_val_lem _ hD, ?_⟩
  · rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero g with hlt | h0
    · exact (deg_nat_deg_le_of_mvpoly_poly_lem S _).trans_lt hlt
    · rw [h0, map_zero, degreeOf_zero]
      exact hg
  · rw [poly_deriv_eq_of_mvpoly_lem_14, ← map_mul, ← map_mul, ← map_add, h_step_hyp_6948]
    simp only [mvpolyPolyDef_516, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  · exact (hψ _).mp (by rw [h_eq_hyp_322]; exact h_step_hyp_46626)
  · intro x _
    apply (hψ _).mp
    rw [map_sub, map_mul, artin_galois_eq_lem_5486, map_sub, map_mul, h_eq_hyp_322,
      artin_galois_eq_of_mvpoly_poly_lem_96, ← hh x]
    simp
  · intro f hf IsPolyCoeffNatDegLePred6 hmem
    obtain ⟨r, rfl⟩ := artin_galois_exists_of_mvpoly_poly_lem_52 S f hf
    have hr : r.natDegree < g.natDegree :=
      (deg_nat_deg_le_of_mvpoly_poly_lem_2 S r).trans_lt IsPolyCoeffNatDegLePred6
    rw [artin_galois_exists_of_submodule_matrix_lem r (by rw [← h_eq_hyp_322]; exact (hψ _).mpr hmem) hr, map_zero]

private theorem artin_galois_prop_of_mvpoly_poly_lem_260 {L : Type} [Field L] [CharZero L]
    (h_step_hyp_46974 : SumStruct82) (h_eq_hyp_8170 : PolyInjNatDegStruct)
    (P : Ideal (MvPolynomial (Fin n) ℤ)) (ψ : MvPolynomial (Fin n) ℤ →+* L)
    (hψ : ∀ f, ψ f = 0 ↔ f ∈ P) : ∃ s : PolynomialRingsNs2026 n, s.WittSubspaceNs8 P := by
  set x : Fin n → L := fun i => ψ (X i) with hx
  have h_step_hyp_46412 : ∀ f, ψ f = aeval x f := by
    have h : ψ = (aeval x).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp) (fun i => by simp [x])
    intro f
    rw [h]
    rfl
  obtain ⟨S, lam, hind, halg, hmem⟩ := h_step_hyp_46974 L n x
  set ι : MvPolynomial S ℤ →+* L :=
    ψ.comp (rename fun i : S => (i : Fin n)).toRingHom with h_step_hyp_33100
  have h_inj_hyp_116 : Function.Injective ι := by
    intro a b hab
    apply algebraicIndependent_iff_injective_aeval.mp hind
    simpa [ι, h_step_hyp_46412, aeval_rename, Function.comp_def] using hab
  set w : L := ∑ i, (lam i : L) * x i with h_step_hyp_24272
  have hw : ψ (∑ l, C (lam l) * X l) = w := by simp [w, x, map_sum]
  have hK : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
      c ∈ Subfield.closure (Set.range ι) := by
    intro c hc
    let F : IntermediateField ℚ L := (Subfield.closure (Set.range ι)).toIntermediateField
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
    have hle : IntermediateField.adjoin ℚ (x '' ↑S) ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact Subfield.subset_closure ⟨X ⟨i, hi⟩, by simp [ι, x]⟩
    exact hle hc
  let _ : Algebra (MvPolynomial S ℤ) L := ι.toAlgebra
  have h_step_hyp_54260 : IsAlgebraic (MvPolynomial S ℤ) w := by
    obtain ⟨p, hp0, h_eq_hyp_6708⟩ := halg
    obtain ⟨q, polynomial_rings_eq_lem_1442, hqw⟩ := poly_ne_zero_of_coeff_lem ι w (p.map (algebraMap _ L))
      (Polynomial.map_ne_zero hp0)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact h_eq_hyp_6708)
      fun i => artin_galois_exists_lem_22 ι
        (by rw [Polynomial.coeff_map]; exact hK _ (p.coeff i).2)
    exact ⟨q, polynomial_rings_eq_lem_1442, by rw [Polynomial.aeval_def]; exact hqw⟩
  have h_mem_hyp_2968 : ∀ i,
      x i ∈ Subfield.closure (Set.range (algebraMap (MvPolynomial S ℤ) L) ∪ {w}) := by
    intro i
    have hKG : ∀ c ∈ IntermediateField.adjoin ℚ (x '' ↑S),
        c ∈ Subfield.closure (Set.range ι ∪ {w}) :=
      fun c hc => Subfield.closure_mono Set.subset_union_left (hK c hc)
    let G : IntermediateField (IntermediateField.adjoin ℚ (x '' ↑S)) L :=
      (Subfield.closure (Set.range ι ∪ {w})).toIntermediateField fun k => hKG _ k.2
    have hle : IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' ↑S)) {w} ≤ G :=
      IntermediateField.adjoin_simple_le_iff.mpr (Subfield.subset_closure (Or.inr rfl))
    exact hle (hmem i)
  obtain ⟨g, hg, h_step_hyp_46626, h_step_hyp_47678, δ, h, hδ, hh, D, U, B, hD, h_step_hyp_6948⟩ :=
    h_eq_hyp_8170 (MvPolynomial S ℤ) L h_inj_hyp_116 w h_step_hyp_54260 n x h_mem_hyp_2968
  rw [Polynomial.aeval_def] at h_step_hyp_46626
  refine artin_galois_prop_of_mvpoly_poly_lem_136 P ψ hψ S lam ι rfl h_inj_hyp_116 w hw g hg h_step_hyp_46626
    (fun r hr hd => h_step_hyp_47678 r (by rw [Polynomial.aeval_def]; exact hr) hd) δ h hδ
    (fun i => ?_) D U B hD h_step_hyp_6948
  have hhi := hh i
  rw [Polynomial.aeval_def] at hhi
  exact hhi

theorem artin_galois_eq_lem_3622 : IsArtinGaloisEqPred132 := by
  intro h_step_hyp_46974 h_eq_hyp_8170 n P hP hchar
  have := hP
  let ψ : MvPolynomial (Fin n) ℤ →+* FractionRing (MvPolynomial (Fin n) ℤ ⧸ P) :=
    (algebraMap (MvPolynomial (Fin n) ℤ ⧸ P) _).comp (Ideal.Quotient.mk P)
  have hψ : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => by
    simp only [ψ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have : CharZero (FractionRing (MvPolynomial (Fin n) ℤ ⧸ P)) :=
    charZero_of_inj_zero fun m hm => by
      have h1 : ψ (C (m : ℤ)) = 0 := by
        rw [show (C (m : ℤ) : MvPolynomial (Fin n) ℤ) = (m : MvPolynomial (Fin n) ℤ) by simp,
          map_natCast]
        exact hm
      exact_mod_cast hchar _ ((hψ _).mp h1)
  exact artin_galois_prop_of_mvpoly_poly_lem_260 h_step_hyp_46974 h_eq_hyp_8170 P ψ hψ

end Arithmetic2.AbelianHeights
