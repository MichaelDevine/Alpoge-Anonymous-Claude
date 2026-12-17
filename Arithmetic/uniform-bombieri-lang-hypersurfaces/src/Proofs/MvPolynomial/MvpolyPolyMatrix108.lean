module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Valuation.ValuationMvpolyPoly10
public import Proofs.MvPolynomial.MvpolyPolyMatrix111
public import Proofs.Analytic.ComplexAnalyticEventuallyNeZero
public import Proofs.MvPolynomial.MvpolyPolyRingHom60

@[expose] public section

namespace AuxNs3019.AuxNs273


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups

private lemma complex_analytic_of_matrix_lem {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) :
    AnalyticAt ℂ (fun z => R ψ τ₀ (ofComplex z)) τ₁ := by
  have hb : ∀ i, AnalyticAt ℂ (fun z => b i (ofComplex z)) τ₁ := fun i =>
    (UpperHalfPlane.mdifferentiable_iff.1 (hR.expansion i).1).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ₁.2)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.pos.2.ne'
  have heq : (fun z => R ψ τ₀ (ofComplex z)) = fun z =>
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₀ * b i' (ofComplex z) := by
    funext z
    rw [← hR.tensor ψ τ₀ (ofComplex z) hψ, inv_mul_cancel_left₀ hn]
  rw [heq]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun i' _ => analyticAt_const.mul (hb i'))

private lemma mvpoly_poly_le_of_ring_hom_lem_3 {S K : Type*} [CommRing S] [CommRing K] (f : S →+* K) (a : K)
    (P : MvPolynomial (Fin 2) S) :
    (MvPolynomial.eval₂ (C.comp f) ![C a, X] P).natDegree ≤ P.degreeOf 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [Fin.prod_univ_two]
  simp only [RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← C_pow, ← mul_assoc, ← C_mul]
  exact (natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hs)

private lemma le_of_matrix_det_lem_18 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (h_step_46242 : matrixDetZmodDef_6 t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (τ₀ τ₁ : ℍ) (hmo : matrixZmodDef_4 ψ τ₀ τ₁) (h0 : aux_sym_10519 τ₁ ≠ 0) (h1728 : aux_sym_10519 τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁) :
    e ≤ A / p := by
  classical
  set S := Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) with hS
  have hmem : ∀ ψ', ψ' ∈ S ↔ ψ'.det = t := fun ψ' => by simp [hS]
  obtain ⟨Q, hQ, aux_sym_8921, hconj⟩ := AuxNs1031.mvpoly_poly_le_of_prime_lem hR
  obtain ⟨φ, -, hφ, hfac⟩ := hconj (RingEquiv.refl _)
  have h_step_4492 : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (aux_sym_540 p).subtype
      ![aux_sym_10519 z₁, aux_sym_10519 z₂]) = ∏ ψ' ∈ S, (X - C (R ψ' z₁ z₂)) := by
    intro z₁ z₂
    simpa [hφ rfl] using hfac z₁ z₂
  have hd : Q.natDegree = S.card := by
    have := congrArg natDegree (h_step_4492 τ₀ τ₀)
    rwa [hQ.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at this
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨ψ, (hmem ψ).2 hψ⟩
  set c : ℂ[X] := MvPolynomial.eval₂ (C.comp (aux_sym_540 p).subtype) ![C (aux_sym_10519 τ₀), X]
    (Q.coeff 0) with hc
  have h_step_55510 : ∀ w, c.eval w =
      MvPolynomial.eval₂ (aux_sym_540 p).subtype ![aux_sym_10519 τ₀, w] (Q.coeff 0) := by
    intro w
    rw [hc, ← coe_evalRingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext x
      simp
    · funext i
      fin_cases i <;> simp
  have hfz : ∀ z : ℂ, c.eval (aux_sym_10519 (ofComplex z)) = ∏ ψ' ∈ S, -R ψ' τ₀ (ofComplex z) := by
    intro z
    rw [h_step_55510, ← MvPolynomial.coe_eval₂Hom, ← coeff_map, h_step_4492, coeff_zero_eq_eval_zero,
      eval_prod]
    simp
  have han : AnalyticAt ℂ (fun z => c.eval (aux_sym_10519 (ofComplex z))) τ₁ := by
    simp_rw [hfz]
    exact Finset.analyticAt_fun_prod _ fun ψ' h => ((hle ψ' ((hmem ψ').1 h)).1).neg
  have hg : ∀ ψ' ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
      ∀ᶠ z in nhds (τ₁ : ℂ), R ψ' τ₀ (ofComplex z) = (z - τ₁) ^ e • g z := fun ψ' h =>
    (natCast_le_analyticOrderAt (hle ψ' ((hmem ψ').1 h)).1).1 (hle ψ' ((hmem ψ').1 h)).2
  choose! g hga h_step_31969 using hg
  have h_step_26621 : ((e * S.card : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z => (c.map (RingHom.id ℂ)).eval (aux_sym_10519 (ofComplex z))) τ₁ := by
    rw [Polynomial.map_id]
    refine (natCast_le_analyticOrderAt han).2 ⟨fun z => ∏ ψ' ∈ S, -g ψ' z,
      Finset.analyticAt_fun_prod _ fun ψ' h => (hga ψ' h).neg, ?_⟩
    filter_upwards [(Filter.eventually_all_finset S).2 h_step_31969] with z hz
    rw [hfz, Finset.prod_congr rfl fun ψ' h => by rw [hz ψ' h], smul_eq_mul, pow_mul,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ' _ => ?_
    rw [smul_eq_mul, mul_neg]
  have hdvd := of_poly_ring_hom_lem_15 (RingHom.id ℂ) c τ₁ (aux_sym_10519 τ₁) rfl h0 h1728 _ h_step_26621
  have hc0 : c ≠ 0 := by
    intro hc0
    have aux_sym_8036 : ∀ ψ' ∈ S, ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, R ψ' τ₀ (ofComplex z) ≠ 0 := by
      intro ψ' h
      refine ((hle ψ' ((hmem ψ').1 h)).1.eventually_eq_zero_or_eventually_ne_zero).resolve_left
        fun hz => ?_
      exact (h_step_46242 ψ ψ' τ₀ τ₁ hψ ((hmem ψ').1 h) hmo).1 (analyticOrderAt_eq_top.2 hz)
    obtain ⟨z, hz⟩ := ((Filter.eventually_all_finset S).2 aux_sym_8036).exists
    have h1 := hfz z
    rw [hc0, eval_zero] at h1
    exact Finset.prod_ne_zero_iff.2 (fun ψ' h => neg_ne_zero.2 (hz ψ' h)) h1.symm
  have h_step_21926 : e * S.card ≤ S.card * A / p := by
    have h1 := natDegree_le_of_dvd hdvd hc0
    rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one] at h1
    have h2 := (aux_sym_8921 0).2
    rw [hd, Nat.sub_zero] at h2
    exact h1.trans ((mvpoly_poly_le_of_ring_hom_lem_3 _ _ _).trans h2)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Nat.le_div_iff_mul_le hp] at h_step_21926 ⊢
  refine Nat.le_of_mul_le_mul_left ?_ hcard
  calc S.card * (e * p) = e * S.card * p := by ring
    _ ≤ S.card * A := h_step_21926

theorem matrix_det_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (h_step_46242 : matrixDetZmodDef_6 t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (τ₀ τ₁ : ℍ) (hmo : matrixZmodDef_4 ψ τ₀ τ₁) (h0 : aux_sym_10519 τ₁ ≠ 0) (h1728 : aux_sym_10519 τ₁ ≠ 1728) :
    ∃ (e : ℕ) (H : ℂ → ℂ), AnalyticAt ℂ H τ₁ ∧ H τ₁ ≠ 0 ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₁) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁) ∧
      e ≤ A / p := by
  have h_step_1082 := fun ψ' (hψ' : ψ'.det = t) => h_step_46242 ψ ψ' τ₀ τ₁ hψ hψ' hmo
  have h_step_23859 : analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁ =
      ((analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁).toNat : ℕ∞) :=
    (ENat.natCast_toNat (h_step_1082 ψ hψ).1).symm
  set e := (analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁).toNat with he
  obtain ⟨H, h_step_35348, h_step_51771, h_step_34586⟩ :=
    complex_analytic_ne_zero_lem_5 (complex_analytic_of_matrix_lem hR ψ hψ τ₀ τ₁) h0 h1728 e h_step_23859.ge
  have hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁ := fun ψ' hψ' =>
    ⟨complex_analytic_of_matrix_lem hR ψ' hψ' τ₀ τ₁, h_step_23859 ▸ (h_step_1082 ψ' hψ').2⟩
  exact ⟨e, H, h_step_35348, h_step_34586 h_step_23859, h_step_51771, hle,
    le_of_matrix_det_lem_18 hR h_step_46242 ψ hψ τ₀ τ₁ hmo h0 h1728 e hle⟩

theorem poly_coeff_of_mvpoly_lem_14 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (Q : Polynomial (MvPolynomial (Fin 2) (aux_sym_540 p))) (hQ : Q.Monic)
    (hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (aux_sym_540 p).subtype
        ![aux_sym_10519 z₁, aux_sym_10519 z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)))
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : aux_sym_10519 τ₁ ≠ 0)
    (h1728 : aux_sym_10519 τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_step_2868 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₁) ^ e * H z)
    (E : Subfield ℂ) (hE : ∀ x ∈ aux_sym_540 p, x ∈ E) (x₀ x₁ : E) (hx₀ : (x₀ : ℂ) = aux_sym_10519 τ₀)
    (hx₁ : (x₁ : ℂ) = aux_sym_10519 τ₁) (h_step_45991 : H τ₁ ∈ E) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvpolyPolyRingHomDef_7 (ringHomSubfieldPrimeDef p E hE) Q x₀).coeff i) ∧
      (polyFinsetCoeffDef_4 (mvpolyPolyRingHomDef_7 (ringHomSubfieldPrimeDef p E hE) Q x₀) x₁ e).IsRoot ⟨H τ₁, h_step_45991⟩ := by
  classical
  have h_step_20851 : (Q.map (MvPolynomial.map (ringHomSubfieldPrimeDef p E hE))).Monic := hQ.map _
  have aux_sym_8921 : (Q.map (MvPolynomial.map (ringHomSubfieldPrimeDef p E hE))).natDegree = Q.natDegree :=
    hQ.natDegree_map _
  have h_step_5480 : mvpolyPolyRingHomDef_7 (RingHom.id E) (Q.map (MvPolynomial.map (ringHomSubfieldPrimeDef p E hE))) x₀ =
      mvpolyPolyRingHomDef_7 (ringHomSubfieldPrimeDef p E hE) Q x₀ := by
    simp only [mvpolyPolyRingHomDef_7, Polynomial.map_map]
    congr 1
    ext <;> simp [ringHomSubfieldPrimeDef]
  have aux_sym_8200 : ∀ z₁ z₂ : ℍ, (Q.map (MvPolynomial.map (ringHomSubfieldPrimeDef p E hE))).map
      ((MvPolynomial.eval ![aux_sym_10519 z₁, aux_sym_10519 z₂]).comp (MvPolynomial.map E.subtype)) =
      ∏ k : {ψ : Matrix (Fin 2) (Fin 2) (ZMod p) // ψ.det = t}, (X - C (R k.1 z₁ z₂)) := by
    intro z₁ z₂
    have hcomp : ((MvPolynomial.eval ![aux_sym_10519 z₁, aux_sym_10519 z₂]).comp
        (MvPolynomial.map E.subtype)).comp (MvPolynomial.map (ringHomSubfieldPrimeDef p E hE)) =
        MvPolynomial.eval₂Hom (aux_sym_540 p).subtype ![aux_sym_10519 z₁, aux_sym_10519 z₂] := by
      ext <;> simp [ringHomSubfieldPrimeDef]
    rw [Polynomial.map_map, hcomp, hfac, Finset.prod_subtype
      (p := fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) _ (fun ψ => by simp)]
  obtain ⟨h1, h2⟩ := poly_ring_hom_eq_of_mvpoly_lem _ h_step_20851
    (fun k : {ψ : Matrix (Fin 2) (Fin 2) (ZMod p) // ψ.det = t} => R k.1) aux_sym_8200 τ₀ τ₁ x₀ x₁ hx₀
    hx₁ h0 h1728 e fun k => hle k.1 k.2
  rw [h_step_5480, aux_sym_8921] at h1
  rw [h_step_5480] at h2
  exact ⟨h1, h2 ⟨ψ, hψ⟩ H hH h_step_2868 h_step_45991⟩

end AuxNs3019.AuxNs273
