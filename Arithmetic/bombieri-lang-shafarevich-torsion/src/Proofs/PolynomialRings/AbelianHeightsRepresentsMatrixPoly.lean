module
public import Proofs.PolynomialRings.AbelianHeightsMatrix34

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private def matrixPolyDef {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = N then -F.coeff i else if (i : ℕ) = j + 1 then 1 else 0

private theorem polynomial_rings_eq_of_poly_lem_14 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : (matrixPolyDef F N).map φ = matrixPolyDef (F.map φ) N := by
  ext i j
  simp only [matrixPolyDef, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

private theorem polynomial_rings_eq_of_matrix_lem_160 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (m : ℕ) : (M.map φ ^ m).trace = φ ((M ^ m).trace) := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, Matrix.trace, Matrix.trace,
    map_sum]
  rfl

private def polyMatrixDetDef {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) : R :=
  (Matrix.of fun i j : Fin N => (matrixPolyDef F N ^ ((i : ℕ) + j)).trace).det

private theorem polynomial_rings_eq_of_poly_lem_4 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : φ (polyMatrixDetDef F N) = polyMatrixDetDef (F.map φ) N := by
  rw [polyMatrixDetDef, RingHom.map_det, polyMatrixDetDef]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    ← polynomial_rings_eq_of_poly_lem_14, polynomial_rings_eq_of_matrix_lem_160]

private theorem matrix_eq_of_poly_nat_deg_lem {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (core_arithmetic_eq_lem_15176 : ∀ k, G.eval (v k) = 0) :
    Matrix.vandermonde v * matrixPolyDef G N = Matrix.diagonal v * Matrix.vandermonde v := by
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  simp only [Matrix.vandermonde_apply, matrixPolyDef, Matrix.of_apply]
  split_ifs with hj
  · have matrix_linear_eq_of_mvpoly_poly_lem_12 := core_arithmetic_eq_lem_15176 k
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, hN,
      ← Fin.sum_univ_eq_sum_range (fun i => G.coeff i * v k ^ i)] at matrix_linear_eq_of_mvpoly_poly_lem_12
    have hs : ∑ i : Fin N, v k ^ (i : ℕ) * -G.coeff i =
        -∑ i : Fin N, G.coeff i * v k ^ (i : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← pow_succ', hj]
    linear_combination -matrix_linear_eq_of_mvpoly_poly_lem_12
  · have h_le_hyp_8252 : (j : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ)     + 1, h_le_hyp_8252⟩]
    · simp [pow_succ']
    · intro b _ hb
      have hb' : (b : ℕ) ≠ j + 1 := fun   h => hb (Fin.ext h)
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _)    h

private theorem sum_eq_of_poly_inj_lem {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (core_arithmetic_eq_lem_15176 : ∀ k, G.eval (v k) = 0)
    (hinj : Function.Injective v) (m : ℕ) :
    (matrixPolyDef G N ^ m).trace = ∑ k, v k ^ m := by
  set V := Matrix.vandermonde v
  have diff_det_eq_of_matrix_lem_6 : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have deriv_coeff_nat_deg_le_lem_6 : V * matrixPolyDef G N ^ m = Matrix.diagonal v ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, matrix_eq_of_poly_nat_deg_lem hG hN v core_arithmetic_eq_lem_15176,
        ← mul_assoc, ← pow_succ]
  have hC : matrixPolyDef G N ^ m = V⁻¹ * (Matrix.diagonal v ^ m * V) := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← mul_assoc, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, one_mul]
  rw [hC, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, mul_one,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem polynomial_rings_ne_zero_of_poly_separable_lem {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (hsep : G.Separable) : polyMatrixDetDef G N ≠ 0 := by
  classical
  have hcard : G.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← hN]
    exact (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  let e := G.roots.toFinset.equivFin
  let v : Fin N → ℂ := fun k => (e.symm (Fin.cast hcard.symm k) : ℂ)
  have hinj : Function.Injective v := by
    intro a b hab
    have := Subtype.ext hab
    simpa using this
  have core_arithmetic_eq_lem_15176 : ∀ k, G.eval (v k) = 0 := by
    intro k
    have hk := (e.symm (Fin.cast hcard.symm k)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG.ne_zero] at hk
    exact hk
  have h_eq_hyp_8270 : (Matrix.of fun i j : Fin N => (matrixPolyDef G N ^ ((i : ℕ) + j)).trace) =
      (Matrix.vandermonde v).transpose * Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, Matrix.of_apply,
      sum_eq_of_poly_inj_lem hG hN v core_arithmetic_eq_lem_15176 hinj]
  have hV := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  rw [polyMatrixDetDef, h_eq_hyp_8270, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hV hV


section Represents

variable {ι : Type} {d : ℕ}

private theorem mvpoly_poly_eq_lem_88 (H : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : mvpolyPolyMvpolyDef_266 H s y = H.eval₂ (MvPolynomial.eval s) y := by
  rw [mvpolyPolyMvpolyDef_266, Polynomial.eval_map]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_504 (𝒢 : PolynomialRingsNs2284 ι d) (x : ι → ℂ) (c : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord c) = eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]
    rfl

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_78 {F H : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic) (hD : D ≠ 0)
    (hsep : ∀ s, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (IsPolyCoeffNatDegLePred6 : H.natDegree < F.natDegree)
    (hH : ∀ s, eval s D ≠ 0 → ∀ y, mvpolyPolyMvpolyDef_266 F s y = 0 → mvpolyPolyMvpolyDef_266 H s y = 0) : H = 0 := by
  classical
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  have hmul : D * H.coeff j = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul, map_zero]
    by_cases hs : eval s D = 0
    · rw [hs, zero_mul]
    have h_measurable_hyp_90 : (F.map (MvPolynomial.eval s)).Monic := hF.map _
    have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep s hs)),
        ← hF.natDegree_map (MvPolynomial.eval s)]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    have witt_subspace_eq_zero_lem_174 : H.map (MvPolynomial.eval s) = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (F.map (MvPolynomial.eval s)).roots.toFinset
      · intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots h_measurable_hyp_90.ne_zero, Polynomial.IsRoot.def] at hy
        exact hH s hs y hy
      · rw [hcard]
        exact Polynomial.natDegree_map_le.trans_lt IsPolyCoeffNatDegLePred6
    have := congrArg (fun p => Polynomial.coeff p j) witt_subspace_eq_zero_lem_174
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [this, mul_zero]
  exact (mul_eq_zero.1 hmul).resolve_left hD

variable {L : Type*} [Field L] [Algebra (MvPolynomial (Fin d) ℂ) L]

private def PolynomialRingsRepresentsNs (P : Ideal (MvPolynomial ι ℂ)) (𝒢 : PolynomialRingsNs2284 ι d) (ℓ z : L)
    (v : (ι → ℂ) → ℂ) : Prop :=
  ∃ (H : Polynomial (MvPolynomial (Fin d) ℂ)) (m : ℕ),
    z * algebraMap _ L 𝒢.matrix_linear_eq_lem_10600 ^ m = Polynomial.aeval ℓ H ∧
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
      mvpolyPolyMvpolyDef_266 H (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep) = eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ^ m * v x

variable {P : Ideal (MvPolynomial ι ℂ)} {𝒢 : PolynomialRingsNs2284 ι d} {ℓ : L}

private theorem PolynomialRingsRepresentsNs.congr {z z' : L} {v v' : (ι → ℂ) → ℂ} (hz : PolynomialRingsRepresentsNs P 𝒢 ℓ z v)
    (he : z = z') (core_arithmetic_eq_lem_15176 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → v x = v' x) :
    PolynomialRingsRepresentsNs P 𝒢 ℓ z' v' := by
  obtain ⟨H, m, e, p⟩ := hz
  exact ⟨H, m, he ▸ e, fun x hx hD => by rw [p x hx hD, core_arithmetic_eq_lem_15176 x hx hD]⟩

private theorem PolynomialRingsRepresentsNs.add {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : PolynomialRingsRepresentsNs P 𝒢 ℓ z₁ v₁) (h₂ : PolynomialRingsRepresentsNs P 𝒢 ℓ z₂ v₂) :
    PolynomialRingsRepresentsNs P 𝒢 ℓ (z₁ + z₂) (fun x => v₁ x + v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * Polynomial.C (𝒢.matrix_linear_eq_lem_10600 ^ m₂) + H₂ * Polynomial.C (𝒢.matrix_linear_eq_lem_10600 ^ m₁), m₁ + m₂, ?_, ?_⟩
  · simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [mvpoly_poly_eq_lem_88, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, map_pow] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem PolynomialRingsRepresentsNs.mul {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : PolynomialRingsRepresentsNs P 𝒢 ℓ z₁ v₁) (h₂ : PolynomialRingsRepresentsNs P 𝒢 ℓ z₂ v₂) :
    PolynomialRingsRepresentsNs P 𝒢 ℓ (z₁ * z₂) (fun x => v₁ x * v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * H₂, m₁ + m₂, ?_, ?_⟩
  · rw [map_mul, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [mvpoly_poly_eq_lem_88, Polynomial.eval₂_mul] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem PolynomialRingsRepresentsNs.mvpoly_poly_eq_lem_14 {z : L} {v : (ι → ℂ) → ℂ} (h : PolynomialRingsRepresentsNs P 𝒢 ℓ z v) :
    PolynomialRingsRepresentsNs P 𝒢 ℓ (-z) (fun x => -v x) := by
  obtain ⟨H, m, e, p⟩ := h
  refine ⟨-H, m, by rw [map_neg, ← e]; ring, fun x hx hD => ?_⟩
  have q := p x hx hD
  simp only [mvpoly_poly_eq_lem_88, Polynomial.eval₂_neg] at q ⊢
  rw [q]
  ring

private theorem PolynomialRingsRepresentsNs.polynomial_rings_eq_of_mvpoly_poly_lem_966 (c : MvPolynomial (Fin d) ℂ) :
    PolynomialRingsRepresentsNs P 𝒢 ℓ (algebraMap _ L c) (fun x => eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) c) :=
  ⟨Polynomial.C c, 0, by simp, fun x _ _ => by simp [mvpoly_poly_eq_lem_88]⟩

private theorem PolynomialRingsRepresentsNs.aeval {z : L} {v : (ι → ℂ) → ℂ} (hz : PolynomialRingsRepresentsNs P 𝒢 ℓ z v)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    PolynomialRingsRepresentsNs P 𝒢 ℓ (Polynomial.aeval z E) (fun x => mvpolyPolyMvpolyDef_266 E (𝒢.combinatorics_graph_eq_of_finrank_lem x) (v x)) := by
  refine Polynomial.induction_on E (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · exact (PolynomialRingsRepresentsNs.polynomial_rings_eq_of_mvpoly_poly_lem_966 a).congr (by simp) (fun x _ _ => by simp [mvpoly_poly_eq_lem_88])
  · exact (hp.add hq).congr (by simp) (fun x _ _ => by simp [mvpoly_poly_eq_lem_88])
  · exact (ih.mul hz).congr (by simp [pow_succ, mul_assoc])
      (fun x _ _ => by simp [mvpoly_poly_eq_lem_88, pow_succ, mul_assoc])

private theorem PolynomialRingsRepresentsNs.polynomial_rings_eq_zero_lem_8 {h : MvPolynomial ι ℂ} (hpres : 𝒢.IsPresentation P h)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L))
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval ℓ 𝒢.eqn = 0) {z : L} {v : (ι → ℂ) → ℂ}
    (hz : PolynomialRingsRepresentsNs P 𝒢 ℓ z v)
    (core_arithmetic_eq_lem_15176 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → v x = 0) : z = 0 := by
  obtain ⟨h_step_hyp_18768, hirr, hD0, -, -, hF, -, hlift, hsep⟩ := hpres
  obtain ⟨H, m, e, p⟩ := hz
  have IsPolyCoeffNatDegLePred6 : 𝒢.eqn ≠ 1 := fun h1 => hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  have hr : H %ₘ 𝒢.eqn = 0 := by
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_78 h_step_hyp_18768 hD0 hsep
      (Polynomial.natDegree_modByMonic_lt H h_step_hyp_18768 IsPolyCoeffNatDegLePred6) fun s hs y hy => ?_
    obtain ⟨x, hx, hcx, hsx⟩ := hlift s y hs hy
    have h_coeff_ne_zero_hyp_14 : eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 := hcx ▸ hs
    have hH := p x hx h_coeff_ne_zero_hyp_14
    rw [core_arithmetic_eq_lem_15176 x hx h_coeff_ne_zero_hyp_14, mul_zero, hcx, hsx] at hH
    rw [Polynomial.modByMonic_eq_sub_mul_div H 𝒢.eqn]
    simp only [mvpoly_poly_eq_lem_88, Polynomial.eval₂_sub, Polynomial.eval₂_mul] at hH hy ⊢
    rw [hH, hy]
    ring
  have hH : Polynomial.aeval ℓ H = 0 := by
    rw [← Polynomial.modByMonic_add_div H 𝒢.eqn, hr, map_add, map_mul, witt_subspace_prop_of_mvpoly_poly_lem_138]
    simp
  rw [hH] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hD0))

private theorem PolynomialRingsRepresentsNs.matrix_linear_exists_lem_12
    (hF : ∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 𝒢.eqn (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep) = 0)
    (det_exists_lem_30 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v : (ι → ℂ) → ℂ} (hz : PolynomialRingsRepresentsNs P 𝒢 ℓ z v) (h0 : z = 0) :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → v x = 0 := by
  obtain ⟨H, m, e, p⟩ := hz
  rw [h0, zero_mul] at e
  obtain ⟨Q, rfl⟩ := det_exists_lem_30 H e.symm
  intro x hx hD
  have q := p x hx hD
  have h_ne_zero_hyp_1302 := hF x hx
  rw [mvpoly_poly_eq_lem_88] at h_ne_zero_hyp_1302
  rw [mvpoly_poly_eq_lem_88, Polynomial.eval₂_mul, h_ne_zero_hyp_1302, zero_mul] at q
  exact (mul_eq_zero.1 q.symm).resolve_left (pow_ne_zero _ hD)

private theorem PolynomialRingsRepresentsNs.polynomial_rings_ne_zero_of_mvpoly_poly_lem
    (hF : ∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 𝒢.eqn (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep) = 0)
    (det_exists_lem_30 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v v' : (ι → ℂ) → ℂ} (hz : PolynomialRingsRepresentsNs P 𝒢 ℓ z v) (hz' : PolynomialRingsRepresentsNs P 𝒢 ℓ z v') :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → v x = v' x := by
  intro x hx hD
  have := (hz.add hz'.mvpoly_poly_eq_lem_14).matrix_linear_exists_lem_12 hF det_exists_lem_30 (add_neg_cancel z) x hx hD
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

private def IsMvpolyPolyNeZeroPred22 (𝒢 : PolynomialRingsNs2284 ι d) (ℓ : L) : MvPolynomial ι ℂ →+* L :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin d) ℂ) L).comp MvPolynomial.C)
    fun i => Polynomial.aeval ℓ (𝒢.coreArithmeticDef_472 i) * (algebraMap _ L 𝒢.matrix_linear_eq_lem_10600)⁻¹

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_546 (hD : algebraMap _ L 𝒢.matrix_linear_eq_lem_10600 ≠ 0)
    (hnum : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → ∀ i,
      eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 * x i = mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep))
    (f : MvPolynomial ι ℂ) : PolynomialRingsRepresentsNs P 𝒢 ℓ (IsMvpolyPolyNeZeroPred22 𝒢 ℓ f) (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact (PolynomialRingsRepresentsNs.polynomial_rings_eq_of_mvpoly_poly_lem_966 (MvPolynomial.C a)).congr (by simp [IsMvpolyPolyNeZeroPred22])
      (fun x _ _ => by simp)
  | add p q hp hq => exact (hp.add hq).congr (by simp) (fun x _ _ => by simp)
  | mul_X p i hp =>
    have hX : PolynomialRingsRepresentsNs P 𝒢 ℓ (IsMvpolyPolyNeZeroPred22 𝒢 ℓ (X i)) (fun x => x i) :=
      ⟨𝒢.coreArithmeticDef_472 i, 1, by simp [IsMvpolyPolyNeZeroPred22, hD], fun x hx h_coeff_ne_zero_hyp_14 => by
        rw [pow_one]; exact (hnum x hx h_coeff_ne_zero_hyp_14 i).symm⟩
    exact (hp.mul hX).congr (by simp) (fun x _ _ => by simp)

end Represents


private theorem poly_eq_of_mvpoly_lem_80 {ι : Type} {d : ℕ} (𝒢 : PolynomialRingsNs2284 ι d) (x : ι → ℂ)
    (H : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (H.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep) =
      mvpolyPolyMvpolyDef_266 H (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep) := by
  have hc : (MvPolynomial.eval x).comp (aeval 𝒢.coord).toRingHom =
      MvPolynomial.eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) :=
    RingHom.ext fun c => polynomial_rings_eq_of_mvpoly_poly_lem_504 𝒢 x c
  rw [mvpoly_poly_eq_lem_88, Polynomial.hom_eval₂, hc]

private theorem coeff_nat_deg_mem_of_poly_lem_8 {R k : Type*} [CommRing R] [Field k] (φ : R →+* k)
    (q : Polynomial R) (a b : R) (hb : φ b ≠ 0) :
    φ (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * a ^ j * b ^ (q.natDegree - j)) =
      φ b ^ q.natDegree * (q.map φ).eval (φ a / φ b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_le_hyp_8252 : j ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have deriv_coeff_nat_deg_le_lem_6 : φ b ^ q.natDegree = φ b ^ (q.natDegree - j) * φ b ^ j := by
    rw [← pow_add, Nat.sub_add_cancel h_le_hyp_8252]
  rw [map_mul, map_mul, map_pow, map_pow, div_pow, deriv_coeff_nat_deg_le_lem_6]
  field_simp

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_516 {ι : Type} [Fintype ι]
    {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : PolynomialRingsNs2284 ι d}
    (hP : P.IsPrime) (hpres : 𝒢.IsPresentation P h)
    {K L : Type*} [Field K] [Algebra (MvPolynomial (Fin d) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin d) ℂ) K] [Field L] [Algebra K L]
    [Algebra (MvPolynomial (Fin d) ℂ) L] [IsScalarTower (MvPolynomial (Fin d) ℂ) K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L)
    (artin_galois_exists_of_submodule_matrix_lem : minpoly K pb.gen = 𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ) K))
    {q : Polynomial (MvPolynomial ι ℂ)} {w : (ι → ℂ) → ℂ} {A B : MvPolynomial ι ℂ}
    (hq : q.Monic)
    (hqw : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
      (q.map (MvPolynomial.eval x)).eval (w x) = 0) (hB : B ∉ P)
    (hBA : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → eval x B * w x = eval x A) :
    ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
      eval x B ≠ 0 → eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ^ k * w x = eval x A' := by
  have : Module.Finite K L := pb.finite
  have h_exists_hyp_274 := hpres
  obtain ⟨h_step_hyp_18768, -, hD0, hind, hint, hF, hnum, -, hsep⟩ := h_exists_hyp_274
  have h_mem_hyp_3568 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → ∀ i,
      eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 * x i = mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep) :=
    fun x hx hD => (hnum x hx hD).2
  have h_inj_hyp_216 := IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) ℂ) K L]
    exact (algebraMap K L).injective.comp h_inj_hyp_216
  have hDL : algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.matrix_linear_eq_lem_10600 ≠ 0 := (map_ne_zero_iff _ hinj).2 hD0
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval pb.gen 𝒢.eqn = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, ← artin_galois_exists_of_submodule_matrix_lem, minpoly.aeval]
  have det_exists_lem_30 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval pb.gen H = 0 → 𝒢.eqn ∣ H := by
    intro H hH
    have h1 : 𝒢.eqn.map (algebraMap _ K) ∣ H.map (algebraMap _ K) := by
      rw [← artin_galois_exists_of_submodule_matrix_lem]
      exact minpoly.dvd K pb.gen (by rw [Polynomial.aeval_map_algebraMap]; exact hH)
    have h2 : (H %ₘ 𝒢.eqn).map (algebraMap _ K) = 0 := by
      rw [Polynomial.map_modByMonic _ h_step_hyp_18768]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (h_step_hyp_18768.map _)).2 h1
    exact (Polynomial.modByMonic_eq_zero_iff_dvd h_step_hyp_18768).1
      (Polynomial.map_injective _ h_inj_hyp_216 (by rw [h2, Polynomial.map_zero]))
  have rep : ∀ f, PolynomialRingsRepresentsNs P 𝒢 pb.gen (IsMvpolyPolyNeZeroPred22 𝒢 pb.gen f) (fun x => eval x f) :=
    polynomial_rings_eq_of_mvpoly_poly_lem_546 hDL h_mem_hyp_3568
  have h_ne_zero_hyp_230 : IsMvpolyPolyNeZeroPred22 𝒢 pb.gen B ≠ 0 := by
    intro h0
    have h_mem_hyp_1406 := (rep B).matrix_linear_exists_lem_12 hF det_exists_lem_30 h0
    have := hP
    have hmem : B * aeval 𝒢.coord 𝒢.matrix_linear_eq_lem_10600 ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      show eval x (B * aeval 𝒢.coord 𝒢.matrix_linear_eq_lem_10600) = 0
      rw [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_504]
      by_cases hD : eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 = 0
      · rw [hD, mul_zero]
      · rw [h_mem_hyp_1406 x hx hD, zero_mul]
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hB h1
    · exact hind 𝒢.matrix_linear_eq_lem_10600 hD0 h1
  have h_step_hyp_50820 : ∀ f, IsIntegral (MvPolynomial (Fin d) ℂ) (IsMvpolyPolyNeZeroPred22 𝒢 pb.gen f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : IsMvpolyPolyNeZeroPred22 𝒢 pb.gen (MvPolynomial.C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) L (MvPolynomial.C a) := by
        simp [IsMvpolyPolyNeZeroPred22]
      rw [hC]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain ⟨E, h_le_hyp_2016, hE⟩ := hint i
      refine ⟨E, h_le_hyp_2016, ?_⟩
      rw [← Polynomial.aeval_def]
      exact ((rep (X i)).aeval E).polynomial_rings_eq_zero_lem_8 hpres hinj witt_subspace_prop_of_mvpoly_poly_lem_138 (fun x hx _ => by simpa using hE x hx)
  set z := IsMvpolyPolyNeZeroPred22 𝒢 pb.gen A / IsMvpolyPolyNeZeroPred22 𝒢 pb.gen B with hz
  have hzint : IsIntegral (MvPolynomial (Fin d) ℂ) z := by
    have hgB := (rep ((∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * A ^ j * B ^ (q.natDegree - j)) * B)).polynomial_rings_eq_zero_lem_8 hpres hinj witt_subspace_prop_of_mvpoly_poly_lem_138
      fun x hx hD => by
        show eval x (_ * B) = 0
        by_cases h_ne_zero_hyp_872 : eval x B = 0
        · rw [map_mul, h_ne_zero_hyp_872, mul_zero]
        · rw [map_mul, coeff_nat_deg_mem_of_poly_lem_8 (MvPolynomial.eval x) q A B h_ne_zero_hyp_872]
          have hw : eval x A / eval x B = w x := by
            rw [← hBA x hx hD]
            field_simp
          rw [hw, hqw x hx hD, mul_zero, zero_mul]
    rw [map_mul] at hgB
    have hg := (mul_eq_zero.1 hgB).resolve_right h_ne_zero_hyp_230
    rw [coeff_nat_deg_mem_of_poly_lem_8 (IsMvpolyPolyNeZeroPred22 𝒢 pb.gen) q A B h_ne_zero_hyp_230] at hg
    have hqz := (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ h_ne_zero_hyp_230)
    let Φ' : MvPolynomial ι ℂ →+* integralClosure (MvPolynomial (Fin d) ℂ) L :=
      (IsMvpolyPolyNeZeroPred22 𝒢 pb.gen).codRestrict (integralClosure (MvPolynomial (Fin d) ℂ) L) h_step_hyp_50820
    have hz' : IsIntegral (integralClosure (MvPolynomial (Fin d) ℂ) L) z := by
      refine ⟨q.map Φ', hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hqz
      exact hqz
    exact isIntegral_trans z hz'
  have hgen : IsIntegral (MvPolynomial (Fin d) ℂ) pb.gen :=
    ⟨𝒢.eqn, h_step_hyp_18768, by rw [← Polynomial.aeval_def]; exact witt_subspace_prop_of_mvpoly_poly_lem_138⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgen hzint
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨H₀, h_step_hyp_334⟩ := hmem
  change Polynomial.aeval pb.gen H₀ = _ at h_step_hyp_334
  have hdim : pb.dim = 𝒢.eqn.natDegree := by
    rw [← pb.natDegree_minpoly, artin_galois_exists_of_submodule_matrix_lem, h_step_hyp_18768.natDegree_map]
  have hleft : Algebra.leftMulMatrix pb.basis pb.gen =
      (matrixPolyDef 𝒢.eqn pb.dim).map (algebraMap _ K) := by
    rw [PowerBasis.leftMulMatrix, pb.minpolyGen_eq, artin_galois_exists_of_submodule_matrix_lem]
    ext i j
    simp only [matrixPolyDef, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
    split_ifs <;> simp
  have hdisc : Algebra.discr K pb.basis = algebraMap _ K (polyMatrixDetDef 𝒢.eqn pb.dim) := by
    rw [Algebra.discr_def, polyMatrixDetDef, RingHom.map_det]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, pb.basis_eq_pow i, pb.basis_eq_pow j, ← pow_add,
      Algebra.trace_eq_matrix_trace pb.basis, map_pow, hleft, polynomial_rings_eq_of_matrix_lem_160]
  have hδ : ∀ s, eval s 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → eval s (polyMatrixDetDef 𝒢.eqn pb.dim) ≠ 0 := by
    intro s hs
    rw [polynomial_rings_eq_of_poly_lem_4]
    exact polynomial_rings_ne_zero_of_poly_separable_lem (h_step_hyp_18768.map _) (by rw [h_step_hyp_18768.natDegree_map, hdim]) (hsep s hs)
  have h_integral_hyp_2 : 𝒢.matrix_linear_eq_lem_10600 ∈ (Ideal.span {polyMatrixDetDef 𝒢.eqn pb.dim}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro s hs
    rw [MvPolynomial.mem_zeroLocus_iff] at hs
    by_contra hDs
    exact hδ s hDs (hs _ (Ideal.mem_span_singleton_self _))
  obtain ⟨k, hk⟩ := h_integral_hyp_2
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.1 hk
  have hz' : z * algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.matrix_linear_eq_lem_10600 ^ k =
      Polynomial.aeval pb.gen (Polynomial.C E * H₀) := by
    rw [map_mul, Polynomial.aeval_C, h_step_hyp_334, hdisc, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, ← map_pow, ← hE, map_mul]
    ring
  refine ⟨(Polynomial.C E * H₀).eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep, k,
    fun x hx hD h_ne_zero_hyp_872 => ?_⟩
  have r₁ := (rep B).mul (⟨Polynomial.C E * H₀, 0, by simp, fun x _ _ => by simp⟩ :
    PolynomialRingsRepresentsNs P 𝒢 pb.gen (Polynomial.aeval pb.gen (Polynomial.C E * H₀))
      (fun x => mvpolyPolyMvpolyDef_266 (Polynomial.C E * H₀) (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep)))
  have r₂ := (rep A).mul (PolynomialRingsRepresentsNs.polynomial_rings_eq_of_mvpoly_poly_lem_966 (P := P) (ℓ := pb.gen) (𝒢.matrix_linear_eq_lem_10600 ^ k))
  have heq : IsMvpolyPolyNeZeroPred22 𝒢 pb.gen B * Polynomial.aeval pb.gen (Polynomial.C E * H₀) =
      IsMvpolyPolyNeZeroPred22 𝒢 pb.gen A * algebraMap (MvPolynomial (Fin d) ℂ) L (𝒢.matrix_linear_eq_lem_10600 ^ k) := by
    rw [← hz', map_pow, hz]
    field_simp
  have hxe := PolynomialRingsRepresentsNs.polynomial_rings_ne_zero_of_mvpoly_poly_lem hF det_exists_lem_30 r₁ (r₂.congr heq.symm (fun _ _ _ => rfl)) x hx hD
  rw [poly_eq_of_mvpoly_lem_80]
  apply mul_left_cancel₀ h_ne_zero_hyp_872
  rw [hxe, map_pow, ← hBA x hx hD]
  ring

theorem mvpoly_poly_irred_eq_lem_2 : MvpolyPolyIdealStruct84 := by
  intro ι _ P h d 𝒢 hP hpres q w A B hq hqw hB hBA
  have h_irred_hyp_62 : Irreducible (𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
    (hpres.1.irreducible_iff_irreducible_map_fraction_map).1 hpres.2.1
  have := Fact.mk h_irred_hyp_62
  have : Module.Finite (FractionRing (MvPolynomial (Fin d) ℂ)) (AdjoinRoot (𝒢.eqn.map
      (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :=
    (AdjoinRoot.powerBasis h_irred_hyp_62.ne_zero).finite
  refine polynomial_rings_prop_of_mvpoly_poly_lem_516 hP hpres (AdjoinRoot.powerBasis h_irred_hyp_62.ne_zero) ?_
    hq hqw hB hBA
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root h_irred_hyp_62.ne_zero,
    (hpres.1.map _).leadingCoeff]
  simp

end Arithmetic2.AbelianHeights
