module
public import Proofs.MvPolynomial.MvpolyPolyMatrix35

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private def polyMatrixCoeffDef_12 {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = N then -F.coeff i else if (i : ℕ) = j + 1 then 1 else 0

private theorem eq_of_poly_ring_hom_lem_36 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : (polyMatrixCoeffDef_12 F N).map φ = polyMatrixCoeffDef_12 (F.map φ) N := by
  ext i j
  simp only [polyMatrixCoeffDef_12, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

private theorem trace_eq_of_matrix_ring_hom_lem_2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (m : ℕ) : (M.map φ ^ m).trace = φ ((M ^ m).trace) := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, Matrix.trace, Matrix.trace,
    map_sum]
  rfl

private def polyMatrixDetDef_6 {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) : R :=
  (Matrix.of fun i j : Fin N => (polyMatrixCoeffDef_12 F N ^ ((i : ℕ) + j)).trace).det

private theorem eq_of_poly_ring_hom_lem_18 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : φ (polyMatrixDetDef_6 F N) = polyMatrixDetDef_6 (F.map φ) N := by
  rw [polyMatrixDetDef_6, RingHom.map_det, polyMatrixDetDef_6]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    ← eq_of_poly_ring_hom_lem_36, trace_eq_of_matrix_ring_hom_lem_2]

private theorem matrix_eq_of_poly_complex_lem {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (aux_sym_6589 : ∀ k, G.eval (v k) = 0) :
    Matrix.vandermonde v * polyMatrixCoeffDef_12 G N = Matrix.diagonal v * Matrix.vandermonde v := by
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  simp only [Matrix.vandermonde_apply, polyMatrixCoeffDef_12, Matrix.of_apply]
  split_ifs with hj
  · have aux_sym_398 := aux_sym_6589 k
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, hN,
      ← Fin.sum_univ_eq_sum_range (fun i => G.coeff i * v k ^ i)] at aux_sym_398
    have hs : ∑ i : Fin N, v k ^ (i : ℕ) * -G.coeff i =
        -∑ i : Fin N, G.coeff i * v k ^ (i : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← pow_succ', hj]
    linear_combination -aux_sym_398
  · have h_step_29609 : (j : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ)     + 1, h_step_29609⟩]
    · simp [pow_succ']
    · intro b _ hb
      have hb' : (b : ℕ) ≠ j + 1 := fun   h => hb (Fin.ext h)
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _)    h

private theorem trace_sum_eq_of_poly_lem {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (aux_sym_6589 : ∀ k, G.eval (v k) = 0)
    (hinj : Function.Injective v) (m : ℕ) :
    (polyMatrixCoeffDef_12 G N ^ m).trace = ∑ k, v k ^ m := by
  set V := Matrix.vandermonde v
  have aux_sym_6395 : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have aux_sym_5406 : V * polyMatrixCoeffDef_12 G N ^ m = Matrix.diagonal v ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, matrix_eq_of_poly_complex_lem hG hN v aux_sym_6589,
        ← mul_assoc, ← pow_succ]
  have hC : polyMatrixCoeffDef_12 G N ^ m = V⁻¹ * (Matrix.diagonal v ^ m * V) := by
    rw [← aux_sym_5406, ← mul_assoc, Matrix.nonsing_inv_mul _ aux_sym_6395, one_mul]
  rw [hC, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ aux_sym_6395, mul_one,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem ne_zero_of_poly_complex_lem_4 {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (hsep : G.Separable) : polyMatrixDetDef_6 G N ≠ 0 := by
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
  have aux_sym_6589 : ∀ k, G.eval (v k) = 0 := by
    intro k
    have hk := (e.symm (Fin.cast hcard.symm k)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG.ne_zero] at hk
    exact hk
  have h_step_47478 : (Matrix.of fun i j : Fin N => (polyMatrixCoeffDef_12 G N ^ ((i : ℕ) + j)).trace) =
      (Matrix.vandermonde v).transpose * Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, Matrix.of_apply,
      trace_sum_eq_of_poly_lem hG hN v aux_sym_6589 hinj]
  have hV := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  rw [polyMatrixDetDef_6, h_step_47478, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hV hV


section Represents

variable {ι : Type} {d : ℕ}

private theorem mvpoly_eval_eq_of_poly_lem (H : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : auxDef_8561 H s y = H.eval₂ (MvPolynomial.eval s) y := by
  rw [auxDef_8561, Polynomial.eval_map]

private theorem aeval_eval_eq_of_mvpoly_lem_29 (𝒢 : AuxNs6719 ι d) (x : ι → ℂ) (c : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord c) = eval (𝒢.aux_sym_313 x) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]
    rfl

private theorem eq_zero_of_mvpoly_poly_lem_6 {F H : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic) (hD : D ≠ 0)
    (hsep : ∀ s, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (aux_sym_8921 : H.natDegree < F.natDegree)
    (hH : ∀ s, eval s D ≠ 0 → ∀ y, auxDef_8561 F s y = 0 → auxDef_8561 H s y = 0) : H = 0 := by
  classical
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  have hmul : D * H.coeff j = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul, map_zero]
    by_cases hs : eval s D = 0
    · rw [hs, zero_mul]
    have h_step_40784 : (F.map (MvPolynomial.eval s)).Monic := hF.map _
    have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep s hs)),
        ← hF.natDegree_map (MvPolynomial.eval s)]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    have aux_sym_6647 : H.map (MvPolynomial.eval s) = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (F.map (MvPolynomial.eval s)).roots.toFinset
      · intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots h_step_40784.ne_zero, Polynomial.IsRoot.def] at hy
        exact hH s hs y hy
      · rw [hcard]
        exact Polynomial.natDegree_map_le.trans_lt aux_sym_8921
    have := congrArg (fun p => Polynomial.coeff p j) aux_sym_6647
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [this, mul_zero]
  exact (mul_eq_zero.1 hmul).resolve_left hD

variable {L : Type*} [Field L] [Algebra (MvPolynomial (Fin d) ℂ) L]

private def AuxNs352 (P : Ideal (MvPolynomial ι ℂ)) (𝒢 : AuxNs6719 ι d) (ℓ z : L)
    (v : (ι → ℂ) → ℂ) : Prop :=
  ∃ (H : Polynomial (MvPolynomial (Fin d) ℂ)) (m : ℕ),
    z * algebraMap _ L 𝒢.aux_sym_8326 ^ m = Polynomial.aeval ℓ H ∧
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
      auxDef_8561 H (𝒢.aux_sym_313 x) (eval x 𝒢.sep) = eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ^ m * v x

variable {P : Ideal (MvPolynomial ι ℂ)} {𝒢 : AuxNs6719 ι d} {ℓ : L}

private theorem AuxNs352.congr {z z' : L} {v v' : (ι → ℂ) → ℂ} (hz : AuxNs352 P 𝒢 ℓ z v)
    (he : z = z') (aux_sym_6589 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → v x = v' x) :
    AuxNs352 P 𝒢 ℓ z' v' := by
  obtain ⟨H, m, e, p⟩ := hz
  exact ⟨H, m, he ▸ e, fun x hx hD => by rw [p x hx hD, aux_sym_6589 x hx hD]⟩

private theorem AuxNs352.add {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : AuxNs352 P 𝒢 ℓ z₁ v₁) (h₂ : AuxNs352 P 𝒢 ℓ z₂ v₂) :
    AuxNs352 P 𝒢 ℓ (z₁ + z₂) (fun x => v₁ x + v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * Polynomial.C (𝒢.aux_sym_8326 ^ m₂) + H₂ * Polynomial.C (𝒢.aux_sym_8326 ^ m₁), m₁ + m₂, ?_, ?_⟩
  · simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [mvpoly_eval_eq_of_poly_lem, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, map_pow] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem AuxNs352.mul {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : AuxNs352 P 𝒢 ℓ z₁ v₁) (h₂ : AuxNs352 P 𝒢 ℓ z₂ v₂) :
    AuxNs352 P 𝒢 ℓ (z₁ * z₂) (fun x => v₁ x * v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * H₂, m₁ + m₂, ?_, ?_⟩
  · rw [map_mul, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [mvpoly_eval_eq_of_poly_lem, Polynomial.eval₂_mul] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem AuxNs352.aux_sym_191 {z : L} {v : (ι → ℂ) → ℂ} (h : AuxNs352 P 𝒢 ℓ z v) :
    AuxNs352 P 𝒢 ℓ (-z) (fun x => -v x) := by
  obtain ⟨H, m, e, p⟩ := h
  refine ⟨-H, m, by rw [map_neg, ← e]; ring, fun x hx hD => ?_⟩
  have q := p x hx hD
  simp only [mvpoly_eval_eq_of_poly_lem, Polynomial.eval₂_neg] at q ⊢
  rw [q]
  ring

private theorem AuxNs352.alg_hom_eval_of_mvpoly_lem (c : MvPolynomial (Fin d) ℂ) :
    AuxNs352 P 𝒢 ℓ (algebraMap _ L c) (fun x => eval (𝒢.aux_sym_313 x) c) :=
  ⟨Polynomial.C c, 0, by simp, fun x _ _ => by simp [mvpoly_eval_eq_of_poly_lem]⟩

private theorem AuxNs352.aeval {z : L} {v : (ι → ℂ) → ℂ} (hz : AuxNs352 P 𝒢 ℓ z v)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    AuxNs352 P 𝒢 ℓ (Polynomial.aeval z E) (fun x => auxDef_8561 E (𝒢.aux_sym_313 x) (v x)) := by
  refine Polynomial.induction_on E (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · exact (AuxNs352.alg_hom_eval_of_mvpoly_lem a).congr (by simp) (fun x _ _ => by simp [mvpoly_eval_eq_of_poly_lem])
  · exact (hp.add hq).congr (by simp) (fun x _ _ => by simp [mvpoly_eval_eq_of_poly_lem])
  · exact (ih.mul hz).congr (by simp [pow_succ, mul_assoc])
      (fun x _ _ => by simp [mvpoly_eval_eq_of_poly_lem, pow_succ, mul_assoc])

private theorem AuxNs352.aux_eq_zero_lem_13 {h : MvPolynomial ι ℂ} (hpres : 𝒢.aux_decl_163 P h)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L))
    (aux_sym_5102 : Polynomial.aeval ℓ 𝒢.eqn = 0) {z : L} {v : (ι → ℂ) → ℂ}
    (hz : AuxNs352 P 𝒢 ℓ z v)
    (aux_sym_6589 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → v x = 0) : z = 0 := by
  obtain ⟨h_step_16576, hirr, hD0, -, -, hF, -, hlift, hsep⟩ := hpres
  obtain ⟨H, m, e, p⟩ := hz
  have aux_sym_8921 : 𝒢.eqn ≠ 1 := fun h1 => hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  have hr : H %ₘ 𝒢.eqn = 0 := by
    refine eq_zero_of_mvpoly_poly_lem_6 h_step_16576 hD0 hsep
      (Polynomial.natDegree_modByMonic_lt H h_step_16576 aux_sym_8921) fun s hs y hy => ?_
    obtain ⟨x, hx, hcx, hsx⟩ := hlift s y hs hy
    have h_step_14152 : eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 := hcx ▸ hs
    have hH := p x hx h_step_14152
    rw [aux_sym_6589 x hx h_step_14152, mul_zero, hcx, hsx] at hH
    rw [Polynomial.modByMonic_eq_sub_mul_div H 𝒢.eqn]
    simp only [mvpoly_eval_eq_of_poly_lem, Polynomial.eval₂_sub, Polynomial.eval₂_mul] at hH hy ⊢
    rw [hH, hy]
    ring
  have hH : Polynomial.aeval ℓ H = 0 := by
    rw [← Polynomial.modByMonic_add_div H 𝒢.eqn, hr, map_add, map_mul, aux_sym_5102]
    simp
  rw [hH] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hD0))

private theorem AuxNs352.aux_lem_399
    (hF : ∀ x ∈ zeroLocus ℂ P, auxDef_8561 𝒢.eqn (𝒢.aux_sym_313 x) (eval x 𝒢.sep) = 0)
    (aux_sym_5181 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v : (ι → ℂ) → ℂ} (hz : AuxNs352 P 𝒢 ℓ z v) (h0 : z = 0) :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → v x = 0 := by
  obtain ⟨H, m, e, p⟩ := hz
  rw [h0, zero_mul] at e
  obtain ⟨Q, rfl⟩ := aux_sym_5181 H e.symm
  intro x hx hD
  have q := p x hx hD
  have h_step_36299 := hF x hx
  rw [mvpoly_eval_eq_of_poly_lem] at h_step_36299
  rw [mvpoly_eval_eq_of_poly_lem, Polynomial.eval₂_mul, h_step_36299, zero_mul] at q
  exact (mul_eq_zero.1 q.symm).resolve_left (pow_ne_zero _ hD)

private theorem AuxNs352.aux_lem_510
    (hF : ∀ x ∈ zeroLocus ℂ P, auxDef_8561 𝒢.eqn (𝒢.aux_sym_313 x) (eval x 𝒢.sep) = 0)
    (aux_sym_5181 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v v' : (ι → ℂ) → ℂ} (hz : AuxNs352 P 𝒢 ℓ z v) (hz' : AuxNs352 P 𝒢 ℓ z v') :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → v x = v' x := by
  intro x hx hD
  have := (hz.add hz'.aux_sym_191).aux_lem_399 hF aux_sym_5181 (add_neg_cancel z) x hx hD
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

private def auxDef_4252 (𝒢 : AuxNs6719 ι d) (ℓ : L) : MvPolynomial ι ℂ →+* L :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin d) ℂ) L).comp MvPolynomial.C)
    fun i => Polynomial.aeval ℓ (𝒢.aux_sym_1845 i) * (algebraMap _ L 𝒢.aux_sym_8326)⁻¹

private theorem eval_of_mvpoly_alg_hom_lem_2 (hD : algebraMap _ L 𝒢.aux_sym_8326 ≠ 0)
    (hnum : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → ∀ i,
      eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 * x i = auxDef_8561 (𝒢.aux_sym_1845 i) (𝒢.aux_sym_313 x) (eval x 𝒢.sep))
    (f : MvPolynomial ι ℂ) : AuxNs352 P 𝒢 ℓ (auxDef_4252 𝒢 ℓ f) (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact (AuxNs352.alg_hom_eval_of_mvpoly_lem (MvPolynomial.C a)).congr (by simp [auxDef_4252])
      (fun x _ _ => by simp)
  | add p q hp hq => exact (hp.add hq).congr (by simp) (fun x _ _ => by simp)
  | mul_X p i hp =>
    have hX : AuxNs352 P 𝒢 ℓ (auxDef_4252 𝒢 ℓ (X i)) (fun x => x i) :=
      ⟨𝒢.aux_sym_1845 i, 1, by simp [auxDef_4252, hD], fun x hx h_step_14152 => by
        rw [pow_one]; exact (hnum x hx h_step_14152 i).symm⟩
    exact (hp.mul hX).congr (by simp) (fun x _ _ => by simp)

end Represents


private theorem aeval_eval_of_mvpoly_lem_9 {ι : Type} {d : ℕ} (𝒢 : AuxNs6719 ι d) (x : ι → ℂ)
    (H : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (H.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep) =
      auxDef_8561 H (𝒢.aux_sym_313 x) (eval x 𝒢.sep) := by
  have hc : (MvPolynomial.eval x).comp (aeval 𝒢.coord).toRingHom =
      MvPolynomial.eval (𝒢.aux_sym_313 x) :=
    RingHom.ext fun c => aeval_eval_eq_of_mvpoly_lem_29 𝒢 x c
  rw [mvpoly_eval_eq_of_poly_lem, Polynomial.hom_eval₂, hc]

private theorem of_poly_lem_189 {R k : Type*} [CommRing R] [Field k] (φ : R →+* k)
    (q : Polynomial R) (a b : R) (hb : φ b ≠ 0) :
    φ (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * a ^ j * b ^ (q.natDegree - j)) =
      φ b ^ q.natDegree * (q.map φ).eval (φ a / φ b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_step_29609 : j ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have aux_sym_5406 : φ b ^ q.natDegree = φ b ^ (q.natDegree - j) * φ b ^ j := by
    rw [← pow_add, Nat.sub_add_cancel h_step_29609]
  rw [map_mul, map_mul, map_pow, map_pow, div_pow, aux_sym_5406]
  field_simp

private theorem mvpoly_complex_ne_zero_of_poly_lem_3 {ι : Type} [Fintype ι]
    {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : AuxNs6719 ι d}
    (hP : P.IsPrime) (hpres : 𝒢.aux_decl_163 P h)
    {K L : Type*} [Field K] [Algebra (MvPolynomial (Fin d) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin d) ℂ) K] [Field L] [Algebra K L]
    [Algebra (MvPolynomial (Fin d) ℂ) L] [IsScalarTower (MvPolynomial (Fin d) ℂ) K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L)
    (aux_sym_2099 : minpoly K pb.gen = 𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ) K))
    {q : Polynomial (MvPolynomial ι ℂ)} {w : (ι → ℂ) → ℂ} {A B : MvPolynomial ι ℂ}
    (hq : q.Monic)
    (hqw : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
      (q.map (MvPolynomial.eval x)).eval (w x) = 0) (hB : B ∉ P)
    (hBA : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → eval x B * w x = eval x A) :
    ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
      eval x B ≠ 0 → eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ^ k * w x = eval x A' := by
  have : Module.Finite K L := pb.finite
  have h_step_32106 := hpres
  obtain ⟨h_step_16576, -, hD0, hind, hint, hF, hnum, -, hsep⟩ := h_step_32106
  have h_step_45989 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → ∀ i,
      eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 * x i = auxDef_8561 (𝒢.aux_sym_1845 i) (𝒢.aux_sym_313 x) (eval x 𝒢.sep) :=
    fun x hx hD => (hnum x hx hD).2
  have h_step_36340 := IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) ℂ) K L]
    exact (algebraMap K L).injective.comp h_step_36340
  have hDL : algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.aux_sym_8326 ≠ 0 := (map_ne_zero_iff _ hinj).2 hD0
  have aux_sym_5102 : Polynomial.aeval pb.gen 𝒢.eqn = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, ← aux_sym_2099, minpoly.aeval]
  have aux_sym_5181 : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval pb.gen H = 0 → 𝒢.eqn ∣ H := by
    intro H hH
    have h1 : 𝒢.eqn.map (algebraMap _ K) ∣ H.map (algebraMap _ K) := by
      rw [← aux_sym_2099]
      exact minpoly.dvd K pb.gen (by rw [Polynomial.aeval_map_algebraMap]; exact hH)
    have h2 : (H %ₘ 𝒢.eqn).map (algebraMap _ K) = 0 := by
      rw [Polynomial.map_modByMonic _ h_step_16576]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (h_step_16576.map _)).2 h1
    exact (Polynomial.modByMonic_eq_zero_iff_dvd h_step_16576).1
      (Polynomial.map_injective _ h_step_36340 (by rw [h2, Polynomial.map_zero]))
  have rep : ∀ f, AuxNs352 P 𝒢 pb.gen (auxDef_4252 𝒢 pb.gen f) (fun x => eval x f) :=
    eval_of_mvpoly_alg_hom_lem_2 hDL h_step_45989
  have h_step_6921 : auxDef_4252 𝒢 pb.gen B ≠ 0 := by
    intro h0
    have h_step_17180 := (rep B).aux_lem_399 hF aux_sym_5181 h0
    have := hP
    have hmem : B * aeval 𝒢.coord 𝒢.aux_sym_8326 ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      show eval x (B * aeval 𝒢.coord 𝒢.aux_sym_8326) = 0
      rw [map_mul, aeval_eval_eq_of_mvpoly_lem_29]
      by_cases hD : eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 = 0
      · rw [hD, mul_zero]
      · rw [h_step_17180 x hx hD, zero_mul]
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hB h1
    · exact hind 𝒢.aux_sym_8326 hD0 h1
  have h_step_44996 : ∀ f, IsIntegral (MvPolynomial (Fin d) ℂ) (auxDef_4252 𝒢 pb.gen f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : auxDef_4252 𝒢 pb.gen (MvPolynomial.C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) L (MvPolynomial.C a) := by
        simp [auxDef_4252]
      rw [hC]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain ⟨E, h_step_7437, hE⟩ := hint i
      refine ⟨E, h_step_7437, ?_⟩
      rw [← Polynomial.aeval_def]
      exact ((rep (X i)).aeval E).aux_eq_zero_lem_13 hpres hinj aux_sym_5102 (fun x hx _ => by simpa using hE x hx)
  set z := auxDef_4252 𝒢 pb.gen A / auxDef_4252 𝒢 pb.gen B with hz
  have hzint : IsIntegral (MvPolynomial (Fin d) ℂ) z := by
    have hgB := (rep ((∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * A ^ j * B ^ (q.natDegree - j)) * B)).aux_eq_zero_lem_13 hpres hinj aux_sym_5102
      fun x hx hD => by
        show eval x (_ * B) = 0
        by_cases h_step_24503 : eval x B = 0
        · rw [map_mul, h_step_24503, mul_zero]
        · rw [map_mul, of_poly_lem_189 (MvPolynomial.eval x) q A B h_step_24503]
          have hw : eval x A / eval x B = w x := by
            rw [← hBA x hx hD]
            field_simp
          rw [hw, hqw x hx hD, mul_zero, zero_mul]
    rw [map_mul] at hgB
    have hg := (mul_eq_zero.1 hgB).resolve_right h_step_6921
    rw [of_poly_lem_189 (auxDef_4252 𝒢 pb.gen) q A B h_step_6921] at hg
    have hqz := (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ h_step_6921)
    let Φ' : MvPolynomial ι ℂ →+* integralClosure (MvPolynomial (Fin d) ℂ) L :=
      (auxDef_4252 𝒢 pb.gen).codRestrict (integralClosure (MvPolynomial (Fin d) ℂ) L) h_step_44996
    have hz' : IsIntegral (integralClosure (MvPolynomial (Fin d) ℂ) L) z := by
      refine ⟨q.map Φ', hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hqz
      exact hqz
    exact isIntegral_trans z hz'
  have hgen : IsIntegral (MvPolynomial (Fin d) ℂ) pb.gen :=
    ⟨𝒢.eqn, h_step_16576, by rw [← Polynomial.aeval_def]; exact aux_sym_5102⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgen hzint
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨H₀, h_step_265⟩ := hmem
  change Polynomial.aeval pb.gen H₀ = _ at h_step_265
  have hdim : pb.dim = 𝒢.eqn.natDegree := by
    rw [← pb.natDegree_minpoly, aux_sym_2099, h_step_16576.natDegree_map]
  have hleft : Algebra.leftMulMatrix pb.basis pb.gen =
      (polyMatrixCoeffDef_12 𝒢.eqn pb.dim).map (algebraMap _ K) := by
    rw [PowerBasis.leftMulMatrix, pb.minpolyGen_eq, aux_sym_2099]
    ext i j
    simp only [polyMatrixCoeffDef_12, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
    split_ifs <;> simp
  have hdisc : Algebra.discr K pb.basis = algebraMap _ K (polyMatrixDetDef_6 𝒢.eqn pb.dim) := by
    rw [Algebra.discr_def, polyMatrixDetDef_6, RingHom.map_det]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, pb.basis_eq_pow i, pb.basis_eq_pow j, ← pow_add,
      Algebra.trace_eq_matrix_trace pb.basis, map_pow, hleft, trace_eq_of_matrix_ring_hom_lem_2]
  have hδ : ∀ s, eval s 𝒢.aux_sym_8326 ≠ 0 → eval s (polyMatrixDetDef_6 𝒢.eqn pb.dim) ≠ 0 := by
    intro s hs
    rw [eq_of_poly_ring_hom_lem_18]
    exact ne_zero_of_poly_complex_lem_4 (h_step_16576.map _) (by rw [h_step_16576.natDegree_map, hdim]) (hsep s hs)
  have h_step_3470 : 𝒢.aux_sym_8326 ∈ (Ideal.span {polyMatrixDetDef_6 𝒢.eqn pb.dim}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro s hs
    rw [MvPolynomial.mem_zeroLocus_iff] at hs
    by_contra hDs
    exact hδ s hDs (hs _ (Ideal.mem_span_singleton_self _))
  obtain ⟨k, hk⟩ := h_step_3470
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.1 hk
  have hz' : z * algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.aux_sym_8326 ^ k =
      Polynomial.aeval pb.gen (Polynomial.C E * H₀) := by
    rw [map_mul, Polynomial.aeval_C, h_step_265, hdisc, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, ← map_pow, ← hE, map_mul]
    ring
  refine ⟨(Polynomial.C E * H₀).eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep, k,
    fun x hx hD h_step_24503 => ?_⟩
  have r₁ := (rep B).mul (⟨Polynomial.C E * H₀, 0, by simp, fun x _ _ => by simp⟩ :
    AuxNs352 P 𝒢 pb.gen (Polynomial.aeval pb.gen (Polynomial.C E * H₀))
      (fun x => auxDef_8561 (Polynomial.C E * H₀) (𝒢.aux_sym_313 x) (eval x 𝒢.sep)))
  have r₂ := (rep A).mul (AuxNs352.alg_hom_eval_of_mvpoly_lem (P := P) (ℓ := pb.gen) (𝒢.aux_sym_8326 ^ k))
  have heq : auxDef_4252 𝒢 pb.gen B * Polynomial.aeval pb.gen (Polynomial.C E * H₀) =
      auxDef_4252 𝒢 pb.gen A * algebraMap (MvPolynomial (Fin d) ℂ) L (𝒢.aux_sym_8326 ^ k) := by
    rw [← hz', map_pow, hz]
    field_simp
  have hxe := AuxNs352.aux_lem_510 hF aux_sym_5181 r₁ (r₂.congr heq.symm (fun _ _ _ => rfl)) x hx hD
  rw [aeval_eval_of_mvpoly_lem_9]
  apply mul_left_cancel₀ h_step_24503
  rw [hxe, map_pow, ← hBA x hx hD]
  ring

theorem aux_lem_6578 : mvpolyPolyIdealDef_14 := by
  intro ι _ P h d 𝒢 hP hpres q w A B hq hqw hB hBA
  have h_step_34492 : Irreducible (𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
    (hpres.1.irreducible_iff_irreducible_map_fraction_map).1 hpres.2.1
  have := Fact.mk h_step_34492
  have : Module.Finite (FractionRing (MvPolynomial (Fin d) ℂ)) (AdjoinRoot (𝒢.eqn.map
      (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :=
    (AdjoinRoot.powerBasis h_step_34492.ne_zero).finite
  refine mvpoly_complex_ne_zero_of_poly_lem_3 hP hpres (AdjoinRoot.powerBasis h_step_34492.ne_zero) ?_
    hq hqw hB hBA
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root h_step_34492.ne_zero,
    (hpres.1.map _).leadingCoeff]
  simp

end aux_sym_5167.aux_sym_6953
