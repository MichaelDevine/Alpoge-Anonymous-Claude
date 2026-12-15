module
public import Proofs.MatrixLinear.PolynomialRingsFieldNs2ExtendShift
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsFieldNs2

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

section ConvexMeasureNs2232
variable {σ τ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_poly_tot_deg_le_lem_60 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 m h

theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.1 h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_82 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {g g' : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : PolynomialRingsNs1488 g p) (h : g ≤ g') :
    PolynomialRingsNs1488 g' p :=
  ⟨hp.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hp.2 k)⟩

theorem mvpoly_poly_coeff_le_lem_94 {g : ℕ} {a : MvPolynomial σ ℤ} (h : Bounded2 g a) : PolynomialRingsNs1488 g (Polynomial.C a) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h
  · exact mvpoly_poly_le_lem_90 g

theorem mvpoly_poly_prop_lem_354 {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    PolynomialRingsNs1488 g (Polynomial.X - Polynomial.C (X i : MvPolynomial σ ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hg, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_tot_deg_eq_lem_20 (mvpoly_poly_inj_le_lem_8 (σ := σ) i))
  · simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega),
      sub_zero]
    exact mvpoly_poly_le_lem_90 g

theorem abs_le_lem_304 (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

end ConvexMeasureNs2232

variable {n : ℕ}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1084 {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {P : MvPolynomial (Fin (n + 2)) ℤ} (hP : Bounded2 g P) : Bounded2 (g + g * (2 * g + 1)) (shift ℤ c P) := by
  refine combinatorics_graph_prop_of_mvpoly_poly_lem_82 hP _ fun i => ?_
  have h1 : Bounded2 (g + g) (X i : MvPolynomial (Fin (n + 2)) ℤ) := witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 i)
  have h2 : Bounded2 (g + g) (C ((c i : ℤ) : ℤ) * X 0 : MvPolynomial (Fin (n + 2)) ℤ) :=
    polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_tot_deg_le_lem_60 _ (by simpa using hc i)) (witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_inj_le_lem_8 0))
  have h3 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 h1 h2
  rwa [← two_mul] at h3

theorem polynomial_rings_prop_of_mvpoly_poly_lem_560 {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} (hp : PolynomialRingsNs1488 g p) :
    PolynomialRingsNs1488 (g + g * (2 * g + 1)) (p.map (shift ℤ c).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_map]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_1084 hg c hc (hp.2 k)⟩

theorem polynomial_rings_iff_of_mvpoly_poly_lem_44 (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {F P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} :
    F.map (shift ℤ c).toRingHom ∣ P ↔ F ∣ P.map (shift ℤ (-c)).toRingHom := by
  have h1 : ∀ Q, shift ℤ c (shift ℤ (-c) Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, mvpoly_poly_eq_zero_lem_50 c hc, AlgHom.id_apply]
  have h2 : ∀ Q, shift ℤ (-c) (shift ℤ c Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, matrix_linear_eq_lem_6604 c hc, AlgHom.id_apply]
  have e1 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ (-c)).toRingHom).map (shift ℤ c).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h1]
  have e2 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ c).toRingHom).map (shift ℤ (-c)).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h2]
  constructor
  · intro h
    have := Polynomial.map_dvd (shift ℤ (-c)).toRingHom h
    rwa [e2] at this
  · intro h
    have := Polynomial.map_dvd (shift ℤ c).toRingHom h
    rwa [e1] at this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1166 {S : Type} [CommRing S] (c : Fin (n + 2) → ℤ) (t : Fin (n + 2) → S)
    (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (y : S) :
    P.eval₂ (aeval (move c t)).toRingHom y = (P.map (shift ℤ (-c)).toRingHom).eval₂ (aeval t).toRingHom y := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun Q => by simp [matrix_linear_eq_of_mvpoly_poly_lem_376]

section Field
variable {L : Type} [Field L] [CharZero L]

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) {P : MvPolynomial (Fin (n + 2)) ℤ}
    (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h0
  apply hP
  have h1 : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial (Fin (n + 2)) ℚ) := by
    rw [aeval_map_algebraMap, h0, map_zero]
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]
    exact Int.cast_injective
  exact MvPolynomial.map_injective (f := algebraMap ℤ ℚ) hinj ((h h1).trans (map_zero _).symm)

theorem polynomial_rings_prop_lem_978 (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) :
    AlgebraicIndependent ℚ (move c t) := by
  rw [algebraicIndependent_iff_injective_aeval] at h ⊢
  have e : (aeval (move c t) : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] L) = (aeval t).comp (shift ℚ (-c)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [matrix_linear_eq_of_mvpoly_poly_lem_376]
  rw [e]
  exact h.comp (inj_prop_of_mvpoly_poly_lem_10 (R := ℚ) (-c) (by simp [hc]))

end Field

section Change
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

def polynomialRingsDef_264 (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) : Fin (n + 2) → β × α × α → ℤ :=
  fun j q => ℓ j q - c j * ℓ 0 q

theorem polynomial_rings_eq_lem_3408 (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) {S : Type} [CommRing S]
    (x : Option ι → S) : forms (polynomialRingsDef_264 c ℓ) ρ θ u x = move c (forms ℓ ρ θ u x) := by
  funext j
  simp only [forms, polynomialRingsDef_264, move]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  funext q
  ring

def mvpolyPolyDef_452 (M : ArtinGaloisNs80 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.complex_analytic_eq_lem_98 k).map (shift ℤ c).toRingHom) fun j => Polynomial.C (shift ℤ c M.Δ * X j)

def mvpolyPolyDef_118 (M : ArtinGaloisNs80 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.eqn k).map (shift ℤ c).toRingHom) fun j => Polynomial.X - Polynomial.C (X j)

def matrix_linear_prop_of_mvpoly_poly_lem_16 (M : ArtinGaloisNs80 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (j : Fin (n + 2)) : MvPolynomial (Fin M.N) ℤ :=
  X (M.base j) - C (c j) * X (M.base 0)

def IsMvpolyPolyLtPred28 (M : ArtinGaloisNs80 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (i : ℕ) : MvPolynomial (Fin (M.N + (n + 2))) ℤ :=
  if h : i < n + 2 then X (Fin.natAdd M.N ⟨i, h⟩) - rename (Fin.castAdd (n + 2)) (matrix_linear_prop_of_mvpoly_poly_lem_16 M c ⟨i, h⟩)
  else rename (Fin.castAdd (n + 2)) (M.rel (i - (n + 2)))

theorem matrix_linear_eq_zero_lem_542 (M : ArtinGaloisNs80 s ρ w θ u v T n) (j : Fin (n + 2)) :
    M.value_2 (M.base j) = forms M.ℓ ρ θ u (IsCardAbsSumLePred2 T w) j := by
  have hΔ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 M.indep M.ne_zero.2.2.1
  rw [ArtinGaloisNs80.value_2, M.val_fld_6554.1 j, mul_div_cancel_left₀ _ hΔ]

theorem polynomial_rings_eq_lem_3078 (M : ArtinGaloisNs80 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) :
    (fun k => (mvpolyPolyDef_452 M c k).eval₂ (aeval (forms (polynomialRingsDef_264 c M.ℓ) ρ θ u (IsCardAbsSumLePred2 T w))).toRingHom M.y /
      aeval (forms (polynomialRingsDef_264 c M.ℓ) ρ θ u (IsCardAbsSumLePred2 T w)) (shift ℤ c M.Δ)) =
      extend_2 M.value_2 fun j => map (Int.castRingHom ℚ) (matrix_linear_prop_of_mvpoly_poly_lem_16 M c j) := by
  have hΔ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 M.indep M.ne_zero.2.2.1
  funext k
  rw [polynomial_rings_eq_lem_3408, matrix_linear_eq_of_mvpoly_poly_lem_92 c hc]
  induction k using Fin.addCases with
  | left k =>
    rw [matrix_linear_eq_of_mvpoly_poly_lem_94]
    simp only [mvpolyPolyDef_452, Fin.addCases_left]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_150 c hc]
    rfl
  | right j =>
    rw [matrix_linear_eq_of_mvpoly_poly_lem_48, ← algebraMap_int_eq, aeval_map_algebraMap]
    simp only [mvpolyPolyDef_452, Fin.addCases_right, Polynomial.eval₂_C]
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, move, matrix_linear_eq_of_mvpoly_poly_lem_92 c hc, matrix_linear_eq_zero_lem_542, hΔ]

def change (M : ArtinGaloisNs80 s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) (hcs : ∀ j, (c j).natAbs ≤ s)
    (s' : ℕ) (hs' : s + s * (2 * s + 1) + 4 ≤ s') : ArtinGaloisNs80 s' ρ w θ u v T n where
  wt := M.wt
  F := M.F.map (shift ℤ c).toRingHom
  Δ := shift ℤ c M.Δ
  num o := (M.num o).map (shift ℤ c).toRingHom
  ℓ := polynomialRingsDef_264 c M.ℓ
  lead := M.lead
  N := M.N + (n + 2)
  complex_analytic_eq_lem_98 := mvpolyPolyDef_452 M c
  eqn := mvpolyPolyDef_118 M c
  base j := Fin.natAdd M.N j
  product q := Fin.castAdd (n + 2) (M.product q)
  rel := IsMvpolyPolyLtPred28 M c
  off := M.off
  y := M.y
  size := by
    obtain ⟨hs1, hF, hΔ, hnum, hℓ, hoff, hN, IsSumExistsPred28, hrel, h_sum_mem_hyp_86⟩ := M.size
    have hs0 : 1 ≤ s := by have := M.ne_zero.1; omega
    have hss : s ≤ s * (2 * s + 1) := Nat.le_mul_of_pos_right s (by omega)
    have hsq : s * s ≤ s * (2 * s + 1) := Nat.mul_le_mul_left s (by omega)
    have h2 : ∀ j, (c j).natAbs ≤ 2 ^ s := fun j => (hcs j).trans (abs_le_lem_304 s)
    have hB : s + s * (2 * s + 1) ≤ s' := by omega
    have h_step_hyp_55418 := polynomial_rings_prop_of_mvpoly_poly_lem_1084 hs0 c h2 hΔ
    have matrixLinearDef_1242 : ∀ j, Bounded2 (s + 2) (matrix_linear_prop_of_mvpoly_poly_lem_16 M c j) := fun j => by
      rw [matrix_linear_prop_of_mvpoly_poly_lem_16, sub_eq_add_neg]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 _))
        (mvpoly_poly_tot_deg_eq_lem_20 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_tot_deg_le_lem_60 _ (h2 j)) (mvpoly_poly_inj_le_lem_8 _)))
    refine ⟨by omega, witt_subspace_prop_of_mvpoly_poly_lem_18 (polynomial_rings_prop_of_mvpoly_poly_lem_560 hs0 c h2 hF) hB, witt_subspace_prop_of_mvpoly_poly_lem_190 hB h_step_hyp_55418,
      fun o => witt_subspace_prop_of_mvpoly_poly_lem_18 (polynomial_rings_prop_of_mvpoly_poly_lem_560 hs0 c h2 (hnum o)) hB, fun j q => ?_,
      witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hoff, by omega, fun k => ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [polynomialRingsDef_264]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul]
      have := Nat.mul_le_mul (hcs j) (hℓ 0 q)
      have := hℓ j q
      omega
    · induction k using Fin.addCases with
      | left k =>
        simp only [mvpolyPolyDef_452, mvpolyPolyDef_118, Fin.addCases_left]
        exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_18 (polynomial_rings_prop_of_mvpoly_poly_lem_560 hs0 c h2 (IsSumExistsPred28 k).1) hB,
          witt_subspace_prop_of_mvpoly_poly_lem_18 (polynomial_rings_prop_of_mvpoly_poly_lem_560 hs0 c h2 (IsSumExistsPred28 k).2) hB⟩
      | right j =>
        simp only [mvpolyPolyDef_452, mvpolyPolyDef_118, Fin.addCases_right]
        exact ⟨mvpoly_poly_coeff_le_lem_94 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 h_step_hyp_55418 (mvpoly_poly_inj_le_lem_8 j))),
          mvpoly_poly_prop_lem_354 (by omega) j⟩
    · simp only [IsMvpolyPolyLtPred28]
      split_ifs with h
      · rw [sub_eq_add_neg]
        exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_inj_le_lem_8 _))
          (mvpoly_poly_tot_deg_eq_lem_20 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (matrixLinearDef_1242 _) _)))
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hrel _) _)
    · simp only [IsMvpolyPolyLtPred28]
      rw [dif_neg (by omega), h_sum_mem_hyp_86 _ (by omega), map_zero]
  ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1,
    fun h => M.ne_zero.2.2.1 (inj_prop_of_mvpoly_poly_lem_10 c hc (h.trans (map_zero _).symm)), M.ne_zero.2.2.2⟩
  monic := by
    refine ⟨M.monic.1.map _, fun k => ?_⟩
    induction k using Fin.addCases with
    | left k => simp only [mvpolyPolyDef_118, Fin.addCases_left]; exact (M.monic.2 k).map _
    | right j => simp only [mvpolyPolyDef_118, Fin.addCases_right]; exact Polynomial.monic_X_sub_C _
  homogeneous := by
    have hd : (shift ℤ c M.Δ).totalDegree = M.Δ.totalDegree := (matrix_linear_prop_of_mvpoly_poly_lem_64 c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (inj_prop_of_mvpoly_poly_lem_10 c hc (h.trans (map_zero _).symm))
    have hinj : Function.Injective (shift ℤ c).toRingHom := inj_prop_of_mvpoly_poly_lem_10 c hc
    refine ⟨by rw [hd]; exact matrix_linear_prop_of_mvpoly_poly_lem_64 c M.homogeneous.1, fun i hi => ?_, fun o i => ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hinj] at hi ⊢
      rw [Polynomial.coeff_map]
      exact matrix_linear_prop_of_mvpoly_poly_lem_64 c (M.homogeneous.2.1 i hi)
    · rw [Polynomial.coeff_map, hd]
      rcases M.homogeneous.2.2 o i with h | ⟨d, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩
      · left
        rw [h, map_zero]
      · exact Or.inr ⟨d, core_arithmetic_eq_lem_3242, matrix_linear_prop_of_mvpoly_poly_lem_64 c has_deriv_eq_lem_62⟩
  separable := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom (shift ℤ c).toRingHom) M.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C] at this
    rwa [← Polynomial.derivative_map] at this
  indep := by
    rw [polynomial_rings_eq_lem_3408]
    exact polynomial_rings_prop_lem_978 c hc M.indep
  minimal := fun P => by
    rw [polynomial_rings_eq_lem_3408, polynomial_rings_eq_of_mvpoly_poly_lem_1166, M.minimal, polynomial_rings_iff_of_mvpoly_poly_lem_44 c hc]
  abs_sum_eq_lem_12 := fun o => by
    rw [polynomial_rings_eq_lem_3408, matrix_linear_eq_of_mvpoly_poly_lem_150 c hc, matrix_linear_eq_of_mvpoly_poly_lem_92 c hc]
    exact M.abs_sum_eq_lem_12 o
  unit := by
    obtain ⟨i, j, a, k, h⟩ := M.unit
    refine ⟨i, j, a.map (shift ℤ c).toRingHom, k, ?_⟩
    rw [polynomial_rings_eq_lem_3408, matrix_linear_eq_of_mvpoly_poly_lem_150 c hc, matrix_linear_eq_of_mvpoly_poly_lem_92 c hc]
    exact h
  val_fld_6554 := by
    refine ⟨fun j => ?_, fun q => ?_⟩
    · simp only [mvpolyPolyDef_452, Fin.addCases_right, Polynomial.eval₂_C]
      rw [polynomial_rings_eq_lem_3408]
      simp [matrix_linear_eq_of_mvpoly_poly_lem_92 c hc]
    · simp only [mvpolyPolyDef_452, Fin.addCases_left]
      rw [polynomial_rings_eq_lem_3408, matrix_linear_eq_of_mvpoly_poly_lem_150 c hc, matrix_linear_eq_of_mvpoly_poly_lem_92 c hc]
      exact M.val_fld_6554.2 q
  mvpoly_poly_mem_fld := by
    have hΔ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 M.indep M.ne_zero.2.2.1
    intro k
    rw [polynomial_rings_eq_lem_3408]
    induction k using Fin.addCases with
    | left k =>
      simp only [mvpolyPolyDef_118, mvpolyPolyDef_452, Fin.addCases_left]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_150 c hc, matrix_linear_eq_of_mvpoly_poly_lem_150 c hc, matrix_linear_eq_of_mvpoly_poly_lem_92 c hc]
      exact M.mvpoly_poly_mem_fld k
    | right j =>
      simp only [mvpolyPolyDef_118, mvpolyPolyDef_452, Fin.addCases_right]
      simp [matrix_linear_eq_of_mvpoly_poly_lem_92 c hc, hΔ]
  relations := by
    rw [polynomial_rings_eq_lem_3078 M c hc]
    refine matrix_linear_prop_of_mvpoly_poly_lem_302 _ _ (fun i => map (Int.castRingHom ℚ) (M.rel i)) M.relations _ (fun j => ?_) (fun i => ?_)
    · simp [IsMvpolyPolyLtPred28, j.isLt, map_rename]
    · have : ¬ (n + 2 + i < n + 2) := by omega
      simp [IsMvpolyPolyLtPred28, this, map_rename]
  closed := by
    rw [polynomial_rings_eq_lem_3078 M c hc]
    show IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (extend_2 M.value_2 _)))
    rw [matrix_linear_eq_of_mvpoly_poly_lem_414]
    exact M.closed
  combinatorics_graph_eq_lem_462 := by
    intro L' _ x hs hoff
    obtain ⟨t, y, h1, h2, h3⟩ := M.combinatorics_graph_eq_lem_462 L' x hs hoff
    refine ⟨move c t, y, ?_, ?_, fun o => ?_⟩
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_92 c hc]
      exact h1
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_150 c hc]
      exact h2
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_150 c hc, matrix_linear_eq_of_mvpoly_poly_lem_92 c hc]
      exact h3 o

end Change

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsFieldNs2

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsFieldNs2

public theorem polynomial_rings_eq_lem_6976 : PolynomialRingsNs1946.PolynomialRingsFieldNs2 := by
  intro G hG s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M
  obtain ⟨b, hb, polynomial_rings_eq_lem_496⟩ := matrix_linear_ne_zero_of_mvpoly_poly_lem_6 M.homogeneous.1 M.ne_zero.2.2.1
  have IsPolyCoeffNatDegLePred6 : M.Δ.totalDegree ≤ s := M.size.2.2.1.1
  set c : Fin (n + 2) → ℤ := Fin.cons 0 fun i => (b i : ℤ)
  have hc : c 0 = 0 := rfl
  have hcs : ∀ j, (c j).natAbs ≤ s := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [c]
    · simp only [c, Fin.cons_succ, Int.natAbs_natCast]
      exact (hb i).trans IsPolyCoeffNatDegLePred6
  have hs0 : 1 ≤ s := by have := M.size.1; have := M.ne_zero.1; omega
  have h4 : s + s * (2 * s + 1) + 4 ≤ (s + 2) ^ 3 := by nlinarith [Nat.zero_le (s * s * s)]
  have hs' : s + s * (2 * s + 1) + 4 ≤ G^[99 ^ 2] s := by
    have h1 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
    have h3 : G^[1] s ≤ G^[99 ^ 2] s := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    simp only [Function.iterate_one] at h3
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨change M c hc hcs _ hs', ?_⟩
  show (shift ℤ c M.Δ).coeff (Finsupp.single 0 (shift ℤ c M.Δ).totalDegree) ≠ 0
  rw [(matrix_linear_prop_of_mvpoly_poly_lem_64 c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (inj_prop_of_mvpoly_poly_lem_10 c hc (h.trans (map_zero _).symm)),
    matrix_linear_eq_lem_4510 M.homogeneous.1]
  exact polynomial_rings_eq_lem_496

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
