module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff
public import Proofs.PolynomialRings.PolynomialRingsLinearNsLinearMvpolyPolyDeriv
public import Proofs.PolynomialRings.WittSubspaceNs908MvpolyPolySupp
public import Proofs.CoreArithmetic.CoreArithmeticNs1778MatrixMatrix258
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
namespace CombinatoricsGraphValuesNs6
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.WittSubspaceNs908
open Fintype (card)

section ConvexMeasureNs2232
variable {τ : Type} {w : ℕ}

def IsMvpolyPolyLePred34 (w e : ℕ) (F : Polynomial (MvPolynomial τ ℤ)) : Prop := Sized2 (w ^ e) (w ^ e) F

private theorem core_arithmetic_le_lem_6720 (hw : 4 ≤ w) (e : ℕ) : 4 * w ^ e ≤ w ^ (e + 1) := by
  rw [pow_succ, mul_comm 4]
  exact Nat.mul_le_mul_left _ hw

private theorem mvpoly_poly_le_lem_166 (hw : 4 ≤ w) (e : ℕ) : 1 ≤ w ^ e := Nat.one_le_pow _ _ (by omega)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_40 (hw : 4 ≤ w) {e e' : ℕ} (h : e ≤ e') {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : IsMvpolyPolyLePred34 w e F) : IsMvpolyPolyLePred34 w e' F :=
  polynomial_rings_prop_lem_1226 hF (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_80 {e d b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : Sized2 d b F)
    (hd : d ≤ w ^ e) (hb : b ≤ w ^ e) : IsMvpolyPolyLePred34 w e F :=
  polynomial_rings_prop_lem_1226 hF hd hb

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_90 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : IsMvpolyPolyLePred34 w e F)
    (hG : IsMvpolyPolyLePred34 w e G) : IsMvpolyPolyLePred34 w (e + 1) (F + G) := by
  have h4 := core_arithmetic_le_lem_6720 hw e
  have h1 := mvpoly_poly_le_lem_166 hw e
  exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_552 hF hG) (by omega) (by omega)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_42 (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : IsMvpolyPolyLePred34 w e F)
    (hG : IsMvpolyPolyLePred34 w e G) : IsMvpolyPolyLePred34 w (e + 1) (F * G) := by
  have h4 := core_arithmetic_le_lem_6720 hw e
  have h1 := mvpoly_poly_le_lem_166 hw e
  exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_874 hF hG) (by omega) (by omega)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_108 (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : IsClosedSchemeExistsPred (w ^ e) (w ^ e) k F) (hk : k ≤ w) : IsMvpolyPolyLePred34 w (e + 3) F := by
  have h1 := mvpoly_poly_le_lem_166 hw e
  have matrix_linear_eq_lem_9940 : w ^ (e + 3) = w * (w * (w * w ^ e)) := by ring
  have h_step_hyp_62032 := Nat.mul_le_mul_right (w ^ e) hk
  have h_step_hyp_3576 := Nat.mul_le_mul_right (w * w ^ e) hw
  have hA : w ^ e ≤ w * w ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hB : w * w ^ e ≤ w * (w * w ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  refine polynomial_rings_prop_lem_1226 hF ?_ ?_
  · rw [matrix_linear_eq_lem_9940]
    exact h_step_hyp_62032.trans (hB.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [matrix_linear_eq_lem_9940]
    refine Nat.mul_le_mul hk ?_
    nlinarith

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_16 (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : IsMvpolyPolyLePred34 w e F)
    (hk : k ≤ w) : IsMvpolyPolyLePred34 w (e + 3) (F ^ k) := by
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_836 (mvpoly_poly_coeff_eq_lem_150 (τ := τ) (w ^ e) (w ^ e)) hF k
  rw [zero_add, one_mul] at h
  exact combinatorics_graph_prop_of_mvpoly_poly_lem_108 hw h hk

theorem sum_mem_of_mvpoly_poly_lem_28 {ι : Type} (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (u : Finset ι)
    (f : ι → Polynomial (MvPolynomial τ ℤ)) (hu : u.card ≤ 2 ^ (w ^ 2)) (hf : ∀ i ∈ u, IsMvpolyPolyLePred34 w e (f i)) :
    IsMvpolyPolyLePred34 w (e + 1) (∑ i ∈ u, f i) := by
  have h := sum_mem_of_mvpoly_poly_lem_46 u (fun _ => (1 : ℤ)) (e := w ^ 2) (by simpa using hu) f hf
  simp only [one_smul] at h
  have h2 : w ^ 2 ≤ w ^ e := Nat.pow_le_pow_right (by omega) he
  have h4 := core_arithmetic_le_lem_6720 hw e
  exact polynomial_rings_prop_lem_1226 h (by omega) (by omega)

private theorem combinatorics_graph_le_lem_1964 (hw : 4 ≤ w) {k : ℕ} (hk : k ≤ w) : k.factorial ≤ 2 ^ (w ^ 2) :=
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ w ^ w := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk)
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left Nat.lt_two_pow_self.le w
    _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]

theorem det_prop_of_mvpoly_poly_lem_6 {κ : Type} [Fintype κ] [DecidableEq κ] (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (hκ : card κ ≤ w)
    (M : Matrix κ κ (Polynomial (MvPolynomial τ ℤ))) (hM : ∀ i j, IsMvpolyPolyLePred34 w e (M i j)) :
    IsMvpolyPolyLePred34 w (e + 4) M.det := by
  rw [Matrix.det_apply]
  have h_abs_hyp_36 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), Sized2 (w ^ (e + 3)) (w ^ (e + 3)) (∏ i, M (p i) i) := by
    intro p _
    have h := sum_prod_mem_of_mvpoly_poly_lem_28 (fun i => M (p i) i) (fun i => hM (p i) i) (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact combinatorics_graph_prop_of_mvpoly_poly_lem_108 hw h hκ
  have hc : ∑ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), ((Equiv.Perm.sign p : ℤˣ) : ℤ).natAbs ≤ 2 ^ (w ^ 2) := by
    simp only [Int.isUnit_iff_natAbs_eq.mp (Units.isUnit _), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_perm]
    exact combinatorics_graph_le_lem_1964 hw hκ
  have h := sum_mem_of_mvpoly_poly_lem_46 Finset.univ (fun p => ((Equiv.Perm.sign p : ℤˣ) : ℤ)) hc _ h_abs_hyp_36
  simp only [Units.smul_def]
  have h2 : w ^ 2 ≤ w ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := core_arithmetic_le_lem_6720 hw (e + 3)
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  exact polynomial_rings_prop_lem_1226 h (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)

end ConvexMeasureNs2232

section CoreArithmeticNs648
variable {γ σ ι : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))

def mvpolyPolyMvpolyDef_354 (l : σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  ∏ l' ∈ Finset.univ.erase l, PolynomialRingsLinearNs.lift Sum.inl (𝒮.A l')

def mvpolyPolyDerivDef : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  PolynomialRingsLinearNs.lift Sum.inl (Polynomial.derivative 𝒮.W) * PolynomialRingsLinearNs.lift Sum.inl 𝒮.B * ∏ l, PolynomialRingsLinearNs.lift Sum.inl (𝒮.A l)

def mvpolyPolyMvpolyDef_142 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  PolynomialRingsLinearNs.mvpolyPolyMvpolyDef_30 𝒮 Sum.inl Z l * mvpolyPolyMvpolyDef_354 𝒮 l

def mvpolyPolyMatrixDef_136 (j : Fin s) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ := Sum.elim 0 (Pi.single j 1)

def mvpolyPolyMatrixDef_86 (I : Fin s → σ ⊕ Fin r) : Matrix (Fin s) (Fin s) (Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :=
  Matrix.of fun j i => mvpolyPolyMvpolyDef_142 𝒮 (mvpolyPolyMatrixDef_136 j) (I i)

def mvpolyPolyMvpolyDef_198 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  (CoreArithmeticNs1778.matrixMatrixDef_258 (mvpolyPolyMatrixDef_86 𝒮 I) (fun i => mvpolyPolyMvpolyDef_142 𝒮 Z (I i)) (fun j => mvpolyPolyMvpolyDef_142 𝒮 (mvpolyPolyMatrixDef_136 j) l)
    (mvpolyPolyMvpolyDef_142 𝒮 Z l)).det

variable {K : Type} [Field K] (p : γ ⊕ ι → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
private theorem poly_eq_of_mvpoly_lem_144 (F : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 p t θ F = Polynomial.eval₂RingHom (abelianHeightsDef_36 p t) θ F := rfl

omit [Fintype γ] [DecidableEq σ] in
theorem poly_deriv_prod_eq_lem_4 : mvpolyPolyDef_1352 p t θ (mvpolyPolyDerivDef (ι := ι) 𝒮) = mvpolyPolyDef_1352 (p ∘ Sum.inl) t θ (Polynomial.derivative 𝒮.W) *
    mvpolyPolyDef_1352 (p ∘ Sum.inl) t θ 𝒮.B * ∏ l, mvpolyPolyDef_1352 (p ∘ Sum.inl) t θ (𝒮.A l) := by
  simp only [mvpolyPolyDerivDef, poly_eq_of_mvpoly_lem_144, map_mul, map_prod]
  simp only [← poly_eq_of_mvpoly_lem_144, PolynomialRingsLinearNs.polynomial_rings_eq_of_mvpoly_poly_lem_1118]

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_4 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (h : mvpolyPolyDef_1352 p t θ (mvpolyPolyDerivDef (ι := ι) 𝒮) ≠ 0) :
    mvpolyPolyDef_1352 p t θ (mvpolyPolyMvpolyDef_142 𝒮 Z l) =
      𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (fun k => abelianHeightsDef_36 p t (Z k)) l * mvpolyPolyDef_1352 p t θ (mvpolyPolyDerivDef (ι := ι) 𝒮) := by
  rw [poly_deriv_prod_eq_lem_4] at h ⊢
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hA : ∀ l, mvpolyPolyDef_1352 (p ∘ Sum.inl) t θ (𝒮.A l) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) l (Finset.mem_univ l)
  have hc : mvpolyPolyDef_1352 p t θ (mvpolyPolyMvpolyDef_354 (ι := ι) 𝒮 l) =
      ∏ l' ∈ Finset.univ.erase l, mvpolyPolyDef_1352 (p ∘ Sum.inl) t θ (𝒮.A l') := by
    simp only [mvpolyPolyMvpolyDef_354, poly_eq_of_mvpoly_lem_144, map_prod]
    simp only [← poly_eq_of_mvpoly_lem_144, PolynomialRingsLinearNs.polynomial_rings_eq_of_mvpoly_poly_lem_1118]
  rw [mvpolyPolyMvpolyDef_142, poly_eq_of_mvpoly_lem_144, map_mul, ← poly_eq_of_mvpoly_lem_144, ← poly_eq_of_mvpoly_lem_144, hc,
    PolynomialRingsLinearNs.deriv_eq_of_mvpoly_poly_lem_224 𝒮 Sum.inl p t θ Z l hW (hA l) hB,
    ← Finset.mul_prod_erase Finset.univ (fun l => mvpolyPolyDef_1352 (p ∘ Sum.inl) t θ (𝒮.A l)) (Finset.mem_univ l)]
  ring

omit [Fintype γ] in
theorem matrix_abs_eq_lem_12 (j : Fin s) : (fun k => abelianHeightsDef_36 p t (mvpolyPolyMatrixDef_136 (ι := ι) j k)) = Sum.elim (0 : γ → K) (Pi.single j 1) := by
  funext k
  rcases k with k | k
  · simp [mvpolyPolyMatrixDef_136]
  · by_cases h : k = j
    · subst h; simp [mvpolyPolyMatrixDef_136]
    · simp [mvpolyPolyMatrixDef_136, h]

theorem combinatorics_graph_eq_of_matrix_lem_92 {R : Type} [CommRing R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (α : R) :
    CoreArithmeticNs1778.matrixMatrixDef_258 (x • M) (x • a) (x • c) (x * α) = x • CoreArithmeticNs1778.matrixMatrixDef_258 M a c α := by
  ext (i | i) (j | j) <;> simp [CoreArithmeticNs1778.matrixMatrixDef_258]

theorem combinatorics_graph_prop_lem_1098 (I : Fin s → σ ⊕ Fin r) (h : mvpolyPolyDef_1352 p t θ (mvpolyPolyDerivDef (ι := ι) 𝒮) ≠ 0) :
    mvpolyPolyDef_1352 p t θ (mvpolyPolyMatrixDef_86 (ι := ι) 𝒮 I).det = mvpolyPolyDef_1352 p t θ (mvpolyPolyDerivDef (ι := ι) 𝒮) ^ s * 𝒮.mvpolyPolyMvpolyDef (p ∘ Sum.inl) t θ I := by
  rw [poly_eq_of_mvpoly_lem_144, RingHom.map_det]
  have hM : (Polynomial.eval₂RingHom (abelianHeightsDef_36 p t) θ).mapMatrix (mvpolyPolyMatrixDef_86 (ι := ι) 𝒮 I) =
      mvpolyPolyDef_1352 p t θ (mvpolyPolyDerivDef (ι := ι) 𝒮) •
        Matrix.of fun j i => 𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i) := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mvpolyPolyMatrixDef_86, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← poly_eq_of_mvpoly_lem_144, combinatorics_graph_prop_of_mvpoly_poly_lem_4 𝒮 p t θ _ _ h, matrix_abs_eq_lem_12]
    ring
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  rfl

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_128 (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r)
    (l : σ ⊕ Fin r) (h : mvpolyPolyDef_1352 p t θ (mvpolyPolyDerivDef (ι := ι) 𝒮) ≠ 0) :
    mvpolyPolyDef_1352 p t θ (mvpolyPolyMvpolyDef_198 𝒮 Z I l) = mvpolyPolyDef_1352 p t θ (mvpolyPolyDerivDef (ι := ι) 𝒮) ^ (s + 1) *
      (CoreArithmeticNs1778.matrixMatrixDef_258 (Matrix.of fun j i => 𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (fun i => 𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (fun k => abelianHeightsDef_36 p t (Z k)) (I i))
        (fun j => 𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (fun k => abelianHeightsDef_36 p t (Z k)) l)).det := by
  rw [mvpolyPolyMvpolyDef_198, poly_eq_of_mvpoly_lem_144, CoreArithmeticNs1778.det_eq_of_matrix_lem_40]
  set x := mvpolyPolyDef_1352 p t θ (mvpolyPolyDerivDef (ι := ι) 𝒮)
  have e : CoreArithmeticNs1778.matrixMatrixDef_258 ((mvpolyPolyMatrixDef_86 (ι := ι) 𝒮 I).map (Polynomial.eval₂RingHom (abelianHeightsDef_36 p t) θ))
      ((Polynomial.eval₂RingHom (abelianHeightsDef_36 p t) θ) ∘ fun i => mvpolyPolyMvpolyDef_142 𝒮 Z (I i))
      ((Polynomial.eval₂RingHom (abelianHeightsDef_36 p t) θ) ∘ fun j => mvpolyPolyMvpolyDef_142 𝒮 (mvpolyPolyMatrixDef_136 j) l)
      ((Polynomial.eval₂RingHom (abelianHeightsDef_36 p t) θ) (mvpolyPolyMvpolyDef_142 𝒮 Z l)) =
      CoreArithmeticNs1778.matrixMatrixDef_258 (x • Matrix.of fun j i => 𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (x • fun i => 𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (fun k => abelianHeightsDef_36 p t (Z k)) (I i))
        (x • fun j => 𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (x * 𝒮.polynomialRingsDef_630 (p ∘ Sum.inl) t θ (fun k => abelianHeightsDef_36 p t (Z k)) l) := by
    congr 1
    · ext j i
      simp only [Matrix.map_apply, mvpolyPolyMatrixDef_86, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← poly_eq_of_mvpoly_lem_144,
        combinatorics_graph_prop_of_mvpoly_poly_lem_4 𝒮 p t θ _ _ h, matrix_abs_eq_lem_12, x]
      ring
    · funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← poly_eq_of_mvpoly_lem_144,
        combinatorics_graph_prop_of_mvpoly_poly_lem_4 𝒮 p t θ _ _ h, x]
      ring
    · funext j
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← poly_eq_of_mvpoly_lem_144,
        combinatorics_graph_prop_of_mvpoly_poly_lem_4 𝒮 p t θ _ _ h, matrix_abs_eq_lem_12, x]
      ring
    · rw [← poly_eq_of_mvpoly_lem_144, combinatorics_graph_prop_of_mvpoly_poly_lem_4 𝒮 p t θ _ _ h]
      ring
  rw [e, combinatorics_graph_eq_of_matrix_lem_92, Matrix.det_smul]
  simp

omit [Fintype γ] [DecidableEq σ] in
theorem polynomial_rings_iff_lem_222 (c : γ → K) (l : σ ⊕ Fin r) (hW : mvpolyPolyDef_1352 c t θ 𝒮.W = 0) :
    𝒮.Regular2 c t θ ↔ mvpolyPolyDef_1352 c t θ (Polynomial.derivative 𝒮.W) * mvpolyPolyDef_1352 c t θ 𝒮.B *
      ∏ l, mvpolyPolyDef_1352 c t θ (𝒮.A l) ≠ 0 := by
  simp only [MatrixLinearNs598.Regular2, MatrixLinearNs598.artinGaloisDef_50, hW, true_and, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (h2 l).2⟩, fun l => (h2 l).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun l => ⟨h3 l, h2⟩⟩

end CoreArithmeticNs648

section Values
variable {S S' V : Type} [Field S] [Field S'] [Algebra S S'] [Fintype V] [DecidableEq V]

theorem sum_prod_le_lem_12 {n : ℕ} (Y : (V → Fin (n + 1)) → S) (x : V → S') (m : S') (hm : m ≠ 0) :
    m ^ n * aeval (fun v => x v / m) (∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) (Y μ)) =
    ∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      algebraMap S S' (Y μ) * ((∏ v, x v ^ (μ v : ℕ)) * m ^ (n - ∑ v, (μ v : ℕ))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ' : ∑ v, (μ v : ℕ) ≤ n := (Finset.mem_filter.mp hμ).2
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hm hμ']
  field_simp

end Values

theorem sum_eq_lem_1450 {K : Type} [Field K] {n : ℕ} (N d m : K) (hd : d ≠ 0) (q : Fin n → K) :
    N ^ n * m ^ n + ∑ k : Fin n, m ^ n * q k * N ^ (k : ℕ) * d ^ (n - k) =
      d ^ n * m ^ n * ((N / d) ^ n + ∑ k : Fin n, q k * (N / d) ^ (k : ℕ)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : d ^ n = d ^ (k : ℕ) * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    rw [e, div_pow]
    field_simp

section Main
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))

def mvpolyPolyDef_524 (n : ℕ) (b : Fin (card σ)) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ PolynomialRingsStruct292 γ σ s r n) ⊕ Fin s) ℤ :=
  Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0

def mvpolyPolyDef_702 {n : ℕ} (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) :
    Polynomial (MvPolynomial ((γ ⊕ PolynomialRingsStruct292 γ σ s r n) ⊕ Fin s) ℤ) :=
  ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m)))))) *
      ((∏ I', (mvpolyPolyMatrixDef_86 𝒮 I').det ^ (m I' : ℕ)) * (mvpolyPolyMatrixDef_86 𝒮 I).det ^ (n - ∑ I', (m I' : ℕ)))

def mvpolyPolyDetDef_12 (n : ℕ) (I : Fin s → σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ PolynomialRingsStruct292 γ σ s r n) ⊕ Fin s) ℤ) :=
  mvpolyPolyDerivDef 𝒮 * (mvpolyPolyMatrixDef_86 𝒮 I).det

def mvpolyPolyDef_246 (n : ℕ) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ PolynomialRingsStruct292 γ σ s r n) ⊕ Fin s) ℤ) :=
  mvpolyPolyMvpolyDef_198 𝒮 (mvpolyPolyDef_524 n b) I l ^ n * (mvpolyPolyMatrixDef_86 𝒮 I).det ^ n +
    ∑ k : Fin n, mvpolyPolyDef_702 𝒮 b I l k * mvpolyPolyMvpolyDef_198 𝒮 (mvpolyPolyDef_524 n b) I l ^ (k : ℕ) * mvpolyPolyDetDef_12 𝒮 n I ^ (n - k)

variable {n : ℕ} {S S' : Type} [Field S] [Field S'] [Algebra S S'] (c : γ → S) (u : PolynomialRingsStruct292 γ σ s r n → S)
  (t : Fin s → S') (ϑ : S')

theorem combinatorics_graph_prop_lem_642 (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hΔ : mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyDerivDef (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮) ≠ 0)
    (artin_galois_exists_of_submodule_matrix_lem : 𝒮.mvpolyPolyMvpolyDef (algebraMap S S' ∘ c) t ϑ I ≠ 0) (y : Fin s → S')
    (hy : ∀ j, 𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) y) (I j) = 0) :
    mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyDef_246 𝒮 n b I l) =
      mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyDetDef_12 𝒮 n I) ^ n *
        mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I).det ^ n *
      (𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) y) l ^ n +
        ∑ k, aeval (fun I' => 𝒮.mvpolyPolyMvpolyDef (algebraMap S S' ∘ c) t ϑ I' / 𝒮.mvpolyPolyMvpolyDef (algebraMap S S' ∘ c) t ϑ I)
          (IsMvpolyPolySumLePred u b I l k) * 𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) y) l ^ (k : ℕ)) := by
  set p := algebraMap S S' ∘ Sum.elim c u with hp
  have hpc : p ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  set Δ := mvpolyPolyDef_1352 p t ϑ (mvpolyPolyDerivDef (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮) with h_step_hyp_61278
  have hmm : ∀ I', mvpolyPolyDef_1352 p t ϑ (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I').det =
      Δ ^ s * 𝒮.mvpolyPolyMvpolyDef (algebraMap S S' ∘ c) t ϑ I' := fun I' => combinatorics_graph_prop_lem_1098 𝒮 p t ϑ I' hΔ
  set ideal_iff_lem_78 := mvpolyPolyDef_1352 p t ϑ (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I).det with h_step_hyp_61876
  have h_ne_zero_hyp_884 : ideal_iff_lem_78 ≠ 0 := by rw [h_step_hyp_61876, hmm]; exact mul_ne_zero (pow_ne_zero _ hΔ) artin_galois_exists_of_submodule_matrix_lem
  have hdir : (fun k => abelianHeightsDef_36 p t (mvpolyPolyDef_524 (s := s) (r := r) n b k)) = Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [mvpolyPolyDef_524, abelianHeightsDef_36, p, mvpolyPolyDef_590]
  have hN := combinatorics_graph_prop_of_mvpoly_poly_lem_128 𝒮 p t ϑ (mvpolyPolyDef_524 n b) I l hΔ
  rw [hdir, hpc] at hN
  have hy' : ∀ j, 𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) 0) (I j) +
      ∑ j', y j' * 𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j' 1)) (I j) = 0 := fun j => by
    rw [← PolynomialRingsLinearNs.sum_eq_lem_2286]
    exact hy j
  have supp_coeff_le_of_mvpoly_poly_lem_80 := CoreArithmeticNs1778.det_sum_eq_of_matrix_lem_22 (Matrix.of fun j i =>
    𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) artin_galois_exists_of_submodule_matrix_lem
    (fun i => 𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) 0) (I i))
    (fun j => 𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) l)
    (𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) 0) l) y hy'
  have hx : mvpolyPolyDef_1352 p t ϑ (mvpolyPolyMvpolyDef_198 𝒮 (mvpolyPolyDef_524 n b) I l) / (Δ * ideal_iff_lem_78) =
      𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) y) l := by
    rw [hN, ← supp_coeff_le_of_mvpoly_poly_lem_80, h_step_hyp_61876, hmm, PolynomialRingsLinearNs.sum_eq_lem_2286 𝒮 (algebraMap S S' ∘ c) t ϑ (algebraMap S S' ∘ mvpolyPolyDef_590 u b) y l]
    have hm' : (Matrix.of fun j i =>
        𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det ≠ 0 := artin_galois_exists_of_submodule_matrix_lem
    field_simp
    simp only [MatrixLinearNs598.mvpolyPolyMvpolyDef, ← h_step_hyp_61278]
    ring
  have hD : mvpolyPolyDef_1352 p t ϑ (mvpolyPolyDetDef_12 𝒮 n I) = Δ * ideal_iff_lem_78 := Polynomial.eval₂_mul _ _
  have hH : ∀ k : Fin n, mvpolyPolyDef_1352 p t ϑ (mvpolyPolyDef_702 𝒮 b I l k) =
      ideal_iff_lem_78 ^ n * aeval (fun I' => 𝒮.mvpolyPolyMvpolyDef (algebraMap S S' ∘ c) t ϑ I' / 𝒮.mvpolyPolyMvpolyDef (algebraMap S S' ∘ c) t ϑ I)
        (IsMvpolyPolySumLePred u b I l k) := by
    intro k
    have h_eq_hyp_4880 : (fun I' => 𝒮.mvpolyPolyMvpolyDef (algebraMap S S' ∘ c) t ϑ I' / 𝒮.mvpolyPolyMvpolyDef (algebraMap S S' ∘ c) t ϑ I) =
        fun I' => mvpolyPolyDef_1352 p t ϑ (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I').det / ideal_iff_lem_78 := by
      funext I'
      rw [h_step_hyp_61876, hmm, hmm, mul_div_mul_left _ _ (pow_ne_zero _ hΔ)]
    rw [h_eq_hyp_4880, show IsMvpolyPolySumLePred u b I l k = ∑ m ∈ Finset.univ.filter
      (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
        monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m)))) from rfl,
      sum_prod_le_lem_12 (fun m => u (.inr (.inl (b, I, l, k, m))))
        (fun I' => mvpolyPolyDef_1352 p t ϑ (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I').det) ideal_iff_lem_78 h_ne_zero_hyp_884]
    simp only [mvpolyPolyDef_702, poly_eq_of_mvpoly_lem_144, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [abelianHeightsDef_36, p]
  rw [poly_eq_of_mvpoly_lem_144, mvpolyPolyDef_246]
  simp only [map_add, map_mul, map_pow, map_sum, ← poly_eq_of_mvpoly_lem_144, hH, hD]
  rw [sum_eq_lem_1450 _ _ _ (mul_ne_zero hΔ h_ne_zero_hyp_884), hx]

end Main

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) {w g : ℕ}

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem combinatorics_graph_prop_of_mvpoly_poly_lem_74 {ι : Type} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized2 g (g + g) h)
    (hg : g + g ≤ w ^ 2) : IsMvpolyPolyLePred34 w 2 (PolynomialRingsLinearNs.lift (π := γ ⊕ ι) (s := s) Sum.inl h) :=
  combinatorics_graph_prop_of_mvpoly_poly_lem_80 (PolynomialRingsLinearNs.polynomial_rings_prop_of_mvpoly_poly_lem_876 Sum.inl_injective hh) (by omega) hg

omit [Fintype γ] in
theorem combinatorics_graph_prop_lem_1480 {ι : Type} (hw : 4 ≤ w) (hA : ∀ l, Sized2 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2)
    (hι : card (σ ⊕ Fin r) ≤ w) (l : σ ⊕ Fin r) : IsMvpolyPolyLePred34 w 5 (mvpolyPolyMvpolyDef_354 (ι := ι) 𝒮 l) := by
  have h := sum_prod_mem_of_mvpoly_poly_lem_28 (fun l' => PolynomialRingsLinearNs.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l'))
    (fun l' => combinatorics_graph_prop_of_mvpoly_poly_lem_74 (polynomial_rings_prop_lem_1226 (hA l') le_rfl (by omega)) hg) (fun _ => 1) (Finset.univ.erase l)
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact combinatorics_graph_prop_of_mvpoly_poly_lem_108 hw h ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hι))

omit [Fintype γ] [DecidableEq σ] in
theorem combinatorics_graph_prop_lem_1452 {ι : Type} (hw : 4 ≤ w) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B)
    (hA : ∀ l, Sized2 g g (𝒮.A l)) (hg : g + g ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w) :
    IsMvpolyPolyLePred34 w 6 (mvpolyPolyDerivDef (ι := ι) 𝒮) := by
  have hW' := combinatorics_graph_prop_of_mvpoly_poly_lem_74 (ι := ι) (deriv_prop_of_mvpoly_poly_lem_20 hW) hg
  have hB' := combinatorics_graph_prop_of_mvpoly_poly_lem_74 (ι := ι) (polynomial_rings_prop_lem_1226 hB le_rfl (by omega)) hg
  have h := sum_prod_mem_of_mvpoly_poly_lem_28 (fun l => PolynomialRingsLinearNs.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l))
    (fun l => combinatorics_graph_prop_of_mvpoly_poly_lem_74 (polynomial_rings_prop_lem_1226 (hA l) le_rfl (by omega)) hg) (fun _ => 1) Finset.univ
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact combinatorics_graph_prop_of_mvpoly_poly_lem_42 hw (combinatorics_graph_prop_of_mvpoly_poly_lem_40 hw (by norm_num) (combinatorics_graph_prop_of_mvpoly_poly_lem_42 hw hW' hB')) (combinatorics_graph_prop_of_mvpoly_poly_lem_108 hw h hι)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_114 {ι : Type} (hw : 4 ≤ w) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B)
    (hA : ∀ l, Sized2 g g (𝒮.A l)) (hg : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w)
    (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (IsConvexMeasureExistsPred82 : ∀ k, Bounded2 (g + 1) (Z k)) (l : σ ⊕ Fin r) :
    IsMvpolyPolyLePred34 w 6 (mvpolyPolyMvpolyDef_142 𝒮 Z l) := by
  have h := PolynomialRingsLinearNs.card_prop_of_mvpoly_poly_lem_4 𝒮 Sum.inl_injective IsConvexMeasureExistsPred82 (polynomial_rings_prop_lem_1226 hW (by omega) (by omega))
    (polynomial_rings_prop_lem_1226 hB (by omega) (by omega)) l (polynomial_rings_prop_lem_1226 (hA l) (by omega) (by omega))
  have h2 : IsMvpolyPolyLePred34 w 2 (PolynomialRingsLinearNs.mvpolyPolyMvpolyDef_30 𝒮 Sum.inl Z l) := combinatorics_graph_prop_of_mvpoly_poly_lem_80 h (by omega) hg
  exact combinatorics_graph_prop_of_mvpoly_poly_lem_42 hw (combinatorics_graph_prop_of_mvpoly_poly_lem_40 hw (by norm_num) h2) (combinatorics_graph_prop_lem_1480 𝒮 hw hA (by omega) hι l)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem combinatorics_graph_prop_of_mvpoly_poly_lem_38 {τ : Type} {m e : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial τ ℤ)))
    (a c : Fin m → Polynomial (MvPolynomial τ ℤ)) (α : Polynomial (MvPolynomial τ ℤ))
    (hM : ∀ i j, IsMvpolyPolyLePred34 w e (M i j)) (ha : ∀ i, IsMvpolyPolyLePred34 w e (a i)) (hc : ∀ j, IsMvpolyPolyLePred34 w e (c j))
    (hα : IsMvpolyPolyLePred34 w e α) : ∀ i j, IsMvpolyPolyLePred34 w e (CoreArithmeticNs1778.matrixMatrixDef_258 M a c α i j) := by
  rintro (i | i) (j | j)
  · exact hM i j
  · exact hc i
  · exact ha j
  · exact hα

omit [Fintype γ] in
theorem combinatorics_graph_prop_lem_678 {ι : Type} (j : Fin s) (k : γ ⊕ Fin s) :
    Bounded2 (g + 1) (mvpolyPolyMatrixDef_136 (γ := γ) (ι := ι) j k) := by
  rcases k with k | k
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_220 (CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 0) (Nat.zero_le _)
  · by_cases h : k = j
    · subst h
      simpa [mvpolyPolyMatrixDef_136] using polynomial_rings_prop_of_mvpoly_poly_lem_220 (Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.PolynomialRingsNs1716.mvpoly_poly_eq_lem_34) (Nat.zero_le (g + 1))
    · simpa [mvpolyPolyMatrixDef_136, h] using CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 (σ := (γ ⊕ ι) ⊕ Fin s) (g + 1)

omit [Fintype γ] [DecidableEq σ] in
theorem combinatorics_graph_prop_lem_1554 {n : ℕ} (b : Fin (card σ)) (k : γ ⊕ Fin s) :
    Bounded2 (g + 1) (mvpolyPolyDef_524 (s := s) (r := r) n b k) := by
  rcases k with k | k
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_220 (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _) (by omega)
  · exact CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _

theorem combinatorics_graph_prop_lem_366 {n : ℕ} (hw : 4 ≤ w)
    (diff_det_eq_of_matrix_lem_6 : ∀ I', IsMvpolyPolyLePred34 w 10 (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I').det) (hn : n ≤ w)
    (hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2)) (b : Fin (card σ))
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) : IsMvpolyPolyLePred34 w 15 (mvpolyPolyDef_702 𝒮 b I l k) := by
  refine sum_mem_of_mvpoly_poly_lem_28 hw (by norm_num) _ _
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]; exact hcard)) fun m hm => ?_
  have hm' := (Finset.mem_filter.mp hm).2
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_836 (sum_prod_mem_of_mvpoly_poly_lem_28 (fun I' => (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I').det) diff_det_eq_of_matrix_lem_6
    (fun I' => (m I' : ℕ)) Finset.univ) (diff_det_eq_of_matrix_lem_6 I) (n - ∑ I', (m I' : ℕ))
  rw [Nat.add_sub_cancel' hm'] at h
  have hC : IsMvpolyPolyLePred34 w 13 (Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m))))) :
      MvPolynomial ((γ ⊕ PolynomialRingsStruct292 γ σ s r n) ⊕ Fin s) ℤ)) :=
    combinatorics_graph_prop_of_mvpoly_poly_lem_80 (poly_prop_of_mvpoly_lem_16 (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)) (Nat.zero_le _) (mvpoly_poly_le_lem_166 hw 13)
  exact combinatorics_graph_prop_of_mvpoly_poly_lem_42 hw hC (combinatorics_graph_prop_of_mvpoly_poly_lem_108 hw h hn)

theorem combinatorics_graph_prop_lem_160 {n : ℕ} (hw : 4 ≤ w) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hN : IsMvpolyPolyLePred34 w 10 (mvpolyPolyMvpolyDef_198 𝒮 (mvpolyPolyDef_524 (s := s) (r := r) n b) I l))
    (hm : IsMvpolyPolyLePred34 w 10 (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I).det)
    (hH : ∀ k : Fin n, IsMvpolyPolyLePred34 w 15 (mvpolyPolyDef_702 𝒮 b I l k)) (hD : IsMvpolyPolyLePred34 w 11 (mvpolyPolyDetDef_12 𝒮 n I)) (hn : n ≤ w) :
    IsMvpolyPolyLePred34 w 19 (mvpolyPolyDef_246 𝒮 n b I l) := by
  unfold mvpolyPolyDef_246
  have h1 := combinatorics_graph_prop_of_mvpoly_poly_lem_42 hw (combinatorics_graph_prop_of_mvpoly_poly_lem_16 hw hN hn) (combinatorics_graph_prop_of_mvpoly_poly_lem_16 hw hm hn)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      IsMvpolyPolyLePred34 w 17 (mvpolyPolyDef_702 𝒮 b I l k * mvpolyPolyMvpolyDef_198 𝒮 (mvpolyPolyDef_524 n b) I l ^ (k : ℕ) * mvpolyPolyDetDef_12 𝒮 n I ^ (n - k)) := by
    intro k _
    exact combinatorics_graph_prop_of_mvpoly_poly_lem_42 hw (combinatorics_graph_prop_of_mvpoly_poly_lem_42 hw (hH k)
      (combinatorics_graph_prop_of_mvpoly_poly_lem_40 hw (by norm_num) (combinatorics_graph_prop_of_mvpoly_poly_lem_16 hw hN (k.2.le.trans hn))))
      (combinatorics_graph_prop_of_mvpoly_poly_lem_40 hw (by norm_num) (combinatorics_graph_prop_of_mvpoly_poly_lem_16 hw hD ((Nat.sub_le _ _).trans hn)))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ (w ^ 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) w)))
  exact combinatorics_graph_prop_of_mvpoly_poly_lem_90 hw (combinatorics_graph_prop_of_mvpoly_poly_lem_40 hw (by norm_num) h1) (sum_mem_of_mvpoly_poly_lem_28 hw (by norm_num) _ _ hcard h2)

end Bounds

end CombinatoricsGraphValuesNs6

open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806 CombinatoricsGraphValuesNs6
open Fintype (card)

theorem combinatorics_graph_eq_lem_390 : IsMvpolyPolyExistsPred6 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b I l
  set w := a + g + 4 with h_step_hyp_24272
  have hw : 4 ≤ w := by omega
  have hσ : 0 < card σ := Fin.pos b
  have hN : card σ + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hι : card (σ ⊕ Fin r) ≤ w := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_step_hyp_14074 : s ≤ w := by omega
  have h_step_hyp_41738 : n ≤ w := by omega
  have hγ : card γ ≤ g := hS.1
  have hg2 : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2 := by nlinarith
  have hV : card (Fin s → σ ⊕ Fin r) ≤ w := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (card σ + r) ^ s ≤ (card σ + r + 1) ^ (card σ + 1) :=
          (Nat.pow_le_pow_left (Nat.le_succ _) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ w := by omega
  have hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ (2 ^ w) ^ w :=
          (Nat.pow_le_pow_left ((by omega : n + 1 ≤ w).trans Nat.lt_two_pow_self.le) _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) hV)
      _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
  have hfin : w ^ 19 ≤ G g := by
    have hf := hG.2 g
    unfold coreArithmeticDef_1626 at hf
    calc w ^ 19 ≤ ((a + g + 2) ^ 2) ^ 19 := Nat.pow_le_pow_left (by nlinarith) 19
      _ = (a + g + 2) ^ 38 := by rw [← pow_mul]
      _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ G g := hf
  have hW : Sized2 g g 𝒮.W := hS.2.1
  have hB : Sized2 g g 𝒮.B := hS.2.2.1
  have hA : ∀ l, Sized2 g g (𝒮.A l) := hS.2.2.2.1
  have h_tot_deg_le_hyp_72 := combinatorics_graph_prop_lem_1452 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 hw hW hB hA (by omega) hι
  have hT : ∀ j l', IsMvpolyPolyLePred34 w 6 (mvpolyPolyMvpolyDef_142 𝒮 (mvpolyPolyMatrixDef_136 (ι := PolynomialRingsStruct292 γ σ s r n) j) l') := fun j l' =>
    combinatorics_graph_prop_of_mvpoly_poly_lem_114 𝒮 hw hW hB hA hg2 hι _ (fun k => combinatorics_graph_prop_lem_678 j k) l'
  have hL : ∀ l', IsMvpolyPolyLePred34 w 6 (mvpolyPolyMvpolyDef_142 𝒮 (mvpolyPolyDef_524 (s := s) (r := r) n b) l') := fun l' =>
    combinatorics_graph_prop_of_mvpoly_poly_lem_114 𝒮 hw hW hB hA hg2 hι _ (fun k => combinatorics_graph_prop_lem_1554 (r := r) b k) l'
  have diff_det_eq_of_matrix_lem_6 : ∀ I', IsMvpolyPolyLePred34 w 10 (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I').det := fun I' =>
    det_prop_of_mvpoly_poly_lem_6 hw (by norm_num) (by rw [Fintype.card_fin]; exact h_step_hyp_14074) _ fun j i => hT j (I' i)
  have h_le_hyp_4398 : IsMvpolyPolyLePred34 w 10 (mvpolyPolyMvpolyDef_198 𝒮 (mvpolyPolyDef_524 (s := s) (r := r) n b) I l) :=
    det_prop_of_mvpoly_poly_lem_6 hw (by norm_num) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega) _
      (combinatorics_graph_prop_of_mvpoly_poly_lem_38 _ _ _ _ (fun j i => hT j (I i)) (fun i => hL (I i)) (fun j => hT j l) (hL l))
  have hDs : IsMvpolyPolyLePred34 w 11 (mvpolyPolyDetDef_12 𝒮 n I) :=
    combinatorics_graph_prop_of_mvpoly_poly_lem_42 hw (combinatorics_graph_prop_of_mvpoly_poly_lem_40 hw (by norm_num) h_tot_deg_le_hyp_72) (diff_det_eq_of_matrix_lem_6 I)
  have hPs := combinatorics_graph_prop_lem_160 𝒮 hw b I l h_le_hyp_4398 (diff_det_eq_of_matrix_lem_6 I) (combinatorics_graph_prop_lem_366 𝒮 hw diff_det_eq_of_matrix_lem_6 h_step_hyp_41738 hcard b I l) hDs h_step_hyp_41738
  refine ⟨mvpolyPolyDetDef_12 𝒮 n I, mvpolyPolyDef_246 𝒮 n b I l, ?_, ?_, ?_⟩
  · have h_step_hyp_13094 : w ^ 11 ≤ w ^ 19 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact polynomial_rings_prop_lem_1226 hDs (h_step_hyp_13094.trans hfin) (h_step_hyp_13094.trans hfin)
  · exact polynomial_rings_prop_lem_1226 hPs hfin hfin
  intro S _ S' _ _ c u t ϑ
  dsimp only
  have hpc : (algebraMap S S' ∘ Sum.elim c u) ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  have h_step_hyp_11022 : mvpolyPolyDef_1352 (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → (𝒮.Regular2 (algebraMap S S' ∘ c) t ϑ ↔
      mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyDerivDef (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮) ≠ 0) := fun h_prod_ne_zero_hyp_6 => by
    rw [poly_deriv_prod_eq_lem_4, hpc]
    exact polynomial_rings_iff_lem_222 𝒮 t ϑ _ l h_prod_ne_zero_hyp_6
  have h_step_hyp_43102 : mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyDetDef_12 𝒮 n I) =
      mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyDerivDef (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮) *
        mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I).det :=
    Polynomial.eval₂_mul _ _
  constructor
  · intro h_step_hyp_53946 h_prod_ne_zero_hyp_6 hD
    rw [h_step_hyp_43102] at hD
    have hΔ := left_ne_zero_of_mul hD
    have h_ne_zero_hyp_884 := right_ne_zero_of_mul hD
    rw [combinatorics_graph_prop_lem_1098 𝒮 _ t ϑ I hΔ] at h_ne_zero_hyp_884
    have artin_galois_exists_of_submodule_matrix_lem : 𝒮.mvpolyPolyMvpolyDef (algebraMap S S' ∘ c) t ϑ I ≠ 0 := right_ne_zero_of_mul h_ne_zero_hyp_884
    have hreg := (h_step_hyp_11022 h_prod_ne_zero_hyp_6).mpr hΔ
    obtain ⟨y, hy⟩ := CoreArithmeticNs1778.sum_eq_lem_276 (Matrix.of fun j i =>
      𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) artin_galois_exists_of_submodule_matrix_lem
      (fun i => 𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) 0) (I i))
    have core_arithmetic_eq_lem_15176 : ∀ j, 𝒮.polynomialRingsDef_630 (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) y) (I j) = 0 :=
      fun j => by rw [PolynomialRingsLinearNs.sum_eq_lem_2286]; exact hy j
    rw [combinatorics_graph_prop_lem_642 𝒮 c u t ϑ b I l hΔ artin_galois_exists_of_submodule_matrix_lem y core_arithmetic_eq_lem_15176, h_step_hyp_53946 hreg y artin_galois_exists_of_submodule_matrix_lem core_arithmetic_eq_lem_15176, mul_zero]
  · intro h_step_hyp_33576 hreg y artin_galois_exists_of_submodule_matrix_lem core_arithmetic_eq_lem_15176
    have hΔ := (h_step_hyp_11022 hreg.1).mp hreg
    have hm0 : mvpolyPolyDef_1352 (algebraMap S S' ∘ Sum.elim c u) t ϑ (mvpolyPolyMatrixDef_86 (ι := PolynomialRingsStruct292 γ σ s r n) 𝒮 I).det ≠ 0 := by
      rw [combinatorics_graph_prop_lem_1098 𝒮 _ t ϑ I hΔ]
      exact mul_ne_zero (pow_ne_zero _ hΔ) artin_galois_exists_of_submodule_matrix_lem
    have hP := h_step_hyp_33576 hreg.1 (by rw [h_step_hyp_43102]; exact mul_ne_zero hΔ hm0)
    rw [combinatorics_graph_prop_lem_642 𝒮 c u t ϑ b I l hΔ artin_galois_exists_of_submodule_matrix_lem y core_arithmetic_eq_lem_15176] at hP
    refine (mul_eq_zero.mp hP).resolve_left ?_
    rw [h_step_hyp_43102]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hΔ hm0)) (pow_ne_zero _ hm0)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
