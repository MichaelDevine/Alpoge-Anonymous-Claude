module
public import Proofs.PolynomialRings.PolynomialRingsNs464WittSubspace270

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs1664

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem abelian_heights_le_lem_8 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded2 e Q)
    (he : e ≤ e') : Bounded2 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {e e' : ℕ}
    (h : AlgOfSize e y a) (he : e ≤ e') : AlgOfSize e' y a := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb he, hz⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (e : ℕ) : Bounded2 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem witt_subspace_prop_lem_130 (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a b : P.K} (ha : AlgOfSize e (P.x ∘ T) a) (hb : AlgOfSize e (P.x ∘ T) b) :
    AlgOfSize (G e) (P.x ∘ T) (a * b) :=
  (hS.1 (wittSubspaceDef_270 P T hind) e a b ha hb).2.1

private theorem witt_subspace_prop_lem_806 (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : AlgOfSize e (P.x ∘ T) a) : AlgOfSize (G e) (P.x ∘ T) a⁻¹ :=
  (hS.1 (wittSubspaceDef_270 P T hind) e a a ha ha).2.2.2.1

private theorem artin_galois_prop_lem_2628 (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : AlgOfSize e (P.x ∘ T) a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ e) :
    AlgOfSize (G e) (P.x ∘ T) (m : P.K) :=
  (hS.1 (wittSubspaceDef_270 P T hind) e a a ha ha).2.2.2.2.2 m hm

theorem prod_eq_lem_342 (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) :
    P.matrixDetDef_90 (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := by
  classical
  have hM : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hD i i]
    · simp [hD i j, h]
  rw [Pair.matrixDetDef_90, hM, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem matrix_linear_prop_lem_124 (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hP : IsWittSubspaceLePred70 g P T)
    (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) {t : ℕ} (u : Fin t → P.K) (hu : ∀ l, QuotOfSize g P.x (u l)) :
    (∀ b, AlgOfSize (G^[6] g) (P.x ∘ T) (P.x b) ∧ AlgOfSize (G^[6] g) (P.x ∘ T) (P.x b)⁻¹) ∧
    (∀ i b, AlgOfSize (G^[6] g) (P.x ∘ T) (P.x i / P.x b)) ∧
    (∀ l, AlgOfSize (G^[6] g) (P.x ∘ T) (u l) ∧ AlgOfSize (G^[6] g) (P.x ∘ T) (u l)⁻¹) ∧
    (∀ I I' : Fin P.n → Fin t, AlgOfSize (G^[6] g) (P.x ∘ T) (P.matrixDetDef_90 (u ∘ I)) ∧
      AlgOfSize (G^[6] g) (P.x ∘ T) (P.matrixDetDef_90 (u ∘ I))⁻¹ ∧
      AlgOfSize (G^[6] g) (P.x ∘ T) (P.matrixDetDef_90 (u ∘ I') / P.matrixDetDef_90 (u ∘ I))) ∧
    ∀ j b, AlgOfSize (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
      AlgOfSize (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ := by
  classical
  obtain ⟨hMr, hind, hx, hg⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have h_le_hyp_11278 : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  have hr : 0 < P.r := by obtain ⟨j, -⟩ := P.proper; exact Fin.pos j
  have h0 : g ≤ G g := abelian_heights_le_lem_8 hG g
  have h1 : G g ≤ G^[2] g := abelian_heights_le_lem_8 hG _
  have h2 : G^[2] g ≤ G^[3] g := abelian_heights_le_lem_8 hG _
  have h3 : G^[3] g ≤ G^[4] g := abelian_heights_le_lem_8 hG _
  have h4 : G^[4] g ≤ G^[5] g := abelian_heights_le_lem_8 hG _
  have h5 : G^[5] g ≤ G^[6] g := abelian_heights_le_lem_8 hG _
  have hn : P.n ≤ G g := by omega
  have hx1 : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b) := fun b => artin_galois_prop_lem_3028 (hx b) h0
  have hxi : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => witt_subspace_prop_lem_806 hS hind (hx b)
  have log_height_finrank_le_lem_62 : ∀ i b, AlgOfSize (G^[2] g) (P.x ∘ T) (P.x i / P.x b) := fun i b => by
    rw [div_eq_mul_inv]; exact witt_subspace_prop_lem_130 hS hind (hx1 i) (hxi b)
  have hu1 : ∀ l, AlgOfSize (G g) (P.x ∘ T) (u l) := fun l =>
    (hS.2.1 (wittSubspaceDef_270 P T hind) g (Fin (P.M + 1))).1 P.x (u l) hx (hu l)
  have hui : ∀ l, AlgOfSize (G^[2] g) (P.x ∘ T) (u l)⁻¹ := fun l => witt_subspace_prop_lem_806 hS hind (hu1 l)
  have sumDef_588 :
      ∀ j, (wittSubspaceDef_270 P T hind).ConvexMeasureNs1988 (G g) (fun i => P.deriv_sum_eq_of_coeff_lem j ((wittSubspaceDef_270 P T hind).y i)) := by
    intro j
    refine ⟨?_, (Fintype.card_fin P.n).le.trans hn, fun l => ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      rw [Fintype.card_fin]; exact hn
    change AlgOfSize (G g) (P.x ∘ T) (P.deriv_sum_eq_of_coeff_lem j (P.x (T l)))
    rw [hD l j]
    split_ifs
    · simpa using artin_galois_prop_lem_2628 hS hind (hx 0) 1 (by simpa using Nat.one_le_two_pow)
    · simpa using artin_galois_prop_lem_2628 hS hind (hx 0) 0 (by simp)
  have hdu : ∀ j l, AlgOfSize (G^[2] g) (P.x ∘ T) (P.deriv_sum_eq_of_coeff_lem j (u l)) := fun j l =>
    hS.2.2.2.2.2.2.2.1 (wittSubspaceDef_270 P T hind) (G g) (P.deriv_sum_eq_of_coeff_lem j) (u l) (sumDef_588 j) (hu1 l)
  have h_step_hyp_1538 : ∀ (I : Fin P.n → Fin t) i j,
      AlgOfSize (G^[3] g) (P.x ∘ T) (P.deriv_sum_eq_of_coeff_lem j ((u ∘ I) i) / (u ∘ I) i) := fun I i j => by
    rw [div_eq_mul_inv]; exact witt_subspace_prop_lem_130 hS hind (hdu j _) (hui _)
  have h_step_hyp_5298 : ∀ I : Fin P.n → Fin t, AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDetDef_90 (u ∘ I)) :=
    fun I => (hS.2.1 (wittSubspaceDef_270 P T hind) (G^[3] g) (Fin P.n)).2 _
      (by rw [Fintype.card_fin]; omega) (fun i j => h_step_hyp_1538 I i j)
  have h_step_hyp_51550 : ∀ I : Fin P.n → Fin t, AlgOfSize (G^[5] g) (P.x ∘ T) (P.matrixDetDef_90 (u ∘ I))⁻¹ :=
    fun I => witt_subspace_prop_lem_806 hS hind (h_step_hyp_5298 I)
  have sumDef_264 : ∀ j b, AlgOfSize (G^[3] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) :=
    fun j b => (hS.2.1 (wittSubspaceDef_270 P T hind) (G^[2] g) (Fin (P.M + 1))).1 (fun i => P.x i / P.x b) _
      (fun i => log_height_finrank_le_lem_62 i b)
      ⟨P.g j, 1, witt_subspace_prop_of_mvpoly_poly_lem_190 (hg j) (by omega), mvpoly_poly_eq_lem_34 _, by simp,
        by rw [map_one]; exact one_mul _⟩
  have h_step_hyp_7630 : ∀ j b, AlgOfSize (G^[4] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ :=
    fun j b => witt_subspace_prop_lem_806 hS hind (sumDef_264 j b)
  refine ⟨fun b => ⟨artin_galois_prop_lem_3028 (hx b) (by omega), artin_galois_prop_lem_3028 (hxi b) (by omega)⟩,
    fun i b => artin_galois_prop_lem_3028 (log_height_finrank_le_lem_62 i b) (by omega),
    fun l => ⟨artin_galois_prop_lem_3028 (hu1 l) (by omega), artin_galois_prop_lem_3028 (hui l) (by omega)⟩,
    fun I I' => ⟨artin_galois_prop_lem_3028 (h_step_hyp_5298 I) (by omega), artin_galois_prop_lem_3028 (h_step_hyp_51550 I) (by omega), ?_⟩,
    fun j b => ⟨artin_galois_prop_lem_3028 (sumDef_264 j b) (by omega),
      artin_galois_prop_lem_3028 (h_step_hyp_7630 j b) (by omega)⟩⟩
  rw [div_eq_mul_inv]
  exact witt_subspace_prop_lem_130 hS hind (artin_galois_prop_lem_3028 (h_step_hyp_5298 I') h4) (h_step_hyp_51550 I)

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
