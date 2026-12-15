module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.MatrixLinear.CoreArithmeticNs2054ArtinGalois3028

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334
open AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768.HeightTransfer

variable {G : ℕ → ℕ}

theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG.core_arithmetic_le_lem_36 _).le

def matrixLinearDef_1078 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    ArtinGaloisNs758 :=
  ⟨P.K, Fin P.n, P.x ∘ T, h⟩

theorem abs_le_lem_20 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  obtain ⟨j₀, -⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
  have := Fintype.card_le_of_injective T hinj
  simp only [Fintype.card_fin] at this
  exact ⟨by omega, hM⟩

theorem artin_galois_prop_lem_2760 (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (E : ArtinGaloisNs758) {g : ℕ} {a b : E.K}
    (ha : AlgOfSize g E.y a) (hb : AlgOfSize g E.y b) : AlgOfSize (G (G g)) E.y (a / b) := by
  have hb' := (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E g b b hb hb).2.2.2.1
  have ha' := PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 ha (hG.core_arithmetic_le_lem_36 g).le
  rw [div_eq_mul_inv]
  exact (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G g) a b⁻¹ ha' hb').2.1

theorem witt_subspace_prop_lem_806 (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (E : ArtinGaloisNs758) {g : ℕ} {a : E.K} (ha : AlgOfSize g E.y a) :
    AlgOfSize (G g) E.y a⁻¹ :=
  (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E g a a ha ha).2.2.2.1

theorem matrix_linear_prop_lem_182 (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : IsWittSubspaceLePred70 g P T) (c : Fin P.n) :
    AlgOfSize (G g) (P.x ∘ T) (P.x (T c)) ∧ AlgOfSize (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := by
  set E := matrixLinearDef_1078 P T hP.2.1
  have h : AlgOfSize (G g) E.y (P.x (T c)) :=
    (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E g (P.x 0) (P.x 0) (hP.2.2.1 0) (hP.2.2.1 0)).2.2.2.2.1 c
  exact ⟨h, witt_subspace_prop_lem_806 witt_subspace_eq_of_mvpoly_poly_lem_350 E h⟩

theorem prod_prop_lem_10 (hG : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) {e : ℕ} (he : e ≤ g) {a : P.K}
    (ha : AlgOfSize g (P.x ∘ T) a) :
    AlgOfSize (G (G (G g))) (P.x ∘ T) (a * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  set E := matrixLinearDef_1078 P T hP.2.1
  let d : Option (Fin P.n × Fin e) → P.K := fun o => o.elim a fun p => (P.x (T p.1))⁻¹
  have diff_det_eq_of_matrix_lem_6 : (Matrix.diagonal d).det = a * (∏ c, (P.x (T c))⁻¹) ^ e := by
    rw [Matrix.det_diagonal, Fintype.prod_option, Fintype.prod_prod_type, ← Finset.prod_pow]
    simp [d]
  have hg₁ : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have ha₁ : AlgOfSize (G g) E.y a := PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 ha hg₁
  have ha₂ : AlgOfSize (G (G g)) E.y a := PolynomialRingsNs858.CoreArithmeticNs2054.artin_galois_prop_lem_3028 ha₁ (hG.core_arithmetic_le_lem_36 _).le
  have witt_subspace_eq_zero_lem_174 : AlgOfSize (G (G g)) E.y 0 := by
    simpa using (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G g) a a ha₁ ha₁).2.2.2.2.2 0 (by simp)
  have hentry : ∀ i j, AlgOfSize (G (G g)) E.y (Matrix.diagonal d i j) := by
    intro i j
    show AlgOfSize (G (G g)) (P.x ∘ T) (Matrix.diagonal d i j)
    rw [Matrix.diagonal_apply]
    split_ifs
    · rcases i with _ | p
      · exact ha₂
      · exact (matrix_linear_prop_lem_182 witt_subspace_eq_of_mvpoly_poly_lem_350 hP p.1).2
    · exact witt_subspace_eq_zero_lem_174
  have hcard : Fintype.card (Option (Fin P.n × Fin e)) ≤ G (G g) := by
    have hn := (abs_le_lem_20 hP).1
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h₁ : P.n * e + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h₂ : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h₁.trans (h₂.trans ((hG.2 g).trans (hG.core_arithmetic_le_lem_36 _).le))
  rw [← diff_det_eq_of_matrix_lem_6]
  exact (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G (G g)) _).2 (Matrix.diagonal d) hcard hentry

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334
