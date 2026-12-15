module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.WittSubspaceNs268
open AbcStatement NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hgh : g ≤ h) (hP : Bounded2 g P) :
    Bounded2 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : AlgOfSize g y x) : AlgOfSize h y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hgh hb, hz⟩

theorem artin_galois_prop_lem_1888 (E : ArtinGaloisNs758) {ι : Type} [Fintype ι] {w : ι → E.K} {g h : ℕ} (hgh : g ≤ h) (hw : E.ConvexMeasureNs1988 g w) :
    E.ConvexMeasureNs1988 h w :=
  ⟨hw.1.trans hgh, hw.2.1.trans hgh, fun l => artin_galois_prop_lem_3028 hgh (hw.2.2 l)⟩

theorem polynomial_rings_prop_lem_1960 {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : CoreArithmeticNs62 K F} {e e' : ℕ} (hee : e' ≤ e)
    (hz : IsWittSubspaceMemPred14 e y z) : IsWittSubspaceMemPred14 e' y z :=
  fun f hf => hz f (artin_galois_prop_lem_3028 hee hf)

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) hij
  rw [Function.iterate_succ_apply']
  exact combinatorics_graph_le_lem_1332 hG _

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {n : ℕ} (hn : 1 ≤ n) :
    AlgOfSize n y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hn
  · simp [MvPolynomial.support_X, MvPolynomial.coeff_X, Nat.one_le_two_pow]

theorem polynomial_rings_eq_lem_1662 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs1630 G) (E : ArtinGaloisNs758) (g : ℕ) {α : Type}
    [Fintype α] (a : α → E.K) (ha : E.ConvexMeasureNs1988 g a) (c : ℚ) (hc : c = g.factorial ∨ c = (g.factorial : ℚ)⁻¹) :
    E.ConvexMeasureNs1988 (G^[4] g) (fun i => a i * c) ∧ AlgOfSize (G^[4] g) E.y (c : E.K) := by
  have hle : ∀ n, g ≤ G^[n] g := fun n => combinatorics_graph_le_lem_1586 hG (Nat.zero_le n) g
  have h_le_hyp_9768 : g.factorial ≤ G g :=
    calc g.factorial ≤ g ^ g := Nat.factorial_le_pow g
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have val_fld_2938 : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
  obtain ⟨k, hk⟩ : ∃ k : E.K, k = ((g.factorial : ℤ) : E.K) := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_1694 : AlgOfSize (G^[2] g) E.y k := by
    rw [hk]
    exact (hL E (G g) 0 0 (matrix_linear_le_lem_1434 E.y val_fld_2938) (matrix_linear_le_lem_1434 E.y val_fld_2938)).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact h_le_hyp_9768.trans Nat.lt_two_pow_self.le)
  have hai : ∀ n i, AlgOfSize (G^[n] g) E.y (a i) := fun n i => artin_galois_prop_lem_3028 (hle n) (ha.2.2 i)
  have h_step_hyp_40180 : AlgOfSize (G^[3] g) E.y k⁻¹ := (hL E (G^[2] g) k k core_arithmetic_eq_lem_1694 core_arithmetic_eq_lem_1694).2.2.2.1
  have hcard : Fintype.card E.τ ≤ G^[4] g ∧ Fintype.card α ≤ G^[4] g :=
    ⟨ha.1.trans (hle 4), ha.2.1.trans (hle 4)⟩
  rcases hc with rfl | rfl
  · have h_eq_hyp_9468 : (((g.factorial : ℚ)) : E.K) = k := by simp [hk]
    simp only [h_eq_hyp_9468]
    have complex_analytic_lt_lem_12 : G^[3] g ≤ G^[4] g := combinatorics_graph_le_lem_1586           hG (by norm_num) g
    have h_le_hyp_12202 : G^[2] g ≤ G^[4] g := combinatorics_graph_le_lem_1586           hG (by norm_num) g
    exact ⟨⟨hcard.1, hcard.2, fun i => artin_galois_prop_lem_3028            complex_analytic_lt_lem_12
      ((hL E (G^[2] g) (a i) k (hai 2 i) core_arithmetic_eq_lem_1694).2.1 : AlgOfSize (G^[3] g) E.y (a i * k))⟩, artin_galois_prop_lem_3028 h_le_hyp_12202 core_arithmetic_eq_lem_1694⟩
  · have h_eq_hyp_9468 : (((g.factorial : ℚ)⁻¹ : ℚ) : E.K) = k⁻¹ := by simp [hk]
    simp only [h_eq_hyp_9468]
    exact ⟨⟨hcard.1, hcard.2, fun i => (hL E (G^[3] g) (a i) k⁻¹  (hai 3 i) h_step_hyp_40180).2.1⟩,
      artin_galois_prop_lem_3028 (combinatorics_graph_le_lem_1586 hG (i := 3) (j := 4)                       (by norm_num) g) h_step_hyp_40180⟩

end Arithmetic2.CompleteVarieties.WittSubspaceNs268
