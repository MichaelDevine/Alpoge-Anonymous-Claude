module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.PolynomialRings.WittSubspaceNormsNsArtinGalois278
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.MatrixLinearNs2284
open AbcStatement NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting
open Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.WittSubspaceNormsNs

private theorem artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, core_arithmetic_eq_lem_15176⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, core_arithmetic_eq_lem_15176⟩

private theorem polynomial_rings_prop_lem_290 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : IsWittSubspaceLePred70 g P T) : IsWittSubspaceLePred70 g' P T := by
  obtain ⟨hM, hind, hx, hB⟩ := hP
  exact ⟨hM.trans h, hind, fun c => artin_galois_prop_lem_278 h (hx c),
    fun j => ⟨(hB j).1.trans h, (hB j).2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩⟩

private theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [CoreArithmeticNs62.val, ha]

private theorem polynomial_rings_eq_lem_716 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hc, polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem abelian_heights_eq_lem_2794 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem polynomial_rings_eq_lem_4792 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem polynomial_rings_le_lem_954 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorial_2 a) ≤ w.bound (factorial_2 c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial_2 c = factorial_2 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorial_2 a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorial_2 a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem matrix_linear_prop_lem_2030 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) (hT : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) {c : P.K} {e : ℕ} (he : e ≤ g)
    (hc : AlgOfSize g (P.x ∘ T) c) {u : Fin P.n → P.K} (hu : ∀ l, AlgOfSize (G g) (P.x ∘ T) (u l)) :
    AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDetDef_90 u) ∧
      AlgOfSize (G^[6] g) (P.x ∘ T) (c * P.matrixDetDef_90 u ^ e) := by
  classical
  let E : ArtinGaloisNs758 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hg1 : g ≤ G g := hG.core_arithmetic_le_lem_262 1 g
  have hx0 : AlgOfSize g (P.x ∘ T) (P.x 0) := hP.2.2.1 0
  have matrix_eq_zero_lem_168 : AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDetDef_90 u) :=
    (witt_subspace_prop_lem_544 hG hL (polynomial_rings_prop_lem_290 hg1 hP) hT (artin_galois_prop_lem_278 hg1 hx0) hu).1
  refine ⟨matrix_eq_zero_lem_168, ?_⟩
  have h0 : AlgOfSize (G^[4] g) (P.x ∘ T) (0 : P.K) := by
    rw [Function.iterate_succ_apply']
    have h := (hL.1 E (G^[3] g) _ _ (artin_galois_prop_lem_278 (hG.core_arithmetic_le_lem_262 3 g) hx0)
      (artin_galois_prop_lem_278 (hG.core_arithmetic_le_lem_262 3 g) hx0)).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have deriv_coeff_nat_deg_le_lem_6 : AlgOfSize (G^[5] g) (P.x ∘ T) (P.matrixDetDef_90 u ^ e) := by
    have diff_det_eq_of_matrix_lem_6 := (hL.2.1 E (G^[4] g) (Fin e)).2 (Matrix.diagonal fun _ : Fin e => P.matrixDetDef_90 u)
      (by rw [Fintype.card_fin]; exact he.trans (hG.core_arithmetic_le_lem_262 4 g)) fun i j => by
        rw [Matrix.diagonal_apply]
        split_ifs
        · exact matrix_eq_zero_lem_168
        · exact h0
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at diff_det_eq_of_matrix_lem_6
    rw [Function.iterate_succ_apply']
    exact diff_det_eq_of_matrix_lem_6
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[5] g) _ _ (artin_galois_prop_lem_278 (hG.core_arithmetic_le_lem_262 5 g) hc) deriv_coeff_nat_deg_le_lem_6).2.1

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.MatrixLinearNs2284

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open AbcStatement NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting
open Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.WittSubspaceNormsNs MatrixLinearNs2284

theorem matrix_linear_eq_lem_2386 : MatrixLinearNs2284 := by
  classical
  intro hPL G G' h_step_hyp_58680 hL hC h_step_hyp_50318 hDF g P T s n e t b hP hT hs hn he ht hb polynomial_rings_eq_lem_496 log_height_le_lem_26 F _ _ z w hz hw
  have hG := h_step_hyp_58680.1
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have h_le_hyp_10786 := polynomial_rings_le_lem_598 hP
  have hg1 : g ≤ G g := hG.core_arithmetic_le_lem_262 1 g
  obtain ⟨h_finite_hyp_88, hSc⟩ := hC E (G g) (show Fintype.card (Fin P.n) ≤ G g by simpa using h_le_hyp_10786.trans hg1)
  let S : Set P.K := {f | AlgOfSize (G g) (P.x ∘ T) f}
  have : Fintype S := h_finite_hyp_88.fintype
  have h_step_hyp_35856 : Fintype.card S ≤ G^[2] g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let ι := {u : Fin P.n → S // P.matrixDetDef_90 (fun l => (u l : P.K)) ≠ 0} × Fin n
  let lin_indep_exists_lem : ι → P.K := fun j => b j.2 * P.matrixDetDef_90 (fun l => (j.1.1 l : P.K)) ^ e
  let g₁ := G^[6] g
  have h_le_hyp_9780 : g ≤ g₁ := hG.core_arithmetic_le_lem_262 6 g
  have h_step_hyp_39806 : G g₁ ≤ G' g := h_step_hyp_58680.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hsize : ∀ (u : Fin P.n → S) (i : Fin n), AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDetDef_90 fun l => (u l : P.K)) ∧
      AlgOfSize g₁ (P.x ∘ T) (b i * P.matrixDetDef_90 (fun l => (u l : P.K)) ^ e) :=
    fun u i => matrix_linear_prop_lem_2030 hG hL hP hT he (hb i) fun l => (u l).2
  have hcard : Fintype.card ι ≤ g₁ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    refine hG.up (i := 4) ?_ (by norm_num)
    refine hG.tensor_liouville_le_lem_8 (i := 3) ((Fintype.card_subtype_le _).trans ?_) (hn.trans (hG.core_arithmetic_le_lem_262 3 g))
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.artin_galois_le_of_nat_deg_lem (i := 2) h_step_hyp_35856 (h_le_hyp_10786.trans (hG.core_arithmetic_le_lem_262 2 g))
  have h_has_deriv_hyp_4 : E.ConvexMeasureNs1988 g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using h_le_hyp_10786.trans h_le_hyp_9780, by simpa using hs.trans h_le_hyp_9780,
      fun l => artin_galois_prop_lem_278 h_le_hyp_9780 (ht l)⟩
  have hFc : E.ConvexMeasureNs1988 g₁ lin_indep_exists_lem :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using h_le_hyp_10786.trans h_le_hyp_9780, hcard, fun j => (hsize j.1.1 j.2).2⟩
  have zmodDef_48 : ∀ O : ValuationSubring E.K, SchemesCurvesSchemeNs O t → ∃ j, 1 ≤ O.valuation (lin_indep_exists_lem j) := by
    intro O hO
    obtain ⟨u, i, hu, h_lt_hyp_1466, h1⟩ := hDF g P T s n e t b hP hT he ht hb polynomial_rings_eq_lem_496 log_height_le_lem_26 O hO
    exact ⟨(⟨fun l => ⟨u l, hu l⟩, h_lt_hyp_1466⟩, i), h1⟩
  have hgen : IsWittSubspaceMemPred14 (G g₁) E.y z := fun f hf => hz f (artin_galois_prop_lem_278 h_step_hyp_39806 hf)
  obtain ⟨⟨⟨u, h_lt_hyp_1466⟩, i⟩, hj⟩ := h_step_hyp_50318 E g₁ (Fin s) ι t lin_indep_exists_lem h_has_deriv_hyp_4 hFc zmodDef_48 F z w hgen
    fun l => (hw l).trans (polynomial_rings_le_lem_954 hPL w h_le_hyp_9780)
  have hGG' : G g ≤ G' g := h_step_hyp_58680.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  refine ⟨fun l => (u l : P.K), i, fun l => artin_galois_prop_lem_278 hGG' (u l).2, h_lt_hyp_1466, ?_⟩
  have h_mvpoly_poly_mem_hyp_4 : b i ∈ z.A := hz _ (artin_galois_prop_lem_278 (hg1.trans hGG') (hb i))
  have h_mem_hyp_3576 : P.matrixDetDef_90 (fun l => (u l : P.K)) ∈ z.A :=
    hz _ (artin_galois_prop_lem_278 (h_step_hyp_58680.le (i := 4) le_rfl (by norm_num)) (hsize u i).1)
  have hl := (hPL F).1 w
  change 1 ≤ w.bound (factorial_2 (G g₁)) * w.norm (z.val (b i * P.matrixDetDef_90 (fun l => (u l : P.K)) ^ e)) at hj
  rw [polynomial_rings_eq_lem_716 z h_mvpoly_poly_mem_hyp_4 (z.A.pow_mem h_mem_hyp_3576 e), (hl _ _).1, abelian_heights_eq_lem_2794 z h_mem_hyp_3576, polynomial_rings_eq_lem_4792 hPL] at hj
  have hX : 0 ≤ w.norm (z.val (b i)) * w.norm (z.val (P.matrixDetDef_90 fun l => (u l : P.K))) ^ e :=
    mul_nonneg (hl _ 1).2.2.1 (pow_nonneg (hl _ 1).2.2.1 e)
  exact hj.trans (mul_le_mul_of_nonneg_right (polynomial_rings_le_lem_954 hPL w h_step_hyp_39806) hX)

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
