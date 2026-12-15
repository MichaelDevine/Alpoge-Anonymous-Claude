module
public import Proofs.PolynomialRings.WittSubspaceNormsNsArtinGalois278
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting
open WittSubspaceNormsNs

private theorem artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, core_arithmetic_eq_lem_15176⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, core_arithmetic_eq_lem_15176⟩

private theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [CoreArithmeticNs62.val, ha]

private theorem polynomial_rings_eq_lem_716 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hc, polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

private theorem polynomial_rings_le_lem_954 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorial_2 a) ≤ w.bound (factorial_2 c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial_2 c = factorial_2 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorial_2 a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorial_2 a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem core_arithmetic_eq_lem_19138 : WittSubspaceNormsNs := by
  intro hPL G G' h_step_hyp_58680 hL hC h_step_hyp_50318 g P T s t b hP hT hs ht hb hF F _ _ z w hz hw
  have hG := h_step_hyp_58680.1
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn := polynomial_rings_le_lem_598 hP
  obtain ⟨h_finite_hyp_88, hSc⟩ := hC E g (show Fintype.card (Fin P.n) ≤ g by simpa using hn)
  let S : Set P.K := {f | AlgOfSize g (P.x ∘ T) f}
  have : Fintype S := h_finite_hyp_88.fintype
  have h_step_hyp_35856 : Fintype.card S ≤ G g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let g₁ := G^[4] g
  have h_le_hyp_9780 : g ≤ g₁ := hG.core_arithmetic_le_lem_262 4 g
  have h_step_hyp_39806 : G g₁ ≤ G' g := h_step_hyp_58680.le (i := 5) (Function.iterate_succ_apply' G 4 g).ge (by norm_num)
  have hsize : ∀ u : Fin P.n → S, AlgOfSize (G^[3] g) (P.x ∘ T) (P.matrixDetDef_90 fun i => (u i : P.K)) ∧
      AlgOfSize (G^[4] g) (P.x ∘ T) (b * P.matrixDetDef_90 fun i => (u i : P.K)) :=
    fun u => witt_subspace_prop_lem_544 hG hL hP hT hb fun i => (u i).2
  have hcard : Fintype.card (Fin P.n → S) ≤ g₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.up (hG.artin_galois_le_of_nat_deg_lem (i := 1) (by simpa using h_step_hyp_35856) (hn.trans (hG.core_arithmetic_le_lem_262 1 g))) (by norm_num)
  have h_has_deriv_hyp_4 : E.ConvexMeasureNs1988 g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans h_le_hyp_9780, by simpa using hs.trans h_le_hyp_9780,
      fun l => artin_galois_prop_lem_278 h_le_hyp_9780 (ht l)⟩
  have hFc : E.ConvexMeasureNs1988 g₁ fun u : Fin P.n → S => b * P.matrixDetDef_90 fun i => (u i : P.K) :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans h_le_hyp_9780, hcard, fun u => (hsize u).2⟩
  have zmodDef_48 : ∀ O : ValuationSubring E.K, SchemesCurvesSchemeNs O t →
      ∃ u : Fin P.n → S, 1 ≤ O.valuation (b * P.matrixDetDef_90 fun i => (u i : P.K)) := by
    intro O hO
    obtain ⟨u, hu, h1⟩ := hF O hO
    exact ⟨fun i => ⟨u i, hu i⟩, h1⟩
  have hgen : IsWittSubspaceMemPred14 (G g₁) E.y z := fun f hf => hz f (artin_galois_prop_lem_278 h_step_hyp_39806 hf)
  obtain ⟨j, hj⟩ := h_step_hyp_50318 E g₁ (Fin s) (Fin P.n → S) t _ h_has_deriv_hyp_4 hFc zmodDef_48 F z w hgen
    fun l => (hw l).trans (polynomial_rings_le_lem_954 hPL w h_le_hyp_9780)
  set u : Fin P.n → P.K := fun i => (j i : P.K)
  have h_mvpoly_poly_mem_hyp_4 : b ∈ z.A := hz b (artin_galois_prop_lem_278 (h_step_hyp_58680.le (i := 0) le_rfl (by norm_num)) hb)
  have h_mem_hyp_3576 : P.matrixDetDef_90 u ∈ z.A := hz _ (artin_galois_prop_lem_278 (h_step_hyp_58680.le (i := 3) le_rfl (by norm_num)) (hsize j).1)
  have val_fld_1682 := (hPL F).1 w
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := (hPL F).2.1 w
  have hj' : 1 ≤ w.bound (factorial_2 (G g₁)) * (w.norm (z.val b) * w.norm (z.val (P.matrixDetDef_90 u))) := by
    rw [← (val_fld_1682 _ _).1, ← polynomial_rings_eq_lem_716 z h_mvpoly_poly_mem_hyp_4 h_mem_hyp_3576]
    exact hj
  have hB1 : 1 ≤ w.bound (factorial_2 (G g₁)) := (polynomial_rings_mem_of_mvpoly_poly_lem_170 _ 1).1
  have hnb := (val_fld_1682 (z.val b) 1).2.2.1
  have h_mem_hyp_1250 := (val_fld_1682 (z.val (P.matrixDetDef_90 u)) 1).2.2.1
  have hpos : 0 < w.norm (z.val b) * w.norm (z.val (P.matrixDetDef_90 u)) := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have polynomial_rings_eq_lem_496 : 0 < w.norm (z.val b) := lt_of_le_of_ne hnb fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have h_lt_hyp_1466 : 0 < w.norm (z.val (P.matrixDetDef_90 u)) :=
    lt_of_le_of_ne h_mem_hyp_1250 fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨u, fun i => (j i).2, fun h0 => ?_, ?_⟩
  · rw [h0, artin_galois_eq_zero_lem_6, ((val_fld_1682 0 1).2.2.2.1).2 rfl] at h_lt_hyp_1466
    exact lt_irrefl _ h_lt_hyp_1466
  · have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (w.bound (factorial_2 (G g₁))) + Real.log (w.norm (z.val b)) +
        Real.log (w.norm (z.val (P.matrixDetDef_90 u))) := by
      rw [← Real.log_mul (by positivity) polynomial_rings_eq_lem_496.ne', ← Real.log_mul (by positivity) h_lt_hyp_1466.ne']
      exact Real.log_nonneg (by rw [mul_assoc]; exact hj')
    have h_nat_deg_eq_hyp_30 := Real.log_le_log (by positivity) (polynomial_rings_le_lem_954 hPL w h_step_hyp_39806)
    linarith

end Arithmetic2.CompleteVarieties
