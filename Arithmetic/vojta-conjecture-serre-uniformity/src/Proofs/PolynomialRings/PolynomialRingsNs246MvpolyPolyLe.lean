module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

namespace PolynomialRingsNs1522

theorem mvpoly_poly_le_lem_296 {ι : Type} {b b' : ℕ} {P : MvPolynomial ι ℤ} (h : b ≤ b') (hP : Bounded2 b P) : Bounded2 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem abelian_heights_le_lem_8 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : x ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc x ≤ a + x + 2 := by omega
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _

theorem combinatorics_graph_le_lem_1586 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have hk : ∀ k z, z ≤ G^[k] z := by
    intro k z
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans ((abelian_heights_le_lem_8 hG _).trans_eq (Function.iterate_succ_apply' G k z).symm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hxy.trans (hk k y))

theorem polynomial_rings_le_lem_278 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : 4 * x ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 4 * x ≤ (a + x + 2) * (a + x + 2) := by nlinarith
    _ = (a + x + 2) ^ 2 := (sq _).symm
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by omega : 2 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

theorem polynomial_rings_le_lem_996 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ]
    (s r n g : ℕ)
    (hs : s ≤ card σ) (ha : (card σ + r + 1) ^ (card σ + 1) ≤ a) (hn : n ≤ g) (hγ : card γ ≤ g) :
    card (PolynomialRingsStruct292 γ σ s r n) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold coreArithmeticDef_1626
  simp only [PolynomialRingsStruct292, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_unit]
  have h_le_hyp_3124 : card σ ≤ card σ + r := Nat.le_add_right _ _
  generalize card σ + r = p at *
  have hp : p + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hps : p ^ s ≤ a :=
    (Nat.pow_le_pow_left (Nat.le_succ p) s).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans ha)
  have hng : (n + 1) ^ p ^ s ≤ (g + 1) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hps)
  have h_lt_hyp_1186 : a + 1 ≤ a + g + 2 := by omega
  have hMg : g + 1 ≤ a + g + 2 := by omega
  have hM : 3 ≤ a + g + 2 := by omega
  generalize a + g + 2 = M at *
  have h_le_hyp_11278 : (n + 1) ^ p ^ s ≤ M ^ a := hng.trans (Nat.pow_le_pow_left hMg a)
  calc card σ * card γ + (card σ * (p ^ s * (p * (n * (n + 1) ^ p ^ s))) + (s + 1))
      ≤ M * M + (M * (M * (M * (M * M ^ a))) + M) := by
        gcongr <;> omega
    _ ≤ M ^ (a + 4) + (M ^ (a + 4) + M ^ (a + 4)) := by
        gcongr
        · rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact le_of_eq (by ring)
        · exact Nat.le_self_pow (by omega) _
    _ ≤ M * M ^ (a + 4) := by linarith [Nat.mul_le_mul_right (M ^ (a + 4)) hM]
    _ = M ^ (a + 5) := by ring
    _ ≤ M ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by omega : a + 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

end PolynomialRingsNs1522

open PolynomialRingsNs1522 in
theorem polynomial_rings_eq_lem_6662 : IsPolynomialRingsEqPred668 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 encoding spanning clause a G G' step γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hsize
  obtain ⟨hG, hG'⟩ := step
  have h13 : G g ≤ G^[3] g := combinatorics_graph_le_lem_1586 hG (i := 1) (by norm_num) le_rfl
  have h_eq_hyp_3546 := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2 γ (PolynomialRingsStruct292 γ σ s r n) Bool
    (fun j S _ _ c u => cond j (𝒮.Regular2 c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) ∧ 𝒮.IsMvpolyPolySumExistsPred c (wittCoeffDef_12 u) (CoreArithmeticNs1824 u) (mvpolyPolyDef_590 u))
      (IsMvpolyPolyPropPred2 𝒮 ρ c n (mvpolyPolyDef_590 u) (IsMvpolyPolySumLePred u))) (G^[3] g) (by
        rintro (_ | _)
        · exact clause a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize
        · exact witt_subspace_eq_of_mvpoly_poly_lem_350.1 _ _ _ _ _ h13 (spanning a G hG γ σ s r n g 𝒮 ρ hs ha hn hsize))
  have hW := witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 γ (PolynomialRingsStruct292 γ σ s r n) _
    (fun S _ _ c u => 𝒮.ConvexMeasureNs10 ρ c n (mvpolyPolyDef_590 u) (IsMvpolyPolySumLePred u) (wittCoeffDef_12 u) (CoreArithmeticNs1824 u)) _ (by
      intro S _ _ c u
      simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false]
      exact ⟨fun h => ⟨fun b I l k => ((encoding γ σ S s r n).1 u b I l k).1, h.2.1, h.2.2, h.1⟩,
        fun h => ⟨h.2.2.2, h.2.1, h.2.2.1⟩⟩)
    h_eq_hyp_3546
  obtain ⟨α, κ, _, _, Y, hα, hY, hiff⟩ := hW
  simp only [Fintype.card_bool] at hα hY
  have h3 : 3 * G^[3] g ≤ G' g := by
    have h4 : 4 * G^[3] g ≤ G^[4] g := by
      rw [Function.iterate_succ_apply']; exact polynomial_rings_le_lem_278 hG _
    have h_le_hyp_4540 : G^[4] g ≤ G^[9] g := combinatorics_graph_le_lem_1586 hG (by norm_num) le_rfl
    have := hG' g
    omega
  have hcard : card (PolynomialRingsStruct292 γ σ s r n) + card α ≤ G' g := by
    have h1 := polynomial_rings_le_lem_996 hG γ σ s r n g hs ha hn hsize.1
    have h4 : 4 * G^[3] g ≤ G^[4] g := by
      rw [Function.iterate_succ_apply']; exact polynomial_rings_le_lem_278 hG _
    have h_le_hyp_4540 : G^[4] g ≤ G^[9] g := combinatorics_graph_le_lem_1586 hG (by norm_num) le_rfl
    have := hG' g
    omega
  refine ⟨PolynomialRingsStruct292 γ σ s r n ⊕ α, κ, inferInstance, inferInstance, Y, by rwa [Fintype.card_sum],
    fun i => mvpoly_poly_le_lem_296 (by omega) (hY i), fun S _ _ c => ⟨?_, ?_⟩⟩
  · rintro z q t₀ h_step_hyp_47282 hw
    obtain ⟨u, rfl, rfl, rfl, rfl⟩ := (encoding γ σ S s r n).2 z q t₀ h_step_hyp_47282 hw.1
    obtain ⟨w, hw⟩ := (hiff S c u).1 hw
    exact ⟨Sum.elim u w, hw⟩
  · intro y hy
    have hw := (hiff S c (y ∘ Sum.inl)).2 ⟨y ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩
    refine ⟨_, _, _, _, hw, fun b k => ⟨_, rfl⟩, fun b I l k e => ?_⟩
    exact Set.insert_subset_insert (Set.range_comp_subset_range _ _)
      (((encoding γ σ S s r n).1 (y ∘ Sum.inl) b I l k).2 e)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
