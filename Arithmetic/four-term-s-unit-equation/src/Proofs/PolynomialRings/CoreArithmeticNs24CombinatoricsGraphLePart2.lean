module
public import Proofs.ArtinGalois.CoreArithmeticNs24MvpolyPolyStruct188

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field

namespace PolynomialRingsNs2038

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  have h : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun a => combinatorics_graph_le_lem_1332 hG a) k _

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {a b : ℕ} (hab : a ≤ b) {ι : Type} {P : MvPolynomial ι ℤ} (h : Bounded2 a P) : Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

theorem abelian_heights_prop_lem_178 {a b : ℕ} (hab : a ≤ b) {ι R : Type} [CommRing R] {t : ι → R} (h : Exceptional a t) :
    Exceptional b t := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hab hb, he⟩

end PolynomialRingsNs2038

open PolynomialRingsNs2038 in
theorem polynomial_rings_eq_lem_4092 : IsArtinGaloisExistsPred128 := by
  intro G hG witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_41690 g σ ν _ _ _ _ S X c' x' 𝒢 hS h_step_hyp_39190 F _ c x hspec
  let E : ArtinGaloisNs758 := { K := X.K, τ := S.U ⊕ S.T, y := S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl), indep := hS.indep }
  have h_le_hyp_10858 : G g ≤ G^[30] g := combinatorics_graph_le_lem_1586 hG (i := 1) (by norm_num) g
  have hcard := hS.card_le
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 (G^[30] g) (Sum.elim c' x') := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (S.U ⊕ S.T) ≤ _
      omega
    · rw [Fintype.card_sum]
      omega
    · rintro (j | l)
      · exact abelian_heights_prop_lem_178 h_le_hyp_10858 (hS.size.1 j)
      · exact abelian_heights_prop_lem_178 h_le_hyp_10858 (hS.size.2.1 l)
  obtain ⟨h, hb, coeff_ne_zero_of_val_lem, matrix_linear_exists_lem_288⟩ := h_step_hyp_41690 E (G^[30] g) _ (Sum.elim c' x') 𝒢 matrix_linear_le_lem_2438 hS.top h_step_hyp_39190
  by_cases hz : aeval (Sum.elim c x) h = 0
  · left
    let T : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hT : Sum.elim c' x' ∘ T = E.y := by
      funext k
      rcases k with j | i <;> rfl
    have halg : ∀ l, AlgOfSize (G (G^[30] g)) E.y (Sum.elim c' x' l) := fun l =>
      abelian_heights_prop_lem_178 (combinatorics_graph_le_lem_1332 hG _) (matrix_linear_le_lem_2438.2.2 l)
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_13730⟩ :=
      witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.1 E (G (G^[30] g)) _ (Sum.elim c' x') T h hT halg hb coeff_ne_zero_of_val_lem
    have h32 : G (G (G^[30] g)) ≤ G^[60] g := by
      have e : G (G (G^[30] g)) = G^[2 + 30] g := by rw [Function.iterate_add_apply]; rfl
      rw [e]
      exact combinatorics_graph_le_lem_1586 hG (by norm_num) g
    refine ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 h32 h_step_hyp_60686, ?_⟩
    have core_arithmetic_eq_lem_15176 := h_step_hyp_13730 F (Sum.elim c x) hspec hz
    convert core_arithmetic_eq_lem_15176 using 3
    funext k
    rcases k with j | i <;> rfl
  · right
    obtain ⟨z, h_step_hyp_56860, hzw⟩ := matrix_linear_exists_lem_288 F (Sum.elim c x) hspec hz
    exact ⟨z, h_step_hyp_56860, fun j => hzw (.inl j), fun l => hzw (.inr l)⟩

end Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
