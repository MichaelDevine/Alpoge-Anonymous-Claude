module
public import Proofs.WittSubspace.PolynomialRingsNs1842ArtinGaloisNs20
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

public section

namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

variable {a : ℕ} {G G' : ℕ → ℕ}

namespace ArtinGaloisNs2378

theorem log_le_lem_14 (h : ArtinGaloisNs2378 a G) (b : ℕ) : a + b + 2 ≤ G b := (Nat.le_self_pow (by norm_num) _).trans (h.submodule_mem_lem_284 b)

theorem combinatorics_graph_le_lem_1586 (h : ArtinGaloisNs2378 a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  have le : id ≤ G := fun x => le_trans (by change x ≤ a + x + 2; omega) (h.log_le_lem_14 x)
  (h.mono.iterate i hb).trans (Function.monotone_iterate_of_id_le le hij b')

theorem core_arithmetic_le_lem_262 (h : ArtinGaloisNs2378 a G) (i b : ℕ) : b ≤ G^[i] b := h.combinatorics_graph_le_lem_1586 (Nat.zero_le i) le_rfl

theorem artin_galois_le_lem_3310 (h : ArtinGaloisNs2378 a G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := h.log_le_lem_14 (G^[i] b)
    rw [Function.iterate_succ_apply']
    omega

theorem abelian_heights_le_lem_2 (h : ArtinGaloisNs2378 a G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.mono hx

theorem artin_galois_le_of_nat_deg_lem (h : ArtinGaloisNs2378 a G) {x i b : ℕ} (hx : x ≤ a + G^[i] b + 2) : x ^ 4 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_left hx 4).trans (h.submodule_mem_lem_284 _)

theorem abelian_heights_le_lem_614 (h : ArtinGaloisNs2378 a G) {x y i b : ℕ} (hx : x ≤ a + G^[i] b) (hy : y ≤ a + G^[i] b) :
    4 * (x * y + x + y + 1) ≤ G^[i + 1] b := by
  refine le_trans ?_ (h.artin_galois_le_of_nat_deg_lem le_rfl)
  generalize a + G^[i] b = t at hx hy
  have h₁ : (x + 1) * (y + 1) ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 2 * 2 ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  calc 4 * (x * y + x + y + 1) = 2 * 2 * ((x + 1) * (y + 1)) := by ring
    _ ≤ (t + 2) * (t + 2) * ((t + 2) * (t + 2)) := Nat.mul_le_mul h₂ h₁
    _ = (t + 2) ^ 4 := by ring

theorem polynomial_rings_ne_zero_lem_4 (h : ArtinGaloisNs2378 a G) {K F τ : Type} [Field K] [CharZero K] [Field F] [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g s : ℕ} (hs : G g ≤ s) {z : CoreArithmeticNs62 K F} (hz : IsWittSubspaceMemPred14 s y z) {x : K}
    (hx : AlgOfSize g y x) (hx₀ : x ≠ 0) : z.val x * z.val x⁻¹ = 1 := by
  have inv := (h.core_arithmetic_eq_lem_13166 ⟨K, τ, y, hy⟩ g x x hx hx).2.2.2.1
  have hg : g ≤ s := le_trans (by have := h.log_le_lem_14 g; omega) hs
  have h₁ := hz x (artin_galois_prop_lem_3028 hg hx)
  have h₂ := hz x⁻¹ (artin_galois_prop_lem_3028 hs inv)
  rw [polynomial_rings_eq_lem_4206 z h₁, polynomial_rings_eq_lem_4206 z h₂, ← map_mul, ← map_one z.φ]
  exact congrArg z.φ (Subtype.ext (mul_inv_cancel₀ hx₀))

theorem artin_galois_prop_of_card_lem_76 (h : ArtinGaloisNs2378 a G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsPolynomialRingsLePred166 a P T)
    (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) {g : ℕ} {u : Fin P.n → P.K} (hu : ∀ l, AlgOfSize g (P.x ∘ T) (u l)) :
    AlgOfSize (G^[4] g) (P.x ∘ T) (P.matrixDetDef_90 u) := by
  have law := h.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := h.core_arithmetic_eq_lem_13166 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have entry : ∀ i j, AlgOfSize (G (G (G g))) (P.x ∘ T) (P.deriv_sum_eq_of_coeff_lem j (u i) / u i) := fun i j => by
    obtain ⟨-, -, -, inv, -, int⟩ := am g (u i) (u i) (hu i) (hu i)
    have deriv_sum_eq_of_coeff_lem := law.deriv (G g) (P.deriv_sum_eq_of_coeff_lem j) (u i) (fun l => by
      change AlgOfSize _ _ (P.deriv_sum_eq_of_coeff_lem j (P.x (T l)))
      rw [hD l j]
      split_ifs
      · simpa using int 1 Nat.one_le_two_pow
      · simpa using int 0 (Nat.zero_le _)) (artin_galois_prop_lem_3028 (h.core_arithmetic_le_lem_262 1 g) (hu i))
    rw [div_eq_mul_inv]
    exact (am _ _ _ deriv_sum_eq_of_coeff_lem (artin_galois_prop_lem_3028 (h.core_arithmetic_le_lem_262 1 _) inv)).2.1
  exact law.det _ _ fun i j => entry _ _

end ArtinGaloisNs2378

namespace CoreArithmeticNs24

theorem le (h : CoreArithmeticNs24 a G G') {i b b' : ℕ} (hi : i ≤ 99) (hb : b ≤ b') : G^[i] b ≤ G' b' :=
  (h.1.combinatorics_graph_le_lem_1586 hi hb).trans (h.2 b')

theorem core_arithmetic_le_lem_2330 (h : CoreArithmeticNs24 a G G') {i L : ℕ} (hi : i ≤ 99 * L) (b : ℕ) : G^[i] b ≤ G'^[L] b := by
  refine (h.1.combinatorics_graph_le_lem_1586 hi le_rfl).trans ?_
  rw [Function.iterate_mul]
  exact (h.1.mono.iterate 99).iterate_le_of_le h.2 L b

end CoreArithmeticNs24

end Arithmetic2.PolynomialRingsNs1842
