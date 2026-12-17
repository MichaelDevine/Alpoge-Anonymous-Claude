module
public import Proofs.NumberField.NumberFieldPlaceMvpolyDefs4
public import Proofs.NumberField.NumberFieldMvpolyLog6

public section

namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs890.aux_sym_7242

variable {a : ℕ} {G G' : ℕ → ℕ}

namespace AuxNs5212

theorem aux_sym_266 (h : AuxNs5212 a G) (b : ℕ) : a + b + 2 ≤ G b := (Nat.le_self_pow (by norm_num) _).trans (h.aux_sym_6938 b)

theorem aux_le_lem_5421 (h : AuxNs5212 a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  have le : id ≤ G := fun x => le_trans (by change x ≤ a + x + 2; omega) (h.aux_sym_266 x)
  (h.mono.iterate i hb).trans (Function.monotone_iterate_of_id_le le hij b')

theorem aux_sym_582 (h : AuxNs5212 a G) (i b : ℕ) : b ≤ G^[i] b := h.aux_le_lem_5421 (Nat.zero_le i) le_rfl

theorem aux_le_lem_9459 (h : AuxNs5212 a G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := h.aux_sym_266 (G^[i] b)
    rw [Function.iterate_succ_apply']
    omega

theorem aux_le_lem_6 (h : AuxNs5212 a G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.mono hx

theorem aux_sym_32 (h : AuxNs5212 a G) {x i b : ℕ} (hx : x ≤ a + G^[i] b + 2) : x ^ 4 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_left hx 4).trans (h.aux_sym_6938 _)

theorem aux_le_lem_5683 (h : AuxNs5212 a G) {x y i b : ℕ} (hx : x ≤ a + G^[i] b) (hy : y ≤ a + G^[i] b) :
    4 * (x * y + x + y + 1) ≤ G^[i + 1] b := by
  refine le_trans ?_ (h.aux_sym_32 le_rfl)
  generalize a + G^[i] b = t at hx hy
  have h₁ : (x + 1) * (y + 1) ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 2 * 2 ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  calc 4 * (x * y + x + y + 1) = 2 * 2 * ((x + 1) * (y + 1)) := by ring
    _ ≤ (t + 2) * (t + 2) * ((t + 2) * (t + 2)) := Nat.mul_le_mul h₂ h₁
    _ = (t + 2) ^ 4 := by ring

theorem aux_lem_253 (h : AuxNs5212 a G) {K F τ : Type} [Field K] [CharZero K] [Field F] [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g s : ℕ} (hs : G g ≤ s) {z : AuxStruct13 K F} (hz : auxDef_12161 s y z) {x : K}
    (hx : aux_sym_9536 g y x) (hx₀ : x ≠ 0) : z.val x * z.val x⁻¹ = 1 := by
  have inv := (h.aux_sym_5779 ⟨K, τ, y, hy⟩ g x x hx hx).2.2.2.1
  have hg : g ≤ s := le_trans (by have := h.aux_sym_266 g; omega) hs
  have h₁ := hz x (aux_sym_10705 hg hx)
  have h₂ := hz x⁻¹ (aux_sym_10705 hs inv)
  rw [aux_sym_6400 z h₁, aux_sym_6400 z h₂, ← map_mul, ← map_one z.φ]
  exact congrArg z.φ (Subtype.ext (mul_inv_cancel₀ hx₀))

theorem aux_lem_26014 (h : AuxNs5212 a G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : auxDef_11380 a P T)
    (hD : aux_sym_8946.auxDef_5423 P T) {g : ℕ} {u : Fin P.n → P.K} (hu : ∀ l, aux_sym_9536 g (P.x ∘ T) (u l)) :
    aux_sym_9536 (G^[4] g) (P.x ∘ T) (P.aux_sym_10671 u) := by
  have law := h.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := h.aux_sym_5779 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have entry : ∀ i j, aux_sym_9536 (G (G (G g))) (P.x ∘ T) (P.aux_sym_1508 j (u i) / u i) := fun i j => by
    obtain ⟨-, -, -, inv, -, int⟩ := am g (u i) (u i) (hu i) (hu i)
    have aux_sym_1508 := law.deriv (G g) (P.aux_sym_1508 j) (u i) (fun l => by
      change aux_sym_9536 _ _ (P.aux_sym_1508 j (P.x (T l)))
      rw [hD l j]
      split_ifs
      · simpa using int 1 Nat.one_le_two_pow
      · simpa using int 0 (Nat.zero_le _)) (aux_sym_10705 (h.aux_sym_582 1 g) (hu i))
    rw [div_eq_mul_inv]
    exact (am _ _ _ aux_sym_1508 (aux_sym_10705 (h.aux_sym_582 1 _) inv)).2.1
  exact law.det _ _ fun i j => entry _ _

end AuxNs5212

namespace AuxNs57

theorem le (h : AuxNs57 a G G') {i b b' : ℕ} (hi : i ≤ 99) (hb : b ≤ b') : G^[i] b ≤ G' b' :=
  (h.1.aux_le_lem_5421 hi hb).trans (h.2 b')

theorem aux_sym_3857 (h : AuxNs57 a G G') {i L : ℕ} (hi : i ≤ 99 * L) (b : ℕ) : G^[i] b ≤ G'^[L] b := by
  refine (h.1.aux_le_lem_5421 hi le_rfl).trans ?_
  rw [Function.iterate_mul]
  exact (h.1.mono.iterate 99).iterate_le_of_le h.2 L b

end AuxNs57

end aux_sym_5167.AuxNs5494
