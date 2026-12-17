module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7
public import Proofs.MvPolynomial.MvpolyPolyRingHom23
public import Proofs.MvPolynomial.MvpolyPolyFinset3
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5223
  aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3913
open Fintype (card)

namespace AuxNs2150

section Eval
variable {κ K : Type} {s : ℕ} [CommRing K] (c : κ → K) (t : Fin s → K) (ϑ : K)

theorem eq_of_mvpoly_poly_lem_15 (p q : Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 c t ϑ (p * q) = mvpolyPolyEvalDef_14 c t ϑ p * mvpolyPolyEvalDef_14 c t ϑ q := Polynomial.eval₂_mul _ _

theorem sum_eq_of_mvpoly_poly_lem {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 c t ϑ (∑ j ∈ u, p j) = ∑ j ∈ u, mvpolyPolyEvalDef_14 c t ϑ (p j) := Polynomial.eval₂_finsetSum _ _ _ _

theorem prod_eq_of_mvpoly_poly_lem_3 {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 c t ϑ (∏ j ∈ u, p j) = ∏ j ∈ u, mvpolyPolyEvalDef_14 c t ϑ (p j) := Polynomial.eval₂_finsetProd _ _ _ _

end Eval

variable {γ σ π : Type} [Fintype γ] [Fintype σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (emb : γ → π)

def aux_decl_360 : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  AuxNs3913.lift emb (Polynomial.derivative 𝒮.W * 𝒮.B * ∏ l, 𝒮.A l)

def aux_sym_4433 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (D : ℕ) (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ l, AuxNs3913.lift emb (aux_sym_5556 (pderiv l ρ) 𝒮.A 𝒮.B D) * mvpolyDef_26 𝒮 emb Z l

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (ϑ : K)

omit [Fintype γ] in
theorem poly_prod_eq_lem : mvpolyPolyEvalDef_14 p t ϑ (aux_decl_360 𝒮 emb) = mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) *
    mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ 𝒮.B * ∏ l, mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ (𝒮.A l) := by
  rw [aux_decl_360, AuxNs3913.of_mvpoly_poly_lem_97, eq_of_mvpoly_poly_lem_15, eq_of_mvpoly_poly_lem_15, prod_eq_of_mvpoly_poly_lem_3]

theorem mvpoly_poly_eq_lem_3 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hB : mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ 𝒮.B ≠ 0)
    (hW : mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) (hA : ∀ l, mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ (𝒮.A l) ≠ 0) :
    mvpolyPolyEvalDef_14 p t ϑ (aux_sym_4433 𝒮 emb ρ D Z) = mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ 𝒮.B ^ (D + 2) *
      mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) * ∑ l, aeval (𝒮.aux_sym_271 (p ∘ emb) t ϑ) (pderiv l ρ) *
        (𝒮.aux_sym_271 (p ∘ emb) t ϑ l * 𝒮.auxDef_7086 (p ∘ emb) t ϑ (fun k => aux_sym_636 p t (Z k)) l) := by
  rw [aux_sym_4433, sum_eq_of_mvpoly_poly_lem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hH : mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ (aux_sym_5556 (pderiv l ρ) 𝒮.A 𝒮.B D) =
      mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ 𝒮.B ^ D * aeval (𝒮.aux_sym_271 (p ∘ emb) t ϑ) (pderiv l ρ) :=
    eval_eq_of_mvpoly_ring_hom_lem_27 (aux_sym_636 (p ∘ emb) t) ϑ _ _ _ (hD l) hB
  rw [eq_of_mvpoly_poly_lem_15, AuxNs3913.of_mvpoly_poly_lem_97, hH, eq_of_mvpoly_lem_287 𝒮 emb p t ϑ Z l hW (hA l) hB, AuxNs1544.aux_sym_271]
  field_simp
  ring


theorem mvpoly_aeval_iff_lem_18 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    (𝒮.AuxNs315 (p ∘ emb) t ϑ → ∑ l, aeval (𝒮.aux_sym_271 (p ∘ emb) t ϑ) (pderiv l ρ) *
      (𝒮.aux_sym_271 (p ∘ emb) t ϑ l * 𝒮.auxDef_7086 (p ∘ emb) t ϑ (fun k => aux_sym_636 p t (Z k)) l) = 0) ↔
    (mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ 𝒮.W = 0 → mvpolyPolyEvalDef_14 p t ϑ (aux_decl_360 𝒮 emb) ≠ 0 →
      mvpolyPolyEvalDef_14 p t ϑ (aux_sym_4433 𝒮 emb ρ D Z) = 0) := by
  constructor
  · intro h h_step_30850 hden
    rw [poly_prod_eq_lem] at hden
    obtain ⟨h_step_9734, hA⟩ := mul_ne_zero_iff.mp hden
    obtain ⟨hW, hB⟩ := mul_ne_zero_iff.mp h_step_9734
    rw [Finset.prod_ne_zero_iff] at hA
    rw [mvpoly_poly_eq_lem_3 𝒮 emb p t ϑ ρ hD Z hB hW fun l => hA l (Finset.mem_univ l),
      h ⟨h_step_30850, hW, fun l => div_ne_zero (hA l (Finset.mem_univ l)) hB⟩, mul_zero]
  · rintro h ⟨h_step_30850, hW, hc⟩
    by_cases hB : mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ 𝒮.B = 0
    · exact Finset.sum_eq_zero fun l _ => absurd (by rw [AuxNs1544.aux_sym_271, hB, div_zero]) (hc l)
    have hA : ∀ l, mvpolyPolyEvalDef_14 (p ∘ emb) t ϑ (𝒮.A l) ≠ 0 := fun l => (div_ne_zero_iff.mp (hc l)).1
    have hnum := h h_step_30850 (by
      rw [poly_prod_eq_lem]
      exact mul_ne_zero (mul_ne_zero hW hB) (Finset.prod_ne_zero_iff.mpr fun l _ => hA l))
    rw [mvpoly_poly_eq_lem_3 𝒮 emb p t ϑ ρ hD Z hB hW hA] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (pow_ne_zero _ hB) hW)

theorem aux_le_lem_1345 {x k : ℕ} (hx : 1 ≤ x) (hk : k ≤ x) :
    1 ≤ x ^ 3 ∧ x ≤ x ^ 3 ∧ x * x ≤ x ^ 3 ∧ k * x ≤ x ^ 3 ∧ k * (k * x) ≤ x ^ 3 ∧ x * (x * x) = x ^ 3 := by
  have h2 : x * x ≤ x ^ 3 :=
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h1 : x ≤ x * x := Nat.le_mul_of_pos_right _ hx
  have hkx : k * x ≤ x * x := Nat.mul_le_mul_right _ hk
  refine ⟨hx.trans (h1.trans h2), h1.trans h2, h2, hkx.trans h2, ?_, by ring⟩
  calc k * (k * x) ≤ x * (x * x) := Nat.mul_le_mul hk hkx
    _ = x ^ 3 := by ring

omit [Fintype γ] in
theorem of_card_lem_84 (h_step_13798 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (hW : AuxNs302 x x 𝒮.W) (hB : AuxNs302 x x 𝒮.B) (hA : ∀ l, AuxNs302 x x (𝒮.A l)) :
    AuxNs302 (128 * x ^ 3) (128 * x ^ 3) (aux_decl_360 𝒮 emb) := by
  have aux_sym_8200 : AuxNs302 (card (σ ⊕ Fin r) * x) (card (σ ⊕ Fin r) * (x + card (σ ⊕ Fin r) * x + 1))
      (∏ l, 𝒮.A l) := by
    have h := sum_prod_mem_of_mvpoly_lem_11 𝒮.A hA (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h
  have h := AuxNs3913.of_mvpoly_poly_lem_95 h_step_13798 (of_mvpoly_lem_353 (of_mvpoly_lem_353 (of_mvpoly_lem_257 hW) hB) aux_sym_8200)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := aux_le_lem_1345 (by omega) hl
  refine aux_lem_20031 h ?_ ?_
  · linarith
  · nlinarith

theorem of_mvpoly_card_lem_22 (h_step_13798 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x) (hγ : card γ ≤ x) (hs : s ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (hρ : aux_sym_388 x ρ)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (aux_sym_5944 : ∀ k, aux_sym_388 x (Z k)) (hW : AuxNs302 x x 𝒮.W)
    (hB : AuxNs302 x x 𝒮.B) (hA : ∀ l, AuxNs302 x x (𝒮.A l)) :
    AuxNs302 (128 * x ^ 3) (128 * x ^ 3) (aux_sym_4433 𝒮 emb ρ (2 * x) Z) := by
  have h_step_12338 : ∀ l ∈ (Finset.univ : Finset (σ ⊕ Fin r)), AuxNs302 (2 * x * x + 3 * x)
      (2 * x * (x + 2 * x * x + 1) + 2 * x + (9 * x + 5 + (card γ + s)) + (2 * x * x + 1))
      (AuxNs3913.lift emb (aux_sym_5556 (pderiv l ρ) 𝒮.A 𝒮.B (2 * x)) * mvpolyDef_26 𝒮 emb Z l) := fun l _ =>
    of_mvpoly_lem_353 (AuxNs3913.of_mvpoly_poly_lem_95 h_step_13798 (of_mvpoly_lem_345 (pderiv l ρ) (AuxNs3435.mvpoly_lem_307 hρ l) 𝒮.A 𝒮.B hA hB))
      (card_of_mvpoly_lem_2 𝒮 h_step_13798 aux_sym_5944 hW hB l (hA l))
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ := aux_le_lem_1345 (by omega) hl
  refine aux_lem_20031 (card_sum_of_mvpoly_lem _ _ h_step_12338) ?_ ?_
  · nlinarith
  · rw [Finset.card_univ]
    nlinarith

theorem aux_le_lem_253 {a g : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) : 128 * (a + g + 2) ^ 3 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  have hx : 2 ≤ a + g + 2 := by omega
  calc 128 * (a + g + 2) ^ 3 ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 3 :=
        Nat.mul_le_mul_right _ ((show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_left hx 7))
    _ = (a + g + 2) ^ 10 := by ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end AuxNs2150

open AuxNs2150 in
theorem aux_lem_13861 : mvpolyPolyAlgHomDef_6 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b i
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := hS
  have hl : card (σ ⊕ Fin r) ≤ a := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha)
  have hσ : card σ ≤ a := by
    rw [Fintype.card_sum] at hl
    omega
  have h_step_13798 : Function.Injective (Sum.inl : γ → γ ⊕ cardDef_95 γ σ s r n) := Sum.inl_injective
  let Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ cardDef_95 γ σ s r n) ⊕ Fin s) ℤ :=
    Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
  have aux_sym_5944 : ∀ k, aux_sym_388 (a + g + 2) (Z k) := by
    rintro (k | k)
    · exact AuxNs3435.aux_sym_6714 (by omega) (AuxNs3435.mvpoly_lem_226 _)
    · exact AuxNs3435.mvpoly_lem_83 _
  have hx : 2 ≤ a + g + 2 := by omega
  have hW' : AuxNs302 (a + g + 2) (a + g + 2) 𝒮.W := aux_lem_20031 hW (by omega) (by omega)
  have hB' : AuxNs302 (a + g + 2) (a + g + 2) 𝒮.B := aux_lem_20031 hB (by omega) (by omega)
  have hA' : ∀ l, AuxNs302 (a + g + 2) (a + g + 2) (𝒮.A l) := fun l => aux_lem_20031 (hA l) (by omega) (by omega)
  have hG' := aux_le_lem_253 (g := g) hG
  refine ⟨aux_decl_360 𝒮 Sum.inl, aux_sym_4433 𝒮 Sum.inl (ρ i) (2 * (a + g + 2)) Z,
    aux_lem_20031 (of_card_lem_84 𝒮 Sum.inl h_step_13798 hx (by omega) hW' hB' hA') hG' hG',
    aux_lem_20031 (of_mvpoly_card_lem_22 𝒮 Sum.inl h_step_13798 hx (by omega) (by omega) (by omega) (ρ i)
      (AuxNs3435.aux_sym_6714 (by omega) (hρ i)) Z aux_sym_5944 hW' hB' hA') hG' hG', ?_⟩
  intro S _ S' _ _ c u t ϑ
  have hD : ∀ l, (pderiv l (ρ i)).totalDegree ≤ 2 * (a + g + 2) := fun l =>
    (AuxNs3435.aux_sym_6705 _ _).trans ((hρ i).1.trans (by omega))
  have hz : (fun k => aux_sym_636 (algebraMap S S' ∘ Sum.elim c u) t (Z k)) = Sum.elim (algebraMap S S' ∘ aux_sym_4468 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [Z, aux_sym_636, aux_sym_4468]
  have h := mvpoly_aeval_iff_lem_18 𝒮 Sum.inl (algebraMap S S' ∘ Sum.elim c u) t ϑ (ρ i) hD Z
  rw [hz] at h
  exact h

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
