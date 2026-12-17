module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.MvPolynomial.MvpolyPolyIdeal8

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open MvPolynomial aux_sym_5167.V.aux_sym_286
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.aux_sym_10678.AuxNs5246 (AuxNs6115)

namespace AuxNs1894

theorem aux_lem_11190 {σ : Type} (W : Polynomial (MvPolynomial σ ℤ)) (hW : W.Monic) (D : ℕ)
    (hD : ∀ k, (W.coeff k).totalDegree ≤ D) : ∀ (n E : ℕ) (q : Polynomial (MvPolynomial σ ℤ)), q.natDegree ≤ n →
      (∀ k, (q.coeff k).totalDegree ≤ E) → ∃ t r : Polynomial (MvPolynomial σ ℤ), q = W * t + r ∧
        r.natDegree ≤ W.natDegree ∧ ∀ k, (r.coeff k).totalDegree ≤ E + D * n := by
  intro n
  induction n with
  | zero =>
    intro E q hq hE
    exact ⟨0, q, by ring, by omega, fun k => by simpa using hE k⟩
  | succ n ih =>
    intro E q hq hE
    by_cases hm : n + 1 ≤ W.natDegree
    · exact ⟨0, q, by ring, by omega, fun k => (hE k).trans (Nat.le_add_right _ _)⟩
    set j := n + 1 - W.natDegree
    set q' := q - Polynomial.C (q.coeff (n + 1)) * (Polynomial.X ^ j * W) with hq'
    have hc : ∀ k, q'.coeff k = q.coeff k - q.coeff (n + 1) * (if j ≤ k then W.coeff (k - j) else 0) := by
      intro k
      rw [hq', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have aux_sym_8921 : q'.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hc N]
      simp only [show j ≤ N by omega, ↓reduceIte]
      rcases Nat.lt_or_ge (n + 1) N with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < N),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < N - j)]
        ring
      · have hN' : N = n + 1 := by omega
        subst hN'
        rw [show n + 1 - j = W.natDegree by omega, hW.coeff_natDegree]
        ring
    have h_step_42058 : ∀ k, (q'.coeff k).totalDegree ≤ E + D := by
      intro k
      rw [hc k]
      refine (totalDegree_sub _ _).trans (max_le ((hE k).trans (Nat.le_add_right _ _)) ?_)
      refine (totalDegree_mul _ _).trans (Nat.add_le_add (hE _) ?_)
      split_ifs
      · exact hD _
      · simp
    obtain ⟨t, r, hqr, hr, hrk⟩ := ih (E + D) q' aux_sym_8921 h_step_42058
    refine ⟨t + Polynomial.C (q.coeff (n + 1)) * Polynomial.X ^ j, r, ?_, hr, fun k => ?_⟩
    · linear_combination hqr - hq'
    · calc (r.coeff k).totalDegree ≤ E + D + D * n := hrk k
        _ = E + D * (n + 1) := by ring

def auxDef_8252 (g : ℕ) : ℕ := g + g * (2 * g) + 1

section Frame
open AuxNs3636
variable {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)
  (𝓜 : AuxNs400 γ s Φ B) {g : ℕ} (hg : AuxNs4843 g 𝓜) {I : Ideal (MvPolynomial γ ℤ)} (h_step_36310 : mvpolyPolyIdealDef_4 𝓜 I)
  (hc : AuxNs1139 I c)
include hg h_step_36310 hc

theorem aux_decl_225 (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ auxDef_8252 g) ∧
      aeval (fun i => AuxNs3636.gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * AuxNs3636.gen c 𝓜 x * aux_sym_153 c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => AuxNs3636.gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * aux_sym_153 c 𝓜 ^ (b : ℕ) := by
  obtain ⟨-, -, ⟨h_step_2235, h_step_16388⟩, h_step_16731, -⟩ := hg
  have hq : (𝓜.el x * Polynomial.X ^ (a : ℕ)).natDegree ≤ 2 * g := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (h_step_16731 x).1
    have h2 : (Polynomial.X ^ (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)).natDegree ≤ g :=
      (Polynomial.natDegree_X_pow_le _).trans (by omega)
    omega
  have hE : ∀ k, ((𝓜.el x * Polynomial.X ^ (a : ℕ)).coeff k).totalDegree ≤ g := by
    intro k
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((h_step_16731 x).2 _).1
    · simp
  obtain ⟨t, r, hqr, hr, hrk⟩ := aux_lem_11190 𝓜.W 𝓜.monic.1 g (fun k => (h_step_16388 k).1) (2 * g) g _ hq hE
  refine ⟨fun b => aux_sym_7549 c (r.coeff b), fun b => (mvpoly_le_lem_138 c _).trans ?_, ?_⟩
  · exact (hrk b).trans (by unfold auxDef_8252; omega)
  · simp only [den, aeval_eq_of_mvpoly_lem_176 c 𝓜 h_step_36310 hc]
    have h1 : (𝓜.el x).eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜) * aux_sym_153 c 𝓜 ^ (a : ℕ) =
        (𝓜.el x * Polynomial.X ^ (a : ℕ)).eval₂ (aux_decl_158 c 𝓜) (aux_sym_153 c 𝓜) := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [eval_eq_lem_66, h1, hqr, Polynomial.eval₂_add, Polynomial.eval₂_mul, eval_eq_zero_lem_8, zero_mul, zero_add,
      Polynomial.eval₂_eq_sum_range' (aux_decl_158 c 𝓜) (Nat.lt_succ_of_le hr), Finset.sum_range]

def mvpolyPolyDef_19 : AuxNs6115 Λ (AuxStruct9 c 𝓜) s (auxDef_8252 g) 𝓜.W.natDegree Φ B :=
  { AuxNs3636.mvpolyPolyDef_19 c 𝓜 h_step_36310 hc with
    deg := fun β => by
      have h1 := mvpoly_le_lem_138 c (𝓜.P β)
      have h2 := hg.2.2.2.2 β
      have h3 := h2.1
      show (aux_sym_7549 c (𝓜.P β)).totalDegree < auxDef_8252 g
      unfold auxDef_8252
      omega
    mvpoly_aeval_fld := by
      refine ⟨(AuxNs3636.mvpolyPolyDef_19 c 𝓜 h_step_36310 hc).mvpoly_aeval_fld.1, ?_⟩
      have h1 := mvpoly_le_lem_138 c 𝓜.dl
      have h2 := hg.2.1.1
      show (aux_sym_7549 c 𝓜.dl).totalDegree ≤ auxDef_8252 g
      unfold auxDef_8252
      omega
    table := aux_decl_225 c 𝓜 hg h_step_36310 hc }

theorem aux_lem_85 : ringHomAlgHomDef_45 𝓜 c (mvpolyPolyDef_19 c 𝓜 hg h_step_36310 hc) :=
  AuxNs3636.aux_lem_85 c 𝓜 h_step_36310 hc

end Frame

theorem aux_le_lem_6438 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : auxDef_8252 g + g ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold auxDef_8252
  rcases Nat.eq_zero_or_pos g with h | h
  · subst h; norm_num
  · have h3 : (g + 2) ^ 3 = (g + 2) * (g + 2) * (g + 2) := by ring
    calc g + g * (2 * g) + 1 + g ≤ (g + 2) ^ 3 := by rw [h3]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  have aux_sym_8526 : id ≤ G := fun x =>
    ((by omega : x ≤ x + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.1.2 x)
  rw [show 99 = 98 + 1 from rfl, Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le aux_sym_8526 98 (G b)

end AuxNs1894

open AuxNs1894 in
theorem aux_lem_33478 : AuxNs1894 := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 g hg
  refine ⟨auxDef_8252 g, 𝓜.W.natDegree, ?_, fun I h_step_36310 Λ _ c hc => ?_⟩
  · have h1 := aux_le_lem_6438 hG.1 g
    have h2 := aux_le_lem_5447 hG g
    have h3 := hg.2.2.1.1
    omega
  · exact ⟨AuxNs3636.AuxStruct9 c 𝓜, inferInstance, inferInstance, mvpolyPolyDef_19 c 𝓜 hg h_step_36310 hc, aux_lem_85 c 𝓜 hg h_step_36310 hc⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
