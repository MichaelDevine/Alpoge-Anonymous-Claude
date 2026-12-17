import Proofs.Matrix.MatrixComplexFinset12
import Proofs.General.AuxModule13
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace aux_sym_1701.aux_sym_9779

open Complex ComplexConjugate NumberField AuxNs1944 AuxNs372 AuxNs2092 AuxNs2092.K
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : aux_sym_4014 →+* ℂ}

open aux_sym_6445 MatrixComplexNs17 Matrix in
theorem aux_sym_216 {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : V n → ℂ} (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω') (hm : Even m) (hF : aux_sym_8435 Ω 1 F) (hF' : aux_sym_8435 Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, aux_sym_79 1 ((m : ℝ) • aux_sym_5846 l) F = F) (hl' : ∀ l, aux_sym_79 1 ((m : ℝ) • aux_sym_5846 l) F' = F')
    (T : V n →ₗ[ℝ] V n) (Λ : AddSubgroup (V n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (aux_sym_5846 l) = aux_sym_5846 (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (aux_sym_5846 l) = (m : ℝ) • aux_sym_5846 l' → ∃ l'', aux_sym_5846 l = (m : ℝ) • aux_sym_5846 l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (T a) (T b)))
    (h₅ : ∀ l, aux_sym_5846 l ∈ Λ) (h₆ : ∀ b : aux_sym_6119 n m, aux_sym_283 b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (aux_sym_4578 Ω a) = d * aux_sym_4578 Ω' (T a) := by
  have k : (Fintype.card (aux_sym_6119 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((complex_card_eq_lem_9 (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := aux_sym_5281 h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := aux_sym_9272 b
  have hu' : (m : ℝ) • T (aux_sym_283 b) = aux_sym_5846 (u + (2 : ℤ) • U u) := by rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := aux_eq_lem_4855 h' hm hF' hl' hu'
  choose r hr using fun c : aux_sym_6119 n m => aux_sym_27 (m := m) (up c + (2 : ℤ) • U (up c))
  choose w hw using fun c => hr c 0
  simp only [show up (0 : aux_sym_6119 n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (up c + (-1 : ℤ) • up c') (w c + (-1 : ℤ) • w c') (by
      rw [aux_lem_8507, aux_eq_lem_10001, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [aux_lem_8507, aux_eq_lem_10001]
      push_cast
      module)
    rw [← Int.cast_natCast, ← aux_eq_lem_10001] at hl
    exact aux_lem_5275 (l := l) (by rw [← aux_injective_lem_368 hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (aux_sym_4578 Ω a) = c * c₁ * aux_sym_4578 Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - aux_sym_283 b))
    have e' := congrFun hc' (T (a - aux_sym_283 b))
    rw [MatrixComplexNs17.Q, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => ex (-2 * sym (T (aux_sym_283 b)) (aux_sym_5846 (up c))) • S (up c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ => (MatrixComplexNs17.aux_sym_5201 hm hl' hu' (up (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [P, S, aux_sym_79, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (aux_ne_zero_lem_866 (sym (T (aux_sym_283 b)) (T (a - aux_sym_283 b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (up l))
    rw [map_neg, map_add, aux_eq_lem_16444, aux_eq_lem_16444, aux_eq_lem_12285, aux_eq_lem_12285, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), aux_lem_5761, map_zpow₀, map_neg,
      map_one, ← aux_lem_5761, eq_of_complex_lem_13 (s := ((up l + (2 : ℤ) • U (up l)).1 ⬝ᵥ
        (up l + (2 : ℤ) • U (up l)).2 : ℤ)) (t := ((up l).1 ⬝ᵥ (up l).2 : ℤ))
        ((up l).1 ⬝ᵥ (U (up l)).2 + (U (up l)).1 ⬝ᵥ (up l).2 + 2 * ((U (up l)).1 ⬝ᵥ (U (up l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end aux_sym_1701.aux_sym_9779
