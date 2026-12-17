import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 AuxNs163)

namespace AuxNs2765

variable {A : AuxStruct6} {n : ℕ}

theorem aux_sym_6756 {S : AuxNs218 A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → auxDef_263}
    {p p' : ℝ} (h : S.AuxStruct302 Z p) (hp : p ≤ p') : S.AuxStruct302 Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem le_of_finset_lem_55 {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ finsetCardDef x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold finsetCardDef
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem finset_eq_lem_28 {r : ℕ} (x : ℝ) : finsetCardDef x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [finsetCardDef]

theorem card_eq_lem_2 (K : aux_sym_190 A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem exp_le_lem_90 {K : aux_sym_190 A n} (h : K.AuxNs2514) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.aux_sym_8911 - K.aux_sym_10236)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.aux_le_lem_2126 (i := 60) (j := 80) (by norm_num), h.aux_lt_lem_883 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) * 4 = 8 * c * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by ring
    _ ≤ K.π := h.aux_sym_10912.2

theorem exp_le_lem_294 {K : aux_sym_190 A n} (h : K.AuxNs2514) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.aux_sym_10236) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.aux_sym_8911 := mul_nonneg (Nat.cast_nonneg n) h.aux_sym_9445.2.1
  have he : Real.exp (-K.aux_sym_10236) ≤ Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.aux_sym_10236)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.aux_le_lem_2126 (i := 35) (j := 80) (by norm_num), h.aux_lt_lem_883 35]
  rw [le_div_iff₀ (h.aux_lt_lem_883 20)]
  calc 2 * c * Real.exp (-K.aux_sym_10236) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) * (K.Q : ℝ) ^ 20 := by
          have := h.aux_lt_lem_883 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) := by ring
    _ ≤ K.π := h.aux_sym_10912.2

theorem aux_le_lem_466 {K : aux_sym_190 A n} (h : K.AuxNs2514) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.aux_sym_10912.1.le (by norm_num)
    (by linarith [h.aux_le_lem_2126 (i := 0) (j := 20) (by norm_num)])

end AuxNs2765

open AuxNs2765 in
theorem aux_lem_6012 : auxDef_2386 := by
  intro hB A n K hK
  have aux_sym_9871 : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → auxDef_263) (z : 𝒜 → ℝ) (i : ℕ),
      AuxNs6477 Z z 0 → (∀ α, K.aux_sym_10236 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.AuxStruct302 Z (i * K.π) ∧ K.S.AuxStruct302 Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i aux_sym_5944 hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := aux_sym_6756 ((hB Z z K.aux_sym_10236 aux_sym_5944).1 K.S hz) (exp_le_lem_90 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨aux_sym_6756 h4 ?_, h4⟩
    nlinarith [hK.aux_sym_10912.1]
  refine ⟨aux_sym_9871, ?_⟩
  intro σ _ _ Z z aux_sym_5944 hσ
  have hx := hK.aux_sym_9445.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_eq_lem_2]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (aux_sym_9871 Z (K.aux_decl_311 z) i aux_sym_5944 (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (le_of_finset_lem_55 hx l.2))
  · rw [card_eq_lem_2]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.fld_374]) (by norm_num)))
  · intro α γ u hαγ hu
    have h_step_32633 : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have aux_sym_6647 : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have aux_sym_7917 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.aux_decl_311 z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.aux_decl_311 z l - K.aux_sym_10236) := by
      intro v aux_sym_6589 l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := aux_sym_6589 (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.aux_decl_311 z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.aux_sym_10236) * Real.exp (finsetCardDef K.x l.2 - K.aux_sym_10236) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [aux_sym_190.aux_decl_311]; ring
          _ ≤ Real.exp (z α) * Real.exp (finsetCardDef K.x l.2 - K.aux_sym_10236) := by gcongr
          _ = Real.exp (K.aux_decl_311 z l - K.aux_sym_10236) := by
              rw [← Real.exp_add]; congr 1; simp only [aux_sym_190.aux_decl_311, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.aux_decl_311 z) K.aux_sym_10236 aux_sym_5944).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) h_step_32633 aux_sym_6647 aux_sym_7917
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        aux_sym_805 (auxDef_2226 α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [aux_sym_805, auxDef_2226]
      · simp [aux_sym_805, auxDef_2226, hl]
    rw [he] at hg
    exact hg.trans (exp_le_lem_294 hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have h_step_32633 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have aux_sym_7917 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.aux_decl_311 z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.aux_decl_311 z l - K.aux_sym_10236) := by
      intro v aux_sym_6589 l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := aux_sym_6589 (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : finsetCardDef K.x (∅ : K.C) ≤ 2 * K.x * K.r + finsetCardDef K.x l.2 := by
          rw [finset_eq_lem_28]; linarith [le_of_finset_lem_55 hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.aux_decl_311 z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.aux_sym_10236 +
                (finsetCardDef K.x l.2 - K.aux_sym_10236)) := by
              gcongr; simp only [aux_sym_190.aux_decl_311]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.aux_sym_10236) *
                Real.exp (finsetCardDef K.x l.2 - K.aux_sym_10236) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (finsetCardDef K.x l.2 - K.aux_sym_10236) := by gcongr
          _ = Real.exp (K.aux_decl_311 z l - K.aux_sym_10236) := by
              rw [← Real.exp_add]; congr 1; simp only [aux_sym_190.aux_decl_311, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.aux_decl_311 z) K.aux_sym_10236 aux_sym_5944).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) h_step_32633
      (fun v l hl => hnone v l hl) aux_sym_7917
    exact ⟨g, hg.trans ((exp_le_lem_294 hK hcard).trans (aux_le_lem_466 hK))⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
