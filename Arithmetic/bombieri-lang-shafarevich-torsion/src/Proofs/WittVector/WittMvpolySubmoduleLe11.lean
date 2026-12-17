import Proofs.WittVector.WittMvpolyMatrix4

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs4852

private lemma le_of_submodule_lem_27 {K S : Type} [Field K] [CommRing S] [Algebra K S] {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma le_of_witt_prime_lem (hS : aux_sym_280.wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    submoduleDef_114 p K n w a * submoduleDef_114 p K n w b ≤ submoduleDef_114 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma le_of_witt_submodule_lem (hS : aux_sym_280.wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * submoduleDef_114 p K n w a * submoduleDef_114 p K n w b ≤ A * submoduleDef_114 p K n w c := by
  rw [mul_assoc]
  exact le_of_submodule_lem_27 le_rfl ((le_of_witt_prime_lem hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma le_of_witt_submodule_lem_4 (hS : aux_sym_280.wittPrimeDef_11) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * submoduleDef_114 p K n w a ⊔ R ≤ (A ⊔ R) * submoduleDef_114 p K n w a := by
  refine sup_le (le_of_submodule_lem_27 le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx) ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma of_witt_lem_48 (hS : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : AuxNs1362 p K n w c a) (hc : c ≤ c') : AuxNs1362 p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma aux_le_lem_5462 {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤ a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma aux_le_lem_10586 {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a) (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := aux_le_lem_5462 ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end AuxNs4852

open AuxNs4852 in
theorem aux_lem_31449 : AuxNs4852 := by
  intro hS hU hW hTop hCS h_step_10328 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc hΓ hk h_step_16022
    hj₁ h_step_25307
  set R := wittMvpolySubmoduleDef_19 p m k ρ z
  set J := submoduleDef_114 p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have h_step_48230 : ∀ I' : aux_sym_87 fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, aux_sym_8248 p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (aux_sym_6637 p m z.x (P.aux_sym_900 z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := h_step_10328 p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (h_step_25307 (j + 1) (by omega) (by omega)) I' hI' hn
      exact le_of_submodule_lem_27 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have h_step_36960 : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [h_step_36960, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk h_step_16022 hI' hn
      have hcs : P.aux_sym_900 z (j : ℕ) = P.aux_sym_900 z s := by rw [h_step_36960]
      rw [hcs]
      have h' := le_of_submodule_lem_27 (le_of_witt_submodule_lem_4 hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine le_of_witt_submodule_lem hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ aux_sym_8248 p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ submoduleDef_45 p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) := hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, aux_sym_8248 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.aux_sym_1567.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, AuxNs1362 p K (m + 1) w (g : ℝ) (P.aux_sym_288 z j l a) := by
      intro l a
      unfold aux_sym_3711.aux_sym_288
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact of_witt_lem_48 hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact of_witt_lem_48 hS h (by positivity)
    have hcols : ∀ l a, AuxNs1362 p K (m + 1) w ((g + g : ℕ) : ℝ) (P.aux_sym_900 z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have h_step_27836 : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.aux_sym_7090
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x
      (P.aux_sym_900 z j) w _ I i (by omega) (by have := hc.size; have := hc.fld_477; omega) h_step_27836 hQ hc.aux_sym_3509
      hcols h_step_16022 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := le_of_submodule_lem_27 (le_of_submodule_lem_27 (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine le_of_witt_submodule_lem hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have h_step_24382 := hc.degree_lt
    exact_mod_cast aux_le_lem_10586 ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := aux_le_lem_5462 ha4 hba
      refine Submodule.mem_sup_right (le_of_submodule_lem_27 le_rfl (hmono ?_) (h_step_48230 I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have h_step_44622 : AuxNs1402 p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        le_of_submodule_lem_27 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (h_step_16022 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk h_step_44622 h_step_48230 hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.aux_sym_201 z (some j) f)).1
      have hb := aux_le_lem_5462 ha4 hba
      refine sup_le_sup (le_of_submodule_lem_27 le_rfl (hE ?_)) (le_of_witt_submodule_lem hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end aux_sym_5167.AuxNs1036
