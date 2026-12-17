import Proofs.WittVector.WittMvpolyMatrix38
import Proofs.Computability.Computable5

noncomputable section
namespace aux_sym_5167.E.AuxNs306.aux_sym_8188
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.E.AuxNs306

section aux_sym_5050
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_13606 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    aux_sym_2528 p dep K (X l) = X (aux_sym_9444.aux_decl_417 h0 l) ^ p ^ (dep l - 1) := by
  rw [aux_sym_2528, aeval_X, ← aux_sym_9444.coeff_lem_88 (p := p) (aux_sym_9444.aux_decl_417 h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem mvpoly_ne_zero_lem_28 (h1 : ∀ l, dep l = 1) {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ aux_sym_2528 p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := aux_sym_9444.aux_lem_25906 (aux_eq_lem_13606 (p := p) h0) (R := Q) fun b _ =>
    aux_sym_9444.aux_lem_18408 (fun l l' hl => congrArg (fun w : aux_sym_384 dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have aux_sym_8036 : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have aux_sym_8921 : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← aux_sym_9444.finsupp_lem_33 (p := p) h0]
    exact aux_iff_lem_956.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 aux_sym_8036
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, aux_sym_8036, fun b hb => ?_, aux_sym_8921 a ha, hh⟩
  exact_mod_cast (aux_sym_8921 b (mem_support_iff.2 hb)).trans (aux_sym_8921 a ha).symm

private theorem aux_lem_33034 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : AuxStruct4 K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : AuxStruct4 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleDef_85 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ algHomDef_111 p dep _ K Q' ∈ aux_sym_7393 p 2 Q := by
  let y : aux_sym_384 dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_step_24658, hle₁, h_step_41229, hs₁⟩ := aux_ne_zero_lem_655 hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := aux_ne_zero_lem_779 hy hy0 hQ₁ h_step_24658 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := aux_sym_9444.aux_le_lem_6028 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact aux_le_lem_845 h_step_41229 hD'

end aux_sym_5050

theorem aux_lem_32418 : auxDef_11722 := by
  unfold auxDef_11722
  intro S
  induction S with
  | zero =>
    intro N₁
    show mvpolyPrimeSumDef_6 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_28 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_step_36383.trans_le hN), aux_sym_9444.aux_sym_8657 (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [aux_eq_lem_14536]
    have hκ := ih (aux_sym_3303 N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_28 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (h_step_36383.trans_le hN)), aux_sym_9444.aux_sym_8657 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have aux_sym_7560 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := aux_lem_33034 aux_sym_7560 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h_step_51736, hS'⟩ := aux_sym_9444.sum_le_lem_215 h0 aux_sym_7560 hS
    obtain ⟨h, δ, hh, hδ, h_step_22942, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h_step_51736 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right h_step_22942, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← eq_of_mvpoly_lem_255 hle h_step_51736 h, h2]
    exact aux_le_lem_845 hD (aux_mem_lem_2607 hle hb)

theorem aux_lem_15992 : auxDef_3448 := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := aux_ne_zero_lem_226 hP hP0
  have h_step_3007 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := aux_sym_6919.1 (aux_le_lem_4791 h1) a ha
    rw [aux_iff_lem_956.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, aux_sym_8602, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (auxDef_2553 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_step_3007
  refine ⟨h, δ, aux_sym_8602, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_le_lem_8 hγ (mem_of_mvpoly_lem_114 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := aux_mem_lem_893 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end aux_sym_5167.E.AuxNs306.aux_sym_8188
