module
public import Proofs.WittVector.WittMvpolyIdeal9
import Proofs.WittVector.WittMvpolySubmodule34
import Proofs.WittVector.WittMvpolyIdeal3

@[expose] public section

namespace aux_sym_5167.AuxNs191
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem aux_lem_25201 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    aux_sym_2528 p dep K (X l) = X (aux_sym_9444.aux_decl_417 h0 l) ^ p ^ (dep l - 1) := by
  rw [aux_sym_2528, aeval_X, ← aux_sym_9444.coeff_lem_88 (p := p) (aux_sym_9444.aux_decl_417 h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem mvpoly_ne_zero_lem_22 (h1 : ∀ l, dep l = 1) {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ aux_sym_2528 p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := aux_sym_9444.aux_lem_25906 (aux_lem_25201 (p := p) h0) (R := Q) fun b _ =>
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

private theorem aux_ne_zero_lem_787 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : AuxStruct4 K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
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

private theorem aux_le_lem_9484 (S N : ℕ) : N ≤ aux_decl_936 S N :=
  (Nat.le_succ N).trans (Nat.le_self_pow (by positivity) _)

private theorem aux_le_lem_4172 (S N : ℕ) : aux_decl_936 S ((N + 1) * N) ≤ aux_decl_936 (S + 1) N := by
  unfold aux_decl_936
  rw [pow_succ', pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [sq, mul_add_one]
  exact Nat.add_le_add_left (Nat.le_add_left 1 N) _

theorem aux_lem_17694 : mvpolyPrimeSumDef := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_22 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (h_step_36383.trans_le hN)).trans (aux_le_lem_9484 _ _),
      aux_sym_9444.aux_sym_8657 (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_22 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, (Nat.cast_le.1 (h_step_36383.trans_le hN)).trans (aux_le_lem_9484 _ _),
        aux_sym_9444.aux_sym_8657 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have aux_sym_7560 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      aux_ne_zero_lem_787 aux_sym_7560 hQ hγ hN ((aux_le_lem_9484 _ _).trans_lt hp)
    obtain ⟨hle, h_step_51736, hS'⟩ := aux_sym_9444.sum_le_lem_215 h0 aux_sym_7560 hS
    obtain ⟨h, δ, hh, hδ, h_step_22942, hb⟩ :=
      ih ((N₁ + 1) * N₁) p ((aux_le_lem_4172 S N₁).trans_lt hp) K ι _ Q' γ' h_step_51736 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, h_step_22942.trans (aux_le_lem_4172 S N₁), ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← eq_of_mvpoly_lem_255 hle h_step_51736 h, h2]
    exact aux_le_lem_845 hD (aux_mem_lem_2607 hle hb)

end aux_sym_5167.AuxNs191
