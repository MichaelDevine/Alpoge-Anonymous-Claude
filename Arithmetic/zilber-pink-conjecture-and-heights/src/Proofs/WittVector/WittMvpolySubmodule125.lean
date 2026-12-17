module
public import Proofs.MvPolynomial.MvpolyPolyMatrix191
import Proofs.WittVector.WittMvpolyIdeal16
import Proofs.MvPolynomial.MvpolySubalgebraPrimeIff2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep h_step_5712 : ι → ℕ} {K : Type}
  [Field K]

variable (p K dep h_step_5712) in
def algHomDef_111 : AuxStruct4 K h_step_5712 →ₐ[K] AuxStruct4 K dep := ev K h_step_5712 (aux_sym_3628.aux_decl_111 (fun l => dep l - h_step_5712 l) (aux_sym_3790 p dep K))

variable (p K dep) in
def aux_sym_2528 : MvPolynomial ι K →ₐ[K] AuxStruct4 K dep := aeval fun l => (aux_sym_3790 p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem aux_mem_lem_2559 {c : ℝ} {Q R : AuxStruct4 K dep} (h : R ∈ aux_sym_7393 p c Q) (I : aux_sym_87 dep) :
    D p K I R ∈ aux_sym_7393 p (c + aux_sym_377 p 1 I) Q :=
  aux_sym_9444.aux_mem_lem_2395 h I

theorem aux_le_lem_845 {c c' : ℝ} {Q R : AuxStruct4 K dep} (h : R ∈ aux_sym_7393 p c Q) : aux_sym_7393 p c' R ≤ aux_sym_7393 p (c + c') Q :=
  Ideal.span_le.2 fun _ ⟨I, hI, hx⟩ => hx ▸ aux_sym_9444.aux_le_lem_5763 (by linarith) Q (aux_mem_lem_2559 h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_16343 [CharP K p] (h : ∀ l, h_step_5712 l ≤ dep l) (v : aux_sym_384 h_step_5712) :
    algHomDef_111 p dep h_step_5712 K (X v) = X (aux_sym_9444.aux_sym_362 h v) ^ p ^ (dep v.1.1 - h_step_5712 v.1.1) := by
  rw [algHomDef_111, aux_lem_23598, aux_sym_3628.aux_decl_111, WittVector.iterate_frobenius_coeff]
  exact congrArg (· ^ _) (aux_sym_9444.coeff_lem_88 (p := p) (aux_sym_9444.aux_sym_362 h v))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_13606 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    aux_sym_2528 p dep K (X l) = X (aux_sym_9444.aux_decl_417 h0 l) ^ p ^ (dep l - 1) := by
  rw [aux_sym_2528, aeval_X]
  exact congrArg (· ^ _) (aux_sym_9444.coeff_lem_88 (p := p) (aux_sym_9444.aux_decl_417 h0 l))

theorem aux_mem_lem_2607 [CharP K p] (h : ∀ l, h_step_5712 l ≤ dep l) {c : ℝ} {Q R : AuxStruct4 K h_step_5712}
    (hR : R ∈ aux_sym_7393 p c Q) : algHomDef_111 p dep h_step_5712 K R ∈ aux_sym_7393 p c (algHomDef_111 p dep h_step_5712 K Q) :=
  aux_sym_9444.aux_mem_lem_2587 (aux_eq_lem_16343 h) hR

theorem eq_of_mvpoly_lem_255 [CharP K p] (h : ∀ l, h_step_5712 l ≤ dep l) (h0 : ∀ l, 1 ≤ h_step_5712 l)
    (f : MvPolynomial ι K) : algHomDef_111 p dep h_step_5712 K (aux_sym_2528 p h_step_5712 K f) = aux_sym_2528 p dep K f := by
  show ((algHomDef_111 p dep h_step_5712 K).comp (aux_sym_2528 p h_step_5712 K)) f = aux_sym_2528 p dep K f
  refine AlgHom.congr_fun (algHom_ext fun l => ?_) f
  rw [AlgHom.comp_apply, aux_eq_lem_13606 h0, map_pow, aux_eq_lem_16343 h, aux_eq_lem_13606 fun l => (h0 l).trans (h l), ← pow_mul,
    ← pow_add]
  congr 2
  exact tsub_add_tsub_cancel (h l) (h0 l)

theorem mem_of_mvpoly_lem_114 (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    aux_sym_2528 p dep K f ∈ submoduleDef_85 p dep K 1 δ := by
  rw [aux_iff_lem_956]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := aux_sym_9444.aux_lem_6521 (aux_eq_lem_13606 h0) hb
  rw [aux_sym_9444.finsupp_lem_33 h0, hf (mem_support_iff.1 ha)]

theorem aux_ne_zero_lem_779 [CharP K p] [Infinite K] {y : aux_sym_384 dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0) {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDef_85 p dep K 1 γ)
    (hs : Q ∈ supported K {u : aux_sym_384 dep | u ≠ y}) :
    ∃ (Q' : AuxStruct4 K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleDef_85 p _ K 1 γ' ∧
      γ' ≤ γ ∧ algHomDef_111 p dep _ K Q' ∈ aux_sym_7393 p 1 Q := by
  obtain ⟨R, γ', hR, h_step_43714, hγ', aux_sym_6679, hRs, h_step_12408⟩ := aux_sym_9444.mvpoly_ne_zero_lem_25 hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    rw [Function.update_apply]; split_ifs with hl <;> (try subst hl) <;> omega
  have hwy : ∀ w : aux_sym_384 dep, w.1.1 = y.1.1 → y.1.2 ≤ w.1.2 → w = y := fun w hl hj =>
    Subtype.ext (Prod.ext hl (by have hw := w.2; rw [hl] at hw; omega))
  obtain ⟨Q', hQ', hQR⟩ := aux_sym_9444.aux_eq_lem_5312 (aux_eq_lem_16343 hle) h_step_43714
    (fun b hb w hw => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self] at hw
        rw [hwy w hl hw]
        exact aux_sym_9444.aux_iff_lem_588.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        exact absurd w.2 (not_lt.2 hw))
    (fun b hb w => by
      rcases eq_or_ne w.1.1 y.1.1 with hl | hl
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact aux_sym_9444.of_mvpoly_lem_396 (h_step_12408 w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  exact ⟨Q', γ', fun h0 => hR (hQR.symm.trans (h0 ▸ map_zero _)), hQ', hγ', hQR ▸ aux_sym_6679⟩

omit [DecidableEq ι] in
private theorem mvpoly_ne_zero_lem_28 (h1 : ∀ l, dep l = 1) {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      aux_sym_2528 p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  have hbot : ∀ w : aux_sym_384 dep, aux_sym_9444.aux_decl_417 h0 w.1.1 = w := fun w => by
    have hw := w.2
    rw [h1] at hw
    exact Subtype.ext (Prod.ext rfl (show 0 = w.1.2 by omega))
  obtain ⟨h, hh, hs⟩ := aux_sym_9444.aux_lem_25906 (aux_eq_lem_13606 (p := p) h0) (R := Q) fun b _ =>
    aux_sym_9444.aux_lem_18408 (fun l l' e => congrArg (fun w : aux_sym_384 dep => w.1.1) e)
      (fun w hw => (hw ⟨w.1.1, hbot w⟩).elim) fun l => by simp [h1]
  have aux_sym_8036 : h ≠ 0 := fun e => hQ (hh.symm.trans (e ▸ map_zero _))
  have aux_sym_8921 : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha =>
    (aux_sym_9444.finsupp_lem_33 (p := p) h0 a).symm.trans (aux_iff_lem_956.1 hγ _ (hs a ha))
  obtain ⟨a, ha⟩ := support_nonempty.2 aux_sym_8036
  exact ⟨h, _, aux_sym_8036, fun b hb => Nat.cast_injective ((aux_sym_8921 b (mem_support_iff.2 hb)).trans
    (aux_sym_8921 a ha).symm), aux_sym_8921 a ha, hh⟩

private theorem aux_lem_33034 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : AuxStruct4 K dep} {γ : ℝ}
    {N₁ : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ submoduleDef_85 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : AuxStruct4 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ submoduleDef_85 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ algHomDef_111 p dep _ K Q' ∈ aux_sym_7393 p 2 Q := by
  let y : aux_sym_384 dep := ⟨(l, dep l - 1), by show dep l - 1 < dep l; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by show dep l - 1 + 1 = dep l; omega
  have hy0 : y.1.2 ≠ 0 := by show dep l - 1 ≠ 0; omega
  obtain ⟨Q₁, γ₁, hQ₁, h_step_24658, hle₁, h_step_41229, hs₁⟩ :=
    aux_ne_zero_lem_655 hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := aux_ne_zero_lem_779 hy hy0 hQ₁ h_step_24658 hs₁
  have hsq : (γ + 1) * γ ≤ ((N₁ : ℝ) + 1) * N₁ :=
    mul_le_mul (by linarith) hN (aux_sym_9444.aux_le_lem_6028 hQ hγ) (by positivity)
  refine ⟨Q', γ', hQ', hγ', by push_cast; linarith, ?_⟩
  exact (by norm_num : (1 : ℝ) + 1 = 2) ▸ aux_le_lem_845 h_step_41229 hD'

theorem mvpoly_prime_ne_zero_lem (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : AuxStruct4 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ submoduleDef_85 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        aux_sym_2528 p dep K h ∈ aux_sym_7393 p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hS) l (Finset.mem_univ l)
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_28 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, by exact_mod_cast h_step_36383.trans_le hN, aux_sym_9444.aux_sym_8657 (by norm_num) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_step_36383, rfl⟩ := mvpoly_ne_zero_lem_28 h1 hQ hγ
      refine ⟨h, δ, hh, hδ, le_max_of_le_left ?_, aux_sym_9444.aux_sym_8657 (by positivity) _⟩
      exact_mod_cast h_step_36383.trans_le hN
    push_neg at h1
    obtain ⟨l, hl⟩ := h1
    have aux_sym_7560 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ :=
      aux_lem_33034 aux_sym_7560 hQ hγ hN (lt_of_le_of_lt (le_max_left _ _) hp)
    obtain ⟨hle, h_step_51736, hS'⟩ := aux_sym_9444.sum_le_lem_215 h0 aux_sym_7560 hS
    obtain ⟨h, δ, hh, hδ, h_step_22942, hb⟩ :=
      hκ p (lt_of_le_of_lt (le_max_right _ _) hp) K ι _ Q' γ' h_step_51736 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, h_step_22942.trans (le_max_right _ _), ?_⟩
    have key := aux_le_lem_845 hD (aux_mem_lem_2607 hle hb)
    rw [eq_of_mvpoly_lem_255 hle h_step_51736 h] at key
    convert key using 2; push_cast; ring

theorem submodule_le_lem_8 {c γ δ : ℝ} {Q R : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_85 p dep K 1 γ) (hR : R ∈ submoduleDef_85 p dep K 1 δ)
    (h : R ∈ aux_sym_7393 p c Q) :
    R ∈ Submodule.span K
      {x | ∃ I : aux_sym_87 dep, aux_sym_377 p 1 I ≤ c ∧ ∃ A ∈ submoduleDef_45 p dep K 1 δ, x = D p K I Q * A} := by
  simpa only [mul_one, aux_sym_9444.aux_lem_27408 hR] using aux_sym_9444.submodule_lem_16 (δ := δ) hQ h 1

end aux_sym_4249.AuxNs4096.aux_sym_9450
