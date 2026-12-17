import Proofs.MvPolynomial.MvpolySubmoduleAlgHom8

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

theorem aux_eq_lem_9038 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p (fun l => ω₁ l + ω₂ l) a = aux_sym_377 p ω₁ a + aux_sym_377 p ω₂ a := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem le_of_finset_lem_97 {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ aux_sym_5845 T l := by
  unfold aux_sym_5845; split_ifs <;> norm_num

theorem aux_le_lem_526 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : AuxStruct4 K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ submoduleDef_45 p dep K ω γ) {a : aux_sym_87 dep} (ha : a ∈ Q.support) : aux_sym_377 p ω a ≤ γ := h ha

theorem aux_le_lem_4311 (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]

theorem aux_lem_1400 : primeDef_27 := by
  intro p _ r s l m aux_sym_3628 hr hl h1 h2 h3 h4 h5
  constructor
  · rw [aux_sym_6919]
    intro a ha
    have e1 := aux_le_lem_526 h1 ha
    have e2 := aux_le_lem_526 h2 ha
    have aux_sym_7858 := aux_le_lem_526 h3 ha
    have aux_sym_755 := aux_le_lem_526 h4 ha
    have aux_sym_6595 := aux_le_lem_526 h5 ha
    have hw : ∀ y : AuxStruct24 r, (1 : AuxStruct24 r → ℝ) y ≤
        aux_sym_5845 {AuxStruct24.aux_decl_275} y + aux_sym_5845 {AuxStruct24.aux_sym_3389} y + aux_sym_5845 {AuxStruct24.aux_decl_274} y + aux_sym_5845 {AuxStruct24.aux_sym_246} y +
          aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ) y := by
      intro y
      have n1 := le_of_finset_lem_97 ({AuxStruct24.aux_decl_275} : Finset (AuxStruct24 r)) y
      have aux_sym_6544 := le_of_finset_lem_97 ({AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) y
      have aux_sym_1186 := le_of_finset_lem_97 ({AuxStruct24.aux_decl_274} : Finset (AuxStruct24 r)) y
      have aux_sym_9071 := le_of_finset_lem_97 ({AuxStruct24.aux_sym_246} : Finset (AuxStruct24 r)) y
      have aux_sym_9878 := le_of_finset_lem_97 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ : Finset (AuxStruct24 r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246} : Finset (AuxStruct24 r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : aux_sym_5845 ({AuxStruct24.aux_decl_275} : Finset (AuxStruct24 r)) AuxStruct24.aux_decl_275 = 1 := by simp [aux_sym_5845]
          linarith
        · have : aux_sym_5845 ({AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) AuxStruct24.aux_sym_3389 = 1 := by simp [aux_sym_5845]
          linarith
        · have : aux_sym_5845 ({AuxStruct24.aux_decl_274} : Finset (AuxStruct24 r)) AuxStruct24.aux_decl_274 = 1 := by simp [aux_sym_5845]
          linarith
        · have : aux_sym_5845 ({AuxStruct24.aux_sym_246} : Finset (AuxStruct24 r)) AuxStruct24.aux_sym_246 = 1 := by simp [aux_sym_5845]
          linarith
      · have : aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ : Finset (AuxStruct24 r)) y = 1 := by
          unfold aux_sym_5845; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := aux_lem_31732 (p := p) hw a
    rw [aux_eq_lem_9038, aux_eq_lem_9038, aux_eq_lem_9038, aux_eq_lem_9038] at hm
    have hA := aux_le_lem_4311 r s l (aux_sym_4230 m) hr hl
    have hA' : ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) + ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) + ((aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * aux_sym_4230 m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [aux_sym_6919]
    intro a ha
    have e1 := aux_le_lem_526 h1 ha
    have e2 := aux_le_lem_526 h2 ha
    have hw : ∀ y : AuxStruct24 r, aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) y ≤ aux_sym_5845 {AuxStruct24.aux_decl_275} y + aux_sym_5845 {AuxStruct24.aux_sym_3389} y := by
      intro y
      have n1 := le_of_finset_lem_97 ({AuxStruct24.aux_decl_275} : Finset (AuxStruct24 r)) y
      have aux_sym_6544 := le_of_finset_lem_97 ({AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) y
      by_cases hy : y ∈ ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : aux_sym_5845 ({AuxStruct24.aux_decl_275} : Finset (AuxStruct24 r)) AuxStruct24.aux_decl_275 = 1 := by simp [aux_sym_5845]
          have : aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) AuxStruct24.aux_decl_275 = 1 := by simp [aux_sym_5845]
          linarith
        · have : aux_sym_5845 ({AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) AuxStruct24.aux_sym_3389 = 1 := by simp [aux_sym_5845]
          have : aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) AuxStruct24.aux_sym_3389 = 1 := by simp [aux_sym_5845]
          linarith
      · have : aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389} : Finset (AuxStruct24 r)) y = 0 := by
          unfold aux_sym_5845; rw [if_neg hy]
        linarith
    have hm := aux_lem_31732 (p := p) hw a
    rw [aux_eq_lem_9038] at hm
    have hA' : ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) + ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) = ((2 * aux_sym_4230 m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith

end aux_sym_5167.A
