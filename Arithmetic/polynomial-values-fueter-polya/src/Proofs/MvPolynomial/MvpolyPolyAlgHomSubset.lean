module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial
open scoped Polynomial

namespace MvpolyPolyNs61

lemma aux_subset_lem_154 {lam : ℚ} {κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    AuxNs6656 lam κ c ⊆ AuxNs6656 lam κ₁ c₁ := by
  rintro z ⟨h1, h2, h3⟩
  have aux_sym_6589 : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg aux_sym_6589.le _)), by linarith⟩

lemma aux_subset_lem_190 {lam : ℚ} {a κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    auxDef_6577 lam a κ c ⊆ auxDef_6577 lam a κ₁ c₁ := by
  rintro z ⟨h1, h2⟩
  have aux_sym_6589 : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg aux_sym_6589.le _)), by linarith⟩

lemma aux_lem_496 {lam h_step_53604 : ℚ} {κ c : ℝ} (hl : h_step_53604 ≤ lam) (hκ : 0 ≤ κ) (hc : 1 ≤ c) :
    AuxNs6656 h_step_53604 κ c ⊆ AuxNs6656 lam κ c := by
  rintro z ⟨h1, h2, h3⟩
  have aux_sym_6589 : 1 ≤ (z.2 : ℝ) := by linarith
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hκ), h3⟩
  exact Real.rpow_le_rpow_of_exponent_le aux_sym_6589 (by exact_mod_cast hl)

lemma aux_sym_5501 {lam h_step_53604 : ℚ} {S : Set (ℚ × ℚ)} (hl : h_step_53604 ≤ lam) (h : AuxNs3832 (AuxNs6656 lam) (· ⊆ S)) :
    AuxNs3832 (AuxNs6656 h_step_53604) (· ⊆ S) := by
  obtain ⟨κ, c, hκ, hc, hS⟩ := h
  refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
  exact (aux_lem_496 hl hκ.le (le_max_right _ _)).trans
    ((aux_subset_lem_154 le_rfl (le_max_left _ _) hc.le).trans hS)

lemma aux_le_lem_9105 {d : ℝ} (hd : 0 < d) (X : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ v : ℝ, c ≤ v → X ≤ v ^ d := by
  refine ⟨max 1 (max X 0 ^ d⁻¹), le_max_left _ _, fun v aux_sym_6589 => ?_⟩
  have h0 : 0 ≤ max X 0 ^ d⁻¹ := Real.rpow_nonneg (le_max_right _ _) _
  calc X ≤ max X 0 := le_max_left _ _
    _ = (max X 0 ^ d⁻¹) ^ d := (Real.rpow_inv_rpow (le_max_right _ _) hd.ne').symm
    _ ≤ v ^ d := Real.rpow_le_rpow h0 ((le_max_right _ _).trans aux_sym_6589) hd.le

lemma aux_subset_lem_161 {lam h_step_53604 : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)} (hl : h_step_53604 < lam) (ha : 0 < a)
    (h : AuxNs3832 (AuxNs6656 lam) (· ⊆ S)) : AuxNs3832 (auxDef_6577 h_step_53604 a) (· ⊆ S) := by
  obtain ⟨aux_sym_6518, c₀, h_step_30784, hc₀, hS⟩ := h
  obtain ⟨c₁, hc₁, aux_sym_6589⟩ := aux_le_lem_9105 (d := (lam : ℝ) - h_step_53604) (by
    have : (h_step_53604 : ℝ) < lam := by exact_mod_cast hl
    linarith) (3 * a / (2 * aux_sym_6518))
  refine ⟨a / 2, max c₀ c₁, by positivity, lt_max_of_lt_left hc₀, ?_⟩
  refine Set.Subset.trans ?_ hS
  rintro z ⟨h1, h2⟩
  have h_step_37913 := le_max_left c₀ c₁
  have h_step_24320 := le_max_right c₀ c₁
  have h_step_33717 : 0 < (z.2 : ℝ) := by linarith
  have hp : 0 < (z.2 : ℝ) ^ (h_step_53604 : ℝ) := Real.rpow_pos_of_pos h_step_33717 _
  have hsplit :
      (z.2 : ℝ) ^ (lam : ℝ) = (z.2 : ℝ) ^ (h_step_53604 : ℝ) * (z.2 : ℝ) ^ ((lam : ℝ) - h_step_53604) := by
    rw [← Real.rpow_add h_step_33717]
    congr 1
    ring
  have hX := aux_sym_6589 (z.2 : ℝ) (by linarith)
  have hX' : 3 * a / 2 ≤ aux_sym_6518 * (z.2 : ℝ) ^ ((lam : ℝ) - h_step_53604) := by
    have e : 3 * a / 2 = aux_sym_6518 * (3 * a / (2 * aux_sym_6518)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hX h_step_30784.le
  obtain ⟨h_step_30231, h2b⟩ := abs_le.mp h1
  refine ⟨?_, ?_, by linarith⟩
  · have : (0 : ℝ) < z.1 := by nlinarith
    exact_mod_cast this
  · rw [hsplit]
    nlinarith

abbrev algHomDef_228 : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199 := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

lemma aux_eq_lem_16544 (z : ℚ × ℚ) : aux_sym_3472 algHomDef_228 z = (z.2, z.1) := by
  simp [aux_sym_3472, ev, algHomDef_228, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma aux_lem_4723 {f : aux_sym_3199} {lam : ℚ} {S : Set (ℚ × ℚ)} (aux_sym_6910 : 0 < lam)
    (hS : AuxNs3832 (AuxNs6656 lam) (· ⊆ S)) (hd : f.degreeOf 1 ≤ 1) : auxDef_12235 f S := by
  obtain ⟨κ, c₀, hκ, hc₀, hsub⟩ := hS
  refine ⟨algHomDef_228, 0, ?_, ?_, ?_⟩
  · rw [aux_eq_lem_16544]
    rfl
  · have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    simpa [algHomDef_228, h] using hd
  · intro c hc
    obtain ⟨c₁, hc₁, aux_sym_6589⟩ := aux_le_lem_9105 (d := (lam : ℝ)) (by exact_mod_cast aux_sym_6910) (c / κ)
    refine ⟨(⌈max c₀ c₁⌉₊ : ℚ), fun t ht => hsub ?_⟩
    rw [aux_eq_lem_16544]
    have ht' : max c₀ c₁ < (t : ℝ) := by
      have h1 : max c₀ c₁ ≤ (⌈max c₀ c₁⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈max c₀ c₁⌉₊ : ℚ) : ℝ) < (t : ℝ) := by exact_mod_cast ht
      push_cast at h2
      linarith
    have hX := aux_sym_6589 (t : ℝ) (by linarith [le_max_right c₀ c₁])
    refine ⟨hc, ?_, by linarith [le_max_left c₀ c₁]⟩
    rw [div_le_iff₀ hκ] at hX
    linarith

lemma mem_of_finset_lem_80 (hL : auxDef_6153) {f : aux_sym_3199} (R : Finset ℝ) (T : ℝ → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, auxDef_10555 f (T a)) : auxDef_10555 f {z | ∃ a ∈ R, z ∈ T a} := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine (hL f).1 _ _ ?_ ((hL f).2.2 0).1
    rintro z ⟨a, ha, -⟩
    simp at ha
  | insert a R ha ih =>
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
    rintro z ⟨b, hb, hz⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl hz
    · exact Or.inr ⟨b, hb, hz⟩

lemma of_finset_lem_255 (hL : auxDef_6153) {f : aux_sym_3199} {lam : ℚ} (R : Finset ℝ)
    (h : ∀ a ∈ R, AuxNs3832 (auxDef_6577 lam a) (auxDef_10555 f)) : ∃ aux_sym_6518 c₀ : ℝ, 0 < aux_sym_6518 ∧ 1 ≤ c₀ ∧
      ∀ κ c : ℝ, κ ≤ aux_sym_6518 → c₀ ≤ c → ∀ a ∈ R, auxDef_10555 f (auxDef_6577 lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, le_rfl, fun _ _ _ _ a ha => by simp at ha⟩
  | insert a R ha ih =>
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min κ₁ κ₂, max c₁ c₂, lt_min hκ₁ hκ₂, le_max_of_le_right hc₂, fun κ c hκ hc b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hL f).1 _ _ (aux_subset_lem_190 (hκ.trans (min_le_left _ _))
        ((le_max_left _ _).trans hc) hc₁.le) h₁
    · exact h₂ κ c (hκ.trans (min_le_right _ _)) ((le_max_right _ _).trans hc) b hb

lemma aux_lem_10855 {f : aux_sym_3199} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hd : auxDef_248 f S') :
    auxDef_248 f S := by
  obtain ⟨c, hc, hd⟩ := hd
  exact ⟨c, hc, fun z hz => hd z (h hz)⟩

lemma of_mvpoly_lem_469 (hM : AuxNs2834) {f : aux_sym_3199} {lam : ℚ} {κ c : ℝ} {D : Set (ℚ × ℚ)}
    (h3 : 3 ≤ f.totalDegree) (h1 : 2 ≤ f.degreeOf 1) (h_step_52885 : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (hc : 1 ≤ c) (hD : D ⊆ AuxNs6656 lam κ c) (hdom : auxDef_248 f D) : auxDef_10555 f D := by
  refine hM f D hdom (fun z hz => ⟨(hD hz).1, ?_⟩) h3 h1 ?_
  · have := (hD hz).2.2
    have : (0 : ℝ) < z.2 := by linarith
    exact_mod_cast this
  · rcases h_step_52885 with hl | h0
    · refine Or.inr ⟨(⌈max κ 0⌉₊ : ℚ), fun z hz => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hD hz
      have aux_sym_6589 : 1 ≤ (z.2 : ℝ) := by linarith
      have aux_sym_5406 : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_6589 (show (lam : ℝ) ≤ 1 by exact_mod_cast hl)
      have hκ : max κ 0 ≤ (⌈max κ 0⌉₊ : ℝ) := Nat.le_ceil _
      have key : (z.1 : ℝ) ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := by
        calc (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) := h2
          _ ≤ max κ 0 * (z.2 : ℝ) ^ (lam : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ max κ 0 * z.2 := mul_le_mul_of_nonneg_left aux_sym_5406 (le_max_right _ _)
          _ ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := mul_le_mul_of_nonneg_right hκ (by linarith)
      exact_mod_cast key
    · exact Or.inl h0

def aux_decl_388 (f : aux_sym_3199) (lam μ : ℚ) : Finset ℝ :=
  ((aux_decl_391 f lam μ).map (algebraMap ℚ ℝ)).roots.toFinset.filter (fun a => 0 < a)

lemma aux_mem_lem_1648 {f : aux_sym_3199} {lam μ : ℚ} {a : ℝ} (ha : 0 < a) (hm : 0 < aux_sym_199 f lam μ a) :
    a ∈ aux_decl_388 f lam μ := by
  rw [aux_sym_199, Polynomial.rootMultiplicity_pos'] at hm
  simp only [aux_decl_388, Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨Polynomial.mem_roots'.mpr hm, ha⟩

lemma aux_le_lem_9443 {f : aux_sym_3199} {lam μ : ℚ} {a : ℝ} (ha : a ∈ aux_decl_388 f lam μ) :
    0 < a ∧ 1 ≤ aux_sym_199 f lam μ a := by
  simp only [aux_decl_388, Finset.mem_filter, Multiset.mem_toFinset] at ha
  refine ⟨ha.2, ?_⟩
  rw [aux_sym_199, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Polynomial.rootMultiplicity_pos']
  exact Polynomial.mem_roots'.mp ha.1

lemma poly_le_lem_192 (f : aux_sym_3199) (lam μ : ℚ) (a : ℝ) :
    aux_sym_199 f lam μ a ≤ (aux_decl_391 f lam μ).natDegree := by
  classical
  rw [aux_sym_199, ← Polynomial.count_roots, ← Polynomial.natDegree_map (algebraMap ℚ ℝ)]
  exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)

lemma aux_sym_8812 (hL : auxDef_6153) (hN : polyDef_101) (hM : AuxNs2834) (hT : mvpolyPolyDef_29)
    {f : aux_sym_3199} {lam μ : ℚ} (htop : AuxNs103 f lam μ) (aux_sym_6910 : 0 < lam)
    (h_step_40379 : ∀ (g : aux_sym_3199) (l ν : ℚ), AuxNs103 g l ν → 0 < l →
      (aux_decl_391 g l ν).natTrailingDegree < (aux_decl_391 f lam μ).natTrailingDegree → mvpolyDef_256 g l)
    (h_step_3743 : ∀ (g : aux_sym_3199) (n : ℕ) (ν : ℚ), AuxNs103 g n ν → 1 ≤ n →
      (aux_decl_391 g n ν).natTrailingDegree = (aux_decl_391 f lam μ).natTrailingDegree → (n : ℚ) < lam →
        mvpolyDef_256 g n)
    {S : Set (ℚ × ℚ)} (hS : AuxNs3832 (AuxNs6656 lam) (· ⊆ S))
    (hsub : (3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ aux_sym_4585 S)
    (h3 : 3 ≤ f.totalDegree) (aux_sym_1538 : 2 ≤ f.degreeOf 1) (h_step_52885 : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) :
    AuxNs3832 (AuxNs6656 lam) (auxDef_10555 f) ∨ AuxNs5216 f S := by
  by_cases aux_sym_2720 : AuxNs5216 f S
  · exact Or.inr aux_sym_2720
  left
  rcases hN f lam μ htop aux_sym_6910 with
    ⟨A, κ, c, hκ, hc, hdom⟩ | ⟨h_step_53604, μ', h_step_19156, hl'l, h_step_32622, h_step_13311, h_step_2570, κ, hκ, hκ'⟩
  · refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
    have hD : auxDef_10555 f (AuxNs6656 lam κ (max c 1) ∩ {z | A < z.1}) :=
      of_mvpoly_lem_469 hM h3 aux_sym_1538 h_step_52885 (le_max_right _ _) Set.inter_subset_left
        (aux_lem_10855
          (Set.inter_subset_inter_left _ (aux_subset_lem_154 le_rfl (le_max_left _ _) hc.le)) hdom)
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hD ((hL f).2.2 A).1)
    intro z hz
    by_cases hA : A < z.1
    · exact Or.inl ⟨hz, hA⟩
    · right
      change |z.1| ≤ A
      rw [abs_of_pos hz.1]
      exact le_of_not_gt hA
  ·
    have h_step_42074 : h_step_53604 ≤ 1 ∨ 2 ≤ f.degreeOf 0 := h_step_52885.imp_left fun h => hl'l.le.trans h
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h_step_34877⟩ : AuxNs3832 (AuxNs6656 h_step_53604) (auxDef_10555 f) := by
      have h_step_6494 : (3 ≤ f.totalDegree ∧ h_step_53604 ≤ 1) ∨ aux_sym_4585 S :=
        hsub.imp_left fun h => ⟨h.1, hl'l.le.trans h.2⟩
      rcases h_step_40379 f h_step_53604 μ' h_step_32622 h_step_19156 h_step_2570 S (aux_sym_5501 hl'l.le hS) h_step_6494 with h | h | h
      · exact h
      · exact absurd h aux_sym_2720
      · exfalso
        rcases h_step_52885 with h' | h'
        · exact h.1 ⟨h3, hl'l.le.trans h'⟩
        · omega
    have hR : ∀ a ∈ aux_decl_388 f h_step_53604 μ', AuxNs3832 (auxDef_6577 h_step_53604 a) (auxDef_10555 f) := by
      intro a ha
      obtain ⟨ha0, hk⟩ := aux_le_lem_9443 ha
      have aux_sym_7550 : aux_sym_199 f h_step_53604 μ' a ≤ (aux_decl_391 f lam μ).natTrailingDegree :=
        h_step_13311 ▸ poly_le_lem_192 f h_step_53604 μ' a
      refine (hT f h_step_53604 μ' a S h_step_32622 h_step_19156 ha0 hk (aux_subset_lem_161 hl'l ha0 hS) h3 aux_sym_1538 h_step_42074
        fun g n ν aux_sym_1552 hn aux_sym_6778 aux_sym_6598 => ?_).resolve_right aux_sym_2720
      rcases lt_or_eq_of_le aux_sym_7550 with hlt | heq
      · exact h_step_40379 g n ν aux_sym_1552 (by exact_mod_cast hn) (aux_sym_6778 ▸ hlt)
      · rcases aux_sym_6598 with hn' | hlt'
        · exact h_step_3743 g n ν aux_sym_1552 hn (aux_sym_6778.trans heq) (hn' ▸ hl'l)
        · exfalso
          rw [h_step_13311] at hlt'
          omega
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h_step_47686⟩ := of_finset_lem_255 hL (aux_decl_388 f h_step_53604 μ') hR
    obtain ⟨c, hc, hdom⟩ := hκ' (min κ₁ κ₂) (lt_min hκ₁ hκ₂)
    set κ' := min κ₁ κ₂ with h_step_36195
    set c' := max (max c c₁) c₂ with h_step_7631
    have h_step_35289 : c ≤ c' := (le_max_left _ _).trans (le_max_left _ _)
    have h_step_9906 : c₁ ≤ c' := (le_max_right _ _).trans (le_max_left _ _)
    have h_step_889 : c₂ ≤ c' := le_max_right _ _
    have h_step_14888 : 1 ≤ c' := hc₂.trans h_step_889
    refine ⟨κ, c', hκ, by linarith, ?_⟩
    have hDs :
        auxDef_10555 f ((AuxNs6656 lam κ c \ (AuxNs6656 h_step_53604 κ' c ∪ auxDef_8276 f h_step_53604 μ' κ' c)) ∩ AuxNs6656 lam κ c') :=
      of_mvpoly_lem_469 hM h3 aux_sym_1538 h_step_52885 h_step_14888 Set.inter_subset_right
        (aux_lem_10855 Set.inter_subset_left hdom)
    have hTs : auxDef_10555 f {z | ∃ a ∈ aux_decl_388 f h_step_53604 μ', z ∈ auxDef_6577 h_step_53604 a κ' c'} :=
      mem_of_finset_lem_80 hL _ _ fun a ha => h_step_47686 κ' c' (min_le_right _ _) h_step_889 a ha
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hDs ((hL f).2.1 _ _ h_step_34877 hTs))
    intro z hz
    by_cases hH : z ∈ AuxNs6656 h_step_53604 κ' c
    · right; left
      obtain ⟨h1, h2, -⟩ := hH
      have aux_sym_6589 : 0 < (z.2 : ℝ) := by linarith [hz.2.2]
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg aux_sym_6589.le _)), by linarith [hz.2.2]⟩
    by_cases h_step_15173 : z ∈ auxDef_8276 f h_step_53604 μ' κ' c
    · right; right
      obtain ⟨a, ha, hm, ht⟩ := h_step_15173
      exact ⟨a, aux_mem_lem_1648 ha hm, ht.1, hz.2.2⟩
    · left
      exact ⟨⟨aux_subset_lem_154 le_rfl h_step_35289 hc.le hz, fun h => h.elim hH h_step_15173⟩, hz⟩

lemma aux_sym_302 (hL : auxDef_6153) (hN : polyDef_101) (hM : AuxNs2834) (hD : mvpolyDef_5) (hT : mvpolyPolyDef_29)
    {f : aux_sym_3199} {lam μ : ℚ} (htop : AuxNs103 f lam μ) (aux_sym_6910 : 0 < lam)
    (h_step_40379 : ∀ (g : aux_sym_3199) (l ν : ℚ), AuxNs103 g l ν → 0 < l →
      (aux_decl_391 g l ν).natTrailingDegree < (aux_decl_391 f lam μ).natTrailingDegree → mvpolyDef_256 g l)
    (h_step_3743 : ∀ (g : aux_sym_3199) (n : ℕ) (ν : ℚ), AuxNs103 g n ν → 1 ≤ n →
      (aux_decl_391 g n ν).natTrailingDegree = (aux_decl_391 f lam μ).natTrailingDegree → (n : ℚ) < lam →
        mvpolyDef_256 g n) :
    mvpolyDef_256 f lam := by
  intro S hS hsub
  by_cases aux_sym_1538 : f.degreeOf 1 ≤ 1
  · exact Or.inr (Or.inl (Or.inl (aux_lem_4723 aux_sym_6910 hS aux_sym_1538)))
  have h_step_47959 : 2 ≤ f.degreeOf 1 := by omega
  by_cases hA : 3 ≤ f.totalDegree ∧ lam ≤ 1
  · rcases aux_sym_8812 hL hN hM hT htop aux_sym_6910 h_step_40379 h_step_3743 hS hsub hA.1 h_step_47959 (Or.inl hA.2) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hW : aux_sym_4585 S := hsub.resolve_left hA
  by_cases h0 : f.degreeOf 0 ≤ 1
  · exact Or.inr (Or.inr ⟨hA, h0⟩)
  by_cases h2 : f.totalDegree ≤ 2
  · rcases hD f S h2 hW with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr ⟨hA, h⟩)
  rcases aux_sym_8812 hL hN hM hT htop aux_sym_6910 h_step_40379 h_step_3743 hS hsub (by omega) h_step_47959 (Or.inr (by omega)) with
    h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma aux_lem_25391 {f : aux_sym_3199} (hf : f ≠ 0) (lam : ℚ) : ∃ μ, AuxNs103 f lam μ := by
  have aux_sym_8036 : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf)
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (wt lam) aux_sym_8036
  exact ⟨wt lam m, hmax, m, hm, rfl⟩

lemma aux_sym_10209 (hL : auxDef_6153) (hN : polyDef_101) (hM : AuxNs2834) (hD : mvpolyDef_5)
    (hT : mvpolyPolyDef_29)
    (t : ℕ) : ∀ (n : ℕ) (f : aux_sym_3199) (lam μ : ℚ), AuxNs103 f lam μ → 0 < lam →
      (aux_decl_391 f lam μ).natTrailingDegree = t → ⌈lam⌉₊ = n → mvpolyDef_256 f lam := by
  induction t using Nat.strong_induction_on with
  | _ t h_step_19079 =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro f lam μ htop aux_sym_6910 ht hn
  refine aux_sym_302 hL hN hM hD hT htop aux_sym_6910 ?_ ?_
  · intro g l ν aux_sym_1552 hl hlt
    exact h_step_19079 _ (ht ▸ hlt) _ g l ν aux_sym_1552 hl rfl rfl
  · intro g k ν aux_sym_1552 hk heq hlt
    refine ihn k ?_ g k ν aux_sym_1552 (by exact_mod_cast hk) (heq.trans ht) (Nat.ceil_natCast k)
    rw [← hn]
    exact Nat.lt_ceil.mpr hlt

end MvpolyPolyNs61

open MvpolyPolyNs61 in
theorem aux_sym_1235 : auxDef_1539 := by
  intro hL hN hM hD hT f lam hf aux_sym_6910
  obtain ⟨μ, htop⟩ := aux_lem_25391 hf lam
  exact aux_sym_10209 hL hN hM hD hT _ _ f lam μ htop aux_sym_6910 rfl rfl
end aux_sym_5167.AuxNs288.AuxNs4518
