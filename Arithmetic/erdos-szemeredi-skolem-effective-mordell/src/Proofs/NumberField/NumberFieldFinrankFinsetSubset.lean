module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank19

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs2861
open Finset
open scoped Pointwise Classical

private theorem subset_of_finset_lem_4 {F : Type} [AddCommMonoid F] (A : Finset F) : A ⊆ aux_sym_10018 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem subset_of_finset_lem_8 {F : Type} [CommMonoid F] (A : Finset F) : A ⊆ aux_decl_144 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem subset_of_finset_lem_2 {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) :
    A + aux_sym_10018 j A ⊆ aux_sym_10018 (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.sum_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem subset_of_finset_lem_6 {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) :
    A * aux_decl_144 j A ⊆ aux_decl_144 (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.prod_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem le_of_finset_lem_14 {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) : #(aux_sym_10018 j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem le_of_finset_lem_109 {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) : #(aux_decl_144 j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem nonempty_of_finset_lem_8 {F : Type} [AddCommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (aux_sym_10018 j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem nonempty_of_finset_lem_4 {F : Type} [CommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (aux_decl_144 j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem aux_lem_22183 {F : Type} [AddCommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    aux_sym_10018 h A ⊆ aux_sym_10018 h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem subset_of_finset_lem_13 {F : Type} [CommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    aux_decl_144 h A ⊆ aux_decl_144 h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem of_finset_lem_361 {F : Type} [Field F] {A : Finset F} (hA : (0 : F) ∉ A) (j : ℕ) :
    (0 : F) ∉ aux_decl_144 j A := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := mem_image.mp h0
  refine prod_ne_zero_iff.mpr (fun i _ hi => hA ?_) hx0
  simpa [hi] using Fintype.mem_piFinset.mp hx i

private theorem aux_le_lem_3539 {n δ : ℝ} (hn : 0 < n) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (aux_sym_5024 : ∀ j, 1 ≤ j → j < h → n ^ (1 - δ) * f j < f (j + 1)) :
    ∀ j, 1 ≤ j → j ≤ h → n ^ ((j : ℝ) - δ * ((j : ℝ) - 1)) ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simpa using h1
  | succ j hj ih =>
    intro h_step_52762
    have aux_sym_4200 : ((j + 1 : ℕ) : ℝ) - δ * (((j + 1 : ℕ) : ℝ) - 1) = (1 - δ) + ((j : ℝ) - δ * ((j : ℝ) - 1)) := by
      push_cast; ring
    rw [aux_sym_4200, Real.rpow_add hn]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.rpow_nonneg hn.le _)).trans
      (aux_sym_5024 j hj (by omega)).le

private theorem aux_le_lem_6870 {n ε : ℝ} (hn : 1 ≤ n) (hε : 0 ≤ ε) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hh : 1 ≤ h) (hlt : f h < n ^ ((h : ℝ) - ε)) :
    ∃ j, 1 ≤ j ∧ j < h ∧ f (j + 1) ≤ n ^ (1 - ε / h) * f j := by
  by_contra hcon
  push Not at hcon
  have hfh := aux_le_lem_3539 (δ := ε / h) (by linarith) f h1 hcon h hh le_rfl
  have h_step_7459 : (0 : ℝ) < h := by exact_mod_cast hh
  have aux_sym_4200 : (h : ℝ) - ε ≤ (h : ℝ) - ε / h * ((h : ℝ) - 1) := by
    have : ε / h * ((h : ℝ) - 1) = ε - ε / h := by field_simp
    rw [this]
    linarith [div_nonneg hε h_step_7459.le]
  exact absurd (hlt.trans_le ((Real.rpow_le_rpow_of_exponent_le hn aux_sym_4200).trans hfh)) (lt_irrefl _)

private theorem le_of_number_field_finrank_lem_14 {h d N₀ : ℕ} {ε : ℝ} (hh : 2 ≤ h) (hε : 0 < ε)
    (hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A * C))
    (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F ≤ d) (A : Finset F) (hA : A.Nonempty)
    (h0 : (0 : F) ∉ A) (hN : N₀ ≤ #A) :
    (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(aux_sym_10018 h A) : ℝ) (#(aux_decl_144 h A) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  have aux_sym_1930 : (0 : ℝ) < #A := by linarith
  by_contra hlt
  obtain ⟨hs, hp⟩ := max_lt_iff.mp (not_le.mp hlt)
  obtain ⟨j, hj1, h_step_52762, hjs⟩ := aux_le_lem_6870 hn1 hε.le (fun j => (#(aux_sym_10018 j A) : ℝ))
    (by exact_mod_cast card_le_card (subset_of_finset_lem_4 A)) (by omega) hs
  obtain ⟨k, aux_sym_6640, h_step_22961, hkp⟩ := aux_le_lem_6870 hn1 hε.le (fun j => (#(aux_decl_144 j A) : ℝ))
    (by exact_mod_cast card_le_card (subset_of_finset_lem_8 A)) (by omega) hp
  have aux_sym_5406 : #A ≤ #A ^ h := Nat.le_self_pow (by omega) _
  have key := hN₀ F hd A (aux_sym_10018 j A) (aux_decl_144 k A) (#A ^ h) hA (nonempty_of_finset_lem_8 hA j) (nonempty_of_finset_lem_4 hA k) h0
    (of_finset_lem_361 h0 k) aux_sym_5406 ((le_of_finset_lem_14 A j).trans (Nat.pow_le_pow_right hA.card_pos h_step_52762.le))
    ((le_of_finset_lem_109 A k).trans (Nat.pow_le_pow_right hA.card_pos h_step_22961.le)) (hN.trans aux_sym_5406)
  have hN : ((#A ^ h : ℕ) : ℝ) ^ (-(ε / h / h)) = (#A : ℝ) ^ (-(ε / h)) := by
    have aux_sym_8602 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul aux_sym_1930.le]
    congr 1
    field_simp
  have aux_sym_5024 : (#A : ℝ) ^ (1 - ε / h) = #A * (#A : ℝ) ^ (-(ε / h)) := by
    rw [sub_eq_add_neg, Real.rpow_add aux_sym_1930, Real.rpow_one]
  rw [hN] at key
  rcases key with key | key
  · have hsub : (#(A + aux_sym_10018 j A) : ℝ) ≤ #(aux_sym_10018 (j + 1) A) := by
      exact_mod_cast card_le_card (subset_of_finset_lem_2 A j)
    have : (#(aux_sym_10018 (j + 1) A) : ℝ) ≤ #A * #(aux_sym_10018 j A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [aux_sym_5024] at hjs
      linarith
    linarith
  · have hsub : (#(A * aux_decl_144 k A) : ℝ) ≤ #(aux_decl_144 (k + 1) A) := by
      exact_mod_cast card_le_card (subset_of_finset_lem_6 A k)
    have : (#(aux_decl_144 (k + 1) A) : ℝ) ≤ #A * #(aux_decl_144 k A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [aux_sym_5024] at hkp
      linarith
    linarith

theorem aux_lem_30279 : auxDef_51 := by
  intro N₀ h_step_49735 hSP h d n hh F _ _ hd A hA
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_step_14735
  obtain ⟨ε', h_step_9592⟩ : ∃ ε', ε' = ε := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [h_step_9592, h_step_14735]; positivity
  have h_step_7337 : ε' ≤ 1 := by
    rw [h_step_9592, h_step_14735, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_step_37589 : ε' ≤ ε := h_step_9592.le
  set n' := h ^ 2 * (n + 1) - 1 with hn'
  have h_step_54665 : n' + 1 = h ^ 2 * (n + 1) := Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n))
  have hη : ε' / h / h = 1 / ((n' : ℝ) + 1) := by
    have hc : ((n' : ℝ) + 1) = (h : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast h_step_54665
    have aux_sym_8602 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [hc, h_step_9592, h_step_14735]; field_simp
  set M : ℕ := N₀ d n' with h_step_20107
  have hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → M ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A * C) := by
    rw [hη]; exact hSP d n'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h_step_49735 d n'
  have aux_sym_7333 : (M : ℝ) ≠ 0 := by linarith
  have key : 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(aux_sym_10018 h A) : ℝ) (#(aux_decl_144 h A) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
    have h_step_11681 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hcard : #A ≤ #(A.erase 0) + 1 := by
      have := pred_card_le_card_erase (s := A) (a := (0 : F))
      omega
    have hmax : (1 : ℝ) ≤ max (#(aux_sym_10018 h A) : ℝ) (#(aux_decl_144 h A) : ℝ) :=
      le_max_of_le_left (by exact_mod_cast (nonempty_of_finset_lem_8 hA h).card_pos)
    rcases lt_or_ge #(A.erase 0) M with h_step_41736 | h_step_37040
    · have h_step_32240 : (#A : ℝ) ≤ M := by exact_mod_cast (by omega : #A ≤ M)
      have hrp : (#A : ℝ) ^ ((h : ℝ)     - ε) ≤ (M : ℝ) ^ h := by
        refine (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : (h : ℝ) - ε ≤ h)).trans ?_
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) h_step_32240 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h)     * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h)    * (M : ℝ) ^ h := by gcongr
        _ = 1 / 2 ^ h := by field_simp
        _ ≤ 1 := by rw [div_le_one (by   positivity)]; exact one_le_pow₀ (by norm_num)
        _ ≤ _ := hmax
    · have h_step_26996 : 1 ≤ #(A.erase 0) := (h_step_49735 d n').trans h_step_37040
      have hA' : (A.erase 0).Nonempty := card_pos.mp h_step_26996
      have key := le_of_number_field_finrank_lem_14 hh hε' hN₀ F hd (A.erase 0) hA' (notMem_erase 0 A)
        h_step_37040
      have hmono : max (#(aux_sym_10018 h (A.erase 0)) : ℝ) (#(aux_decl_144 h (A.erase 0)) : ℝ) ≤
          max (#(aux_sym_10018 h A) : ℝ) (#(aux_decl_144 h A) : ℝ) :=
        max_le_max (by exact_mod_cast card_le_card (aux_lem_22183 (erase_subset 0 A) h))
          (by exact_mod_cast card_le_card (subset_of_finset_lem_13 (erase_subset 0 A) h))
      have h2 : (#A : ℝ) ≤ 2 * #(A.erase 0) := by exact_mod_cast (by omega : #A ≤ 2 * #(A.erase 0))
      have aux_sym_4200 : 0 ≤ (h : ℝ) - ε' := by linarith
      have hA2 : (#A : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') := by
        refine (Real.rpow_le_rpow (by positivity) h2 aux_sym_4200).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        calc (2 : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ (h : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 ^ h := Real.rpow_natCast 2 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε') := by
            gcongr
        _ ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε')) := by gcongr
        _ = (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') / (M : ℝ) ^ h := by field_simp
        _ ≤ (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') :=
            div_le_self (by positivity) (one_le_pow₀ hM1)
        _ ≤ _ := key.trans hmono
  have hc : (0 : ℝ) < 2 ^ h * (M : ℝ) ^ h := mul_pos (pow_pos two_pos h) (pow_pos (by linarith) h)
  rw [one_div_mul_eq_div, div_le_iff₀ hc] at key
  push_cast
  rw [mul_pow]
  linarith

end AuxNs3019.AuxNs6261.AuxNs2861
