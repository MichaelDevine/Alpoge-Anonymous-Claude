module
public import Proofs.NumberField.NumberFieldMvpolyPoly91
public import Proofs.General.AuxLemmas1167
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open Module aux_sym_4157 AuxNs5658 aux_sym_5167.V.aux_sym_7037

variable {F : Type} [Field F] {d : ℕ}

private theorem aux_eq_lem_9169 (f : AuxNs5658 F d) (α : Fin 2 → F) (m : ℕ) :
    f.aux_decl_327 α (m + 1) = f.apply (f.aux_decl_327 α m) :=
  Function.iterate_succ_apply' _ _ _

private theorem aux_eq_lem_4484 (f : AuxNs5658 F d) {α : Fin 2 → F}
    (hα : ¬ f.auxDef_11535 α) {m k : ℕ} (hm : f.aux_decl_327 α m 1 = 0) (hk : f.aux_decl_327 α k 1 = 0) :
    m = k := by
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with h | h
  · exact hα ⟨m, k, h, by simp [auxDef_9693, hm, hk]⟩
  · exact hα ⟨k, m, h, by simp [auxDef_9693, hm, hk]⟩

private theorem aux_eq_lem_3057 (f : AuxNs5658 F d) {α : Fin 2 → F} (hα : ¬ f.auxDef_11535 α)
    {m k : ℕ} (hm : f.aux_decl_327 α m 1 ≠ 0) (hk : f.aux_decl_327 α k 1 ≠ 0)
    (h : aux_sym_172 (f.aux_decl_327 α m) = aux_sym_172 (f.aux_decl_327 α k)) : m = k := by
  rw [aux_sym_172, aux_sym_172, div_eq_div_iff hm hk] at h
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
  · exact hα ⟨m, k, hlt, by rw [auxDef_9693]; linear_combination h⟩
  · exact hα ⟨k, m, hlt, by rw [auxDef_9693]; linear_combination -h⟩

variable [NumberField F]

private theorem aux_le_lem_4490 (x : Fin 2 → F) : 0 ≤ finrankDef_38 x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

section Growth

variable {f : AuxNs5658 F d} {α : Fin 2 → F} {C : ℝ} (hd : 2 ≤ d)
  (h : ∀ x, d * finrankDef_38 x ≤ finrankDef_38 (f.apply x) + C)
include hd h

private theorem aux_le_lem_449 (m : ℕ) :
    2 * finrankDef_38 (f.aux_decl_327 α m) ≤ finrankDef_38 (f.aux_decl_327 α (m + 1)) + C := by
  rw [aux_eq_lem_9169]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [h (f.aux_decl_327 α m), aux_le_lem_4490 (f.aux_decl_327 α m)]

private theorem aux_lem_504 (N : ℕ) :
    ∑ m ∈ Finset.range N, finrankDef_38 (f.aux_decl_327 α m) ≤
      finrankDef_38 (f.aux_decl_327 α N) - finrankDef_38 (f.aux_decl_327 α 0) + N * C := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [aux_le_lem_449 hd h (α := α) N]

private theorem aux_le_lem_3342 (m k : ℕ) :
    2 ^ k * (finrankDef_38 (f.aux_decl_327 α m) - C) ≤ finrankDef_38 (f.aux_decl_327 α (m + k)) - C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← add_assoc]
    linarith [aux_le_lem_449 hd h (α := α) (m + k)]

end Growth

private theorem aux_le_lem_153 {G : ℕ → ℕ} (hpc : auxDef_9984 G) {g : ℕ} (hF : finrank ℚ F ≤ g)
    {f : AuxNs5658 F d} {α : Fin 2 → F} (hα : ¬ f.auxDef_11535 α) {C n : ℕ}
    (hn : ∀ m ≤ n, finrankDef_38 (f.aux_decl_327 α m) ≤ C + 1) : n ≤ G (C + 1 + g) := by
  classical
  set S := (Finset.range (n + 1)).filter fun m => f.aux_decl_327 α m 1 ≠ 0
  have hT : ((Finset.range (n + 1)).filter fun m => ¬ f.aux_decl_327 α m 1 ≠ 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm k hk => ?_
    simp only [Finset.mem_filter, not_not] at hm hk
    exact aux_eq_lem_4484 f hα hm.2 hk.2
  have hS := Finset.card_filter_add_card_filter_not (s := Finset.range (n + 1))
    (fun m => f.aux_decl_327 α m 1 ≠ 0)
  have hinj : Set.InjOn (fun m => aux_sym_172 (f.aux_decl_327 α m)) S := fun m hm k hk aux_sym_1068 =>
    aux_eq_lem_3057 f hα (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hk).2 aux_sym_1068
  have hsub : (↑(S.image fun m => aux_sym_172 (f.aux_decl_327 α m)) : Set F) ⊆
      {x : F | ht x ≤ ((C + 1 + g : ℕ) : ℝ)} := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm
    simp only [Set.mem_ofPred_eq]
    rw [aux_lem_14880 F _ hm.2]
    have := hn m (by omega)
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hcard := (Set.encard_le_encard hsub).trans (hpc (C + 1 + g) F (by omega))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at hcard
  have := ENat.natCast_le_natCast.1 hcard
  rw [Finset.card_range] at hS
  change S.card + _ = n + 1 at hS
  omega

theorem aux_lem_841 : auxDef_5293 := by
  intro G G' hGG' aux_sym_8976 hpc g F _ _ d f α hF hd hf _ hα N
  have hG := hGG'.1
  have h_step_7295 := aux_sym_8976 g F d f (by omega) hf
  set K := G (G g + 1 + g)
  have h1 : G g ≤ G^[1] g := by simp
  have h0 : 1 ≤ G^[1] g := by
    have := hG.aux_le_lem_2123 g
    rw [Function.iterate_one]
    omega
  have hK : K + 1 ≤ G' g := by
    have h2 : G g + 1 ≤ G^[2] g := hG.aux_sym_266 h1 h0
    have h3 : G g + 1 + g ≤ G^[3] g := hG.aux_sym_266 h2 (hG.aux_sym_582 2 g)
    exact hGG'.le (hG.aux_sym_266 (hG.aux_le_lem_6 h3) (hG.up h0 (by norm_num))) (by norm_num)
  have h_step_6125 : 1 < finrankDef_38 (f.aux_decl_327 α (K + 1)) - G g := by
    by_contra hle
    refine absurd (aux_le_lem_153 hpc hF hα (n := K + 1) (C := G g) fun m hm => ?_) (by omega)
    have aux_sym_5406 := aux_le_lem_3342 hd h_step_7295 (α := α) m (K + 1 - m)
    rw [Nat.add_sub_cancel' hm] at aux_sym_5406
    have aux_sym_3753 : (1 : ℝ) ≤ 2 ^ (K + 1 - m) := one_le_pow₀ one_le_two
    nlinarith [aux_le_lem_4490 (f.aux_decl_327 α m)]
  refine ⟨(aux_lem_504 hd h_step_7295 N).trans ?_, fun hN => ?_⟩
  · have h_step_48981 : (G g : ℝ) ≤ G' g := by exact_mod_cast hGG'.le h1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h_step_48981 (Nat.cast_nonneg (α := ℝ) N)
    linarith [aux_le_lem_4490 (f.aux_decl_327 α         0)]
  · have aux_sym_5406 := aux_le_lem_3342 hd h_step_7295 (α := α) (K + 1) (N - (K + 1))
    rw [Nat.add_sub_cancel' (by omega)] at aux_sym_5406
    have h2 : (2 : ℝ) ^ (N - G' g) ≤ 2 ^ (N - (K + 1)) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos : (0 : ℝ) < 2 ^ (N - (K + 1)) := by positivity
    have := mul_lt_mul_of_pos_left h_step_6125 hpos
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]

end AuxNs3019.AuxNs1893
