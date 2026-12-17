import Proofs.MvPolynomial.MvpolyPrimeLog10
import Proofs.WittVector.WittMvpolyFinrankLt

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

variable [AuxNs32]

section lists

private theorem sum_eq_of_list_lem_20 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem finset_sum_eq_lem_84 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [sum_eq_of_list_lem_20, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem aux_le_lem_7780 (hn : 0 < n) (l : aux_sym_319.AuxNs6835 ι κ φ s) : aux_sym_319.aux_sym_7386 ι κ φ n s l
    ≤ n := by
  rcases l with m | c | aux_sym_9256 | aux_sym_9735 | u <;> simp [aux_sym_319.aux_sym_7386] <;> omega

theorem finset_mem_lem_26 (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : aux_sym_319.AuxNs6835 ι κ φ s) ∈ (aux_sym_319.aux_sym_7844 κ i : Finset
        (aux_sym_319.AuxNs6835 ι κ φ s)) := by
  simp [aux_sym_319.aux_sym_7844]

theorem finset_subset_lem_3 {i j : Fin s} (h : j ≤ i) : (aux_sym_319.aux_sym_7844 κ j : Finset (aux_sym_319.AuxNs6835 ι
    κ φ s)) ⊆ aux_sym_319.aux_sym_7844 κ i := by
  intro l hl
  rcases l with m | c | aux_sym_9256 | ⟨j', m⟩ | u <;> simp [aux_sym_319.aux_sym_7844] at hl ⊢
  exact hl.trans h

theorem finset_subset_lem_10 (i : Fin s) : (aux_sym_319.aux_sym_10646 κ : Finset (aux_sym_319.AuxNs6835 ι κ φ s)) ⊆
    aux_sym_319.aux_sym_7844 κ i := by
  intro l hl
  rcases l with m | c | aux_sym_9256 | ⟨j', m⟩ | u
      <;> simp [aux_sym_319.aux_sym_7844, aux_sym_319.aux_sym_10646] at hl ⊢

def aux_sym_2991 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) :
    aux_sym_319.AuxNs6835 ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

private def aux_sym_3289 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    aux_sym_319.AuxNs6835 ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_eq_of_mvpoly_lem_37 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : aux_sym_319.AuxNs6835 ι κ φ s) :
    eval (fun a => w (e.symm a)) (aux_sym_2991 e ρ u i l) = aux_sym_3289 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [aux_sym_2991, aux_sym_3289] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem eq_of_mvpoly_lem_12 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (aux_sym_319.auxDef_4559 ι n s k + 1)) (l : aux_sym_319.AuxNs6835 ι κ φ s) :
    aux_sym_319.aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = aux_sym_3289 ρ u i
        (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [aux_sym_5721, aux_sym_3289]; split_ifs <;> rfl)

theorem of_mvpoly_eval_lem_7 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : aux_sym_319.AuxNs6835 ι κ φ s) :
    aux_sym_3289 ρ u i z l ≡ aux_sym_319.aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^
            n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [aux_sym_3289, aux_sym_319.aux_sym_2469]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem eq_of_mvpoly_finset_lem (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : aux_sym_319.AuxNs6835 ι κ φ s) (hl : l ∈ (aux_sym_319.aux_sym_7844 κ j :
        Finset (aux_sym_319.AuxNs6835 ι κ φ s))) :
    aux_sym_319.aux_sym_2469 (s := s) (k := k) n z ρ u (.inr (.inl j)) l = aux_sym_319.aux_sym_2469 (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [aux_sym_319.aux_sym_7844] at hl; simp [aux_sym_319.aux_sym_2469, hl, hl.trans h])

theorem eq_of_mvpoly_finset_lem_9 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : aux_sym_319.AuxNs6835 ι κ φ s) (hl : l ∈ (aux_sym_319.aux_sym_10646 κ : Finset
        (aux_sym_319.AuxNs6835 ι κ φ s))) :
    aux_sym_319.aux_sym_2469 (s := s) (k := k) n z ρ u (.inl ()) l = aux_sym_319.aux_sym_2469 (s := s) (k :=
        k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [aux_sym_319.aux_sym_10646] at hl <;> rfl

theorem of_mvpoly_lem_137 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : aux_sym_319.AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k) → aux_sym_319.AuxNs6835 ι κ φ s → ℤ} (hy :
        aux_sym_319.auxDef_11475 p n y' (aux_sym_319.aux_sym_2469 (s := s) (k := k) n z ρ u))
    {v w : aux_sym_319.AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k)} {l : aux_sym_319.AuxNs6835 ι κ φ s}
    (h : aux_sym_319.aux_sym_2469 (s := s) (k := k) n z ρ u v l = aux_sym_319.aux_sym_2469 (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ aux_sym_319.aux_sym_7386 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (aux_le_lem_7780 hn l))

end spec

section log_card_le_lem_70

private theorem aux_lt_lem_870 {k : ℕ} (hk : 1 ≤ k) : 0 < aux_sym_319.auxDef_13324 k := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold aux_sym_319.auxDef_13324
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos aux_sym_6142 2))

private theorem aux_le_lem_8638 {k : ℕ} (hk : 1 ≤ k) : aux_sym_319.auxDef_13324 k / (k : ℝ) ^ 2 ≤ 1 := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ aux_sym_6640
  rw [div_le_one (by linarith)]
  unfold aux_sym_319.auxDef_13324
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem aux_le_lem_2523 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : aux_sym_319.auxDef_10795 k s 1 ≤
    aux_sym_319.auxDef_10795 k s j := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold aux_sym_319.auxDef_10795
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold aux_sym_319.auxDef_12514; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (aux_lt_lem_870 hk).le (sq_nonneg _)) (aux_le_lem_8638 hk) (by omega)

end log_card_le_lem_70

end aux_sym_4781.AuxNs6241
