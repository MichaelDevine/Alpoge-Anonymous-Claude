import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1554

open Module CoreArithmeticNs3662
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

section Norm

variable (hν : AbelianHeightsNs22 b ν ⊤)
include hν

theorem polynomial_rings_eq_zero_lem_4 (c : Ω) (v : V) : ν (c • v) = b c * ν v := by
  obtain ⟨n, f, hs, hf⟩ := hν
  exact hf.smul c (by rw [hs]; trivial)

theorem norm_le_lem_690 (v w : V) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨n, f, hs, hf⟩ := hν
  exact hf.log_le_lem_14 (by rw [hs]; trivial) (by rw [hs]; trivial)

theorem matrix_linear_eq_zero_lem_1118 : ν 0 = 0 := by
  obtain ⟨n, f, hs, hf⟩ := hν
  exact hf.core_arithmetic_eq_zero_lem_6

theorem matrix_linear_le_lem_288 (v : V) : ν (-v) = ν v := by
  rw [← neg_one_smul Ω v, polynomial_rings_eq_zero_lem_4 hν, Valuation.map_neg, map_one, one_mul]

theorem matrix_le_lem_102 (v w : V) : ν (v - w) ≤ max (ν v) (ν w) := by
  rw [sub_eq_add_neg, ← matrix_linear_le_lem_288 hν w]
  exact norm_le_lem_690 hν v (-w)

theorem matrix_linear_le_lem_102 {v w : V} (h : ν w < ν v) : ν (v + w) = ν v := by
  refine le_antisymm ((norm_le_lem_690 hν v w).trans (max_eq_left h.le).le) ?_
  have h1 : ν v ≤ max (ν (v + w)) (ν w) := by
    simpa [matrix_linear_le_lem_288 hν] using norm_le_lem_690 hν (v + w) (-w)
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 h)

theorem log_card_sum_le_lem_2 {ι : Type} (s : Finset ι) (x : ι → V) {R : ℝ≥0} (h : ∀ i ∈ s, ν (x i) ≤ R) :
    ν (∑ i ∈ s, x i) ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrix_linear_eq_zero_lem_1118 hν]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_le_lem_690 hν _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem sum_lt_lem_146 {ι : Type} (s : Finset ι) (x : ι → V) {R : ℝ≥0} (hR : 0 < R) (h : ∀ i ∈ s, ν (x i) < R) :
    ν (∑ i ∈ s, x i) < R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [matrix_linear_eq_zero_lem_1118 hν] using hR
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (norm_le_lem_690 hν _ _) (max_lt (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

end Norm
theorem matrix_linear_eq_lem_4260 {m : ℕ} (f : Fin (m + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i : Fin m => f i.castSucc) (f (Fin.last m)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast j => exact (Finset.le_sup (f := fun i : Fin m => f i.castSucc) (Finset.mem_univ j)).trans (le_max_left _ _)
  · exact max_le (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))

theorem MatrixLinearNs1310.matrix_linear_le_of_submodule_lem_72 {m : ℕ} {w : V} {g : Fin m → V} (h : MatrixLinearNs1310 b ν (Fin.cons w g : Fin (m + 1) → V))
    {v : V} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω (Set.range g)) : ν w ≤ ν (w + v) := by
  obtain ⟨β, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 v core_arithmetic_eq_lem_15176
  have hs : w + ∑ i, β i • g i = ∑ i, (Fin.cons 1 β : Fin (m + 1) → Ω) i • (Fin.cons w g : Fin (m + 1) → V) i := by
    rw [Fin.sum_univ_succ]
    simp
  have h0 : ν w = 1 := by simpa using h.apply 0
  rw [hs, h, h0]
  simpa using Finset.le_sup (f := fun i => b ((Fin.cons 1 β : Fin (m + 1) → Ω) i)) (Finset.mem_univ 0)

theorem matrix_linear_prop_lem_1528 (hν : AbelianHeightsNs22 b ν ⊤) {w : V} (hw : ν w = 1) (g : Fin 0 → V) :
    MatrixLinearNs1310 b ν (Fin.cons w g : Fin 1 → V) := by
  intro a
  rw [Fin.sum_univ_one]
  simp [polynomial_rings_eq_zero_lem_4 hν, hw]

variable (L Ω) in
def abs_sum_ne_zero_lem {ι : Type} [Fintype ι] (Q : ι → V) (l : ι → L) : V := ∑ i, algebraMap L Ω (l i) • Q i

theorem matrix_linear_eq_lem_9630 {ι : Type} [Fintype ι] (Q : ι → V) (l l' : ι → L) :
    abs_sum_ne_zero_lem L Ω Q (l + l') = abs_sum_ne_zero_lem L Ω Q l + abs_sum_ne_zero_lem L Ω Q l' := by
  simp [abs_sum_ne_zero_lem, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_lem_4136 {ι : Type} [Fintype ι] (Q : ι → V) (c : L) (l : ι → L) :
    abs_sum_ne_zero_lem L Ω Q (c • l) = algebraMap L Ω c • abs_sum_ne_zero_lem L Ω Q l := by
  simp [abs_sum_ne_zero_lem, Finset.smul_sum, mul_smul]

theorem matrix_linear_eq_lem_6472 {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → V) (i : ι) :
    abs_sum_ne_zero_lem L Ω Q (Pi.single i 1) = Q i := by
  simp [abs_sum_ne_zero_lem, Pi.single_apply]

theorem submodule_ne_of_finrank_sum_lem (hν : AbelianHeightsNs22 b ν ⊤) (hs : IsContCompactNormExistsPred Ω V V b) (hL : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    {ι : Type} [Fintype ι] (Q : ι → V) (hQ : ∀ i, ν (Q i) ≤ 1)
    (hgen : ∀ v, ν v ≤ 1 → ∃ c : ι → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • Q i)
    {m : ℕ} (g : Fin m → V) (hg : MatrixLinearNs1310 b ν g) (hm : m < finrank Ω V) :
    ∃ S : Submodule L (ι → L), S ≠ ⊤ ∧
      ∀ l ∉ S, MatrixLinearNs1310 b ν (Fin.snoc g (abs_sum_ne_zero_lem L Ω Q l) : Fin (m + 1) → V) := by
  classical
  have hh : ∀ l : ι → L, ν (abs_sum_ne_zero_lem L Ω Q l) ≤ 1 := fun l =>
    log_card_sum_le_lem_2 hν _ _ fun i _ => by rw [polynomial_rings_eq_zero_lem_4 hν]; exact mul_le_one' (hL _) (hQ i)
  let S : Submodule L (ι → L) :=
    { carrier := {l | ∃ c : Fin m → Ω, (∀ i, b (c i) ≤ 1) ∧ ν (abs_sum_ne_zero_lem L Ω Q l - ∑ i, c i • g i) < 1}
      add_mem' := by
        rintro l l' ⟨c, hc, hl⟩ ⟨c', hc', hl'⟩
        refine ⟨c + c', fun i => (Valuation.map_add b _ _).trans (max_le (hc i) (hc' i)), ?_⟩
        have : abs_sum_ne_zero_lem L Ω Q (l + l') - ∑ i, (c + c') i • g i =
            (abs_sum_ne_zero_lem L Ω Q l - ∑ i, c i • g i) + (abs_sum_ne_zero_lem L Ω Q l' - ∑ i, c' i • g i) := by
          rw [matrix_linear_eq_lem_9630]; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
        rw [this]
        exact lt_of_le_of_lt (norm_le_lem_690 hν _ _) (max_lt hl hl')
      zero_mem' := ⟨0, fun _ => by simp, by simp [abs_sum_ne_zero_lem, matrix_linear_eq_zero_lem_1118 hν]⟩
      smul_mem' := by
        rintro μ l ⟨c, hc, hl⟩
        refine ⟨fun i => algebraMap L Ω μ * c i, fun i => by rw [map_mul]; exact mul_le_one' (hL μ) (hc i), ?_⟩
        have : abs_sum_ne_zero_lem L Ω Q (μ • l) - ∑ i, (algebraMap L Ω μ * c i) • g i =
            algebraMap L Ω μ • (abs_sum_ne_zero_lem L Ω Q l - ∑ i, c i • g i) := by
          rw [matrix_linear_eq_lem_4136, smul_sub, Finset.smul_sum]; simp only [mul_smul]
        rw [this, polynomial_rings_eq_zero_lem_4 hν]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hL μ)) hl }
  refine ⟨S, ?_, ?_⟩
  · intro hS
    have hC : ∀ i, ∃ c : Fin m → Ω, (∀ j, b (c j) ≤ 1) ∧ ν (Q i - ∑ j, c j • g j) < 1 := by
      intro i
      have : (Pi.single i 1 : ι → L) ∈ S := hS ▸ Submodule.mem_top
      obtain ⟨c, hc, h⟩ := this
      exact ⟨c, hc, by rwa [matrix_linear_eq_lem_6472] at h⟩
    choose C val_fld_5610 val_fld_1540 using hC
    have coeff_ne_zero_of_val_lem : Submodule.span Ω (Set.range g) ≠ ⊤ := by
      intro h
      have h1 : finrank Ω (Submodule.span Ω (Set.range g)) ≤ m := by
        simpa [Set.finrank] using finrank_range_le_card (R := Ω) g
      rw [h, finrank_top] at h1
      omega
    obtain ⟨r1, s1, e, e', h_mem_hyp_2074, h_submodule_hyp_10, h_step_hyp_2712⟩ := hs.sub ν ⊤ (Submodule.span Ω (Set.range g)) hν le_top
    have hsub : Set.range (Fin.append e e') ⊆ Set.range e ∪ Set.range e' := by
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left j => exact Or.inl ⟨j, by simp⟩
      | right j => exact Or.inr ⟨j, by simp⟩
    have hs1 : 0 < s1 := by
      by_contra h0
      have h0 : s1 = 0 := by omega
      subst h0
      apply coeff_ne_zero_of_val_lem
      rw [← h_mem_hyp_2074, eq_top_iff, ← h_submodule_hyp_10]
      refine Submodule.span_mono (hsub.trans ?_)
      simp
    let ideal_zmod_eventually_lem : Fin s1 := ⟨0, hs1⟩
    have hu : ν (e' ideal_zmod_eventually_lem) = 1 := by simpa using h_step_hyp_2712.apply (Fin.natAdd r1 ideal_zmod_eventually_lem)
    have log_eventually_lem_8 : ∀ w ∈ Submodule.span Ω (Set.range g), 1 ≤ ν (e' ideal_zmod_eventually_lem - w) := by
      intro w hw
      rw [← h_mem_hyp_2074] at hw
      obtain ⟨β, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 w hw
      have : e' ideal_zmod_eventually_lem - ∑ j, β j • e j =
          ∑ i, (Fin.append (-β) (Pi.single ideal_zmod_eventually_lem 1) : Fin (r1 + s1) → Ω) i • Fin.append e e' i := by
        rw [Fin.sum_univ_add]
        simp [Pi.single_apply]
        abel
      rw [this, h_step_hyp_2712]
      simpa using Finset.le_sup (f := fun i => b ((Fin.append (-β) (Pi.single ideal_zmod_eventually_lem 1) : Fin (r1 + s1) → Ω) i))
        (Finset.mem_univ (Fin.natAdd r1 ideal_zmod_eventually_lem))
    obtain ⟨d, hd, hdu⟩ := hgen _ hu.le
    have hw : ∑ i, d i • ∑ j, C i j • g j ∈ Submodule.span Ω (Set.range g) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hlt : ν (e' ideal_zmod_eventually_lem - ∑ i, d i • ∑ j, C i j • g j) < 1 := by
      have : e' ideal_zmod_eventually_lem - ∑ i, d i • ∑ j, C i j • g j = ∑ i, d i • (Q i - ∑ j, C i j • g j) := by
        conv_lhs => rw [hdu]
        simp [smul_sub, Finset.sum_sub_distrib]
      rw [this]
      exact sum_lt_lem_146 hν _ _ one_pos fun i _ => by
        rw [polynomial_rings_eq_zero_lem_4 hν]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hd i)) (val_fld_1540 i)
    exact absurd (log_eventually_lem_8 _ hw) (not_le.2 hlt)
  · intro l hl a
    set h := abs_sum_ne_zero_lem L Ω Q l
    have hnot : ∀ c : Fin m → Ω, (∀ i, b (c i) ≤ 1) → 1 ≤ ν (h - ∑ i, c i • g i) :=
      fun c hc => not_lt.1 fun hlt => hl ⟨c, hc, hlt⟩
    have h_step_hyp_26740 : ν h = 1 := le_antisymm (hh l) (by simpa using hnot 0 (fun _ => by simp))
    rw [Fin.sum_univ_castSucc, matrix_linear_eq_lem_4260]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set x := ∑ i : Fin m, a i.castSucc • g i
    have hx : ν x = Finset.univ.sup fun i : Fin m => b (a i.castSucc) := hg _
    rw [← hx]
    by_cases ha0 : a (Fin.last m) = 0
    · simp [ha0]
    by_cases hlt : b (a (Fin.last m)) < ν x
    · rw [matrix_linear_le_lem_102 hν (by rwa [polynomial_rings_eq_zero_lem_4 hν, h_step_hyp_26740, mul_one]), max_eq_left hlt.le]
    replace hlt := not_lt.1 hlt
    have hpos : 0 < b (a (Fin.last m)) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff b).2 ha0
    set c : Fin m → Ω := fun i => -(a i.castSucc / a (Fin.last m))
    have hc : ∀ i, b (c i) ≤ 1 := fun i => by
      simp only [c, Valuation.map_neg, map_div₀]
      rw [div_le_one₀ hpos]
      refine le_trans ?_ hlt
      rw [hx]
      exact Finset.le_sup (f := fun i : Fin m => b (a i.castSucc)) (Finset.mem_univ i)
    have heq : x + a (Fin.last m) • h = a (Fin.last m) • (h - ∑ i, c i • g i) := by
      simp only [c, x, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]
      rw [smul_add, Finset.smul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ ha0]
    have h1 : ν (h - ∑ i, c i • g i) = 1 := by
      refine le_antisymm ((matrix_le_lem_102 hν _ _).trans (max_le h_step_hyp_26740.le ?_)) (hnot c hc)
      rw [hg]
      exact Finset.sup_le fun i _ => hc i
    rw [heq, polynomial_rings_eq_zero_lem_4 hν, h1, mul_one, max_eq_right hlt]

theorem artin_galois_ne_zero_lem (hν : AbelianHeightsNs22 b ν ⊤) {p : V} (hp : p ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ ν (c • p) = 1 := by
  obtain ⟨n, f, hs, hf⟩ := hν
  obtain ⟨α, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 p (by rw [hs]; trivial)
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (by simp) hp
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem (fun i => b (α i))
  have hsup : ν (∑ i, α i • f i) = b (α j) := by rw [hf, hj]
  have h_measurable_hyp_12 : α j ≠ 0 := by
    intro h0
    apply hp
    have core_arithmetic_eq_lem_7230 : ∀ i, α i = 0 := fun i => by
      have := Finset.le_sup (f := fun i => b (α i)) (Finset.mem_univ i)
      rw [hj, h0, map_zero] at this
      exact (Valuation.zero_iff b).1 (le_antisymm this zero_le)
    simp [core_arithmetic_eq_lem_7230]
  refine ⟨(α j)⁻¹, inv_ne_zero h_measurable_hyp_12, ?_⟩
  rw [hf.smul _ (by rw [hs]; trivial), hsup, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff b).2 h_measurable_hyp_12)]

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1554
