import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3500

open Module AuxNs6291
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

section Norm

variable (hν : AuxNs420 b ν ⊤)
include hν

theorem aux_lem_143 (c : Ω) (v : V) : ν (c • v) = b c * ν v := by
  obtain ⟨n, f, hs, hf⟩ := hν
  exact hf.smul c (by rw [hs]; trivial)

theorem aux_sym_6326 (v w : V) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨n, f, hs, hf⟩ := hν
  exact hf.aux_sym_266 (by rw [hs]; trivial) (by rw [hs]; trivial)

theorem aux_eq_zero_lem_1423 : ν 0 = 0 := by
  obtain ⟨n, f, hs, hf⟩ := hν
  exact hf.aux_eq_zero_lem_15

theorem aux_sym_1458 (v : V) : ν (-v) = ν v := by
  rw [← neg_one_smul Ω v, aux_lem_143 hν, Valuation.map_neg, map_one, one_mul]

theorem aux_sym_3742 (v w : V) : ν (v - w) ≤ max (ν v) (ν w) := by
  rw [sub_eq_add_neg, ← aux_sym_1458 hν w]
  exact aux_sym_6326 hν v (-w)

theorem aux_eq_lem_687 {v w : V} (h : ν w < ν v) : ν (v + w) = ν v := by
  refine le_antisymm ((aux_sym_6326 hν v w).trans (max_eq_left h.le).le) ?_
  have h1 : ν v ≤ max (ν (v + w)) (ν w) := by
    simpa [aux_sym_1458 hν] using aux_sym_6326 hν (v + w) (-w)
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 h)

theorem aux_lem_504 {ι : Type} (s : Finset ι) (x : ι → V) {R : ℝ≥0} (h : ∀ i ∈ s, ν (x i) ≤ R) :
    ν (∑ i ∈ s, x i) ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_1423 hν]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux_sym_6326 hν _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem sum_lt_lem_25 {ι : Type} (s : Finset ι) (x : ι → V) {R : ℝ≥0} (hR : 0 < R) (h : ∀ i ∈ s, ν (x i) < R) :
    ν (∑ i ∈ s, x i) < R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [aux_eq_zero_lem_1423 hν] using hR
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (aux_sym_6326 hν _ _) (max_lt (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

end Norm
theorem finset_eq_of_nnreal_lem_5 {m : ℕ} (f : Fin (m + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i : Fin m => f i.castSucc) (f (Fin.last m)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast j => exact (Finset.le_sup (f := fun i : Fin m => f i.castSucc) (Finset.mem_univ j)).trans (le_max_left _ _)
  · exact max_le (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))

theorem AuxNs3290.le_of_submodule_lem_55 {m : ℕ} {w : V} {g : Fin m → V} (h : AuxNs3290 b ν (Fin.cons w g : Fin (m + 1) → V))
    {v : V} (aux_sym_6589 : v ∈ Submodule.span Ω (Set.range g)) : ν w ≤ ν (w + v) := by
  obtain ⟨β, rfl⟩ := AuxNs3290.aux_sym_143 v aux_sym_6589
  have hs : w + ∑ i, β i • g i = ∑ i, (Fin.cons 1 β : Fin (m + 1) → Ω) i • (Fin.cons w g : Fin (m + 1) → V) i := by
    rw [Fin.sum_univ_succ]
    simp
  have h0 : ν w = 1 := by simpa using h.apply 0
  rw [hs, h, h0]
  simpa using Finset.le_sup (f := fun i => b ((Fin.cons 1 β : Fin (m + 1) → Ω) i)) (Finset.mem_univ 0)

theorem aux_lem_20746 (hν : AuxNs420 b ν ⊤) {w : V} (hw : ν w = 1) (g : Fin 0 → V) :
    AuxNs3290 b ν (Fin.cons w g : Fin 1 → V) := by
  intro a
  rw [Fin.sum_univ_one]
  simp [aux_lem_143 hν, hw]

variable (L Ω) in
def aux_decl_294 {ι : Type} [Fintype ι] (Q : ι → V) (l : ι → L) : V := ∑ i, algebraMap L Ω (l i) • Q i

theorem aux_sym_7569 {ι : Type} [Fintype ι] (Q : ι → V) (l l' : ι → L) :
    aux_decl_294 L Ω Q (l + l') = aux_decl_294 L Ω Q l + aux_decl_294 L Ω Q l' := by
  simp [aux_decl_294, add_smul, Finset.sum_add_distrib]

theorem aux_sym_3411 {ι : Type} [Fintype ι] (Q : ι → V) (c : L) (l : ι → L) :
    aux_decl_294 L Ω Q (c • l) = algebraMap L Ω c • aux_decl_294 L Ω Q l := by
  simp [aux_decl_294, Finset.smul_sum, mul_smul]

theorem aux_eq_lem_7578 {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → V) (i : ι) :
    aux_decl_294 L Ω Q (Pi.single i 1) = Q i := by
  simp [aux_decl_294, Pi.single_apply]

theorem aux_lem_1838 (hν : AuxNs420 b ν ⊤) (hs : aux_decl_590 Ω V V b) (hL : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    {ι : Type} [Fintype ι] (Q : ι → V) (hQ : ∀ i, ν (Q i) ≤ 1)
    (hgen : ∀ v, ν v ≤ 1 → ∃ c : ι → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • Q i)
    {m : ℕ} (g : Fin m → V) (hg : AuxNs3290 b ν g) (hm : m < finrank Ω V) :
    ∃ S : Submodule L (ι → L), S ≠ ⊤ ∧
      ∀ l ∉ S, AuxNs3290 b ν (Fin.snoc g (aux_decl_294 L Ω Q l) : Fin (m + 1) → V) := by
  classical
  have hh : ∀ l : ι → L, ν (aux_decl_294 L Ω Q l) ≤ 1 := fun l =>
    aux_lem_504 hν _ _ fun i _ => by rw [aux_lem_143 hν]; exact mul_le_one' (hL _) (hQ i)
  let S : Submodule L (ι → L) :=
    { carrier := {l | ∃ c : Fin m → Ω, (∀ i, b (c i) ≤ 1) ∧ ν (aux_decl_294 L Ω Q l - ∑ i, c i • g i) < 1}
      add_mem' := by
        rintro l l' ⟨c, hc, hl⟩ ⟨c', hc', hl'⟩
        refine ⟨c + c', fun i => (Valuation.map_add b _ _).trans (max_le (hc i) (hc' i)), ?_⟩
        have : aux_decl_294 L Ω Q (l + l') - ∑ i, (c + c') i • g i =
            (aux_decl_294 L Ω Q l - ∑ i, c i • g i) + (aux_decl_294 L Ω Q l' - ∑ i, c' i • g i) := by
          rw [aux_sym_7569]; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
        rw [this]
        exact lt_of_le_of_lt (aux_sym_6326 hν _ _) (max_lt hl hl')
      zero_mem' := ⟨0, fun _ => by simp, by simp [aux_decl_294, aux_eq_zero_lem_1423 hν]⟩
      smul_mem' := by
        rintro μ l ⟨c, hc, hl⟩
        refine ⟨fun i => algebraMap L Ω μ * c i, fun i => by rw [map_mul]; exact mul_le_one' (hL μ) (hc i), ?_⟩
        have : aux_decl_294 L Ω Q (μ • l) - ∑ i, (algebraMap L Ω μ * c i) • g i =
            algebraMap L Ω μ • (aux_decl_294 L Ω Q l - ∑ i, c i • g i) := by
          rw [aux_sym_3411, smul_sub, Finset.smul_sum]; simp only [mul_smul]
        rw [this, aux_lem_143 hν]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hL μ)) hl }
  refine ⟨S, ?_, ?_⟩
  · intro hS
    have hC : ∀ i, ∃ c : Fin m → Ω, (∀ j, b (c j) ≤ 1) ∧ ν (Q i - ∑ j, c j • g j) < 1 := by
      intro i
      have : (Pi.single i 1 : ι → L) ∈ S := hS ▸ Submodule.mem_top
      obtain ⟨c, hc, h⟩ := this
      exact ⟨c, hc, by rwa [aux_eq_lem_7578] at h⟩
    choose C aux_sym_9197 aux_sym_2752 using hC
    have aux_sym_8036 : Submodule.span Ω (Set.range g) ≠ ⊤ := by
      intro h
      have h1 : finrank Ω (Submodule.span Ω (Set.range g)) ≤ m := by
        simpa [Set.finrank] using finrank_range_le_card (R := Ω) g
      rw [h, finrank_top] at h1
      omega
    obtain ⟨r1, s1, e, e', h_step_26873, h_step_5243, h_step_2341⟩ := hs.sub ν ⊤ (Submodule.span Ω (Set.range g)) hν le_top
    have hsub : Set.range (Fin.append e e') ⊆ Set.range e ∪ Set.range e' := by
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left j => exact Or.inl ⟨j, by simp⟩
      | right j => exact Or.inr ⟨j, by simp⟩
    have hs1 : 0 < s1 := by
      by_contra h0
      have h0 : s1 = 0 := by omega
      subst h0
      apply aux_sym_8036
      rw [← h_step_26873, eq_top_iff, ← h_step_5243]
      refine Submodule.span_mono (hsub.trans ?_)
      simp
    let aux_sym_3336 : Fin s1 := ⟨0, hs1⟩
    have hu : ν (e' aux_sym_3336) = 1 := by simpa using h_step_2341.apply (Fin.natAdd r1 aux_sym_3336)
    have aux_sym_3399 : ∀ w ∈ Submodule.span Ω (Set.range g), 1 ≤ ν (e' aux_sym_3336 - w) := by
      intro w hw
      rw [← h_step_26873] at hw
      obtain ⟨β, rfl⟩ := AuxNs3290.aux_sym_143 w hw
      have : e' aux_sym_3336 - ∑ j, β j • e j =
          ∑ i, (Fin.append (-β) (Pi.single aux_sym_3336 1) : Fin (r1 + s1) → Ω) i • Fin.append e e' i := by
        rw [Fin.sum_univ_add]
        simp [Pi.single_apply]
        abel
      rw [this, h_step_2341]
      simpa using Finset.le_sup (f := fun i => b ((Fin.append (-β) (Pi.single aux_sym_3336 1) : Fin (r1 + s1) → Ω) i))
        (Finset.mem_univ (Fin.natAdd r1 aux_sym_3336))
    obtain ⟨d, hd, hdu⟩ := hgen _ hu.le
    have hw : ∑ i, d i • ∑ j, C i j • g j ∈ Submodule.span Ω (Set.range g) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hlt : ν (e' aux_sym_3336 - ∑ i, d i • ∑ j, C i j • g j) < 1 := by
      have : e' aux_sym_3336 - ∑ i, d i • ∑ j, C i j • g j = ∑ i, d i • (Q i - ∑ j, C i j • g j) := by
        conv_lhs => rw [hdu]
        simp [smul_sub, Finset.sum_sub_distrib]
      rw [this]
      exact sum_lt_lem_25 hν _ _ one_pos fun i _ => by
        rw [aux_lem_143 hν]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hd i)) (aux_sym_2752 i)
    exact absurd (aux_sym_3399 _ hw) (not_le.2 hlt)
  · intro l hl a
    set h := aux_decl_294 L Ω Q l
    have hnot : ∀ c : Fin m → Ω, (∀ i, b (c i) ≤ 1) → 1 ≤ ν (h - ∑ i, c i • g i) :=
      fun c hc => not_lt.1 fun hlt => hl ⟨c, hc, hlt⟩
    have h_step_23650 : ν h = 1 := le_antisymm (hh l) (by simpa using hnot 0 (fun _ => by simp))
    rw [Fin.sum_univ_castSucc, finset_eq_of_nnreal_lem_5]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set x := ∑ i : Fin m, a i.castSucc • g i
    have hx : ν x = Finset.univ.sup fun i : Fin m => b (a i.castSucc) := hg _
    rw [← hx]
    by_cases ha0 : a (Fin.last m) = 0
    · simp [ha0]
    by_cases hlt : b (a (Fin.last m)) < ν x
    · rw [aux_eq_lem_687 hν (by rwa [aux_lem_143 hν, h_step_23650, mul_one]), max_eq_left hlt.le]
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
      refine le_antisymm ((aux_sym_3742 hν _ _).trans (max_le h_step_23650.le ?_)) (hnot c hc)
      rw [hg]
      exact Finset.sup_le fun i _ => hc i
    rw [heq, aux_lem_143 hν, h1, mul_one, max_eq_right hlt]

theorem aux_lem_47 (hν : AuxNs420 b ν ⊤) {p : V} (hp : p ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ ν (c • p) = 1 := by
  obtain ⟨n, f, hs, hf⟩ := hν
  obtain ⟨α, rfl⟩ := AuxNs3290.aux_sym_143 p (by rw [hs]; trivial)
  have aux_sym_8036 : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (by simp) hp
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036 (fun i => b (α i))
  have hsup : ν (∑ i, α i • f i) = b (α j) := by rw [hf, hj]
  have h_step_5462 : α j ≠ 0 := by
    intro h0
    apply hp
    have aux_sym_3246 : ∀ i, α i = 0 := fun i => by
      have := Finset.le_sup (f := fun i => b (α i)) (Finset.mem_univ i)
      rw [hj, h0, map_zero] at this
      exact (Valuation.zero_iff b).1 (le_antisymm this zero_le)
    simp [aux_sym_3246]
  refine ⟨(α j)⁻¹, inv_ne_zero h_step_5462, ?_⟩
  rw [hf.smul _ (by rw [hs]; trivial), hsup, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff b).2 h_step_5462)]

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3500
