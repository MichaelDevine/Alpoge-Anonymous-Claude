import Proofs.General.AuxDefs43
import Proofs.Polynomial.PolyLaurentSubmodule10
import Proofs.Polynomial.PolyLaurentFinrankNeZero

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
open aux_sym_5167.aux_sym_7962.AuxNs3968 aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.AuxNs3344.AuxNs5107.PolyLaurentNs3 aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204.AuxNs3344.AuxNs5107.PolyLaurentNs2

variable {K : Type} [Field K]

private theorem submodule_mem_of_laurent_lem_3 {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91) {v : K⸨X⸩}
    (aux_sym_6589 : v ∈ C.ring) : v ∈ Submodule.span K (Set.range C.f) := by
  have hleft : ∀ i y, y ∈ Submodule.span K (Set.range C.f) →
      C.f i * y ∈ Submodule.span K (Set.range C.f) := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hC.mul i j
    | zero => simp
    | add z w _ _ hz hw =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [laurent_alg_hom_eq_lem_5, mul_left_comm, ← laurent_alg_hom_eq_lem_5]
      exact Submodule.smul_mem _ a hz
  have hmul : ∀ x y, x ∈ Submodule.span K (Set.range C.f) → y ∈ Submodule.span K (Set.range C.f) →
      x * y ∈ Submodule.span K (Set.range C.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hleft i y hy
    | zero => simp
    | add z w _ _ hz hw =>
      rw [add_mul]
      exact Submodule.add_mem _ hz hw
    | smul a z _ hz =>
      rw [laurent_alg_hom_eq_lem_5, mul_assoc, ← laurent_alg_hom_eq_lem_5]
      exact Submodule.smul_mem _ a hz
  have aux_sym_3753 : (1 : K⸨X⸩) ∈ Submodule.span K (Set.range C.f) :=
    Submodule.subset_span ⟨0, hC.one⟩
  induction aux_sym_6589 using Algebra.adjoin_induction with
  | mem z hz => exact Submodule.subset_span hz
  | algebraMap r =>
    rw [← mul_one (algebraMap K K⸨X⸩ r), ← laurent_alg_hom_eq_lem_5]
    exact Submodule.smul_mem _ r aux_sym_3753
  | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
  | mul z w _ _ hz hw => exact hmul z w hz hw

private theorem finset_coeff_eq_of_laurent_lem_5 {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91) {v : K⸨X⸩}
    (aux_sym_6589 : v ∈ Submodule.span K (Set.range C.f)) :
    ∃ F : Finset ℕ, v = ∑ l ∈ F, v.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp aux_sym_6589
  have hcoeff : ∀ l ∉ C.aux_sym_7455, v.coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.aux_sym_8234 l hl l hl]
      simp
    · intro i _ aux_sym_5033
      by_cases hi : i ∈ C.aux_sym_7455
      · rw [hC.zero i hi]
        simp
      · rw [hC.aux_sym_8234 i hi l hl]
        simp [Ne.symm aux_sym_5033]
    · intro hl'
      rw [Finsupp.notMem_support_iff.mp hl', zero_mul]
  refine ⟨c.support, ?_⟩
  conv_lhs => rw [← hc]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C.aux_sym_7455
  · rw [hC.zero i hi, smul_zero, smul_zero]
  · rw [hcoeff i hi]

private theorem le_of_laurent_lem_4 {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91) {v : K⸨X⸩}
    (aux_sym_6589 : v ∈ C.ring) : v.order ≤ 0 := by
  obtain ⟨F, hF⟩ := finset_coeff_eq_of_laurent_lem_5 hC (submodule_mem_of_laurent_lem_3 hC aux_sym_6589)
  by_contra h_step_47541
  have hpos := not_le.mp h_step_47541
  have hz : ∀ l : ℕ, v.coeff (-(l : ℤ)) = 0 := fun l =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have aux_sym_10642 : v = 0 := by
    rw [hF]
    simp [hz]
  rw [aux_sym_10642, HahnSeries.order_zero] at hpos
  exact lt_irrefl _ hpos

private theorem coeff_eq_zero_lem_12 {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91) {l N : ℕ}
    (hl : l ≤ N) (hN : 2 * g ≤ N) : ∀ n < -(N : ℤ), (C.f l).coeff n = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  by_cases hlg : l ∈ C.aux_sym_7455
  · rw [hC.zero l hlg]
    simp
  · have hm : m ∉ C.aux_sym_7455 := fun hm => by
      have := (hC.range m hm).2
      omega
    rw [hC.aux_sym_8234 l hlg m hm]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega

private theorem laurent_submodule_mem_of_coeff_lem {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91) {v : K⸨X⸩}
    (aux_sym_6589 : v ∈ C.ring) {N : ℕ} (aux_sym_8976 : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v ∈ Submodule.span K
      (↑(((Finset.range (N + 1)).filter (· ∉ C.aux_sym_7455)).image C.f) : Set K⸨X⸩) := by
  obtain ⟨F, hF⟩ := finset_coeff_eq_of_laurent_lem_5 hC (submodule_mem_of_laurent_lem_3 hC aux_sym_6589)
  rw [hF]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l ∈ C.aux_sym_7455
  · rw [hC.zero l hl, smul_zero]
    exact Submodule.zero_mem _
  by_cases h_step_8977 : l ≤ N
  · refine Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩))))
  · rw [aux_sym_8976 _ (by omega), zero_smul]
    exact Submodule.zero_mem _

private theorem lin_indep_of_laurent_finset_lem (s : Finset ℕ) (v : ℕ → K⸨X⸩)
    (aux_sym_6589 : ∀ i ∈ s, ∀ j ∈ s, (v j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    LinearIndependent K (fun i : s => v i) := by
  rw [linearIndependent_iff']
  intro t c hsum i hi
  have h := congrArg (fun z : K⸨X⸩ => z.coeff (-(i.1 : ℤ))) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · rw [aux_sym_6589 i.1 i.2 i.1 i.2] at h
    simpa using h
  · intro j _ hji
    have aux_sym_8036 : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [aux_sym_6589 i.1 i.2 j.1 j.2]
    simp [aux_sym_8036]
  · intro h'
    exact absurd hi h'

private theorem card_le_of_lin_indep_lem_2 (s t : Finset ℕ) (v w : ℕ → K⸨X⸩)
    (hli : LinearIndependent K (fun i : s => v i))
    (aux_sym_2720 : ∀ i ∈ s, v i ∈ Submodule.span K (↑(t.image w) : Set K⸨X⸩)) : s.card ≤ t.card := by
  have h := linearIndependent_le_span_aux' (fun i : s => v i) hli (↑(t.image w) : Set K⸨X⸩)
    (by rintro _ ⟨i, rfl⟩; exact aux_sym_2720 i.1 i.2)
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (↑(t.image w) : Set K⸨X⸩) := h
    _ = (t.image w).card := by simp
    _ ≤ t.card := Finset.card_image_le

private theorem finset_card_eq_of_laurent_lem {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {N : ℕ} (hN : 2 * g ≤ N) :
    ((Finset.range (N + 1)).filter (· ∉ laurentSubalgebraDef A)).card = g := by
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => le_of_laurent_lem_4 hC (hCA ▸ hf)
  choose! E hE using fun j (hj : j ∈ laurentSubalgebraDef A) => exists_of_laurent_subalgebra_lem A j hj
  set P := (Finset.range (N + 1)).filter (· ∈ laurentSubalgebraDef A) with hP
  set Q := (Finset.range (N + 1)).filter (· ∉ C.aux_sym_7455) with hQ
  have hPQ : P.card ≤ Q.card := by
    refine card_le_of_lin_indep_lem_2 P Q E C.f ?_ ?_
    · refine lin_indep_of_laurent_finset_lem P E fun i hi j hj => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      by_cases hij : i = j
      · subst hij
        simpa using (hE i hi').2.2.1
      · simpa [hij] using (hE j hj').2.2.2 i hi' hij
    · intro i hi
      have aux_sym_11024 : i < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hi' := (Finset.mem_filter.mp hi).2
      refine laurent_submodule_mem_of_coeff_lem hC (hCA ▸ (hE i hi').1) fun n hn => ?_
      exact (hE i hi').2.1 n (by omega)
  have hQP : Q.card ≤ P.card := by
    refine card_le_of_lin_indep_lem_2 Q P C.f E ?_ ?_
    · exact lin_indep_of_laurent_finset_lem Q C.f fun i hi j hj =>
        hC.aux_sym_8234 j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2
    · intro l hl
      have h_step_8977 : l < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
      have hmem : C.f l ∈ A := hCA ▸ Algebra.subset_adjoin ⟨l, rfl⟩
      rw [finset_coeff_eq_of_laurent_lem_11 hA hE hmem N (coeff_eq_zero_lem_12 hC (by omega) hN)]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem E hj)
  have h_step_26686 : (Finset.range (N + 1)).filter (· ∈ C.aux_sym_7455) = C.aux_sym_7455 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hi
    have := (hC.range i hi).2
    omega
  have h_step_21453 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ C.aux_sym_7455)
  have h_step_4684 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun i => i ∈ laurentSubalgebraDef A)
  rw [h_step_26686, hC.card] at h_step_21453
  simp only [Finset.card_range] at h_step_21453 h_step_4684
  have hQ' : Q.card = N + 1 - g := by rw [hQ]; omega
  have hP' : P.card = N + 1 - g := by omega
  rw [hP] at hP'
  omega

private theorem le_of_laurent_subalgebra_lem {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91)
    {A : Subalgebra K K⸨X⸩} (hCA : C.ring = A) {k : ℕ} (hk : k ∉ laurentSubalgebraDef A) : k ≤ 2 * g := by
  by_contra hle
  have hlt : 2 * g < k := Nat.lt_of_not_le hle
  have h_step_41736 := finset_card_eq_of_laurent_lem hC hCA (le_refl (2 * g))
  have h_step_37040 := finset_card_eq_of_laurent_lem hC hCA hlt.le
  have hsub : (Finset.range (2 * g + 1)).filter (· ∉ laurentSubalgebraDef A) ⊂
      (Finset.range (k + 1)).filter (· ∉ laurentSubalgebraDef A) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hk⟩
      · simp only [Finset.mem_filter, Finset.mem_range, not_and]
        intro h
        exact absurd h (by omega)
    · refine Finset.filter_subset_filter _ fun x hx => ?_
      simp only [Finset.mem_range] at hx ⊢
      omega
  have := Finset.card_lt_card hsub
  omega

private theorem ne_of_laurent_subalgebra_lem {g : ℕ} {C : AuxStruct209 K g} (hC : C.AuxNs91) {A : Subalgebra K K⸨X⸩}
    (hCA : C.ring = A) : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g := by
  have h_step_10179 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} =
      ↑((Finset.range (2 * g + 1)).filter (· ∉ laurentSubalgebraDef A)) := by
    ext k
    simp only [Finset.coe_filter, Finset.mem_range]
    show (∀ f ∈ A, f.order ≠ -(k : ℤ)) ↔ _
    constructor
    · intro h
      have hk : k ∉ laurentSubalgebraDef A := fun ⟨f, hf, h_step_40333⟩ => h f hf h_step_40333
      exact ⟨Nat.lt_succ_of_le (le_of_laurent_subalgebra_lem hC hCA hk), hk⟩
    · rintro ⟨_, hk⟩ f hf h_step_40333
      exact hk ⟨f, hf, h_step_40333⟩
  rw [h_step_10179, Set.encard_coe_eq_coe_finsetCard, finset_card_eq_of_laurent_lem hC hCA (le_refl _)]

theorem aux_lem_16367 : auxDef_2974 := by
  intro _ K _ g A
  refine ⟨fun hA h_step_26686 => aux_lem_32638 hA h_step_26686, fun C hC hCA => ?_⟩
  have hA : ∀ f ∈ A, f.order ≤ 0 := fun f hf => le_of_laurent_lem_4 hC (hCA ▸ hf)
  refine ⟨hA, ne_of_laurent_subalgebra_lem hC hCA, fun a y hy ha => ?_⟩
  exact finrank_eq_of_laurent_subalgebra_lem hA (fun k hk => le_of_laurent_subalgebra_lem hC hCA hk) y hy ha

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
