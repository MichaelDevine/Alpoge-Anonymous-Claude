module
public import Proofs.General.Nnreal47
public import Proofs.Measure.MeasurePolyPrime4
public import Proofs.Measure.MeasurePrimeDist4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {h_step_39495 : Type} [Fintype h_step_39495]

def auxDef_8977 (cls : h_step_39495 → OnePoint K) (A : Set (OnePoint K)) {k : ℕ} (x : Fin k → h_step_39495) : Prop :=
  Function.Injective (cls ∘ x) ∧ ∀ j, cls (x j) ∈ A

open Classical in
def finsetDef_241 (cls : h_step_39495 → OnePoint K) (aux_sym_5829 : h_step_39495 → aux_sym_6424 M) {k : ℕ} (x : Fin k → h_step_39495) : aux_sym_3096 p M :=
  aux_sym_48 p (Finset.univ.image (cls ∘ x)) fun v => if h : ∃ j, cls (x j) = v then aux_sym_5829 (x h.choose) else 0

variable {p}

open Classical in
theorem sum_le_of_dist_lem_2 [Nonempty h_step_39495] (cls : h_step_39495 → OnePoint K) (aux_sym_5829 : h_step_39495 → aux_sym_6424 M) (A : Set (OnePoint K)) (k : ℕ)
    (Ψ : OnePoint K → aux_sym_3096 p M → ℝ) {ℓ aux_sym_3989 ε : ℝ} (aux_sym_9320 : ∀ θ, aux_sym_2804 (aux_sym_5829 θ) ≤ ℓ)
    (hΨ : ∀ s w w', Ψ s w - Ψ s w' ≤ aux_sym_3989 * dist w w') (h_step_30142 : 0 ≤ aux_sym_3989) (hε : 0 ≤ ε)
    (hyp : ∀ w : aux_sym_3096 p M, aux_sym_2804 w ≤ k * ℓ → ∀ A' ⊆ A,
      (𝔼 θ, if cls θ ∈ A' then AuxNs4528.aux_sym_281 (cls θ) (aux_sym_5829 θ) w - Ψ (cls θ) w else 0) ≤ ε) :
    (𝔼 x : Fin k → h_step_39495, if auxDef_8977 cls A x then aux_sym_2804 (finsetDef_241 p cls aux_sym_5829 x) ^ 2 else 0) ≤
      (𝔼 x : Fin k → h_step_39495, if auxDef_8977 cls A x then
          (∑ j, Ψ (cls (x j)) (finsetDef_241 p cls aux_sym_5829 x)) - (finsetDef_241 p cls aux_sym_5829 x).aux_sym_92 else 0) +
        k * (ε + ℓ ^ 2 + ℓ * aux_sym_3989) := by
  classical
  have hℓ : 0 ≤ ℓ := (aux_sym_6881 _).trans (aux_sym_9320 (Classical.arbitrary h_step_39495))
  have hc0 : 0 ≤ ℓ ^ 2 + ℓ * aux_sym_3989 := by positivity
  set T : Fin k → (Fin k → h_step_39495) → ℝ := fun j x =>
    AuxNs4528.aux_sym_281 (cls (x j)) (aux_sym_5829 (x j)) (finsetDef_241 p cls aux_sym_5829 x) - Ψ (cls (x j)) (finsetDef_241 p cls aux_sym_5829 x) with hT
  have aux_sym_2202 : ∀ x : Fin k → h_step_39495, (if auxDef_8977 cls A x then aux_sym_2804 (finsetDef_241 p cls aux_sym_5829 x) ^ 2 else 0) =
      (if auxDef_8977 cls A x then (∑ j, Ψ (cls (x j)) (finsetDef_241 p cls aux_sym_5829 x)) - (finsetDef_241 p cls aux_sym_5829 x).aux_sym_92
        else 0) + ∑ j, (if auxDef_8977 cls A x then T j x else 0) := by
    intro x
    by_cases hg : auxDef_8977 cls A x
    · simp only [if_pos hg]
      have aux_sym_7270 : finsetDef_241 p cls aux_sym_5829 x = finsetDef_275 p cls aux_sym_5829 x := by
        unfold finsetDef_241 finsetDef_275
        congr
        funext v
        unfold auxDef_3262
        congr
      have H : AuxNs4528.AuxNs3240 (Finset.univ.image (cls ∘ x)) (auxDef_3262 cls aux_sym_5829 x) (finsetDef_275 p cls aux_sym_5829 x) :=
        aux_lem_17755 p (Finset.univ.image (cls ∘ x)) (auxDef_3262 cls aux_sym_5829 x)
      rw [← aux_sym_7270] at H
      have hs : ∑ v ∈ Finset.univ.image (cls ∘ x), AuxNs4528.aux_sym_281 v (auxDef_3262 cls aux_sym_5829 x v) (finsetDef_241 p cls aux_sym_5829 x) =
          ∑ i, AuxNs4528.aux_sym_281 (cls (x i)) (aux_sym_5829 (x i)) (finsetDef_241 p cls aux_sym_5829 x) :=
        finset_sum_eq_lem_35 aux_sym_5829 hg.1 (fun v z => AuxNs4528.aux_sym_281 v z (finsetDef_241 p cls aux_sym_5829 x))
      have e1 : aux_sym_2804 (finsetDef_241 p cls aux_sym_5829 x) ^ 2 =
          (∑ i, AuxNs4528.aux_sym_281 (cls (x i)) (aux_sym_5829 (x i)) (finsetDef_241 p cls aux_sym_5829 x)) - (finsetDef_241 p cls aux_sym_5829 x).aux_sym_92 := by
        rw [← H.eq]
        unfold AuxNs4528.AuxNs6552
        rw [hs]
      rw [e1]
      simp only [hT]
      rw [Finset.sum_sub_distrib]
      ring
    · simp [if_neg hg]
  have hj : ∀ j : Fin k, (𝔼 x : Fin k → h_step_39495, if auxDef_8977 cls A x then T j x else 0) ≤
      ε + (ℓ ^ 2 + ℓ * aux_sym_3989) := by
    intro j
    rw [← aux_eq_lem_11751 j]
    refine (Finset.expect_le_expect fun x _ => ?_).trans
      (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
    set y : {i // i ≠ j} → h_step_39495 := fun i => x i with hy
    set w := finsetDef_275 p cls aux_sym_5829 y with hw
    set AuxNs2885 : Prop := Function.Injective (cls ∘ y) ∧ ∀ i, cls (y i) ∈ A with h_step_6722
    set A' : Set (OnePoint K) := if AuxNs2885 then A \ Set.range (cls ∘ y) else ∅ with hA'
    have h_step_16422 : A' ⊆ A := by
      simp only [hA']
      split_ifs
      · exact Set.diff_subset
      · exact Set.empty_subset _
    have h_step_12352 : ∀ θ, (fun i : {i // i ≠ j} => Function.update x j θ i) = y :=
      fun θ => funext fun i => Function.update_of_ne i.2 _ _
    have h_step_52168 : ∀ θ, auxDef_8977 cls A (Function.update x j θ) ↔ cls θ ∈ A' := by
      intro θ
      constructor
      · rintro ⟨hinj, aux_sym_7472⟩
        have hG : AuxNs2885 := by
          refine ⟨fun a b hab => Subtype.ext (@hinj a b ?_), fun i => ?_⟩
          · simpa [hy, Function.comp, Function.update_of_ne a.2, Function.update_of_ne b.2] using hab
          · simpa [hy, Function.update_of_ne i.2] using aux_sym_7472 i
        simp only [hA', if_pos hG]
        refine ⟨by simpa using aux_sym_7472 j, ?_⟩
        rintro ⟨i, hi⟩
        apply i.2
        apply hinj
        simpa [hy, Function.comp, Function.update_of_ne i.2] using hi
      · intro hθ
        by_cases hG : AuxNs2885
        · simp only [hA', if_pos hG] at hθ
          obtain ⟨h_step_11789, h_step_33977⟩ := hθ
          obtain ⟨hinj, aux_sym_7472⟩ := hG
          refine ⟨fun a b hab => ?_, fun i => ?_⟩
          · by_cases ha : a = j <;> by_cases hb : b = j
            · rw [ha, hb]
            · exfalso
              apply h_step_33977
              refine ⟨⟨b, hb⟩, ?_⟩
              subst ha
              simpa [hy, Function.comp, Function.update_of_ne hb] using hab.symm
            · exfalso
              apply h_step_33977
              refine ⟨⟨a, ha⟩, ?_⟩
              subst hb
              simpa [hy, Function.comp, Function.update_of_ne ha] using hab
            · have := @hinj ⟨a, ha⟩ ⟨b, hb⟩
                (by simpa [hy, Function.comp, Function.update_of_ne ha, Function.update_of_ne hb] using hab)
              exact congrArg Subtype.val this
          · by_cases hi : i = j
            · subst hi
              simpa using h_step_11789
            · simpa [hy, Function.update_of_ne hi] using aux_sym_7472 ⟨i, hi⟩
        · simp only [hA', if_neg hG] at hθ
          exact hθ.elim
    have hwn : aux_sym_2804 w ≤ k * ℓ := by
      refine (card_le_lem_8 cls y hℓ aux_sym_9320).trans (mul_le_mul_of_nonneg_right ?_ hℓ)
      exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (Fintype.card_fin k))
    have h_step_8572 : ∀ θ, (if auxDef_8977 cls A (Function.update x j θ) then T j (Function.update x j θ) else 0) ≤
        (if cls θ ∈ A' then AuxNs4528.aux_sym_281 (cls θ) (aux_sym_5829 θ) w - Ψ (cls θ) w else 0) +
          (if cls θ ∈ A' then ℓ ^ 2 + ℓ * aux_sym_3989 else 0) := by
      intro θ
      by_cases hg : auxDef_8977 cls A (Function.update x j θ)
      · have hθ : cls θ ∈ A' := (h_step_52168 θ).1 hg
        rw [if_pos hg, if_pos hθ, if_pos hθ]
        have hxj : Function.update x j θ j = θ := by simp
        have hd : dist (finsetDef_241 p cls aux_sym_5829 (Function.update x j θ)) w ≤ aux_sym_2804 (aux_sym_5829 θ) := by
          have h1 := dist_le_lem_309 (p := p) aux_sym_5829 hg.1 j
          rw [h_step_12352 θ, hxj] at h1
          have aux_sym_7270 : finsetDef_241 p cls aux_sym_5829 (Function.update x j θ) = finsetDef_275 p cls aux_sym_5829 (Function.update x j θ) := by
            unfold finsetDef_241 finsetDef_275
            congr
            funext v
            unfold auxDef_3262
            congr
          rw [aux_sym_7270]
          exact h1
        have hd' : dist (finsetDef_241 p cls aux_sym_5829 (Function.update x j θ)) w ≤ ℓ := hd.trans (aux_sym_9320 θ)
        simp only [hT, hxj]
        have c1 := AuxNs4528.dist_le_lem_65 (finsetDef_241 p cls aux_sym_5829 (Function.update x j θ)) w (cls θ) (aux_sym_5829 θ)
        have c2 := hΨ (cls θ) w (finsetDef_241 p cls aux_sym_5829 (Function.update x j θ))
        rw [dist_comm] at c2
        have m1 : aux_sym_2804 (aux_sym_5829 θ) * dist (finsetDef_241 p cls aux_sym_5829 (Function.update x j θ)) w ≤ ℓ * ℓ :=
          mul_le_mul (aux_sym_9320 θ) hd' dist_nonneg hℓ
        have aux_sym_1112 : aux_sym_3989 * dist (finsetDef_241 p cls aux_sym_5829 (Function.update x j θ)) w ≤ aux_sym_3989 * ℓ :=
          mul_le_mul_of_nonneg_left hd' h_step_30142
        have aux_sym_7858 : ℓ ^ 2 + ℓ * aux_sym_3989 = ℓ * ℓ + aux_sym_3989 * ℓ := by ring
        rw [aux_sym_7858]
        linarith
      · have hθ : cls θ ∉ A' := fun h => hg ((h_step_52168 θ).2 h)
        rw [if_neg hg, if_neg hθ, if_neg hθ, add_zero]
    calc (𝔼 θ, if auxDef_8977 cls A (Function.update x j θ) then T j (Function.update x j θ) else 0)
        ≤ 𝔼 θ, ((if cls θ ∈ A' then AuxNs4528.aux_sym_281 (cls θ) (aux_sym_5829 θ) w - Ψ (cls θ) w else 0) +
            (if cls θ ∈ A' then ℓ ^ 2 + ℓ * aux_sym_3989 else 0)) := Finset.expect_le_expect fun θ _ => h_step_8572 θ
      _ = (𝔼 θ, if cls θ ∈ A' then AuxNs4528.aux_sym_281 (cls θ) (aux_sym_5829 θ) w - Ψ (cls θ) w else 0) +
            𝔼 θ, (if cls θ ∈ A' then ℓ ^ 2 + ℓ * aux_sym_3989 else 0) := Finset.expect_add_distrib _ _ _
      _ ≤ ε + (ℓ ^ 2 + ℓ * aux_sym_3989) := by
          gcongr
          · exact hyp w hwn A' h_step_16422
          · refine (Finset.expect_le_expect fun θ _ => ?_).trans
              (le_of_eq (Finset.expect_const Finset.univ_nonempty _))
            split_ifs
            · exact le_rfl
            · exact hc0
  calc (𝔼 x : Fin k → h_step_39495, if auxDef_8977 cls A x then aux_sym_2804 (finsetDef_241 p cls aux_sym_5829 x) ^ 2 else 0)
      = 𝔼 x : Fin k → h_step_39495, ((if auxDef_8977 cls A x then (∑ j, Ψ (cls (x j)) (finsetDef_241 p cls aux_sym_5829 x)) -
          (finsetDef_241 p cls aux_sym_5829 x).aux_sym_92 else 0) + ∑ j, (if auxDef_8977 cls A x then T j x else 0)) :=
        Finset.expect_congr rfl fun x _ => aux_sym_2202 x
    _ = (𝔼 x : Fin k → h_step_39495, if auxDef_8977 cls A x then (∑ j, Ψ (cls (x j)) (finsetDef_241 p cls aux_sym_5829 x)) -
          (finsetDef_241 p cls aux_sym_5829 x).aux_sym_92 else 0) + ∑ j, 𝔼 x : Fin k → h_step_39495, (if auxDef_8977 cls A x then T j x else 0) := by
        rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    _ ≤ (𝔼 x : Fin k → h_step_39495, if auxDef_8977 cls A x then (∑ j, Ψ (cls (x j)) (finsetDef_241 p cls aux_sym_5829 x)) -
          (finsetDef_241 p cls aux_sym_5829 x).aux_sym_92 else 0) + ∑ _j : Fin k, (ε + (ℓ ^ 2 + ℓ * aux_sym_3989)) := by
        gcongr with j
        exact hj j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end aux_sym_9833
