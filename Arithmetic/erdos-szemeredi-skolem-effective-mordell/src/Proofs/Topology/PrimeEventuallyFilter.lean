module

public import Proofs.Measure.MeasurePrimeTendstoLe3
public import Proofs.Measure.MeasurePrimeCoprime2

@[expose] public section

open Filter Topology

namespace aux_sym_4249.AuxNs1028
namespace AuxNs6363
variable {R : AuxNs6363} {Q Q' : (ℕ → ℕ) → Prop}

def AuxNs4317 (R : AuxNs6363) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.aux_sym_1167, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace AuxNs4317

theorem mono (h : R.AuxNs4317 Q) (imp : ∀ P, Q P → Q' P) : R.AuxNs4317 Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩

theorem aux_decl_400 (h : R.AuxNs4317 Q) (h' : R.AuxNs4317 Q') : R.AuxNs4317 fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩

theorem aux_lem_362 (h : ∀ P, Q P) : R.AuxNs4317 Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem aux_lem_508 {p : Prop} (h : p → R.AuxNs4317 Q) : R.AuxNs4317 fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact aux_lem_362 fun _ hp' => absurd hp' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.AuxNs4317 (Q t)) :
    R.AuxNs4317 fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact aux_lem_362 fun _ => isEmptyElim
  obtain ⟨item, aux_sym_1139⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, aux_sym_1167, sub⟩ := R.eventually_filter_mem_lem_4 (fun m => A (item m)) fun m => hA _
  refine ⟨_, aux_sym_1167, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := aux_sym_1139 t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi

theorem aux_decl_65 {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.AuxNs4317 (Q t)) :
    R.AuxNs4317 fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩

theorem aux_sym_3478 (h : R.AuxNs4317 Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.aux_sym_3054 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.aux_sym_1167 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, aux_sym_3054, aux_sym_1167, sub⟩ := R.eventually_filter_mem_lem_4 (fun _ => A) fun _ => hA
  refine ⟨𝒢, aux_sym_3054, aux_sym_1167, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end AuxNs4317

theorem eventually_filter_eq_lem_15 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterComapDef, q p) : R.AuxNs4317 fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.prime_eventually_iff_lem.1 h).and R.eventually_mem_lem_5, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
  have prime : (P i).Prime := (R.aux_lem_5941 hi.2 aux_sym_5952).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩

theorem eventually_filter_mem_lem_3 : R.AuxNs4317 fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i := ⟨_, R.eventually_mem_lem_5, fun _ h => h⟩

theorem of_eventually_filter_lem_12 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) : (aux_sym_360.fin P).AuxNs149 R := by
  have aux_sym_5952 := tendsto_filter_lem_9 (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, aux_sym_5952] with i hi aux_sym_5952 using (R.aux_lem_5941 hi aux_sym_5952).1.two_le
  · filter_upwards [h, aux_sym_5952] with i hi aux_sym_5952
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [aux_sym_360.u, aux_sym_2745, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.aux_lem_5941 hi aux_sym_5952).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num

theorem aux_lem_22127 : R.AuxNs4317 fun P => (aux_sym_360.fin P).AuxNs149 R := eventually_filter_mem_lem_3.mono fun _ => of_eventually_filter_lem_12

end AuxNs6363
end aux_sym_4249.AuxNs1028
