module
public import Proofs.Measure.MeasurePrimeTendstoLe4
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
  let ⟨A, hA, hQ⟩ := h
  ⟨A, hA, fun P hP => imp P (hQ P hP)⟩

theorem aux_decl_400 (h : R.AuxNs4317 Q) (h' : R.AuxNs4317 Q') : R.AuxNs4317 fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨B, hB, hQ'⟩ := h'
  exact ⟨A ∩ B, inter_mem hA hB,
    fun P hP => ⟨hQ P (hP.mono fun _ h => h.1), hQ' P (hP.mono fun _ h => h.2)⟩⟩

theorem aux_lem_362 (h : ∀ P, Q P) : R.AuxNs4317 Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem aux_lem_508 {p : Prop} (h : p → R.AuxNs4317 Q) : R.AuxNs4317 fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact aux_lem_362 fun _ h' => absurd h' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.AuxNs4317 (Q t)) :
    R.AuxNs4317 fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact aux_lem_362 fun _ t => isEmptyElim t
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, h𝒢, aux_sym_7472⟩ := R.eventually_filter_mem_lem_4 (fun m => A (e m)) fun m => hA (e m)
  refine ⟨_, h𝒢, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := he t
  exact hQ _ P ((hP.and (aux_sym_7472 m)).mono fun i hi => hi.2 _ hi.1)

theorem aux_decl_65 {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.AuxNs4317 (Q t)) :
    R.AuxNs4317 fun P => ∀ t ∈ s, Q t P := by
  have : Countable s := hs.to_subtype
  exact (all (Q := fun (t : s) => Q t) fun t => h t t.2).mono fun P hP t ht => hP ⟨t, ht⟩

theorem aux_sym_3478 (h : R.AuxNs4317 Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.aux_sym_3054 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.aux_sym_1167 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, h_step_3053, h𝒢, aux_sym_7472⟩ := R.eventually_filter_mem_lem_4 (fun _ => A) fun _ => hA
  exact ⟨𝒢, h_step_3053, h𝒢, fun P hP => hQ P ((hP.and (aux_sym_7472 0)).mono fun i hi => hi.2 _ hi.1)⟩
end AuxNs4317

theorem eventually_filter_eq_lem_15 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterComapDef, q p) : R.AuxNs4317 fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  classical
  have hprime : ∀ᶠ p in R.aux_sym_1167, p.2.Prime := R.eventually_mem_lem_5.mono fun _ hp => (Finset.mem_filter.1 hp).2
  refine ⟨_, hprime.and (R.prime_eventually_iff_lem.1 h), fun P hP => ?_⟩
  refine ⟨fun i => if hi : (P i).Prime then ⟨P i, hi⟩ else ⟨2, Nat.prime_two⟩, hP.mono fun i hi => ?_⟩
  obtain ⟨hp, hq⟩ : (P i).Prime ∧ ∀ h : (P i).Prime, q (i, ⟨P i, h⟩) := hi
  simp only [hp, ↓reduceDIte]
  exact ⟨trivial, hq hp⟩

theorem eventually_filter_mem_lem_3 : R.AuxNs4317 fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i :=
  ⟨_, R.eventually_mem_lem_5, fun _ hP => hP⟩

theorem of_eventually_filter_lem_12 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) : (aux_sym_360.fin P).AuxNs149 R := by
  have aux_sym_5952 := tendsto_filter_lem_9 (R := R) |>.eventually_ge_atTop 1
  refine ⟨h.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h' => aux_sym_360.noConfusion h'⟩
  filter_upwards [h, aux_sym_5952] with i hi hJi
  have hP : (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.aux_lem_5941 hi hJi).2.2.1
  have h1 := Real.add_one_le_exp (R.J i)
  have h_step_42554 : R.J i ^ 10 ≤ Real.exp (R.J i) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
  have hsplit : Real.exp (11 * R.J i) = Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [hsplit]
  simp only [aux_sym_360.u, aux_sym_2745, Int.cast_natCast, Nat.abs_cast]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ R.J i by linarith) 10]

theorem aux_lem_22127 : R.AuxNs4317 fun P => (aux_sym_360.fin P).AuxNs149 R := eventually_filter_mem_lem_3.mono fun _ => of_eventually_filter_lem_12

end AuxNs6363
end aux_sym_4249.AuxNs1028
