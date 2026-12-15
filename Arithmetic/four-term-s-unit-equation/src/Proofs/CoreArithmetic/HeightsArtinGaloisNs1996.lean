module

public import Proofs.ConvexMeasure.HeightsCardEventually6
public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226

@[expose] public section

open Filter Topology

namespace PlacedTensorLiouville.Heights
namespace ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052} {Q Q' : (ℕ → ℕ) → Prop}

def ArtinGaloisNs1996 (R : ConvexMeasureNs2052) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.convexMeasureDef_102, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace ArtinGaloisNs1996

theorem mono (h : R.ArtinGaloisNs1996 Q) (imp : ∀ P, Q P → Q' P) : R.ArtinGaloisNs1996 Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩

theorem core_arithmetic_eq_lem_264 (h : R.ArtinGaloisNs1996 Q) (h' : R.ArtinGaloisNs1996 Q') : R.ArtinGaloisNs1996 fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩

theorem core_arithmetic_eq_lem_180 (h : ∀ P, Q P) : R.ArtinGaloisNs1996 Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem core_arithmetic_eq_lem_240 {p : Prop} (h : p → R.ArtinGaloisNs1996 Q) : R.ArtinGaloisNs1996 fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact core_arithmetic_eq_lem_180 fun _ hp' => absurd hp' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.ArtinGaloisNs1996 (Q t)) :
    R.ArtinGaloisNs1996 fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact core_arithmetic_eq_lem_180 fun _ => isEmptyElim
  obtain ⟨item, combinatorics_graph_eq_lem_462⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, convexMeasureDef_102, sub⟩ := R.abs_eventually_lem_8 (fun m => A (item m)) fun m => hA _
  refine ⟨_, convexMeasureDef_102, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := combinatorics_graph_eq_lem_462 t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi

theorem core_arithmetic_mem_lem_4 {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.ArtinGaloisNs1996 (Q t)) :
    R.ArtinGaloisNs1996 fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩

theorem core_arithmetic_eventually_of_abs_lem (h : R.ArtinGaloisNs1996 Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.coreArithmeticDef_804 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.convexMeasureDef_102 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, coreArithmeticDef_804, convexMeasureDef_102, sub⟩ := R.abs_eventually_lem_8 (fun _ => A) fun _ => hA
  refine ⟨𝒢, coreArithmeticDef_804, convexMeasureDef_102, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end ArtinGaloisNs1996

theorem prime_eventually_lem_6 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.primeDef_32, q p) : R.ArtinGaloisNs1996 fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.prime_prop_lem_14.1 h).and R.prime_eventually_lem_12, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
  have prime : (P i).Prime := (R.matrix_linear_mem_lem_464 hi.2 matrix_eq_zero_lem_168).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩

theorem core_arithmetic_eventually_lem_30 : R.ArtinGaloisNs1996 fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i := ⟨_, R.prime_eventually_lem_12, fun _ h => h⟩

theorem core_arithmetic_eq_lem_7640 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) : (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R := by
  have matrix_eq_zero_lem_168 := tendsto_abs_eventually_lem_2 (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, matrix_eq_zero_lem_168] with i hi matrix_eq_zero_lem_168 using (R.matrix_linear_mem_lem_464 hi matrix_eq_zero_lem_168).1.two_le
  · filter_upwards [h, matrix_eq_zero_lem_168] with i hi matrix_eq_zero_lem_168
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [CoreArithmeticNs226.u, IsAbelianHeightsLePred24, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.matrix_linear_mem_lem_464 hi matrix_eq_zero_lem_168).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num

theorem core_arithmetic_eq_lem_17078 : R.ArtinGaloisNs1996 fun P => (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R := core_arithmetic_eventually_lem_30.mono fun _ => core_arithmetic_eq_lem_7640

end ConvexMeasureNs2052
end PlacedTensorLiouville.Heights
