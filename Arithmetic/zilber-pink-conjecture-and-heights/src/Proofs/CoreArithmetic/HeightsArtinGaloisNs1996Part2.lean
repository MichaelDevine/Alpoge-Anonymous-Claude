module
public import Proofs.ConvexMeasure.HeightsCardEventually6Part2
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
  let ⟨A, hA, hQ⟩ := h
  ⟨A, hA, fun P hP => imp P (hQ P hP)⟩

theorem core_arithmetic_eq_lem_264 (h : R.ArtinGaloisNs1996 Q) (h' : R.ArtinGaloisNs1996 Q') : R.ArtinGaloisNs1996 fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨B, hB, hQ'⟩ := h'
  exact ⟨A ∩ B, inter_mem hA hB,
    fun P hP => ⟨hQ P (hP.mono fun _ h => h.1), hQ' P (hP.mono fun _ h => h.2)⟩⟩

theorem core_arithmetic_eq_lem_180 (h : ∀ P, Q P) : R.ArtinGaloisNs1996 Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem core_arithmetic_eq_lem_240 {p : Prop} (h : p → R.ArtinGaloisNs1996 Q) : R.ArtinGaloisNs1996 fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact core_arithmetic_eq_lem_180 fun _ h' => absurd h' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.ArtinGaloisNs1996 (Q t)) :
    R.ArtinGaloisNs1996 fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact core_arithmetic_eq_lem_180 fun _ t => isEmptyElim t
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, h𝒢, core_arithmetic_prop_lem_2620⟩ := R.abs_eventually_lem_8 (fun m => A (e m)) fun m => hA (e m)
  refine ⟨_, h𝒢, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := he t
  exact hQ _ P ((hP.and (core_arithmetic_prop_lem_2620 m)).mono fun i hi => hi.2 _ hi.1)

theorem core_arithmetic_mem_lem_4 {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.ArtinGaloisNs1996 (Q t)) :
    R.ArtinGaloisNs1996 fun P => ∀ t ∈ s, Q t P := by
  have : Countable s := hs.to_subtype
  exact (all (Q := fun (t : s) => Q t) fun t => h t t.2).mono fun P hP t ht => hP ⟨t, ht⟩

theorem core_arithmetic_eventually_of_abs_lem (h : R.ArtinGaloisNs1996 Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.coreArithmeticDef_804 i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.convexMeasureDef_102 ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, h_le_hyp_860, h𝒢, core_arithmetic_prop_lem_2620⟩ := R.abs_eventually_lem_8 (fun _ => A) fun _ => hA
  exact ⟨𝒢, h_le_hyp_860, h𝒢, fun P hP => hQ P ((hP.and (core_arithmetic_prop_lem_2620 0)).mono fun i hi => hi.2 _ hi.1)⟩
end ArtinGaloisNs1996

theorem prime_eventually_lem_6 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.primeDef_32, q p) : R.ArtinGaloisNs1996 fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  classical
  have hprime : ∀ᶠ p in R.convexMeasureDef_102, p.2.Prime := R.prime_eventually_lem_12.mono fun _ hp => (Finset.mem_filter.1 hp).2
  refine ⟨_, hprime.and (R.prime_prop_lem_14.1 h), fun P hP => ?_⟩
  refine ⟨fun i => if hi : (P i).Prime then ⟨P i, hi⟩ else ⟨2, Nat.prime_two⟩, hP.mono fun i hi => ?_⟩
  obtain ⟨hp, hq⟩ : (P i).Prime ∧ ∀ h : (P i).Prime, q (i, ⟨P i, h⟩) := hi
  simp only [hp, ↓reduceDIte]
  exact ⟨trivial, hq hp⟩

theorem core_arithmetic_eventually_lem_30 : R.ArtinGaloisNs1996 fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i :=
  ⟨_, R.prime_eventually_lem_12, fun _ hP => hP⟩

theorem core_arithmetic_eq_lem_7640 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) : (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R := by
  have matrix_eq_zero_lem_168 := tendsto_abs_eventually_lem_2 (R := R) |>.eventually_ge_atTop 1
  refine ⟨h.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h' => CoreArithmeticNs226.noConfusion h'⟩
  filter_upwards [h, matrix_eq_zero_lem_168] with i hi hJi
  have hP : (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.matrix_linear_mem_lem_464 hi hJi).2.2.1
  have h1 := Real.add_one_le_exp (R.J i)
  have h_step_hyp_48100 : R.J i ^ 10 ≤ Real.exp (R.J i) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
  have hsplit : Real.exp (11 * R.J i) = Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [hsplit]
  simp only [CoreArithmeticNs226.u, IsAbelianHeightsLePred24, Int.cast_natCast, Nat.abs_cast]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ R.J i by linarith) 10]

theorem core_arithmetic_eq_lem_17078 : R.ArtinGaloisNs1996 fun P => (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R := core_arithmetic_eventually_lem_30.mono fun _ => core_arithmetic_eq_lem_7640

end ConvexMeasureNs2052
end PlacedTensorLiouville.Heights
