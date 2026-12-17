module
public import Proofs.ZMod.RingHomZmodSum
public import Proofs.Measure.MeasureZmodNnreal34
public import Proofs.ZMod.ZmodFinsetCardLe18
public import Proofs.ZMod.ZmodFinsetCardLe5
public import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem aux_exists_lem_62 {P n : ℕ} (hP : P.Prime) (h_step_44034 : m = P ^ n) (hn : n ≠ 0)
    (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : ∃ j, IsUnit (ρ (b j)) := by
  subst h_step_44034
  haveI : NeZero (P ^ n) := ⟨pow_ne_zero _ hP.ne_zero⟩
  haveI : Fact (1 < P ^ n) := ⟨Nat.one_lt_pow hn hP.one_lt⟩
  by_contra h
  push_neg at h
  have hdvd : ∀ x : ZMod (P ^ n), ¬ IsUnit x → ∃ y, x = (P : ZMod (P ^ n)) * y := by
    intro x hx
    have hnc : ¬ (x.val).Coprime (P ^ n) := fun hc =>
      hx (by rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime _ _).2 hc)
    have h_step_28935 : P ∣ x.val := by
      by_contra hnd
      exact hnc (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hP).2 hnd).symm)
    obtain ⟨k, hk⟩ := h_step_28935
    exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk]; push_cast; ring⟩
  choose y hy using fun j => hdvd _ (h j)
  have h1 : (1 : ZMod (P ^ n)) = ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * ρ (b j) := by
    conv_lhs => rw [← map_one ρ, ← b.sum_repr (1 : O)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
  have h2 : (1 : ZMod (P ^ n)) = P * ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j]
    ring
  have h0 : (1 : ZMod (P ^ n)) = 0 := by
    calc (1 : ZMod (P ^ n)) = 1 ^ n := (one_pow n).symm
      _ = (P : ZMod (P ^ n)) ^ n * (∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j) ^ n := by
          rw [← mul_pow, ← h2]
      _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact one_ne_zero h0

theorem zmod_sum_eq_of_ring_hom_lem {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : aux_sym_8728 D q) :
    ρ (aux_sym_1850 b x) = ∑ j, (((x j).val : ℕ) : ZMod m) * ρ (b j) := by
  show ρ (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

namespace RingHomZmodNs3

theorem zmod_sum_ne_of_ring_hom_lem {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (x : aux_sym_8728 D q) :
    ρ (aux_sym_1850 b x) = (((x j₀).val : ℕ) : ZMod m) * ρ (b j₀) +
      ∑ i : {i // i ≠ j₀}, (((x i.1).val : ℕ) : ZMod m) * ρ (b i.1) := by
  rw [zmod_sum_eq_of_ring_hom_lem, Fintype.sum_eq_add_sum_subtype_ne _ j₀]

end RingHomZmodNs3

theorem zmod_le_of_ring_hom_lem_4 {q : ℕ} [NeZero m] [NeZero q] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {X : aux_sym_1797 → aux_sym_8728 D q} (hX : AuxNs2909 X) {Δ : Type}
    {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hXZ : Indep X Z) (hm : m ≤ q) :
    ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ Indep E Z ∧ aux_sym_297 (fun ω => E ω ≠ ρ (aux_sym_1850 b (X ω))) ≤ (m : ℝ) / q := by
  obtain ⟨j₀, hu⟩ := hρ
  have h_step_16686 : AuxNs2909 (aux_sym_352 (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) :=
    aux_sym_1069.aux_lem_17925 hX (Equiv.piSplitAt j₀ fun _ => ZMod q)
  obtain ⟨hY, _, h_step_51055⟩ := aux_sym_3104.1 h_step_16686
  have h_step_2363 : Indep (aux_sym_352 (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) Z :=
    hXZ.mono (fun ω ω' h => congrArg (fun x : aux_sym_8728 D q => (x j₀, fun i : {i // i ≠ j₀} => x i.1)) h)
      (aux_sym_1069.aux_lem_22342 Z)
  have h_step_35546 := (Indep.aux_lem_58 h_step_2363.symm h_step_51055).2
  obtain ⟨E', h_step_42058, h_step_29075, h_step_1806⟩ := AuxNs325.aux_lem_8555 hm hY h_step_35546
  have hs := Indep.aux_sym_4519 h_step_42058 h_step_29075 fun w : Δ × ({i // i ≠ j₀} → ZMod q) =>
    (Units.mulRight hu.unit).trans
      (Equiv.addRight (∑ i : {i // i ≠ j₀}, (((w.2 i).val : ℕ) : ZMod m) * ρ (b i.1)))
  refine ⟨_, hs.1, hs.2.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_10186 _ _), ?_⟩
  refine (AuxNs325.aux_le_lem_3747 fun ω hω => ?_).trans h_step_1806
  intro heq
  apply hω
  rw [RingHomZmodNs3.zmod_sum_ne_of_ring_hom_lem b ρ j₀, ← heq]
  simp [IsUnit.unit_spec]

theorem card_sum_le_lem_56 {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → aux_sym_1797 → aux_sym_8728 D (q α)} (hX : AuxNs2909 fun o α => X α o)
    {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → aux_sym_1797 → aux_sym_8728 D m) (Q : (α : σ) → aux_sym_1797 → (D → Fin (q α / m))),
      AuxNs2909 (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, aux_sym_297 (fun o => aux_sym_1850 (b α) (X α o) ≠
          aux_sym_1850 (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α :=
  ZmodFinsetNs10.card_sum_le_lem_42 b hX aux_sym_5944 hXZ hm

end aux_sym_9833.Field
