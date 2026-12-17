module
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Ideal.IdealRingHomZmodEq3
public import Proofs.ZMod.ZmodFinsetCardEq14

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_1256
open aux_sym_4249.aux_sym_1256.AuxNs325 aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

private theorem eq_of_ring_hom_lem_385 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ}
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) {t t' : O} (h : zmodDef_268 b q t = zmodDef_268 b q t') : ι t = ι t' := by
  have h1 : zmodDef_268 b q (t - t') = 0 := by
    have e := map_sub (auxDef_1389 b q) t t'
    simp only [aux_eq_lem_477] at e
    rw [e, h, sub_self]
  rw [aux_iff_lem_1756] at h1
  have h2 : t - t' ∈ RingHom.ker ι :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)) h1
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

private theorem aux_sym_9259 {K : Type} [CommRing K] {ι : O →+* K} {π : O} {s : ℕ}
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) : π ∈ RingHom.ker ι ∧ ((s : ℕ) : O) ∈ RingHom.ker ι := by
  rw [← hπ]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem ring_hom_mem_lem {K : Type} [CommRing K] {ι : O →+* K} {s : ℕ} (hs : ((s : ℕ) : O) ∈ RingHom.ker ι)
    {N : ℕ} (hN : s ∣ N) : ((N : ℕ) : O) ∈ RingHom.ker ι := by
  obtain ⟨k, rfl⟩ := hN
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hs

private theorem eq_of_ring_hom_zmod_lem_9 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {s : ℕ}
    (hs : ((s : ℕ) : O) ∈ RingHom.ker ι) {q q' : ℕ} {x : aux_sym_8728 D q} {l : aux_sym_8728 D q'}
    (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) : ι (aux_sym_1850 b x) = ι (aux_sym_1850 b l) := by
  apply eq_of_ring_hom_lem_385 ι b hs
  funext j
  simp only [zmodDef_268, aux_eq_lem_9834, Int.cast_natCast]
  exact hx j

private theorem eq_of_ring_hom_lem_386 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (t : O) : ι (aux_sym_1850 b (zmodDef_268 b q t)) = ι t :=
  eq_of_ring_hom_lem_385 ι b hq (aux_eq_lem_2846 b _)

private theorem eq_of_ring_hom_lem_216 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (hq : ((q : ℕ) : O) ∈ RingHom.ker ι) (x : aux_sym_8728 D q) (t : O) : ι (aux_sym_1850 b (auxDef_3892 b x t)) = ι (aux_sym_1850 b x) + ι t := by
  rw [← map_add]
  apply eq_of_ring_hom_lem_385 ι b hq
  rw [aux_eq_lem_2846, aux_eq_lem_9790, aux_eq_lem_2846]
  rfl

def auxDef_8811 (b : Module.Basis D ℤ O) (π : O) (s N : ℕ) {N₁ ρ M : ℕ} (x : aux_sym_8728 D N₁) (r : aux_sym_8728 D ρ)
    (z : aux_sym_8728 D M) : aux_sym_8728 D N :=
  zmodDef_268 b N (aux_sym_1850 b (auxDef_3892 b x (π * aux_sym_1850 b r)) + (s : O) * aux_sym_1850 b z)

theorem eq_of_ideal_ring_hom_lem_5 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O} {s N N₁ ρ M : ℕ}
    [NeZero N] [NeZero N₁] (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_step_49718 : s ∣ N₁) {x : aux_sym_8728 D N₁}
    {l : aux_sym_8728 D N} (hx : ∀ j, (((x j).val : ℕ) : ZMod s) = (((l j).val : ℕ) : ZMod s)) (r : aux_sym_8728 D ρ)
    (z : aux_sym_8728 D M) : ι (aux_sym_1850 b (auxDef_8811 b π s N x r z)) = ι (aux_sym_1850 b l) := by
  obtain ⟨h_step_21499, hsk⟩ := aux_sym_9259 hπ
  have h_step_35146 := ring_hom_mem_lem hsk (show s ∣ N from ⟨M, hNM⟩)
  have h_step_54256 := ring_hom_mem_lem hsk h_step_49718
  unfold auxDef_8811
  rw [eq_of_ring_hom_lem_386 ι b h_step_35146, map_add, map_mul, RingHom.mem_ker.mp hsk, zero_mul, add_zero,
    eq_of_ring_hom_lem_216 ι b h_step_54256, map_mul, RingHom.mem_ker.mp h_step_21499, zero_mul, add_zero]
  exact eq_of_ring_hom_zmod_lem_9 ι b hsk hx

theorem of_ideal_ring_hom_lem_8 {K : Type} [CommRing K] (ι : O →+* K) (b : Module.Basis D ℤ O) {π : O}
    {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero ρ] [NeZero M]
    (hπ : Ideal.span {π, (s : O)} = RingHom.ker ι) (hNM : N = s * M) (h_step_49718 : s ∣ N₁) (h_step_3054 : s ∣ ρ)
    {L : aux_sym_1797 → aux_sym_8728 D N} (hL : AuxNs2909 L) {X₁ : aux_sym_1797 → aux_sym_8728 D N₁}
    (hX : ∀ ω j, (((X₁ ω j).val : ℕ) : ZMod s) = (((L ω j).val : ℕ) : ZMod s))
    {R : aux_sym_1797 → aux_sym_8728 D ρ} {Z' : aux_sym_1797 → aux_sym_8728 D M} (h_step_42381 : AuxNs2909 fun ω => (R ω, Z' ω)) {Δ : Type} {W : aux_sym_1797 → Δ}
    (hW : Loc W) (hi : Indep (fun ω => (R ω, Z' ω)) (fun ω => (W ω, L ω, X₁ ω)))
    (h_step_31911 : Indep (fun ω => ι (aux_sym_1850 b (L ω))) W) :
    AuxNs2909 (fun ω => auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω)) ∧
      Indep (fun ω => auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω)) W := by
  classical
  obtain ⟨h_step_21499, hsk⟩ := aux_sym_9259 hπ
  have h_step_35146 := ring_hom_mem_lem hsk (show s ∣ N from ⟨M, hNM⟩)
  obtain ⟨K₀, hK₀⟩ := AuxNs6220.finset_card_eq_of_ideal_lem ι b hπ hNM h_step_49718 h_step_3054 (D := D)
  have hK : ∀ (x : aux_sym_8728 D N₁) (c : aux_sym_8728 D N),
      (Finset.univ.filter fun e : aux_sym_8728 D ρ × aux_sym_8728 D M => auxDef_8811 b π s N x e.1 e.2 = c).card =
        if ι (aux_sym_1850 b c) = ι (aux_sym_1850 b x) then K₀ else 0 := fun x c => hK₀ x c
  have hX₁ : Loc X₁ := hi.2.1.comp (fun p : Δ × aux_sym_8728 D N × aux_sym_8728 D N₁ => p.2.2)
  have h_step_24291 : ∀ ω, ι (aux_sym_1850 b (X₁ ω)) = ι (aux_sym_1850 b (L ω)) := fun ω => eq_of_ring_hom_zmod_lem_9 ι b hsk (hX ω)
  have key : ∀ (c : aux_sym_8728 D N) (w : Δ),
      aux_sym_297 (fun ω => auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω) = c ∧ W ω = w) =
        (K₀ : ℝ) / Fintype.card (aux_sym_8728 D ρ × aux_sym_8728 D M) * aux_sym_297 (fun ω => ι (aux_sym_1850 b (L ω)) = ι (aux_sym_1850 b c)) *
          aux_sym_297 (fun ω => W ω = w) := by
    intro c w
    have e1 := aux_eq_lem_14091 h_step_42381 hi (fun (aux_sym_9820 : Δ × aux_sym_8728 D N × aux_sym_8728 D N₁) (e : aux_sym_8728 D ρ × aux_sym_8728 D M) =>
      auxDef_8811 b π s N aux_sym_9820.2.2 e.1 e.2 = c ∧ aux_sym_9820.1 = w)
    simp only at e1
    rw [e1, Fintype.expect_eq_sum_div_card]
    have e2 : ∀ e : aux_sym_8728 D ρ × aux_sym_8728 D M, aux_sym_297 (fun ω => auxDef_8811 b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w) =
        ∑ x : aux_sym_8728 D N₁, if auxDef_8811 b π s N x e.1 e.2 = c then aux_sym_297 (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro e
      have hA : Loc fun ω => auxDef_8811 b π s N (X₁ ω) e.1 e.2 = c ∧ W ω = w :=
        (hX₁.aux_sym_352 hW).comp (fun p => auxDef_8811 b π s N p.1 e.1 e.2 = c ∧ p.2 = w)
      rw [sum_eq_of_finset_lem_107 hA hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · exact aux_sym_1069.aux_eq_lem_4678 fun ω => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [h.2]; exact hx, h.1⟩, h.2⟩⟩
      · exact aux_eq_zero_lem_86 fun ω h => hx (by rw [← h.2]; exact h.1.1)
    simp_rw [e2]
    rw [Finset.sum_comm]
    have aux_sym_7858 : ∀ x : aux_sym_8728 D N₁, (∑ e : aux_sym_8728 D ρ × aux_sym_8728 D M,
        if auxDef_8811 b π s N x e.1 e.2 = c then aux_sym_297 (fun ω => W ω = w ∧ X₁ ω = x) else 0) =
          if ι (aux_sym_1850 b c) = ι (aux_sym_1850 b x) then (K₀ : ℝ) * aux_sym_297 (fun ω => W ω = w ∧ X₁ ω = x) else 0 := by
      intro x
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hK x c]
      split_ifs <;> simp
    simp_rw [aux_sym_7858]
    have hA' : Loc fun ω => ι (aux_sym_1850 b (L ω)) = ι (aux_sym_1850 b c) ∧ W ω = w :=
      (hL.1.aux_sym_352 hW).comp (fun p => ι (aux_sym_1850 b p.1) = ι (aux_sym_1850 b c) ∧ p.2 = w)
    have aux_sym_755 : (∑ x : aux_sym_8728 D N₁, if ι (aux_sym_1850 b c) = ι (aux_sym_1850 b x) then (K₀ : ℝ) * aux_sym_297 (fun ω => W ω = w ∧ X₁ ω = x)
        else 0) = K₀ * aux_sym_297 (fun ω => ι (aux_sym_1850 b (L ω)) = ι (aux_sym_1850 b c) ∧ W ω = w) := by
      rw [sum_eq_of_finset_lem_107 hA' hX₁ (s := Finset.univ) (fun _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · congr 1
        refine aux_sym_1069.aux_eq_lem_4678 fun ω => ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rw [← h_step_24291 ω, h.2]
        exact hx.symm
      · have h0 : aux_sym_297 (fun ω => (ι (aux_sym_1850 b (L ω)) = ι (aux_sym_1850 b c) ∧ W ω = w) ∧ X₁ ω = x) = 0 :=
          aux_eq_zero_lem_86 fun ω h => hx (by rw [← h.2, h_step_24291 ω]; exact h.1.1.symm)
        rw [h0, mul_zero]
    rw [aux_sym_755]
    have aux_sym_6595 := aux_eq_lem_13949 h_step_31911 (fun k => k = ι (aux_sym_1850 b c)) w
    rw [aux_sym_6595]
    ring
  have h_step_46249 : Loc fun ω => auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω) :=
    (hX₁.aux_sym_352 h_step_42381.1).comp (fun p => auxDef_8811 b π s N p.1 p.2.1 p.2.2)
  obtain ⟨aux_sym_8799, h_step_12165⟩ := aux_sym_7059 hW
  have aux_sym_5452 : ∀ c : aux_sym_8728 D N, aux_sym_297 (fun ω => auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      (K₀ : ℝ) / Fintype.card (aux_sym_8728 D ρ × aux_sym_8728 D M) * aux_sym_297 (fun ω => ι (aux_sym_1850 b (L ω)) = ι (aux_sym_1850 b c)) := by
    intro c
    have hA : Loc fun ω => auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω) = c := h_step_46249.comp (fun d => d = c)
    rw [sum_eq_of_finset_lem_107 hA hW h_step_12165]
    simp_rw [key]
    rw [← Finset.mul_sum, sum_eq_lem_669 hW h_step_12165, mul_one]
  have aux_sym_1264 : ∀ a a' : aux_sym_8728 D N, ι (aux_sym_1850 b (a + a')) = ι (aux_sym_1850 b a) + ι (aux_sym_1850 b a') := by
    intro a a'
    rw [← map_add]
    apply eq_of_ring_hom_lem_385 ι b h_step_35146
    rw [aux_eq_lem_2846, aux_eq_lem_9790, aux_eq_lem_2846, aux_eq_lem_2846]
  have h0 : ι (aux_sym_1850 b (0 : aux_sym_8728 D N)) = 0 := by
    have := aux_sym_1264 0 0
    rw [add_zero] at this
    linear_combination -this
  have fib : ∀ c : aux_sym_8728 D N, (Finset.univ.filter fun l : aux_sym_8728 D N => ι (aux_sym_1850 b l) = ι (aux_sym_1850 b c)).card =
      (Finset.univ.filter fun l : aux_sym_8728 D N => ι (aux_sym_1850 b l) = ι (aux_sym_1850 b (0 : aux_sym_8728 D N))).card := by
    intro c
    refine Finset.card_bij' (fun l _ => l - c) (fun l _ => l + c) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      have := aux_sym_1264 (l - c) c
      rw [sub_add_cancel] at this
      linear_combination hl - this - h0
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      linear_combination aux_sym_1264 l c + hl + h0
    · intro l _
      exact sub_add_cancel l c
    · intro l _
      exact add_sub_cancel_right l c
  have hpr : ∀ c : aux_sym_8728 D N, aux_sym_297 (fun ω => ι (aux_sym_1850 b (L ω)) = ι (aux_sym_1850 b c)) =
      aux_sym_297 (fun ω => ι (aux_sym_1850 b (L ω)) = ι (aux_sym_1850 b (0 : aux_sym_8728 D N))) := by
    intro c
    have ha := aux_eq_lem_12531 hL.1 (fun l => ι (aux_sym_1850 b l) = ι (aux_sym_1850 b c)) (s := Finset.univ) (fun _ => Finset.mem_univ _)
    have hb := aux_eq_lem_12531 hL.1 (fun l => ι (aux_sym_1850 b l) = ι (aux_sym_1850 b (0 : aux_sym_8728 D N))) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [ha, hb]
    simp_rw [hL.2]
    rw [Finset.sum_const, Finset.sum_const, fib c]
  have hκ : ∀ c : aux_sym_8728 D N, aux_sym_297 (fun ω => auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
      1 / Fintype.card (aux_sym_8728 D N) := by
    have aux_sym_3246 : ∀ c : aux_sym_8728 D N, aux_sym_297 (fun ω => auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω) = c) =
        aux_sym_297 (fun ω => auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω) = 0) := fun c => by rw [aux_sym_5452, aux_sym_5452, hpr c]
    have hsum := sum_eq_lem_669 h_step_46249 (s := Finset.univ) (fun _ => Finset.mem_univ _)
    simp_rw [aux_sym_3246] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    intro c
    rw [aux_sym_3246 c]
    have hpos : (0 : ℝ) < Fintype.card (aux_sym_8728 D N) := by exact_mod_cast Fintype.card_pos
    field_simp
    linarith
  refine ⟨⟨h_step_46249, hκ⟩, h_step_46249, hW, fun c w => ?_⟩
  rw [key, aux_sym_5452]

theorem card_le_lem_122 (b : Module.Basis D ℤ O) (π : O) {s N N₁ ρ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (h_step_49718 : s ∣ N₁) {X₁ : aux_sym_1797 → aux_sym_8728 D N₁} {R : aux_sym_1797 → aux_sym_8728 D ρ} {Z' : aux_sym_1797 → aux_sym_8728 D M}
    (aux_sym_5944 : AuxNs2909 Z') (hi : Indep Z' fun ω => (X₁ ω, R ω)) :
    aux_sym_297 (fun ω => aux_sym_1850 b (auxDef_8811 b π s N (X₁ ω) (R ω) (Z' ω)) ≠
      aux_sym_1850 b (auxDef_3892 b (X₁ ω) (π * aux_sym_1850 b (R ω))) + (s : O) * aux_sym_1850 b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N :=
  AuxNs6220.card_le_lem_427 b hNM h_step_49718 aux_sym_5944
    (aux_lem_22720 hi fun ω ω' h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2])

end aux_sym_9833.Field
