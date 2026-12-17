module
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFinsetCard
import Proofs.Measure.MeasureZmodPrime87
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs21

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020

theorem aux_lt_lem_32 {m g j b : ℕ} (hg : g < m) (hj : j < b / m) : g + m * j < b := by
  have h1 : m * (j + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hj
  have h2 : m * (b / m) ≤ b := Nat.mul_div_le b m
  nlinarith

theorem zmod_card_le_lem_5 {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)]
    (m : ℕ) [NeZero m] (γ : Pl → ZMod m) :
    Fintype.card Γ * ∏ π, (q π / m) ≤
      Fintype.card {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} := by
  classical
  let g : Γ × (∀ π, Fin (q π / m)) →
      {a : (∀ π, ZMod (q π)) × Γ // (fun π => (((a.1 π).val : ℕ) : ZMod m)) = γ} :=
    fun x => ⟨(fun π => (((γ π).val + m * (x.2 π : ℕ) : ℕ) : ZMod (q π)), x.1), by
      funext π
      have hlt : (γ π).val + m * (x.2 π : ℕ) < q π := aux_lt_lem_32 (ZMod.val_lt _) (x.2 π).2
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      push_cast
      simp [ZMod.natCast_self, ZMod.natCast_zmod_val]⟩
  have hg : Function.Injective g := by
    rintro ⟨y, j⟩ ⟨y', j'⟩ h
    simp only [g, Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext h2 (funext fun π => ?_)
    have e := congrArg ZMod.val (congrFun h1 π)
    have hlt := aux_lt_lem_32 (ZMod.val_lt (γ π)) (j π).2
    have hlt' := aux_lt_lem_32 (ZMod.val_lt (γ π)) (j' π).2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at e
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel e))
  have := Fintype.card_le_of_injective g hg
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using this

theorem sum_prod_le_of_finset_lem_10 {ι : Type} (s : Finset ι) (a b : ι → ℝ) (aux_sym_989 : ∀ i ∈ s, 0 ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1) (hab : ∀ i ∈ s, 1 - a i ≤ b i) : 1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => aux_sym_989 i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, b i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => aux_sym_989 i (Finset.mem_insert_of_mem hi)) (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    have hbj := hab j (Finset.mem_insert_self j s)
    have h_step_26489 := hb1 j (Finset.mem_insert_self j s)
    have hc := mul_le_mul_of_nonneg_left hP1 (sub_nonneg.mpr h_step_26489)
    nlinarith

theorem aux_le_lem_3836 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem zmod_dist_le_of_log_lem_17 {K : Type} [Field K] (W : AuxStruct53 K) {Pl Γ : Type} [Fintype Pl] [DecidableEq Pl]
    [Fintype Γ] [Nonempty Γ] {q : Pl → ℕ} [∀ π, NeZero (q π)] (m : ℕ) [NeZero m] (X : aux_sym_1797 → ∀ π, ZMod (q π))
    (Y : aux_sym_1797 → Γ) (h : AuxNs2909 (aux_sym_352 X Y)) {τ L : ℝ} (hτ : ∑ π, (m : ℝ) / q π ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hL : Real.log (Fintype.card ((∀ π, ZMod (q π)) × Γ)) ≤ L) :
    ∃ (k : ℕ) (R : aux_sym_1797 → Fin k), Loc R ∧
      dist (aux_sym_9505 W (aux_sym_352 X Y)) (aux_sym_9505 W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ aux_sym_9505 W R) ≤ 4 * aux_sym_2300 τ L := by
  classical
  let f : (∀ π, ZMod (q π)) × Γ → (∀ π : Pl, ZMod m) := fun a π => (((a.1 π).val : ℕ) : ZMod m)
  have aux_sym_2439 : ∀ π, (0 : ℝ) < q π := fun π => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q π))
  have h_step_8699 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have aux_sym_1714 : ∀ π, (m : ℝ) / q π ≤ 1 / 2 := fun π =>
    ((Finset.single_le_sum (f := fun π => (m : ℝ) / q π) (fun i _ => by positivity) (Finset.mem_univ π)).trans
      hτ).trans hτ2
  have h_step_5074 : ∀ π, 2 * m ≤ q π := by
    intro π
    have h1 := aux_sym_1714 π
    rw [div_le_iff₀ (aux_sym_2439 π)] at h1
    have h2 : (2 * m : ℝ) ≤ q π := by linarith only [h1]
    exact_mod_cast h2
  have aux_sym_2075 : ∀ π, 1 ≤ q π / m := fun π =>
    (Nat.le_div_iff_mul_le h_step_8699).mpr (by have := h_step_5074 π; omega)
  set k : ℕ := Fintype.card Γ * ∏ π, (q π / m) with hk
  have aux_sym_6640 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Fintype.card_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun π _ => by have := aux_sym_2075 π; omega))
  haveI : Nonempty (Fin k) := ⟨⟨0, aux_sym_6640⟩⟩
  obtain ⟨ψ, hψ, h_step_9358⟩ := aux_sym_10207.AuxNs124.MeasureFinsetNs2.eq_of_card_lem_9 f k
    (fun γ => by convert zmod_card_le_lem_5 (Γ := Γ) (q := q) m γ using 1)
  obtain ⟨V, hV, h_step_29195⟩ := aux_sym_10207.AuxNs124.MeasureFinsetNs2.aux_eq_lem_3743 ψ hψ h
  have hpr := aux_sym_10207.AuxNs124.MeasureFinsetNs2.card_eq_lem_159 ψ hψ h
  have hb : ∀ π, 1 - (m : ℝ) / q π ≤ (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π := by
    intro π
    have h1 : (q π : ℝ) < m * (((q π / m : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ (q π) h_step_8699
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (aux_sym_2439 π)]
    linarith only [h1]
  have hb1 : ∀ π, (m : ℝ) * ((q π / m : ℕ) : ℝ) / q π ≤ 1 := fun π =>
    (div_le_one (aux_sym_2439 π)).mpr (by exact_mod_cast Nat.mul_div_le (q π) m)
  have h_step_28292 : (Fintype.card ((∀ π : Pl, ZMod m) × Fin k) : ℝ) / Fintype.card ((∀ π, ZMod (q π)) × Γ) =
      ∏ π, ((m : ℝ) * ((q π / m : ℕ) : ℝ) / q π) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_fin, hk]
    simp only [ZMod.card]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
    have hQ : (0 : ℝ) < ∏ π, (q π : ℝ) := Finset.prod_pos fun π _ => aux_sym_2439 π
    field_simp
  have h_step_9896 : aux_sym_297 (fun ω => aux_sym_352 X Y ω ∉ Set.range ψ) ≤ τ := by
    rw [hpr, h_step_28292]
    exact (sum_prod_le_of_finset_lem_10 Finset.univ _ _ (fun π _ => by positivity) (fun π _ => hb1 π)
      (fun π _ => hb π)).trans hτ
  obtain ⟨aux_sym_8118, aux_sym_3777, hI⟩ := aux_sym_4249.aux_sym_1256.AuxNs2796.aux_lem_16389 hV
  refine ⟨k, Prod.snd ∘ V, aux_sym_3777.1, ?_⟩
  have h_step_9377 : Loc X := Loc.aux_decl_1006 h.1 (aux_sym_10186 X Y)
  have aux_sym_1538 : dist (aux_sym_9505 W (aux_sym_352 X Y)) (aux_sym_9505 W (ψ ∘ V)) ≤ 2 * aux_sym_2300 τ L := by
    refine dist_le_of_log_card_lem_3 W h.1 (Loc.comp hV.1 ψ) ((aux_le_lem_3836 ?_).trans h_step_9896) hτ2 hL
    intro ω aux_sym_8036 hmem
    exact aux_sym_8036 (h_step_29195 ω hmem).symm
  have hcM : Fintype.card (∀ π : Pl, ZMod m) ≤ Fintype.card ((∀ π, ZMod (q π)) × Γ) := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    calc ∏ h_step_23829 : Pl, m ≤ ∏ π, q π := Finset.prod_le_prod fun π _ => by
            have := h_step_5074 π; omega
      _ ≤ (∏ π, q π) * Fintype.card Γ := Nat.le_mul_of_pos_right _ Fintype.card_pos
  have h_step_53199 : Real.log (Fintype.card (∀ π : Pl, ZMod m)) ≤ L :=
    (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hcM)).trans hL
  have aux_sym_5488 : dist (aux_sym_9505 W (Prod.fst ∘ V)) (aux_sym_9505 W (fun o π => (((X o π).val : ℕ) : ZMod m))) ≤ 2 * aux_sym_2300 τ L := by
    refine dist_le_of_log_card_lem_3 W aux_sym_8118.1 (Loc.comp h_step_9377 fun x π => (((x π).val : ℕ) : ZMod m))
      ((aux_le_lem_3836 ?_).trans h_step_9896) hτ2 h_step_53199
    intro ω aux_sym_8036 hmem
    apply aux_sym_8036
    have e1 := h_step_9358 (V ω)
    rw [h_step_29195 ω hmem] at e1
    exact e1.symm
  have h_step_14081 : aux_sym_9505 W (ψ ∘ V) = aux_sym_9505 W (Prod.fst ∘ V) ⊞₂ aux_sym_9505 W (Prod.snd ∘ V) := by
    rw [aux_eq_lem_12077 (W := W) (Z := ψ ∘ V) (Z' := V) (aux_lem_24822 V ψ) (fun ω ω' e => hψ e)]
    exact (aux_sym_9780 (W := W) hI).1
  calc dist (aux_sym_9505 W (aux_sym_352 X Y)) (aux_sym_9505 W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ aux_sym_9505 W (Prod.snd ∘ V))
      ≤ dist (aux_sym_9505 W (aux_sym_352 X Y)) (aux_sym_9505 W (ψ ∘ V)) +
          dist (aux_sym_9505 W (ψ ∘ V)) (aux_sym_9505 W (fun o π => (((X o π).val : ℕ) : ZMod m)) ⊞₂ aux_sym_9505 W (Prod.snd ∘ V)) :=
        dist_triangle _ _ _
    _ ≤ 2 * aux_sym_2300 τ L + (2 * aux_sym_2300 τ L + 0) := by
        refine add_le_add aux_sym_1538 ?_
        rw [h_step_14081]
        refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add aux_sym_5488 ?_)
        rw [dist_self]
    _ = 4 * aux_sym_2300 τ L := by ring

end aux_sym_10207.AuxNs124.MeasureZmodNs21
