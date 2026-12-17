module

public import Proofs.Matrix.MatrixTendstoEventuallyLe
public import Proofs.Convex.ConvexMatrixTendsto
import Proofs.Matrix.MatrixEq

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2136

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {t : R → ∀ σ, aux_sym_340 (𝒜 σ)} {r r' : aux_sym_9784 C R}

theorem eq_of_matrix_lem_396 [𝒰.NeBot] (h : AuxNs1708 F 𝒰 s u t r) (h' : AuxNs1708 F 𝒰 s u t r') {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) : (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem aux_lem_28332 [𝒰.NeBot] (h : AuxNs1708 F 𝒰 s u t r) (h' : AuxNs1708 F 𝒰 s u t r') (h'' : AuxNs1708 F 𝒰 s' u t r') :
    AuxNs1708 F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [eq_of_matrix_lem_396 h h']
  exact h'' b a m
end unique

attribute [local irreducible] AuxNs1708

structure AuxNs1686 (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, aux_sym_340 (𝒜 σ)) (c₀ : C) (r : aux_sym_9784 C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  aux_sym_6549 : AuxNs2510 (𝒱 : Filter S) u
  aux_sym_1882 : AuxNs6276 F (𝒱 : Filter S) u fun (_ : Unit) σ => aux_sym_340.aux_decl_189 (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).AuxNs5089
  filter_fld : AuxNs1708 F (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) 1 (aux_sym_9348 u)
    (fun _ z => aux_sym_340.aux_decl_189 (𝒜 z.2)) r

section aux_sym_1207
variable {A B : Type} [Fintype A] [Fintype B]

theorem aux_eq_zero_lem_1255 : (aux_sym_340.aux_decl_189 A).aux_sym_6549 = 0 := by simp [aux_sym_340.aux_sym_6549, aux_sym_340.aux_decl_189]

theorem aux_lem_32437 {e : aux_sym_340 A} (h : e.AuxNs5089) {t : ℝ} (ht : 0 ≤ t) : (e.aux_sym_226 t).AuxNs5089 :=
  ⟨(h.1.aux_sym_226 ht).trans (aux_sym_340.aux_lem_32437 t).1, (aux_sym_340.aux_lem_32437 t).2.trans (h.2.aux_sym_226 ht)⟩

theorem aux_lem_23116 {e : aux_sym_340 A} {e' : aux_sym_340 B} (h : e.AuxNs5089) (h' : e'.AuxNs5089) : (e.mul e').AuxNs5089 :=
  ⟨(h.1.mul h'.1).trans aux_sym_340.aux_lem_23116.1, aux_sym_340.aux_lem_23116.2.trans (h.2.mul h'.2)⟩

theorem aux_eq_lem_15937 (F : Flat) [Nonempty A] {e : aux_sym_340 A} (h : e.AuxNs5089) :
    (aux_sym_352 1 (aux_sym_340.aux_decl_189 A) e).ex F 1 = 1 :=
  (le_antisymm ((aux_lem_9262 (.aux_sym_169 _) h.1).aux_lem_7908 F one_pos) ((aux_lem_9262 (.aux_sym_169 _) h.2).aux_lem_7908 F one_pos)).trans
    (aux_eq_lem_7942 F zero_le_one 1)
end aux_sym_1207

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {c₀ : C} {r : aux_sym_9784 C Unit}

theorem aux_exists_lem_450 (hF : F.AuxNs5223) (hu : AuxNs2510 (𝒱 : Filter S) u)
    (hb : AuxNs6276 F (𝒱 : Filter S) u fun (_ : Unit) σ => aux_sym_340.aux_decl_189 (𝒜 σ)) : ∃ r : aux_sym_9784 C Unit, r.AuxNs4561 ∧
      ∀ s > (0 : ℝ), AuxNs1708 F (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) s (aux_sym_9348 u)
        (fun _ z => aux_sym_340.aux_decl_189 (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := filter_exists_lem_2 hF hu (fun _ => ⟨0, Eventually.of_forall fun _ => aux_eq_zero_lem_1255.le⟩) hb
  exact ⟨r, hr, fun s hs => AuxNs1708.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.aux_sym_169 _, .aux_sym_169 _⟩)
    fun _ => Eventually.of_forall fun _ => aux_sym_340.aux_lem_32437 _⟩

namespace AuxNs1686
variable (hF : F.AuxNs5223) (W : AuxNs1686 F 𝒱 u c₀ r)
include W

include hF in
theorem filter_lem_25 {s : ℝ} (hs : 0 < s) : AuxNs1708 F (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) s
    (aux_sym_9348 u) (fun _ z => aux_sym_340.aux_decl_189 (𝒜 z.2)) r := by
  obtain ⟨r', -, h⟩ := aux_exists_lem_450 hF W.aux_sym_6549 W.aux_sym_1882
  exact aux_lem_28332 W.filter_fld (h 1 one_pos) (h s hs)

include hF in
theorem exp_eq_of_matrix_lem_5 {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', aux_sym_595, h⟩ := aux_exists_lem_450 hF W.aux_sym_6549 W.aux_sym_1882
  rw [eq_of_matrix_lem_396 W.filter_fld (h 1 one_pos), eq_of_matrix_lem_396 W.filter_fld (h 1 one_pos), ← aux_sym_595.col]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem eventually_filter_nonempty_lem : ∀ᶠ z in (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  eventually_filter_iff_lem_3.2 (Eventually.of_forall fun _ => W.nonempty)

theorem eventually_filter_lem_11 : ∀ᶠ z in (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)), (aux_sym_9348 u c₀ z).AuxNs5089 :=
  eventually_filter_iff_lem_3.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => aux_lem_32437 h (by positivity))

theorem aux_eq_lem_117 : r.aux_sym_62 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (W.filter_fld.aux_sym_62 F c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.eventually_filter_lem_11, W.eventually_filter_nonempty_lem] with z hz hA
  exact (aux_eq_lem_15937 F hz).symm

include hF in
theorem matrix_card_le_lem {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have frob := matrix_card_le_of_eventually_lem F W.eventually_filter_nonempty_lem W.aux_sym_6549.aux_sym_10753 W.eventually_filter_lem_11 h0 h1 (W.filter_lem_25 hF h0)
    W.filter_fld a v
  have hD : (0 : ℝ) ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      r.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := r.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun aux_sym_8036 => hi (Matrix.one_apply_ne aux_sym_8036)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith

include hF in
theorem aux_lem_396 : ∃ r₂ : aux_sym_9784 (C × C) Unit,
    AuxNs1686 F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have aux_sym_6549 : AuxNs2510 (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.aux_sym_6549 c.1
    obtain ⟨B', hB'⟩ := W.aux_sym_6549 c.2
    exact ⟨max B B', (hB.and hB').mono fun σ h => (aux_sym_340.aux_eq_lem_9183 ..).trans_le (max_le_max h.1 h.2)⟩
  have aux_sym_1882 : AuxNs6276 F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => aux_sym_340.aux_decl_189 (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.aux_sym_1882 c.1 ()
    obtain ⟨B', hB'⟩ := W.aux_sym_1882 c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (aux_sym_10314.aux_le_lem_863 ..) ((aux_sym_10314.aux_le_lem_863 ..).trans h.1))
    rw [← aux_eq_lem_7883, MatrixNs2.aux_eq_lem_6447]
    exact (aux_lem_9262 ((aux_sym_340.aux_lem_32437 η).1.trans (aux_lem_23116 (aux_sym_340.aux_lem_32437 η) (aux_sym_340.aux_lem_32437 η)).2)
      (.aux_sym_169 _)).aux_lem_7908 F one_pos
  obtain ⟨r₂, -, h₂⟩ := aux_exists_lem_450 hF aux_sym_6549 aux_sym_1882
  refine ⟨r₂, ⟨W.nonempty.mono fun _ _ => inferInstance, aux_sym_6549, aux_sym_1882, W.plain.mono fun _ h => aux_lem_23116 h h,
    h₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have aux_sym_10753 : AuxNs641 (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => aux_sym_340.aux_decl_189 (𝒜 z.2) := fun _ => by simpa only [aux_eq_zero_lem_1255] using tendsto_const_nhds
  have pulled : AuxNs1708 F (A := fun z : ℕ × S => 𝒜 z.2 × 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) 1
      (fun (c : C × C) z => (aux_sym_9348 u c.1 z).mul (aux_sym_9348 u c.2 z))
      (fun (_ : Unit × Unit) z => (aux_sym_340.aux_decl_189 (𝒜 z.2)).mul (aux_sym_340.aux_decl_189 (𝒜 z.2)))
      (r₂.pull (Tag.aux_decl_402 id) (Tag.aux_decl_402 fun _ => ())) := by
    refine AuxNs1708.congr F one_pos ((h₂ 1 one_pos).pull F id fun _ => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨aux_sym_340.aux_lem_23116.2, aux_sym_340.aux_lem_23116.1⟩
    rw [aux_sym_9348, aux_sym_9348, ← MatrixNs2.aux_eq_lem_6447]
    exact ⟨.aux_sym_169 _, .aux_sym_169 _⟩
  have product := AuxNs1708.mul F one_pos W.filter_fld W.filter_fld pulled
    W.aux_sym_6549.aux_sym_10753 aux_sym_10753 W.aux_sym_6549.aux_sym_10753 aux_sym_10753 (W.eventually_filter_nonempty_lem.mono fun _ h => ⟨h, h⟩)
    (fun _ => ⟨(), 0⟩) a v (fun _ => ⟨(), 0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(), h⟩) _ _) (add_zero 0).symm).trans product
end AuxNs1686

end aux_sym_4249.AuxNs65.AuxNs2136
