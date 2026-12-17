module

public import Proofs.Matrix.MatrixTendstoEventuallyEq4
import Proofs.Matrix.MatrixExpEnnreal2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure AuxNs3507 (r : aux_sym_9784 E E) : Prop where
  aux_sym_595 : r.AuxNs4561
  fld_1747 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix κ (Option ι) ℚ)
    (ξ aux_sym_444 : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • aux_sym_444, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) *
        (r.N b (fun o => o.elim ⟨aux_sym_444, β'⟩ a) m : ℝ) ^ θ
  fld_2245 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E)
    (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) *
        (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.aux_sym_62 ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

private theorem aux_le_lem_5094 {w y z x θ : ℝ} (h : w ≤ y ^ (1 - θ) * z ^ θ) (hx : 0 ≤ x)
    (hy : y = x) (hz : z = x) : w ≤ x := by
  rwa [hy, hz, ← Real.rpow_add' hx (by norm_num), sub_add_cancel, Real.rpow_one] at h

namespace AuxNs3507
variable {r : aux_sym_9784 E E} (h : AuxNs3507 r) (ρ : AuxNs2179 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem aux_sym_159 : AuxNs3507 r.aux_sym_159 := by
  have e : ∀ {ι : Type} (t : Tag E) (a : ι → Tag E),
      Tag.aux_sym_191 ∘ (fun o : Option ι => o.elim t a) = fun o => o.elim t.aux_sym_191 (Tag.aux_sym_191 ∘ a) :=
    fun _ _ => funext fun o => by cases o <;> rfl
  refine ⟨h.aux_sym_595.aux_sym_159, fun b a M ξ aux_sym_444 β β' θ hθ => ?_, fun b a M ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => ?_⟩
  · simpa only [AuxNs1445.matrix_eq_lem_252, e, Tag.aux_sym_191, mul_neg, neg_add] using
      h.fld_2245 (Tag.aux_sym_191 ∘ a) (Tag.aux_sym_191 ∘ b) M.transpose ξ aux_sym_444 (-β) (-β') θ hθ
  · simpa only [AuxNs1445.matrix_eq_lem_252, e, Tag.aux_sym_191, mul_neg, neg_add] using
      h.fld_1747 (Tag.aux_sym_191 ∘ a) (Tag.aux_sym_191 ∘ b) M.transpose ζ ζ' (-β) (-β') θ hθ
  · simpa only [AuxNs1445.aux_sym_62, AuxNs1445.matrix_eq_lem_252, Function.comp_def, Tag.aux_sym_191, neg_zero,
      Matrix.transpose_one, norm_sub_rev] using h.pair ζ ξ

theorem aux_eq_lem_117 (ξ ζ : E) (c d : ℝ) :
    r.aux_sym_62 ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have z : ∀ (x : E) (t : ℝ), (fun _ : Unit => (⟨x, t⟩ : Tag E)) = Tag.up t ∘ fun _ => ⟨x, 0⟩ :=
    fun x t => funext fun _ => Tag.ext rfl (zero_add t).symm
  have hp := h.pair ξ ζ
  rw [AuxNs1445.aux_sym_62] at hp
  rw [AuxNs1445.aux_sym_62, z ξ c, h.aux_sym_595.col, z ζ d, h.aux_sym_595.row, hp, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

theorem aux_sym_6214 (ξ aux_sym_444 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • aux_sym_444, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨aux_sym_444, c'⟩ ⊔ ρ.low b := by
  have hx := aux_le_lem_5094 (h.fld_1747 b ![(⟨ξ, c⟩ : Tag E), ⟨aux_sym_444, c'⟩] (fun _ _ => 1) ξ aux_sym_444 c c' θ hθ)
    (aux_sym_979.aux_le_lem_8544 r b _) (aux_sym_979.option_eq_lem_13 ρ b ![⟨ξ, c⟩, ⟨aux_sym_444, c'⟩] 0)
    (aux_sym_979.option_eq_lem_13 ρ b ![⟨ξ, c⟩, ⟨aux_sym_444, c'⟩] 1)
  rw [← aux_sym_979.aux_eq_lem_1947]
  refine (aux_sym_979.auxDef_12356 ρ.M).aux_le_lem_6906 ?_ ?_
  · show ρ.M.rel _ _ ≤ ρ.M.rel _ _
    rw [← aux_sym_979.option_eq_lem_16, ρ.aux_eq_lem_669, ρ.aux_eq_lem_669]
    exact ENNReal.ofReal_le_ofReal hx
  · show ρ.M.rel _ _ ≠ ⊤
    rw [ρ.aux_eq_lem_669]
    exact ENNReal.ofReal_ne_top

theorem aux_sym_10332 (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤
      ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  have hx := aux_le_lem_5094 (h.fld_2245 ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩] a (fun _ _ => 1) ζ ζ' d d' θ hθ)
    (aux_sym_979.aux_le_lem_8544 r _ a) (aux_sym_979.option_eq_lem_22 ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 0)
    (aux_sym_979.option_eq_lem_22 ρ ![⟨ζ, d⟩, ⟨ζ', d'⟩] a 1)
  rw [← aux_sym_979.aux_eq_lem_15166]
  show OrderDual.toDual _ ≤
    OrderDual.toDual (ρ.low ![(⟨ζ, d⟩ : Tag E), ⟨ζ', d'⟩]) ⊔ OrderDual.toDual (ρ.high a)
  refine (aux_sym_979.auxDef_12356 ρ.M).aux_decl_343.aux_le_lem_6906 ?_ ?_ <;>
    dsimp only [aux_sym_979.AuxStruct333.aux_decl_343, aux_sym_979.auxDef_12356, _root_.ofDual_sup,
      OrderDual.ofDual_toDual]
  · rw [← aux_sym_979.option_eq_lem_3, ρ.aux_eq_lem_669, ρ.aux_eq_lem_669]
    exact ENNReal.ofReal_le_ofReal hx
  · rw [ρ.aux_eq_lem_669]
    exact ENNReal.ofReal_ne_top

private def auxDef_7313 : aux_sym_979.AuxNs3709 E (ρ.Sub Unit) where
  __ := aux_sym_979.auxDef_12356 ρ.M
  U := ρ.U
  K := ρ.K
  fld_2986 := ρ.fld_2986
  fld_1361 := ρ.fld_1361
  pair ξ ζ c d := (ρ.aux_lem_32056 _ _).trans (by rw [h.aux_eq_lem_117])
  aux_sym_6214 ξ aux_sym_444 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.aux_sym_6214 ρ ξ aux_sym_444 c c' hθ b
  aux_sym_10332 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.aux_sym_10332 ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := aux_sym_979.exp_lem_4 h.aux_sym_595 ρ c (fun _ : Unit => u) b
    simp only [AuxNs2179.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    aux_sym_979.aux_lem_13850 (aux_sym_979.eq_of_matrix_lem_942 h.aux_sym_595 c) ρ
      (ρ.pull (aux_sym_979.auxDef_11576 E c) (aux_sym_979.auxDef_11576 E c)) u₀ u₁ u k b i hi

private def auxDef_9114 : aux_sym_979.AuxNs3709 E (ρ.Sub Unit)ᵒᵈ where
  __ := (aux_sym_979.auxDef_12356 ρ.M).aux_decl_343
  U t := OrderDual.toDual (ρ.K t.aux_sym_191)
  K t := OrderDual.toDual (ρ.U t.aux_sym_191)
  fld_2986 _ _ h := ρ.fld_1361 ⟨h.1.symm, neg_le_neg h.2⟩
  fld_1361 _ _ h := ρ.fld_2986 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.aux_lem_32056 _ _).trans
    (by rw [Tag.aux_sym_191, Tag.aux_sym_191, h.aux_eq_lem_117, norm_sub_rev]; congr 2; ring)
  aux_sym_6214 ξ aux_sym_444 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.aux_sym_10332 ρ ξ aux_sym_444 (-c) (-c') hθ (Tag.aux_sym_191 ∘ b)).trans
      (ρ.fld_1361 ⟨rfl, by simp only [Tag.aux_sym_191]; linarith⟩)
  aux_sym_10332 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.aux_sym_6214 ρ ζ ζ' (-d) (-d') hθ (Tag.aux_sym_191 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := aux_sym_979.exp_lem_40 h.aux_sym_595 ρ (-c) (Tag.aux_sym_191 ∘ b) (fun _ : Unit => u.aux_sym_191)
    simp only [AuxNs2179.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg,
      ← aux_sym_979.aux_sym_2371] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := aux_sym_979.aux_lem_21299 (aux_sym_979.eq_of_matrix_lem_942 h.aux_sym_595 (-c)) ρ
      (ρ.pull (aux_sym_979.auxDef_11576 E (-c)) (aux_sym_979.auxDef_11576 E (-c)))
      u₀.aux_sym_191 u₁.aux_sym_191 u.aux_sym_191 k.aux_sym_191 (Tag.aux_sym_191 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, aux_sym_979.aux_sym_2371]
    exact this

theorem tendsto_nhds_lem_38 (ξ aux_sym_444 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨aux_sym_444, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨aux_sym_444, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • aux_sym_444, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (auxDef_7313 h ρ).aux_sym_1779 ξ aux_sym_444 c c' hθ ⟨κ, inferInstance, b, rfl⟩

theorem aux_le_lem_870 (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (auxDef_7313 h ρ).split ξ e c β ⟨κ, inferInstance, b, rfl⟩

theorem aux_le_lem_961 (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤
      ρ.K ⟨ζ, d⟩ := by
  have hn : ∀ t : Tag E, t.aux_sym_191.aux_sym_191 = t := fun t => Tag.ext rfl (neg_neg t.h)
  have H := (auxDef_9114 h ρ).split ζ e (-d) (-β) (B := OrderDual.toDual (ρ.high a))
    ⟨ι, inferInstance, Tag.aux_sym_191 ∘ a, by
      show univ.inf (OrderDual.toDual ∘ ρ.U ∘ a) = _
      exact Finset.inf_congr rfl fun i _ =>
        congrArg (fun t => OrderDual.toDual (ρ.U t)) (hn (a i)).symm⟩
  simp only [auxDef_9114, Tag.aux_sym_191, neg_neg, sub_neg_eq_add, neg_add', ← _root_.toDual_inf,
    ← _root_.toDual_sup, OrderDual.toDual_le_toDual] at H
  rw [sup_comm (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩),
    sup_inf_assoc_of_le _ (le_sup_right : ρ.K ⟨ζ, d⟩ ≤ ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ _)]
  refine sup_le le_rfl (le_trans (le_inf (inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le))
    ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans ?_)) H)
  exact (sup_inf_assoc_of_le _ inf_le_left).le.trans
    (sup_le (le_sup_of_le_right (inf_comm _ _).le) le_sup_left)

end AuxNs3507
end aux_sym_4249.AuxNs65
