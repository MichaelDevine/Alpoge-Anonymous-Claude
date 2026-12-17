module

public import Proofs.Matrix.MatrixTendstoEventuallyEq2
import Proofs.Matrix.MatrixExpEnnreal

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure AuxNs3507 (r : aux_sym_9784 E E) : Prop where
  aux_sym_595 : r.AuxNs4561
  fld_1747 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ)
    (ξ aux_sym_444 : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • aux_sym_444, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) * (r.N b (fun o => o.elim ⟨aux_sym_444, β'⟩ a) m : ℝ) ^ θ
  fld_2245 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) * (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.aux_sym_62 ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

namespace AuxNs3507
variable {r : aux_sym_9784 E E} (h : AuxNs3507 r) (ρ : AuxNs2179 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem aux_sym_159 : AuxNs3507 r.aux_sym_159 where
  aux_sym_595 := h.aux_sym_595.aux_sym_159
  fld_1747 b a m ξ aux_sym_444 β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.aux_sym_191 ∘ fun o => o.elim t a) = fun o : Option _ => o.elim t.aux_sym_191 (Tag.aux_sym_191 ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.fld_2245 (Tag.aux_sym_191 ∘ a) (Tag.aux_sym_191 ∘ b) m.transpose ξ aux_sym_444 (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [AuxNs1445.matrix_eq_lem_252, e]
    exact this
  fld_2245 b a m ξ aux_sym_444 β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.aux_sym_191 ∘ fun o => o.elim t b) = fun o : Option _ => o.elim t.aux_sym_191 (Tag.aux_sym_191 ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.fld_1747 (Tag.aux_sym_191 ∘ a) (Tag.aux_sym_191 ∘ b) m.transpose ξ aux_sym_444 (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [AuxNs1445.matrix_eq_lem_252, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, AuxNs1445.aux_sym_62, AuxNs1445.matrix_eq_lem_252, Matrix.transpose_one]
    simp only [AuxNs1445.aux_sym_62, Function.comp_def, Tag.aux_sym_191, neg_zero]

theorem aux_eq_lem_117 (ξ ζ : E) (c d : ℝ) : r.aux_sym_62 ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have hc := h.aux_sym_595.col (fun _ : Unit => (⟨ζ, d⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 c
  have hr := h.aux_sym_595.row (fun _ : Unit => (⟨ζ, 0⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [AuxNs1445.aux_sym_62, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl

theorem aux_sym_6214 (ξ aux_sym_444 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • aux_sym_444, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨aux_sym_444, c'⟩ ⊔ ρ.low b := by
  let a : Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨aux_sym_444, c'⟩]
  have hN : r.aux_sym_322 b (fun o : Option (Fin 2) => o.elim _ a) ≤
      r.aux_sym_322 b (fun o : Option (Fin 2) => o.elim (a 0) a) ^ (1 - θ) *
        r.aux_sym_322 b (fun o : Option (Fin 2) => o.elim (a 1) a) ^ θ := h.fld_1747 b a (fun _ _ => 1) ξ aux_sym_444 c c' θ hθ
  rw [aux_sym_979.option_eq_lem_13 ρ, aux_sym_979.option_eq_lem_13 ρ, ← Real.rpow_add' (aux_sym_979.aux_le_lem_8544 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.aux_eq_lem_669, ← ρ.aux_eq_lem_669, aux_sym_979.option_eq_lem_16] at hrel
  rw [← aux_sym_979.aux_eq_lem_1947]
  exact (aux_sym_979.auxDef_12356 ρ.M).aux_le_lem_6906 hrel ((ρ.aux_eq_lem_669 _ _).trans_ne ENNReal.ofReal_ne_top)

theorem aux_sym_10332 (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  let b : Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN : r.aux_sym_322 (fun o : Option (Fin 2) => o.elim _ b) a ≤
      r.aux_sym_322 (fun o : Option (Fin 2) => o.elim (b 0) b) a ^ (1 - θ) *
        r.aux_sym_322 (fun o : Option (Fin 2) => o.elim (b 1) b) a ^ θ := h.fld_2245 b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [aux_sym_979.option_eq_lem_22 ρ, aux_sym_979.option_eq_lem_22 ρ, ← Real.rpow_add' (aux_sym_979.aux_le_lem_8544 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.aux_eq_lem_669, ← ρ.aux_eq_lem_669, aux_sym_979.option_eq_lem_3] at hrel
  rw [← aux_sym_979.aux_eq_lem_15166]
  exact (aux_sym_979.auxDef_12356 ρ.M).aux_decl_343.aux_le_lem_6906 (A := OrderDual.toDual _) (B := OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.aux_eq_lem_669 a b).trans_ne ENNReal.ofReal_ne_top)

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
    aux_sym_979.aux_lem_13850 (aux_sym_979.eq_of_matrix_lem_942 h.aux_sym_595 c) ρ (ρ.pull (aux_sym_979.auxDef_11576 E c) (aux_sym_979.auxDef_11576 E c)) u₀ u₁ u k b i hi

private def auxDef_9114 : aux_sym_979.AuxNs3709 E (ρ.Sub Unit)ᵒᵈ where
  __ := (aux_sym_979.auxDef_12356 ρ.M).aux_decl_343
  U t := OrderDual.toDual (ρ.K t.aux_sym_191)
  K t := OrderDual.toDual (ρ.U t.aux_sym_191)
  fld_2986 _ _ h := ρ.fld_1361 ⟨h.1.symm, neg_le_neg h.2⟩
  fld_1361 _ _ h := ρ.fld_2986 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.aux_lem_32056 _ _).trans (by rw [Tag.aux_sym_191, Tag.aux_sym_191, h.aux_eq_lem_117, norm_sub_rev]; congr 2; ring)
  aux_sym_6214 ξ aux_sym_444 c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.aux_sym_10332 ρ ξ aux_sym_444 (-c) (-c') hθ (Tag.aux_sym_191 ∘ b)).trans (ρ.fld_1361 ⟨rfl, by simp only [Tag.aux_sym_191]; linarith⟩)
  aux_sym_10332 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.aux_sym_6214 ρ ζ ζ' (-d) (-d') hθ (Tag.aux_sym_191 ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := aux_sym_979.exp_lem_40 h.aux_sym_595 ρ (-c) (Tag.aux_sym_191 ∘ b) (fun _ : Unit => u.aux_sym_191)
    simp only [AuxNs2179.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg, ← aux_sym_979.aux_sym_2371] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := aux_sym_979.aux_lem_21299 (aux_sym_979.eq_of_matrix_lem_942 h.aux_sym_595 (-c)) ρ (ρ.pull (aux_sym_979.auxDef_11576 E (-c)) (aux_sym_979.auxDef_11576 E (-c)))
      u₀.aux_sym_191 u₁.aux_sym_191 u.aux_sym_191 k.aux_sym_191 (Tag.aux_sym_191 ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, aux_sym_979.aux_sym_2371]
    exact this

theorem tendsto_nhds_lem_38 (ξ aux_sym_444 : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨aux_sym_444, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨aux_sym_444, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • aux_sym_444, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.auxDef_7313 ρ).aux_sym_1779 ξ aux_sym_444 c c' hθ ⟨_, _, b, rfl⟩

theorem aux_le_lem_870 (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (h.auxDef_7313 ρ).split ξ e c β ⟨_, _, b, rfl⟩

theorem aux_le_lem_961 (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS : aux_sym_979.AuxNs4488 (h.auxDef_9114 ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.aux_sym_191 ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key : (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ + e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ - e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.auxDef_9114 ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring : -(-d - -β) = d - β), (by ring : -(-d + -β) = d + β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ + e, d - β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ - e, d + β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)

end AuxNs3507
end aux_sym_4249.AuxNs65
