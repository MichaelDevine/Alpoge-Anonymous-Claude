module

public import Proofs.Matrix.MatrixEnnrealNnreal4
public import Proofs.Matrix.MatrixFilterExpLe
public import Proofs.Matrix.MatrixFilterNorm2

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub

variable {r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} {I : Finset auxDef_9505} (F : MatrixExpFinsetStruct r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def AuxNs4464 (u : F.C) : Prop := u = F.pc aux_sym_1917.aux_sym_256 ∨ ∃ x b, AuxNs2717 I x ∧ 0 < aux_sym_9948 I x ∧ u = F.aux_sym_6786 x b
def auxDef_477 (τ : F.R) : Prop := τ = F.pr aux_sym_1917.aux_sym_256 ∨ ∃ x b, AuxNs2717 I x ∧ 0 < aux_sym_9948 I x ∧ τ = F.sτ x b

theorem card_lem_29 (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (aux_sym_5807 0 fun _ => F.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 fun _ => F.pc aux_sym_1917.aux_sym_256) (1 : Matrix μ μ ℚ) : ℝ) =
      Fintype.card μ := by
  have h := F.aux_sym_1332 (ρ := μ) (Empty.elim : Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.aux_sym_89 _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h

theorem aux_sym_1332 [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, AuxNs4464 F (a i)) (v : Matrix μ ι ℚ) :
    matrixExpCardDef F.r (F.pc aux_sym_1917.aux_sym_256) (F.pr aux_sym_1917.aux_sym_256) a v := fun c hc => F.aux_sym_1332 a v c hc ha

theorem aux_sym_2391 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, auxDef_477 F (b k)) (v : Matrix κ μ ℚ) :
    AuxNs4081 F.r (F.pc aux_sym_1917.aux_sym_256) (F.pr aux_sym_1917.aux_sym_256) b v := fun c hc => F.aux_sym_2391 b v c hc hb

structure AuxNs79 {C R : Type} (r : aux_sym_9784 C R) (aux_sym_3081 : F.C → C) (fr : F.R → R) : Prop where
  aux_sym_595 : r.AuxNs4561
  aux_sym_8414 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C) (m : Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map aux_sym_3081 ∘ a) m = F.r.N b a m
  aux_sym_4042 : ∀ u, AuxNs4464 F u → r.matrixOptionDef_3 (aux_sym_3081 u) (aux_sym_3081 (F.pc aux_sym_1917.aux_sym_256))
  aux_sym_9202 : ∀ τ, auxDef_477 F τ → r.AuxNs1667 (fr τ) (fr (F.pr aux_sym_1917.aux_sym_256))

variable {F} {C R : Type} {r : aux_sym_9784 C R} {aux_sym_3081 : F.C → C} {fr : F.R → R} {ρ : AuxNs2179 r}

def auxDef_397 (aux_sym_3081 : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : AuxNs6111 ρ c₀ t₀) (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, AuxNs4464 F u ∧ auxDef_477 F τ ∧ U = aux_sym_4418 W (aux_sym_3081 u) ∧ U = aux_decl_255 W (fr τ)

theorem aux_sym_3676 (b : ℝ) : auxDef_1027 0 b = 0 ∨ auxDef_1027 0 b = 1 := by
  unfold auxDef_1027
  by_cases hb : b ≤ 0
  · right; simp [hb]
  · left; simp [hb]

namespace AuxNs79
variable (E : AuxNs79 F r aux_sym_3081 fr) (W : AuxNs6111 ρ (aux_sym_3081 (F.pc aux_sym_1917.aux_sym_256)) (fr (F.pr aux_sym_1917.aux_sym_256)))
include E

theorem aux_eq_lem_117 (b : Tag F.R) (a : Tag F.C) : r.aux_sym_62 (b.map fr) (a.map aux_sym_3081) = F.r.aux_sym_62 b a :=
  congrArg NNReal.toReal (E.aux_sym_8414 (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem aux_sym_2828 {a : ι → F.C} (ha : ∀ i, AuxNs4464 F (a i)) (q : Matrix μ ι ℚ) :
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q fun i => aux_sym_4418 W (aux_sym_3081 (a i))) = F.r.N (aux_sym_5807 0 fun _ => F.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 a) q := by
  rw [AuxNs5675.aux_sym_2828 (fun i => E.aux_sym_4042 _ (ha i)), ← E.aux_sym_8414]
  rfl

theorem aux_lem_17954 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, auxDef_477 F (b k)) (p : Matrix κ μ ℚ) :
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p fun k => aux_decl_255 W (fr (b k))) =
      Fintype.card μ - F.r.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => F.pc aux_sym_1917.aux_sym_256) p := by
  rw [AuxNs5675.aux_lem_17954 (fun k => E.aux_sym_9202 _ (hb k)), ← card_lem_29 F μ, ← E.aux_sym_8414, ← E.aux_sym_8414]
  rfl

theorem aux_eq_lem_930 : aux_sym_3844.aux_sym_6360 (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.aux_lem_17954 W (μ := Unit) (b := (Empty.elim : Empty → F.R)) (fun k => k.elim) 0
  simpa [eq_of_matrix_lem_62, F.r.zero] using h

theorem aux_decl_784 (h : AuxNs2687 r₀) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) :
    AuxNs1711 r (fun (_ : Bool) y => aux_sym_3081 (F.pc (aux_decl_870 x y))) (fun _ y => fr (F.pr (aux_decl_870 x y)))
      fun _ _ => aux_sym_1917.aux_sym_4755 I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.of_finset_lem_24
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.aux_decl_870 _) fun _ => hx.aux_decl_870 _, ← E.aux_sym_8414]
  rfl

theorem aux_lem_26282 (h : AuxNs2687 r₀) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (b : ℝ) :
    auxDef_397 aux_sym_3081 fr W (W.read Unit (ρ.aux_sym_23 ⟨fr (F.pr aux_sym_1917.aux_sym_256), 0⟩ (fun y => aux_sym_3081 (F.pc (aux_decl_870 x y))) 0 b)) := by
  have h0 : aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 := ite_eq_left le_rfl
  have hF := E.aux_decl_784 h hx
  have hc : ∀ _ : Bool, aux_sym_3081 (F.pc (aux_decl_870 x 0)) = aux_sym_3081 (F.pc aux_sym_1917.aux_sym_256) := fun _ => by rw [h0]
  have hr : ∀ _ : Bool, fr (F.pr (aux_decl_870 x 0)) = fr (F.pr aux_sym_1917.aux_sym_256) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (aux_sym_1917.aux_sym_4755 I x x)).eq_or_lt with hσ | hσ
  · have hb := aux_le_lem_4834 ρ ⟨fr (F.pr aux_sym_1917.aux_sym_256), 0⟩ (fun y => aux_sym_3081 (F.pc (aux_decl_870 x y))) 0 b
    rw [h0] at hb
    have hl := aux_eq_lem_9229 W le_sup_right ((aux_eq_lem_16223 _).le.trans hb.1) (hb.2.trans (aux_eq_lem_16223 _).ge)
    rw [aux_eq_lem_16223, hF.exp_ennreal_lem hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases aux_sym_3676 b with e | e <;> rw [e] at hl
    · exact .inl (aux_sym_3844.aux_eq_lem_8229 bot_le (by simp [hl, aux_sym_3844.aux_eq_zero_lem_1398])).symm
    · exact .inr (.inl (aux_sym_3844.aux_eq_lem_8229 le_top (by simp [hl, E.aux_eq_lem_930 W])))
  · have hu : AuxNs4464 F (F.aux_sym_6786 x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ : auxDef_477 F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.aux_eq_lem_1522 hc hr ρ E.aux_sym_595 true (Real.sqrt_pos.1 hσ)
        ⟨E.aux_sym_4042 _ hu, fun y hy => (E.aux_eq_lem_117 ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.aux_eq_lem_117 ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.aux_eq_lem_15776 hc hr ρ E.aux_sym_595 true (Real.sqrt_pos.1 hσ)
        ⟨E.aux_sym_9202 _ hτ, fun y hy => (E.aux_eq_lem_117 ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.aux_eq_lem_117 ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end AuxNs79

variable {W : AuxNs6111 ρ (aux_sym_3081 (F.pc aux_sym_1917.aux_sym_256)) (fr (F.pr aux_sym_1917.aux_sym_256))}

theorem matrix_eq_lem_239 {U : ι → W.N.Sub Unit} (hU : ∀ i, auxDef_397 aux_sym_3081 fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, AuxNs4464 F (a i)) ∧ aux_sym_3327 q U = aux_sym_3327 q' fun i => aux_sym_4418 W (aux_sym_3081 (a i)) := by
  have : ∀ i, ∃ (u : F.C) (v : μ → ℚ), AuxNs4464 F u ∧ aux_sym_139 (fun m => q m i) (U i) = aux_sym_139 v (aux_sym_4418 W (aux_sym_3081 u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (AuxStruct26.Sub.eq_of_matrix_lem_14 _).trans (le_bot_iff.1 (iff_of_matrix_lem_2.2 (le_top.trans (matrix_eq_lem _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, aux_eq_lem_3372]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha aux_sym_6589 using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => aux_sym_6589 i⟩

theorem matrix_eq_lem_267 {K : κ → W.N.Sub Unit} (hK : ∀ k, auxDef_397 aux_sym_3081 fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, auxDef_477 F (b k)) ∧ aux_sym_6674 p K = aux_sym_6674 p' fun k => aux_decl_255 W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), auxDef_477 F τ ∧
      (K k).aux_sym_254 (fun _ m => p k m) = (aux_decl_255 W (fr τ)).aux_sym_254 fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, aux_eq_lem_314]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (eq_of_matrix_lem_10 _).trans (matrix_eq_lem _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb aux_sym_6589 using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => aux_sym_6589 k⟩

end aux_sym_4249.AuxNs65.AuxNs5675
