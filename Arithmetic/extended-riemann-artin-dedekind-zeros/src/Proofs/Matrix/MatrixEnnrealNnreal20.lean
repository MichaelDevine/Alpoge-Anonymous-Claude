module

public import Proofs.Matrix.MatrixEnnrealNnreal16
public import Proofs.Matrix.MatrixFilterExpLe2
public import Proofs.Matrix.MatrixFilterEnnreal2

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
    (F.r.N (aux_sym_5807 0 fun _ => F.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 fun _ => F.pc aux_sym_1917.aux_sym_256)
      (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ := by
  have h := F.aux_sym_1332 (ι := Empty) (ρ := μ) Empty.elim 0 0 le_rfl fun i => i.elim
  rwa [← AuxNs1445.aux_sym_89 _ _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl _), Real.exp_zero,
    sub_self, zero_mul, zero_add] at h

theorem aux_sym_1332 [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, AuxNs4464 F (a i)) (v : Matrix μ ι ℚ) :
    matrixExpCardDef F.r (F.pc aux_sym_1917.aux_sym_256) (F.pr aux_sym_1917.aux_sym_256) a v :=
  fun c hc => F.aux_sym_1332 a v c hc ha

theorem aux_sym_2391 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, auxDef_477 F (b k)) (v : Matrix κ μ ℚ) :
    AuxNs4081 F.r (F.pc aux_sym_1917.aux_sym_256) (F.pr aux_sym_1917.aux_sym_256) b v :=
  fun c hc => F.aux_sym_2391 b v c hc hb

structure AuxNs79 {C R : Type} (r : aux_sym_9784 C R) (aux_sym_3081 : F.C → C) (fr : F.R → R) : Prop where
  aux_sym_595 : r.AuxNs4561
  aux_sym_8414 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C)
    (m : Matrix κ ι ℚ), r.N (Tag.map fr ∘ b) (Tag.map aux_sym_3081 ∘ a) m = F.r.N b a m
  aux_sym_4042 : ∀ u, AuxNs4464 F u → r.matrixOptionDef_3 (aux_sym_3081 u) (aux_sym_3081 (F.pc aux_sym_1917.aux_sym_256))
  aux_sym_9202 : ∀ τ, auxDef_477 F τ → r.AuxNs1667 (fr τ) (fr (F.pr aux_sym_1917.aux_sym_256))

variable {F} {C R : Type} {r : aux_sym_9784 C R} {aux_sym_3081 : F.C → C} {fr : F.R → R} {ρ : AuxNs2179 r}

def auxDef_397 (aux_sym_3081 : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : AuxNs6111 ρ c₀ t₀)
    (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, AuxNs4464 F u ∧ auxDef_477 F τ ∧ U = aux_sym_4418 W (aux_sym_3081 u) ∧ U = aux_decl_255 W (fr τ)

theorem aux_sym_3676 (b : ℝ) : auxDef_1027 0 b = 0 ∨ auxDef_1027 0 b = 1 := by
  unfold auxDef_1027
  rcases le_or_gt b 0 with h | h
  · simp [h]
  · simp [h.not_ge]

namespace AuxNs79
variable (E : AuxNs79 F r aux_sym_3081 fr) (W : AuxNs6111 ρ (aux_sym_3081 (F.pc aux_sym_1917.aux_sym_256)) (fr (F.pr aux_sym_1917.aux_sym_256)))
include E

theorem aux_eq_lem_117 (b : Tag F.R) (a : Tag F.C) : r.aux_sym_62 (b.map fr) (a.map aux_sym_3081) = F.r.aux_sym_62 b a :=
  congrArg _ (E.aux_sym_8414 (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem aux_sym_2828 {a : ι → F.C} (ha : ∀ i, AuxNs4464 F (a i)) (q : Matrix μ ι ℚ) :
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q fun i => aux_sym_4418 W (aux_sym_3081 (a i))) =
      F.r.N (aux_sym_5807 0 fun _ => F.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 a) q := by
  rw [AuxNs5675.aux_sym_2828 (W := W) (fun i => E.aux_sym_4042 _ (ha i)) q]
  exact congrArg _ (E.aux_sym_8414 (aux_sym_5807 0 fun _ => F.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 a) q)

theorem aux_lem_17954 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, auxDef_477 F (b k)) (p : Matrix κ μ ℚ) :
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p fun k => aux_decl_255 W (fr (b k))) =
      Fintype.card μ - F.r.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => F.pc aux_sym_1917.aux_sym_256) p := by
  rw [AuxNs5675.aux_lem_17954 (W := W) (fun k => E.aux_sym_9202 _ (hb k)) p, ← card_lem_29 F μ]
  exact congrArg₂ (fun s t : ℝ≥0 => (s : ℝ) - t)
    (E.aux_sym_8414 (aux_sym_5807 0 fun _ => F.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 fun _ => F.pc aux_sym_1917.aux_sym_256) 1)
    (E.aux_sym_8414 (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => F.pc aux_sym_1917.aux_sym_256) p)

theorem aux_eq_lem_930 : aux_sym_3844.aux_sym_6360 (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.aux_lem_17954 W (b := Empty.elim) (fun k => k.elim) (0 : Matrix Empty Unit ℚ)
  simpa [aux_sym_6674, F.r.zero] using h

theorem aux_decl_784 (h : AuxNs2687 r₀) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) :
    AuxNs1711 r (fun (_ : Bool) y => aux_sym_3081 (F.pc (aux_decl_870 x y))) (fun _ y => fr (F.pr (aux_decl_870 x y)))
      fun _ _ => aux_sym_1917.aux_sym_4755 I x x := by
  obtain ⟨q, ξ, r', hF, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.of_finset_lem_24
  refine ⟨q, ξ, r', hF, hG, fun b a m => ?_⟩
  rw [← hN]
  exact (E.aux_sym_8414 _ _ m).trans (F.agree (fun k => ⟨aux_decl_870 x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aux_decl_870 x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.aux_decl_870 _) fun _ => hx.aux_decl_870 _)

theorem aux_lem_26282 (h : AuxNs2687 r₀) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (b : ℝ) :
    auxDef_397 aux_sym_3081 fr W (W.read Unit
      (ρ.aux_sym_23 ⟨fr (F.pr aux_sym_1917.aux_sym_256), 0⟩ (fun y => aux_sym_3081 (F.pc (aux_decl_870 x y))) 0 b)) := by
  have hI := E.aux_decl_784 h hx
  have hc : ∀ _ : Bool, aux_sym_3081 (F.pc (aux_decl_870 x 0)) = aux_sym_3081 (F.pc aux_sym_1917.aux_sym_256) := fun _ => by simp [aux_decl_870]
  have hr : ∀ _ : Bool, fr (F.pr (aux_decl_870 x 0)) = fr (F.pr aux_sym_1917.aux_sym_256) := fun _ => by simp [aux_decl_870]
  rcases (Real.sqrt_nonneg (aux_sym_1917.aux_sym_4755 I x x)).eq_or_lt with hσ | hσ
  · obtain ⟨h1, h2⟩ := aux_le_lem_4834 ρ ⟨fr (F.pr aux_sym_1917.aux_sym_256), 0⟩ (fun y => aux_sym_3081 (F.pc (aux_decl_870 x y))) 0 b
    have hl := aux_eq_lem_9229 W le_sup_right (S := ρ.aux_sym_23 _ _ 0 b) (by rwa [AuxStruct26.Sub.aux_eq_lem_16223])
      (by simpa [aux_decl_870, AuxStruct26.Sub.aux_eq_lem_16223] using h2)
    rw [AuxStruct26.Sub.aux_eq_lem_16223, hI.exp_ennreal_lem hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases aux_sym_3676 b with ht | ht <;> rw [ht, ENNReal.toReal_ofReal (by norm_num)] at hl
    · exact Or.inl (aux_sym_3844.aux_eq_lem_8229 bot_le (by rw [hl, aux_sym_3844.aux_eq_zero_lem_1398])).symm
    · exact Or.inr (Or.inl (aux_sym_3844.aux_eq_lem_8229 le_top (by rw [hl, E.aux_eq_lem_930 W])))
  have hs : 0 < aux_sym_9948 I x := hσ
  have hG := Real.sqrt_pos.mp hσ
  have aux_sym_9897 := F.source x b hx hs
  have aux_sym_1552 := F.target x b hx hs
  refine .inr (.inr ⟨_, _, .inr ⟨x, b, hx, hs, rfl⟩, .inr ⟨x, b, hx, hs, rfl⟩, ?_, ?_⟩)
  · rw [← hI.aux_eq_lem_1522 hc hr ρ E.aux_sym_595 true hG ⟨E.aux_sym_4042 _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.aux_eq_lem_117 _ _).trans_le (aux_sym_9897.kill y hy), aux_sym_9897.mass.trans_eq (E.aux_eq_lem_117 _ _).symm⟩ 0]
    rfl
  · rw [← hI.aux_eq_lem_15776 hc hr ρ E.aux_sym_595 true hG ⟨E.aux_sym_9202 _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.aux_eq_lem_117 _ _).trans_le (aux_sym_1552.kill y hy), aux_sym_1552.mass.trans_eq (E.aux_eq_lem_117 _ _).symm⟩ 0]
    rfl
end AuxNs79

variable {W : AuxNs6111 ρ (aux_sym_3081 (F.pc aux_sym_1917.aux_sym_256)) (fr (F.pr aux_sym_1917.aux_sym_256))}

theorem matrix_eq_lem_239 {U : ι → W.N.Sub Unit} (hU : ∀ i, auxDef_397 aux_sym_3081 fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, AuxNs4464 F (a i)) ∧
      aux_sym_3327 q U = aux_sym_3327 q' fun i => aux_sym_4418 W (aux_sym_3081 (a i)) := by
  have : ∀ i, ∃ u v, AuxNs4464 F u ∧ aux_sym_139 (fun m => q m i) (U i) = aux_sym_139 v (aux_sym_4418 W (aux_sym_3081 u)) := fun i => by
    rcases hU i with h | h | ⟨u, -, hu, -, h, -⟩
    · exact ⟨_, 0, .inl rfl, by rw [h, aux_sym_139, AuxStruct26.Sub.eq_of_matrix_lem_14]; exact (AuxStruct26.Sub.matrix_eq_lem_244 _).symm⟩
    · exact ⟨_, _, .inl rfl, by rw [h, aux_eq_lem_3372]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha aux_sym_6589 using this
  exact ⟨a, Matrix.of fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => aux_sym_6589 i⟩

theorem matrix_eq_lem_267 {K : κ → W.N.Sub Unit} (hK : ∀ k, auxDef_397 aux_sym_3081 fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, auxDef_477 F (b k)) ∧
      aux_sym_6674 p K = aux_sym_6674 p' fun k => aux_decl_255 W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), auxDef_477 F τ ∧
      aux_sym_254 (fun _ m => p k m) (K k) = aux_sym_254 (fun _ m => v m) (aux_decl_255 W (fr τ)) := fun k => by
    rcases hK k with h | h | ⟨-, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, aux_eq_lem_314]⟩
    · exact ⟨_, 0, .inl rfl, by rw [h]; exact (AuxStruct26.Sub.eq_of_matrix_lem_10 _).trans (AuxStruct26.Sub.matrix_eq_lem _).symm⟩
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb aux_sym_6589 using this
  exact ⟨b, Matrix.of fun k m => v k m, hb, Finset.inf_congr rfl fun k _ => aux_sym_6589 k⟩

end aux_sym_4249.AuxNs65.AuxNs5675
