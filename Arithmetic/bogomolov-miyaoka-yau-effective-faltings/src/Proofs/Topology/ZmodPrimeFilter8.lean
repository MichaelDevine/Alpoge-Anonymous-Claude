import Proofs.WittVector.WittMatrixDet10

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17 Core)

namespace AuxNs1988
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} (c : Core W) {n : ℕ}

theorem aux_lem_22543 : aux_sym_3844.AuxNs2400 c.φ := c.aux_sym_6360

theorem aux_eq_lem_12110 (N : AuxNs5727 c.W'.M) (D : ℕ) (t : (aux_sym_7932 p)ˣ) (x : c.W'.M.F) :
    c.aux_decl_62 (auxDef_4375 (N.tor p D t) • x) = auxDef_4375 ((N.map (aux_lem_22543 c)).tor p D t) • c.aux_decl_62 x := by
  rw [← N.aux_eq_lem_6581 (aux_lem_22543 c)]
  exact aux_eq_lem_3124 (aux_lem_22543 c) _ x

theorem aux_iff_lem_1758 {x y : c.W'.M.F} {δ : ℝ} : aux_sym_7087 (c.aux_decl_62 x) (c.aux_decl_62 y) δ ↔ aux_sym_7087 x y δ := aux_iff_lem_240 (aux_lem_22543 c)

theorem aux_lem_4074 (N : AuxNs5727 c.W'.M) {x : c.W'.M.F} (h : N.AuxNs5301 x) : (N.map (aux_lem_22543 c)).AuxNs5301 (c.aux_decl_62 x) :=
  (aux_sym_1256.aux_lem_13510 c.φ ((aux_lem_22543 c) Unit)).2 h

theorem of_zmod_lem_231 {ζ : AuxNs5297 c.W' n} {ξ : matrixZmodNnrealDef_2 c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → aux_sym_1797 → ZMod (p ^ n)} {l : A} {N : AuxNs5727 c.W'.M} (h : matrixZmodDef_40 ζ ξ Z l N) :
    matrixZmodDef_40 (auxDef_12132 c ζ) (fun Z w a => c.aux_decl_62 (ξ Z w a)) Z l (N.map (aux_lem_22543 c)) := by
  refine ⟨fun a => aux_lem_4074 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← aux_eq_lem_12110]
  exact (aux_iff_lem_1758 c).2 hD

variable [NeZero p]

theorem aux_lem_28206 {ζ : AuxNs5297 c.W' n} {ξ : matrixZmodNnrealDef_2 c.W' n} (h : MatrixZmodSumStruct ζ ξ) :
    MatrixZmodSumStruct (auxDef_12132 c ζ) fun Z w a => c.aux_decl_62 (ξ Z w a) where
  base E a hE := congrArg c.aux_decl_62 (h.base E a hE)
  pull Z L w a aux_sym_5944 hL hw := congrArg c.aux_decl_62 (h.pull Z L w a aux_sym_5944 hL hw)
  aux_sym_2144 Z w a g aux_sym_5944 hw := (c.aux_sym_5140 g _).symm.trans (congrArg c.aux_decl_62 (h.aux_sym_2144 Z w a g aux_sym_5944 hw))
  congr Z w w' a aux_sym_5944 hw hd := congrArg c.aux_decl_62 (h.congr Z w w' a aux_sym_5944 hw hd)
  aux_sym_2624 Z l aux_sym_5944 := by
    obtain ⟨_, hN⟩ := h.aux_sym_2624 Z l aux_sym_5944
    exact ⟨_, of_zmod_lem_231 c hN⟩
  aux_sym_2695 := by
    intro _ B _ _ _ _ Z Z' aux_sym_5944 hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.aux_sym_2695 (B := B) Z Z' aux_sym_5944 hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, of_zmod_lem_231 c k, of_zmod_lem_231 c k'⟩
  aux_sym_4519 E a α γ i χ ne hE hl := congrArg c.aux_decl_62 (h.aux_sym_4519 E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem aux_eq_lem_12105 {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {φ : Ω.toAuxStruct26.Hom c.W'.M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 φ) (x : Ω.F) :
    aux_sym_3844.aux_decl_926 (c.φ.comp φ) (h.comp (aux_lem_22543 c) Unit) x = c.aux_decl_62 (aux_sym_3844.aux_decl_926 φ (h Unit) x) := aux_sym_6440.ext rfl

def zmodDef_236 {ζ : AuxNs5297 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}
    (b : AuxNs338 ζ κ j E) : AuxNs338 (auxDef_12132 c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  aux_sym_6360 β := (b.aux_sym_6360 β).comp (aux_lem_22543 c)
  aux_sym_8686 β β' N N' ne hN hN' := by
    rw [aux_eq_lem_12105 c (b.aux_sym_6360 β), aux_eq_lem_12105 c (b.aux_sym_6360 β'), (c.aux_eq_lem_14581 _ _).1, b.aux_sym_8686 β β' N N' ne hN hN']
  zmod_fld_4 β y i hi := by rw [aux_eq_lem_12105 c (b.aux_sym_6360 β), b.zmod_fld_4 β y i hi]; rfl
  aux_sym_10197 β i hi := by rw [aux_eq_lem_12105 c (b.aux_sym_6360 β), b.aux_sym_10197 β i hi]; rfl

theorem aux_lem_25845 {ζ : AuxNs5297 c.W' n} {ξ : matrixZmodNnrealDef_2 c.W' n} {κ : ℝ} (h : wittZmodEventuallyDef ζ ξ κ) :
    wittZmodEventuallyDef (auxDef_12132 c ζ) (fun Z w a => c.aux_decl_62 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨zmodDef_236 c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (aux_iff_lem_240 (aux_lem_22543 c)).2 (hD x hx)
  rw [aux_eq_lem_3124 (aux_lem_22543 c), eq_of_witt_lem_18 _ _ (aux_lem_22543 c)] at key
  exact key

end AuxNs1988

theorem aux_lem_4874 : AuxNs1988 := fun _ _ _ _ c _ _ _ _ =>
  ⟨AuxNs1988.aux_lem_28206 c, AuxNs1988.aux_lem_25845 c⟩

end aux_sym_5167.aux_sym_10058
