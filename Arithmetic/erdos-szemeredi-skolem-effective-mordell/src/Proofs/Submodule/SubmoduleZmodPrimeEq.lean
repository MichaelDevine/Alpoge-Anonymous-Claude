module
public import Proofs.Submodule.SubmodulePrimeFilter
public import Proofs.Measure.MeasureMatrixLinearMap2
public import Proofs.Measure.MeasureZmodPrimeNonempty
import Proofs.Submodule.SubmoduleZmodPrimeEq3
import all Proofs.Measure.MeasureZmodPrimeNonempty

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime]

theorem aux_eq_lem_5389 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {ζ : aux_sym_10453 p m → M.F} (h : AuxNs5396 m κ ζ)
    (inv : AuxNs5986.matrixDef_274 (fun N : {N : aux_sym_10453 p m // AuxNs3625 N} => ζ N.1) fun (g : aux_sym_2902 p m) N => ⟨aux_sym_192 g N.1, N.2.aux_sym_192 g⟩)
    (aux_sym_5985 : ∀ l j, j ≤ m + 1 → ∃ o, aux_sym_6440.aux_sym_9799 (ζ (aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j') ∨ AuxNs6004 1 l N →
        aux_sym_6440.AuxNs5301 (ζ (aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) j)) o (ζ N)) :
    ∃ (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (X : AuxNs2134 m Ω κ) (φ : Ω.toAuxStruct26.Hom M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ),
      ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = ζ N := by
  classical
  obtain ⟨Ω, φ, hφ, a, x₀, mass, hx, move⟩ := AuxNs5986.aux_eq_lem_13699
    (σ := fun (g : aux_sym_2902 p m) (N : {N : aux_sym_10453 p m // AuxNs3625 N}) => ⟨aux_sym_192 g N.1, N.2.aux_sym_192 g⟩)
    (fun N => Subtype.ext (aux_sym_1759 N.1)) (fun g g' N => Subtype.ext (aux_lem_29333 g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [aux_eq_lem_4169] using h.bot
  let h_step_10285 : aux_sym_10453 p m → Ω.F := fun N => if hN : AuxNs3625 N then x₀ ⟨N, hN⟩ else 0
  have h_step_48691 : ∀ {N} (hN : AuxNs3625 N), h_step_10285 N = x₀ ⟨N, hN⟩ := fun hN => dite_eq_left hN
  have e : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (h_step_10285 N) = ζ N := fun N hN => by rw [h_step_48691 hN, hx]
  have aux_sym_2144 : ∀ g N, AuxNs3625 N → a.aux_sym_4638 g (h_step_10285 N) = h_step_10285 (aux_sym_192 g N) := fun g N hN => by
    rw [h_step_48691 hN, h_step_48691 (hN.aux_sym_192 g), move]
  refine ⟨Ω, ⟨⟨a.toAuxStruct247, a.aux_sym_6360⟩, h_step_10285, h.pull φ (hφ Unit) e mass, aux_sym_2144, fun g l j hj => ?_⟩, φ, hφ, e⟩
  have aux_sym_6360 : aux_sym_3844.AuxNs2400 (φ.comp (a.hom g⁻¹)) := aux_sym_3844.AuxNs2400.comp (a.aux_sym_6360 g⁻¹) hφ
  have back : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 (φ.comp (a.hom g⁻¹)) (aux_sym_6360 Unit) (h_step_10285 N) = ζ (aux_sym_192 g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.aux_sym_192 g⁻¹), ← aux_sym_2144 g⁻¹ N hN]
    rfl
  have line : ∀ i, aux_sym_192 g⁻¹ (aux_decl_292 (aux_sym_1256.aux_sym_53 g l) i) = aux_decl_292 (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) i := fun i => by
    rw [aux_eq_lem_5195, ← inv_mul_cancel g]
    rfl
  obtain ⟨o, aux_sym_2786, aux_sym_10934⟩ := aux_sym_5985 l j hj
  refine ⟨M, φ.comp (a.hom g⁻¹), aux_sym_6360, o, by rwa [back _ (.inl (aux_lem_21026 _ _)), line], fun N hN => ?_⟩
  rw [back _ (.inl (aux_lem_21026 _ _)), line]
  rcases hN with ⟨i, hi, rfl⟩ | hN
  · rw [back _ (.inl (aux_lem_21026 _ _)), line]
    exact aux_sym_10934 _ (.inl ⟨i, hi, rfl⟩)
  · rw [back _ hN.aux_sym_2611]
    exact aux_sym_10934 _ (.inr (by simpa only [inv_mul_cancel] using hN.aux_sym_192 g⁻¹))

variable [NeZero p] {W : zmodPrimeDef_17 p} (c : Core W) {n : ℕ}

def auxDef_12132 (ζ : AuxNs1028.AuxNs5297 c.W' n) : AuxNs1028.AuxNs5297 W n := fun E a => c.aux_decl_62 (ζ E a)

omit [NeZero p] in
private theorem eq_of_zmod_lem_81 (ζ : AuxNs1028.AuxNs5297 c.W' n) {σ : Type} [Fintype σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a) :
    auxDef_12132 c ζ E a = c.aux_decl_62 (ζ E a) := rfl

omit [NeZero p] in
private theorem aux_eq_lem_12105 {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {φ : Ω.toAuxStruct26.Hom c.W'.M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 φ) (x : Ω.F) :
    aux_sym_3844.aux_decl_926 (c.φ.comp φ) (h.comp c.aux_sym_6360 Unit) x = c.aux_decl_62 (aux_sym_3844.aux_decl_926 φ (h Unit) x) := aux_sym_6440.ext rfl

omit [NeZero p] in
private theorem eq_of_nnreal_lem_500 (l : ℝ≥0) {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) : c.aux_decl_62 (AuxNs1028.aux_sym_5829 c.W' l Z) = AuxNs1028.aux_sym_5829 W l Z :=
  (c.eq_of_nnreal_lem_250 l (aux_sym_9505 c.W' Z)).trans (congrArg (l • ·) (c.aux_eq_lem_12468 h))

theorem of_nnreal_lem_42 {ζ : AuxNs1028.AuxNs5297 c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : AuxNs1028.ZmodDistNnrealStruct ζ κ κ₁ l) :
    AuxNs1028.ZmodDistNnrealStruct (auxDef_12132 c ζ) κ κ₁ l where
  add E a b hE := by rw [eq_of_zmod_lem_81, eq_of_zmod_lem_81, eq_of_zmod_lem_81, h.add E a b hE, c.aux_eq_lem_1073]
  smul E t a hE := by rw [eq_of_zmod_lem_81, eq_of_zmod_lem_81, h.smul E t a hE, c.eq_of_nnreal_lem_250]
  gram E a b hE := by rw [eq_of_zmod_lem_81, eq_of_zmod_lem_81, (c.aux_eq_lem_14581 _ _).1, h.gram E a b hE]
  sub E i a hE h0 := by rw [eq_of_zmod_lem_81, eq_of_zmod_lem_81, h.sub E i a hE h0]
  aux_sym_2144 E a g hE := by rw [eq_of_zmod_lem_81, eq_of_zmod_lem_81, ← c.aux_sym_5140, h.aux_sym_2144 E a g hE]
  aux_sym_4519 E a α γ β χ ne hβ hE hl := by rw [eq_of_zmod_lem_81, eq_of_zmod_lem_81, h.aux_sym_4519 E a α γ β χ ne hβ hE hl]
  zmod_fld_5 E Z f a hE aux_sym_5944 ha := by
    rw [eq_of_zmod_lem_81, eq_of_zmod_lem_81, ← eq_of_nnreal_lem_500 c l aux_sym_5944.2.1, ← c.aux_eq_lem_1073, ← c.aux_eq_lem_1073, h.zmod_fld_5 E Z f a hE aux_sym_5944 ha]
  mod E E' a hE h_step_42058 := by
    rw [eq_of_zmod_lem_81, eq_of_zmod_lem_81, c.aux_lem_6748.dist_eq]
    exact h.mod E E' a hE h_step_42058
  zmod_fld_3 E Z a hE aux_sym_5944 := by
    rw [eq_of_zmod_lem_81, ← eq_of_nnreal_lem_500 c 1 (hE.1.aux_sym_352 aux_sym_5944.2.1), (c.aux_eq_lem_14581 _ _).1, h.zmod_fld_3 E Z a hE aux_sym_5944]
  aux_sym_778 E a _ := (c.aux_iff_lem_1663 _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE aux_sym_5944 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.aux_iff_lem_256.1 hy
    obtain ⟨x', hx', rfl⟩ := c.aux_iff_lem_256.1 hy'
    rw [eq_of_zmod_lem_81, eq_of_zmod_lem_81, ← c.aux_eq_lem_1073, ← c.aux_eq_lem_1073, c.aux_lem_6748.dist_eq, c.aux_lem_6748.dist_eq,
      c.aux_lem_6748.dist_eq, h.prod E Z a b x x' hE aux_sym_5944 hx hx']
  mean E a hE := by rw [eq_of_zmod_lem_81, (c.aux_eq_lem_13823 _).2, h.mean E a hE]
  tail E a A hE := by
    rw [eq_of_zmod_lem_81, ← c.eq_of_nnreal_lem_210, c.aux_lem_6748.dist_eq, (c.aux_eq_lem_14581 _ 0).2]
    exact h.tail E a A hE

private def zmodDef_236 {ζ : AuxNs1028.AuxNs5297 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}
    (b : AuxNs338 ζ κ j E) : AuxNs338 (auxDef_12132 c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  aux_sym_6360 β := (b.aux_sym_6360 β).comp c.aux_sym_6360
  aux_sym_8686 β β' N N' ne hN hN' := by
    rw [aux_eq_lem_12105 c (b.aux_sym_6360 β), aux_eq_lem_12105 c (b.aux_sym_6360 β'), (c.aux_eq_lem_14581 _ _).1, b.aux_sym_8686 β β' N N' ne hN hN']
  zmod_fld_4 β y i hi := by rw [aux_eq_lem_12105 c (b.aux_sym_6360 β), b.zmod_fld_4 β y i hi, eq_of_zmod_lem_81]
  aux_sym_10197 β i hi := by rw [aux_eq_lem_12105 c (b.aux_sym_6360 β), b.aux_sym_10197 β i hi, eq_of_zmod_lem_81]

theorem AuxNs124.aux_decl_62 {ζ : AuxNs1028.AuxNs5297 c.W' n} {κ : ℝ} (h : AuxNs124 ζ κ) : AuxNs124 (auxDef_12132 c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, z⟩ := h.zeta; ⟨κ₁, l, of_nnreal_lem_42 c z⟩
  normal E a hE := (aux_iff_lem_101 c.φ (c.aux_sym_6360 Unit)).2 (h.normal E a hE)
  blocks j E hj hE := (h.blocks j E hj hE).map (zmodDef_236 c)

end aux_sym_4249.AuxNs4096
