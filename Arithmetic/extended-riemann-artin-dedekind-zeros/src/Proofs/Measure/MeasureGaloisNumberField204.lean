module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.ZMod.ZmodFinset3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_2511 {w : AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ} (ℛ : AuxNs205 w sc c B) (g : aux_sym_6503) :
    Set (w.W.M.F × w.W.M.F) :=
  {y | ∃ (m q : ℕ) (_ : NeZero q) (a a' : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 w.D q), 1 ≤ m ∧ m ≤ sc.n ∧
    aux_sym_4209.aux_sym_7508 g m a ∧ aux_sym_4209.aux_sym_7508 g m a' ∧ aux_sym_7570 w sc m q ∧ AuxNs2909 X ∧ y = (ℛ.aux_sym_3555 a q X, ℛ.aux_sym_3555 a' q X)}

structure AuxNs3964 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  w : AuxNs305.AuxNs1686 L
  sc : AuxStruct286
  B : ℝ
  aux_sym_2847 : ℕ
  ℛ : AuxNs205 w sc aux_sym_2847 B
  Z : ℝ
  aux_sym_5516 : 100 ≤ Z
  aux_sym_5715 : w.aux_sym_9065 ^ 10 ≤ Z
  aux_sym_10437 : Z ≤ sc.n
  aux_sym_8071 : Real.log sc.lo ≤ Real.sqrt Z
  aux_sym_433 : Real.log sc.Y ≤ Real.sqrt Z
  p : aux_sym_360 L
  aux_sym_10850 : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  aux_sym_2504 : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (aux_sym_2504 • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : aux_sym_6503
  aux_sym_7415 : w.AuxNs3444 aux_sym_2847 sc g
  fld_2971 : g.β * sc.T ≤ B
  aux_sym_8480 : (g.K : ℝ) ≤ Z
  aux_sym_4968 : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  aux_sym_7328 : ℕ
  fld_1473 : 2 ≤ N₁
  fld_423 : 1 ≤ m₁
  fld_2823 : m₁ ≤ aux_sym_7328
  fld_1624 : (N₁ : ℝ) * g.η ≤ 1 / 50
  aux_sym_5647 : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  aux_sym_8422 : g.K = N₁ * aux_sym_7328
  υ : ℕ
  fld_1571 : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  fld_189 : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  cp : FinsetStruct w.toExt
  S : AuxNs2966 w.toAuxStruct6 cp p
  γ : ℝ
  fld_329 : 0 < γ
  indep : Indep S (auxDef_2511 ℛ g) (g.β * Z).toNNReal sc.T γ

namespace AuxNs3964
variable (E : AuxNs3964 L)

abbrev P : ℕ := (E.p.1.P : ℕ)

def AuxNs149 (c : ℕ) : Prop := c ≤ E.aux_sym_2847 ∧ E.Z ^ c ≤ E.sc.T ∧ E.γ ≤ (E.sc.T ^ c)⁻¹

theorem AuxNs149.mono {E : AuxNs3964 L} {c c' : ℕ} (hc : c' ≤ c) (h : E.AuxNs149 c) : E.AuxNs149 c' := by
  obtain ⟨h1, h2, h3⟩ := h
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  refine ⟨le_trans hc h1, le_trans (pow_le_pow_right₀ aux_sym_5944 hc) h2, le_trans h3 ?_⟩
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)

def A : ℝ≥0 := (E.g.β * E.Z).toNNReal

def Υ : ℕ := E.P ^ E.υ

instance h_step_25952 : NeZero E.Υ := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def top : ℕ := E.P ^ ⌈E.Z ^ 5⌉₊

instance h_step_15646 : NeZero E.top := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def AuxNs421 (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ q ∧ E.P ^ r * E.Υ ^ 2 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

def aux_sym_81 (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r) :=
  fun o => zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (E.w.algHomDef_175 1 X o)

abbrev aux_sym_74 (a : aux_sym_4209 L) (q : ℕ) [NeZero q] (X : aux_sym_1797 → aux_sym_8728 E.w.D q) : E.S.R.F := E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a q X)

def AuxNs2658 (m r : ℕ) (δ : ℝ) (a : aux_sym_4209 L) : Prop :=
  ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (X' : aux_sym_1797 → aux_sym_8728 E.w.D q'),
    E.AuxNs421 m r q → E.AuxNs421 m r q' → AuxNs2909 X → AuxNs2909 X' →
    aux_sym_297 (fun o => E.aux_sym_81 r X o ≠ E.aux_sym_81 r X' o) ≤ E.sc.τ / 8 → dist (E.aux_sym_74 a q X) (E.aux_sym_74 a q' X') ≤ δ

def auxDef_6353 (r : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - r)

instance h_step_49799 (r : ℕ) : NeZero (E.auxDef_6353 r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def aux_decl_914 (r : ℕ) (X : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) : aux_sym_1797 → aux_sym_8728 E.w.D E.top :=
  fun o j => (((E.aux_sym_81 r X o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod E.top)

def aux_sym_10502 {q q' : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (Y : aux_sym_1797 → aux_sym_8728 E.w.D q') : aux_sym_1797 → aux_sym_8728 E.w.D q :=
  fun ω j => X ω j + (((Y ω j).val : ℕ) : ZMod q)

def zmodDef_105 (r : ℕ) {q q'' : ℕ} (Y : aux_sym_1797 → aux_sym_8728 E.w.D q) (H : aux_sym_1797 → aux_sym_8728 E.w.D q'') (N : ℕ) : aux_sym_1797 → aux_sym_8728 E.w.D N :=
  fun ω j => (((E.aux_sym_81 r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N)

def distDef_7 (m r : ℕ) (δ : ℝ) (a : aux_sym_4209 L) : Prop :=
  E.AuxNs421 m r E.top → ∀ (X : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
    AuxNs2909 (fun o => (X o, H o)) → dist (E.aux_sym_74 a E.top X) (E.aux_sym_74 a E.top (E.aux_decl_914 r X H)) ≤ δ

def aux_decl_89 (j : ℕ) : Finset ℕ := Finset.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1)

def aux_sym_3794 (j : ℕ) : Set ℝ := ⋃ t ∈ E.aux_decl_89 j, E.g.aux_sym_2084 t

def expDef_32 (j : ℕ) : ℝ := E.g.β * Real.exp (j * E.N₁ * E.g.η)

def auxDef_5233 : ℝ := ((E.N₁ : ℝ) - 1) * E.g.η

def auxDef_12773 (x : (L ≃ₐ[ℚ] L) × ℕ) : (L ≃ₐ[ℚ] L) × ℕ :=
  (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - x.2) / E.m₁) * x.1, x.2 + (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁)

abbrev AuxNs2220 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ

def aux_sym_205 (f : AuxNs2220 L) : aux_sym_4209 L := fun τ k μ =>
  ∑ j ∈ Finset.range E.aux_sym_7328, if k < f τ j then (E.aux_sym_3794 j).indicator 1 μ else 0

abbrev AuxNs4072 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℝ≥0

def aux_sym_8338 (v : AuxNs4072 L) : aux_sym_4209 L := fun τ k μ =>
  ∑ j ∈ Finset.range E.aux_sym_7328, v τ j k * (E.aux_sym_3794 j).indicator 1 μ

open Classical in
def AuxNs232 (m r : ℕ) (F : ℕ → AuxNs2220 L) : Prop :=
  F 0 = 0 ∧ (∀ i < r, ∃ τ j, j < E.aux_sym_7328 ∧
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j (F i τ j + 1))) ∧
    ∀ i ≤ r, ∀ τ j, F i τ j ≤ m

def AuxNs423 (m r : ℕ) (f : AuxNs2220 L) : Prop := ∃ F : ℕ → AuxNs2220 L, E.AuxNs232 m r F ∧ F r = f

def aux_sym_134 (f : AuxNs2220 L) : ℕ := ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328, f τ j

def algHomDef_125 (f f' : AuxNs2220 L) : Prop :=
  ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.aux_sym_7328 → y.2 < E.aux_sym_7328 → f x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 → E.auxDef_12773 x ≠ E.auxDef_12773 y

open Classical in
def auxDef_252 : Finset ((L ≃ₐ[ℚ] L) × ℕ) := (Finset.univ ×ˢ Finset.range E.aux_sym_7328).image E.auxDef_12773

open Classical in
def algHomFinsetSumDef_4 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ :=
  ∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = V), f x.1 x.2

open Classical in
def algHomDef_92 (v : AuxNs4072 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : AuxNs4072 L :=
  fun τ j k => if E.auxDef_12773 (τ, j) = V then v τ j k else 0

def matrixOptionDef_8 (μ : Type) [DecidableEq μ] : Matrix (Option μ) (Option μ) ℤ :=
  fun i j => if i = j ∨ (i ≠ none ∧ j = none) then 1 else 0

def matrixSumDef_18 {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ} (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) :
    ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r) :=
  fun i ω => ∑ j, G i j • E.aux_sym_81 r (X j) ω

def AuxNs2627 (m : ℕ) (a : aux_sym_4209 L) (q : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ E.sc.n ∧ (m : ℝ) ≤ E.Z ∧ aux_sym_4209.aux_sym_7508 E.g m a ∧ aux_sym_7570 E.w E.sc m q

def AuxNs458 (z : E.w.W.M.F) : Prop := aux_sym_270 E.w.toExt E.sc.T z ∧ aux_sym_7723 E.w.toExt E.sc.T (E.sc.T ^ 2)⁻¹ z

def auxDef_4480 {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) : Prop :=
  AuxNs2909 (fun o i => X i o)

def finsetDef_88 {ν : Type} [Fintype ν] (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) : E.w.W.M.F :=
  aux_sym_4518 Finset.univ fun i => E.ℛ.aux_sym_3555 (a i) (q i) (X i)

def auxDef_846 {ι : Type} [Fintype ι] (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) : ℝ :=
  aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X))

end AuxNs3964

end aux_sym_10207
