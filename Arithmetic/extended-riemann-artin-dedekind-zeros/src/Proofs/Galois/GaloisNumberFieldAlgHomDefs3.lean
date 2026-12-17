module
public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Galois.GaloisNumberFieldAlgHom6
public import Proofs.NumberField.NumberFieldFinsetSumDefs

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure AuxNs6553 (g : aux_sym_6503) (n R : ℕ) (aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → AuxNs38 g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  aux_sym_5963 : ∀ r τ' i, (S r τ').φ i = 1
  aux_sym_1246 : ∀ r τ' i, (S r τ').f i ≤ n
  aux_sym_6420 : ∀ τ' i, (S 0 τ').f i = 0
  aux_sym_6851 : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  aux_sym_2959 : ∀ r < R, ∀ i, (S (r + 1) (aux_sym_5829 r)).f i =
    (S r (aux_sym_5829 r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  fld_2627 : ∀ r < R, ∀ τ', τ' ≠ aux_sym_5829 r → (S (r + 1) τ').f = (S r τ').f

def AuxNs6553.aux_sym_8338 {g : aux_sym_6503} {n R : ℕ} {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ} (C : AuxNs6553 g n R aux_sym_5829 ϑ) (r : ℕ) : aux_sym_4209 L :=
  fun τ' => (C.S r τ').aux_sym_3831

variable {w : AuxNs1686 L} {sc : AuxStruct286} {aux_sym_2847 : ℕ} {B : ℝ}

def finsetDef_332 (ℛ : AuxNs205 w sc aux_sym_2847 B) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (a : ℕ → aux_sym_4209 L) : w.W.M.F :=
  aux_sym_4518 (Finset.range G.n) fun k => ℛ.aux_sym_3555 (a (G.n - k)) (G.aux_sym_10933 k) (G.X k)

def finsetDef_392 (ℛ : AuxNs205 w sc aux_sym_2847 B) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (a : ℕ → aux_sym_4209 L) : w.W.M.F :=
  aux_sym_4518 (Finset.range G.n) fun k => ℛ.aux_sym_3555 (a (G.n - k)) (G.M k) fun o => zmodDef_268 (w.aux_decl_33 1) (G.M k) (G.aux_sym_7269 k o)

structure AlgHomLogCardStruct (w : AuxNs1686 L) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (p₀ : aux_sym_360 L)
    (aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)) : Prop where
  aux_sym_7415 : w.AuxNs3444 c sc g
  fld_14 : p₀.1.P = G.q₀
  fld_2202 : ∀ k < G.n, p₀.1.ι (aux_sym_5829 (G.n - 1 - k) • G.π k) = 0
  fld_2985 : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  fld_2973 : sc.T ^ c ≤ (G.u : ℝ)
  fld_1346 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  aux_sym_1041 : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.aux_sym_447 : ℝ) ≤ sc.τ / 8
  aux_sym_7128 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.aux_sym_447 : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) ≤ sc.T

end aux_sym_10207.AuxNs316
