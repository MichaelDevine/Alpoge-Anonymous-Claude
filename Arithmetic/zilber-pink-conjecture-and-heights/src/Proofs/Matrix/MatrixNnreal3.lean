module

public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Matrix.MatrixNnreal
public import Proofs.Measure.MeasurePolyMatrixEq16
public import Proofs.Measure.MeasureIntegralPolyEq5
public import Proofs.Measure.MeasurePolyMatrixLe10
public import Proofs.Measure.MeasurePolyFilterEq5
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Polynomial.PolyMatrixSubmoduleEq6
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe3
public import Proofs.Measure.MeasureIntegralEnnrealLe
public import Proofs.Topology.FilterEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

def auxDef_9907 (𝔟 : AuxNs4727 A.M) : AuxStruct302 (A.res P).M := fun e => A.red P (𝔟.b e)

theorem aux_lem_15767 (𝔟 : AuxNs4727 A.M) : (auxDef_9907 P 𝔟).AuxNs387 := by
  intro α β e
  have hcast : ∀ (R : Type) [CommRing R] (a b : ℤ), aux_sym_9362 R (auxDef_4167 a b e) = auxDef_4167 (a : R) (b : R) e := by
    intro R _ a b
    ext i j
    simp only [aux_sym_9362, Matrix.map_apply, auxDef_4167]
    split_ifs <;> simp
  have key : ∀ a b : ℤ,
      (A.red P (𝔟.b e)).map (auxDef_4167 (a : aux_sym_7243 P) (b : aux_sym_7243 P) e) ≤ A.red P (𝔟.b (e + 1)) := by
    intro a b
    have h1 := (A.aux_sym_8319 P (auxDef_4167 a b e) (𝔟.b e)).1
    rw [hcast] at h1
    refine h1.trans ((A.red P).monotone ?_)
    rw [hcast]
    exact 𝔟.sat.mul _ _ e
  have hsplit : auxDef_4167 α β e = α • auxDef_4167 (1 : aux_sym_7243 P) 0 e + β • auxDef_4167 (0 : aux_sym_7243 P) 1 e := by
    ext i j
    simp only [auxDef_4167, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (A.red P (𝔟.b e)).map (auxDef_4167 α β e) ≤ A.red P (𝔟.b (e + 1))
  rw [hsplit]
  refine (AuxNs4651.le_of_matrix_lem _ _ _).trans (sup_le ?_ ?_)
  · refine (AuxStruct26.Sub.aux_le_lem_6595 _ _ _).trans ?_
    simpa using key 1 0
  · refine (AuxStruct26.Sub.aux_le_lem_6595 _ _ _).trans ?_
    simpa using key 0 1

def auxDef_10034 (𝔟 : AuxNs4727 A.M) : AuxNs4727 (A.res P).M := AuxNs4727.gen (auxDef_9907 P 𝔟) (aux_lem_15767 P 𝔟)

theorem aux_le_lem_8988 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {a : AuxStruct302 M} (h : a.AuxNs387) {ρ : ℝ}
    (hlg : ∀ e : ℕ, aux_sym_3844.aux_sym_6360 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_3844.aux_sym_6360 (M := M) ((a e).map (aux_sym_8762 p e)) ≤ ρ := by
  set L := aux_sym_3844.aux_sym_6360 (M := M) ((a e).map (aux_sym_8762 p e))
  have step : ∀ j : ℕ, aux_sym_3844.aux_sym_6360 (a (e + j)) + L ≤ aux_sym_3844.aux_sym_6360 (a (e + j + 1)) := by
    intro j
    have h1 := AuxNs1519.aux_eq_lem_10335 (M := M) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).aux_sym_254 (auxDef_4167 p.2 (-p.1) (e + j)) :=
      AuxStruct26.Sub.iff_of_matrix_lem_7.1 (h _ _ _)
    have h3 : (a e).map (aux_sym_8762 p e) ≤ (a (e + j + 1)).map (aux_sym_8762 p (e + j + 1)) :=
      AuxNs1519.aux_lem_9123 h hp (by omega)
    have h4 := aux_sym_3844.aux_le_lem_1915 h2
    have h5 := aux_sym_3844.aux_le_lem_1915 h3
    linarith
  have ind : ∀ j : ℕ, j * L + aux_sym_3844.aux_sym_6360 (a e) ≤ aux_sym_3844.aux_sym_6360 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : aux_sym_3844.aux_sym_6360 (a (e + (j + 1))) = aux_sym_3844.aux_sym_6360 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := aux_sym_3844.aux_le_lem_9167 (a e)
    push_cast at *
    linarith
  by_contra hc
  push_neg at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

theorem aux_le_lem_5633 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) :
    (auxDef_10034 P 𝔟).AuxNs586 ∧ (auxDef_10034 P 𝔟).aux_sym_332 = 𝔟.aux_sym_332 ∧ (auxDef_10034 P 𝔟).aux_sym_92 ≤ 𝔟.aux_sym_92 ∧
      ∀ e, auxDef_9907 P 𝔟 e ≤ (auxDef_10034 P 𝔟).b e := by
  have h0 : aux_sym_3844.aux_sym_6360 (𝔟.b 0) = 0 := AuxNs1519.aux_eq_zero_lem_495 _
  have hle : ∀ e : ℕ, aux_sym_3844.aux_sym_6360 (auxDef_9907 P 𝔟 e) ≤ e * 𝔟.aux_sym_332 := by
    intro e
    have := 𝔟.aux_mono_lem_150 (Nat.zero_le e)
    simp only [auxDef_9907, A.aux_sym_9838]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have aux_sym_398 : ∀ s e, aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_9907 P 𝔟 e).map (aux_sym_8762 (aux_sym_283 s) e)) ≤ 𝔟.aux_sym_332 :=
    fun s e => aux_le_lem_8988 (aux_lem_15767 P 𝔟) hle (aux_ne_zero_lem_515 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.aux_sym_332 - 𝔟.aux_sym_92 ≤ aux_sym_3844.aux_sym_6360 (auxDef_9907 P 𝔟 e) := by
    intro e
    simp only [auxDef_9907, A.aux_sym_9838]
    have := le_ciSup h e
    unfold AuxNs4727.aux_sym_92
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := AuxNs4727.aux_lem_20550 (aux_lem_15767 P 𝔟) 𝔟.aux_sym_332 𝔟.aux_sym_92 aux_sym_398 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem aux_le_lem_1163 {𝔟 h_step_20252 : AuxNs4727 A.M} (h : 𝔟 ≤ h_step_20252) : auxDef_10034 P 𝔟 ≤ auxDef_10034 P h_step_20252 := by
  rw [AuxNs4727.aux_iff_lem_16]
  intro e
  show (auxDef_9907 P 𝔟).iSupProdDef e ≤ (auxDef_9907 P h_step_20252).iSupProdDef e
  rw [AuxNs1519.i_sup_eq_lem_44, AuxNs1519.i_sup_eq_lem_44]
  refine iSup_mono fun x => ?_
  exact AuxStruct26.Sub.aux_lem_427 _ ((A.red P).monotone (AuxNs4727.aux_iff_lem_16.1 h _))

theorem aux_mono_lem_111 (p : aux_sym_7243 P × aux_sym_7243 P) : Monotone fun 𝔟 : AuxNs4727 A.M => (auxDef_10034 P 𝔟).aux_sym_347 p :=
  fun _ _ h => AuxNs4727.aux_le_lem_53 (aux_le_lem_1163 P h) p

theorem aux_eq_lem_5837 {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) :
    (auxDef_10034 P (AuxNs4727.const (⊤ : A.M.Sub Unit))).aux_sym_347 p = ⊤ := by
  obtain ⟨-, hrk, -, -⟩ := aux_le_lem_5633 P (AuxNs4727.aux_eq_zero_lem_212 (⊤ : A.M.Sub Unit)).1
  apply AuxNs777.aux_eq_lem_4652 le_top
  rw [(auxDef_10034 P _).aux_sym_5305 hp, hrk, AuxNs4727.aux_eq_lem_12304, ← A.aux_sym_9838 P (⊤ : A.M.Sub Unit), aux_sym_279.aux_sym_8649]

theorem aux_eq_lem_12735 (p : aux_sym_7243 P × aux_sym_7243 P) : (auxDef_10034 P (AuxNs4727.const (⊥ : A.M.Sub Unit))).aux_sym_347 p = ⊥ := by
  obtain ⟨-, hrk, -, -⟩ := aux_le_lem_5633 P (AuxNs4727.aux_eq_zero_lem_212 (⊥ : A.M.Sub Unit)).1
  rw [AuxNs4727.aux_eq_lem_12304, aux_sym_3844.aux_eq_zero_lem_1398] at hrk
  have hb : ∀ e, (auxDef_10034 P (AuxNs4727.const (⊥ : A.M.Sub Unit))).b e = ⊥ := by
    intro e
    have := (auxDef_10034 P (AuxNs4727.const (⊥ : A.M.Sub Unit))).aux_mono_lem_150 (Nat.zero_le e)
    have h0 := AuxNs1519.aux_eq_zero_lem_495 (M := (A.res P).M) ((auxDef_10034 P (AuxNs4727.const (⊥ : A.M.Sub Unit))).b 0)
    simp only [Nat.cast_zero, zero_mul, h0, hrk, mul_zero] at this
    exact (AuxNs777.aux_eq_lem_4652 bot_le (by rw [aux_sym_3844.aux_eq_zero_lem_1398]; linarith)).symm
  simp [AuxNs4727.aux_sym_347, hb]

open Classical in
def aux_sym_6016 (c : AuxStruct209 A.M) (p : aux_sym_7243 P × aux_sym_7243 P) : (A.res P).M.F :=
  if hp : p ≠ 0 then (c.aux_lem_19391 _ (aux_mono_lem_111 P p) (aux_eq_lem_5837 P hp) (aux_eq_lem_12735 P p)).aux_sym_4638 else 0

theorem aux_eq_lem_4367 (c : AuxStruct209 A.M) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) (a : ℝ) :
    (aux_sym_6016 P c p).step a = (auxDef_10034 P (c.step a)).aux_sym_347 p := by
  simp [aux_sym_6016, hp]

theorem aux_eq_lem_7280 (c : AuxStruct209 A.M) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) {p' : ℚ × ℚ} (hp' : p' ≠ 0) :
    (aux_sym_6016 P c p).aux_decl_3 = (c.aux_sym_347 p').aux_decl_3 := by
  apply aux_eq_lem_2339
  intro a
  rw [aux_eq_lem_4367 P c hp a, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, (auxDef_10034 P _).aux_sym_5305 hp,
    (aux_le_lem_5633 P (c.deg a)).2.1, show (c.aux_sym_347 p').step a = (c.step a).aux_sym_347 p' from AuxNs639.aux_sym_1662 _ a,
    (c.step a).aux_sym_5305 hp']

end aux_sym_9833
