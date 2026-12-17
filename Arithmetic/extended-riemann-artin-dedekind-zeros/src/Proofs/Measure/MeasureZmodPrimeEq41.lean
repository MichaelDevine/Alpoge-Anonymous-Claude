module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasurableMeasureZmodMem
import Proofs.General.ExpNnrealCardLe2
import Proofs.Measure.MeasureZmodPrimeLe60
import Proofs.Measure.MeasureMatrixDetEq8
import Proofs.Measure.MeasurableMeasureNumberField4
import Proofs.Measure.MeasurableMeasureIntegralIff4
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs83

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs200.AuxNs1422 aux_sym_10207.AuxNs4689

private theorem eq_of_zmod_lem_163 (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : AuxNs269, s.aux_sym_205 p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [AuxNs269.aux_sym_205]⟩

private theorem aux_ne_lem_196 {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    AuxNs269.aux_sym_205 p (some x) ≠ AuxNs269.aux_sym_205 p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem aux_injective_lem_98 {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => AuxNs269.aux_sym_205 p (some (auxDef_8627 v)) := by
  intro a b hab
  have aux_sym_4595 : ∀ a b : Fin 3, |auxDef_8627 b - auxDef_8627 a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, auxDef_8627 b - auxDef_8627 a = 0 → a = b := by decide
  by_contra aux_sym_8036
  exact aux_ne_lem_196 hp (fun h => aux_sym_8036 (hinj a b h)) (aux_sym_4595 a b) hab

private theorem eq_of_zmod_lem_190 {w : aux_sym_9833.AuxNs1686} {m n : ℕ} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (a : Unit → aux_decl_584 m)
    (E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) (v : AuxNs269) :
    aux_sym_86.aux_sym_8110 (w := w) P n a E v = zmodDef_159 (w.sys P hP) n (a ()) (fun o l => E o ((), l)) v := by
  unfold aux_sym_86.aux_sym_8110
  rw [dif_pos hP, Finset.univ_unique]
  exact aux_eq_lem_1467 _ _

private theorem nnreal_lem_23 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    aux_sym_86.nnrealDef_5 (2 * r : ℝ≥0) (fun b : Unit × Fin (aux_sym_637 β r + 1) => aux_sym_8570 h η β r k₀ i (b.2 : ℕ)) () =
      AuxNs214.nnrealDef_146 (aux_sym_637 β r) ((aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η)
        ((aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η) := by
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((aux_sym_637 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [aux_sym_86.nnrealDef_5, aux_sym_8570, nnrealDef_110, aux_sym_2427.aux_sym_3831, AuxNs214.nnrealDef_146, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem of_nnreal_lem_445 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 m b) (hmn : m ≤ n) :
    aux_sym_9833.AuxNs5949 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

theorem zmod_nnreal_le_lem_9 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∃ (h7 : 7 ≤ (P : ℕ)) (L : NnrealStruct2 (P : ℕ) sc.n) (B : Set ℝ)
      (N : Finset (OnePoint (ZMod (P : ℕ)))) (ℓ : OnePoint (ZMod (P : ℕ)) → AuxNs269) (s : AuxNs269),
      1 ≤ sc.n ∧ aux_sym_637 β r < (P : ℕ) ∧ N.card = 3 ∧ (∀ v, (ℓ v).aux_sym_205 (P : ℕ) = v) ∧ measurableDef L B ∧
      ∀ E : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
        zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ •
          zmodFinsetDef_15 (w.sys P h7) L (aux_sym_637 β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s := by
  classical
  obtain ⟨c, hc⟩ := ExpNnrealNs.aux_le_lem_2251
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U h_step_38513 US zc hN h_step_51115 P hP i
  obtain ⟨h_step_21650, h_step_2772, h_step_41930, h_step_29253, -⟩ := hc hN h_step_51115 P hP
  have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := h_step_51115.r_le
  obtain ⟨L, h_step_20551, -, h_step_6363, h_step_47151, hLc, h_step_16022, -⟩ :=
    ne_zero_of_prime_exp_lem hN (p := (P : ℕ)) (n := sc.n) h_step_21650 h_step_2772 hrn le_rfl h_step_41930 i
  have h_step_36804 : 1 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; have := hN.fld_2639; omega
  have hρ : (0 : ℝ) < (aux_sym_3513 β r : ℝ) := by exact_mod_cast h_step_36804
  have h_step_24638 : 0 < aux_sym_9400 h := by unfold aux_sym_9400; have := hN.h_pos; positivity
  have aux_sym_9303 : L.a = aux_sym_8043 h β r * ((aux_sym_3513 β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, aux_sym_8043,
      Real.coe_toNNReal _ (mul_nonneg h_step_24638.le hρ.le), h_step_20551]
    field_simp
  let N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v : Fin 3 => AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v))
  let ℓ : OnePoint (ZMod (P : ℕ)) → AuxNs269 := fun u =>
    if hu : ∃ v : Fin 3, AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v)) = u then some (auxDef_8627 hu.choose)
    else (eq_of_zmod_lem_163 (P : ℕ) u).choose
  have hℓ : ∀ u, (ℓ u).aux_sym_205 (P : ℕ) = u := by
    intro u
    simp only [ℓ]
    split_ifs with hu
    · exact hu.choose_spec
    · exact (eq_of_zmod_lem_163 (P : ℕ) u).choose_spec
  have hNcard : N.card = 3 := by
    simp only [N]
    rw [Finset.card_image_of_injective _ (aux_injective_lem_98 h_step_7542)]
    simp
  have h_step_9219 : auxDef_3059 sc.n (AuxNs214.nnrealDef_146 (aux_sym_637 β r) L.b L.c) := fun l =>
    of_nnreal_lem_445 (AuxNs214.AuxNs6437.of_nnreal_lem_35 L.fld_371 L.fld_1563 l) (by rw [h_step_6363]; exact hrn)
  refine ⟨h_step_7542, L, expDef_70 h η k₀, N, ℓ, some 0, sc.aux_sym_1418, h_step_29253, hNcard, hℓ, h_step_16022, fun E hE => ?_⟩
  have aux_sym_5944 : AuxNs2909 fun o l => E o ((), l) :=
    hE.comp (aux_sym_4249.aux_sym_1256.aux_lem_18682 (Equiv.arrowCongr (Equiv.punitProd (Fin (aux_sym_637 β r + 1))) (Equiv.refl _)))
  have aux_sym_2202 : aux_sym_86.zmodDef_273 (P : ℕ) (0, 1) = AuxNs269.aux_sym_205 (P : ℕ) (some 0) := by
    simp [aux_sym_86.zmodDef_273, AuxNs269.aux_sym_205]
  unfold zmodNnrealFinsetDef_2 AuxNs4689.zmodFinsetDef_15
  rw [aux_sym_2202]
  refine congrArg (fun x => (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ • x) ?_
  refine aux_sym_2444.aux_eq_lem_16612 _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v')) = AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v)) :=
    ⟨v, rfl⟩
  have h_step_7147 : ℓ (AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v))) = some (auxDef_8627 hex.choose) := dif_pos hex
  simp only [aux_sym_86.zmodNnrealDef_27, aux_sym_10020.aux_sym_4274]
  rw [dif_pos hex, h_step_7147, eq_of_nnreal_lem_439 (w.sys P h_step_7542) h_step_9219 L.a aux_sym_5944, eq_of_zmod_lem_190 P h_step_7542, nnreal_lem_23 hN.fld_2639,
    ← h_step_47151, ← hLc, aux_sym_9303]

end aux_sym_10207.AuxNs200.MeasureZmodNs83
