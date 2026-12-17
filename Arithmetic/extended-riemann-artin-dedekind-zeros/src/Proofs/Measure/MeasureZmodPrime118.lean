module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
import Proofs.General.ExpNnrealCardLe2
import Proofs.General.ExpLogNnrealIff
import Proofs.Measure.MeasureZmodPrimeLe60
import Proofs.Measure.MeasureMatrixDetEq8
import Proofs.Measure.MeasureMatrixDet30
import Proofs.Measure.MeasurableMeasureNumberField4
import Proofs.Measure.MeasurableMeasureIntegralIff4
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasureZmodPrime96
import Proofs.Metric.DistNnrealFinsetEq12
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.ZMod.ZmodPrimeNnreal25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

private theorem of_nnreal_lem_445 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 m b) (hmn : m ≤ n) :
    aux_sym_9833.AuxNs5949 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

private def zmodDef_45 (q m : ℕ) : (Unit × Fin (m + 1) → ZMod q) ≃ (Fin (m + 1) → ZMod q) where
  toFun x l := x ((), l)
  invFun y u := y u.2
  left_inv _ := rfl
  right_inv _ := rfl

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
  have hpos : (((aux_sym_637 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [aux_sym_86.nnrealDef_5, aux_sym_8570, nnrealDef_110, aux_sym_2427.aux_sym_3831, AuxNs214.nnrealDef_146, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem eq_of_zmod_prime_lem_14 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n m : ℕ} {a : aux_decl_584 m} (ha : auxDef_3059 n a) (g : auxDef_4947) {E : aux_sym_1797 → Fin (m + 1) → ZMod (p ^ n)}
    (hE : AuxNs2909 E) (u : AuxNs269) : g • zmodDef_159 S n a E u = zmodDef_159 S n a (aux_decl_574 g E) u := by
  cases u with
  | none => exact (aux_sym_9833.Cone.aux_lem_11819 S (fun i => ha _)).eqv g E hE
  | some v => exact (aux_sym_9833.Cone.aux_lem_11819 S ha).eqv g _ (AuxNs1417.of_zmod_lem_269 hE _)

theorem nnreal_mem_lem_2 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      distDef_23 (aux_sym_7357.aux_decl_302 sc 1) (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P)
              (fun E => (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ •
                aux_sym_86.aux_sym_8110 (w := w) P sc.n (fun _ : Unit => indicatorDef_6 h η β r k₀ i) E (some 0)) ∧
        distDef_23 (aux_sym_7357.aux_decl_302 sc 1) (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P)
          (fun E => aux_sym_86.aux_sym_8110 (w := w) P sc.n (fun _ : Unit => fun _ => nnrealDef_33 h η r k₀) E (some 0)) ∧
        Eqv (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P) ∧
        (∀ E, AuxNs2909 E → aux_sym_34 E (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P E)) := by
  classical
  obtain ⟨c, hc⟩ := ExpNnrealNs.aux_le_lem_2251
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U h_step_38513 US zc hN h_step_51115 P hP i
  obtain ⟨h_step_21650, h_step_2772, h_step_41930, h_step_29253, h_step_1806⟩ := hc hN h_step_51115 P hP
  have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := h_step_51115.r_le
  obtain ⟨L, h_step_20551, -, h_step_6363, h_step_47151, hLc, h_step_16022, h_step_13727, h_step_29218, h_step_22929, hc₀, h_step_6444⟩ :=
    ne_zero_of_prime_exp_lem hN (p := (P : ℕ)) (n := sc.n) h_step_21650 h_step_2772 hrn le_rfl h_step_41930 i
  have h_step_36804 : 1 ≤ aux_sym_3513 β r := by unfold aux_sym_3513; have := hN.fld_2639; omega
  have hρ : (0 : ℝ) < (aux_sym_3513 β r : ℝ) := by exact_mod_cast h_step_36804
  have h_step_24638 : 0 < aux_sym_9400 h := by unfold aux_sym_9400; have := hN.h_pos; positivity
  have aux_sym_9303 : L.a = aux_sym_8043 h β r * ((aux_sym_3513 β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, aux_sym_8043,
      Real.coe_toNNReal _ (mul_nonneg h_step_24638.le hρ.le), h_step_20551]
    field_simp
  have h_step_27146 : ((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    unfold aux_sym_8043
    exact (Real.toNNReal_pos.2 (mul_pos h_step_24638 hρ)).ne'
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
  have h_step_18157 : auxDef_3059 sc.n ((L.a : ℝ≥0) • AuxNs214.nnrealDef_146 (aux_sym_637 β r) L.b L.c) := fun l =>
    AuxNs214.AuxNs6437.of_nnreal_lem_302 (h_step_9219 l) L.a
  have h_step_51371 : ∀ E : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      AuxNs2909 fun o l => E o ((), l) :=
    fun E hE => hE.comp (aux_sym_4249.aux_sym_1256.aux_lem_18682 (zmodDef_45 ((P : ℕ) ^ sc.n) (aux_sym_637 β r)))
  have h_step_23817 : ∀ E : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E →
      zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ •
        AuxNs4689.zmodFinsetDef_15 (w.sys P h_step_7542) L (aux_sym_637 β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) (some 0) := by
    intro E hE
    have aux_sym_5944 := h_step_51371 E hE
    have aux_sym_2202 : aux_sym_86.zmodDef_273 (P : ℕ) (0, 1) = AuxNs269.aux_sym_205 (P : ℕ) (some 0) := by
      simp [aux_sym_86.zmodDef_273, AuxNs269.aux_sym_205]
    unfold zmodNnrealFinsetDef_2 AuxNs4689.zmodFinsetDef_15
    rw [aux_sym_2202]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹)) ?_
    refine aux_sym_2444.aux_eq_lem_16612 _ (fun u hu => ?_) _
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ v' : Fin 3, AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v')) = AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v)) :=
      ⟨v, rfl⟩
    have h_step_7147 : ℓ (AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v))) = some (auxDef_8627 hex.choose) := dif_pos hex
    simp only [aux_sym_86.zmodNnrealDef_27, aux_sym_10020.aux_sym_4274]
    rw [dif_pos hex, h_step_7147, eq_of_nnreal_lem_439 (w.sys P h_step_7542) h_step_9219 L.a aux_sym_5944, eq_of_zmod_lem_190 P h_step_7542, nnreal_lem_23 hN.fld_2639,
      ← h_step_47151, ← hLc, aux_sym_9303]
  have key : ∀ aux_sym_5046 : aux_decl_584 (aux_sym_637 β r), auxDef_3059 sc.n aux_sym_5046 →
      (∀ l j μ, μ ∈ AuxNs4689.auxDef_1974 L.a → AuxNs4689.nnrealIndicatorDef_4 (aux_sym_637 β r) L.a L.b L.c l j μ ≤ aux_sym_5046 l j μ) →
      (∀ l j μ, μ ∉ AuxNs4689.auxDef_1974 L.a → aux_sym_5046 l j μ = aux_sym_5046 0 j μ) →
      (∀ j μ, μ ∉ AuxNs4689.auxDef_1974 L.a → j < L.aux_sym_7644 → L.c 0 μ ≠ 0 →
        3 * (L.a : ℝ) * ((2 * r : ℝ) + aux_sym_637 β r / 2) + μ * aux_sym_637 β r / 2 ≤ aux_sym_5046 0 j μ) →
      ∀ E E' : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (aux_sym_352 E E') →
        dist (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P (fun ω => E ω + E' ω) ⊞₂
            (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ • zmodDef_159 (w.sys P h_step_7542) sc.n aux_sym_5046 (fun o l => E' o ((), l)) (some 0))
          (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P E ⊞₂
            (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ • zmodDef_159 (w.sys P h_step_7542) sc.n aux_sym_5046 (fun o l => E' o ((), l)) (some 0)) ≤
          aux_sym_7357.aux_decl_302 sc 1 := by
    intro aux_sym_5046 h_step_55092 hhi hcst aux_sym_8976 E E' h_step_266
    rw [h_step_23817 _ (aux_sym_1069.aux_sym_9113 (aux_sym_4366.aux_lem_3356 h_step_266)), h_step_23817 _ (aux_sym_1069.aux_sym_9113 h_step_266),
      ← aux_sym_10020.aux_sym_7451, ← aux_sym_10020.aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    have h_step_29256 : AuxNs2909 fun ω => ((fun l => E ω ((), l)), (fun l => E' ω ((), l))) :=
      aux_sym_4366.aux_lem_18343 h_step_266 (aux_sym_4249.aux_sym_1256.aux_lem_18682 (zmodDef_45 _ _))
        (aux_sym_4249.aux_sym_1256.aux_lem_18682 (zmodDef_45 _ _))
    have h_step_26621 := AuxNs4689.dist_le_of_zmod_finset_lem_2 (w.sys P h_step_7542) w.aux_sym_545 sc.aux_sym_1418 h_step_7542 h_step_29253 L hNcard ℓ hℓ h_step_29256 h_step_16022 h_step_55092 hhi hcst
      hc₀ aux_sym_8976 (some 0)
    calc _ ≤ (((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(AuxNs4689.aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n)) :=
          mul_le_mul_of_nonneg_left h_step_26621 (NNReal.coe_nonneg _)
      _ ≤ aux_sym_7357.aux_decl_302 sc 1 := h_step_1806
  have h_step_4236 : Eqv (zmodNnrealFinsetDef_2 h η β r k₀ w sc.n i P) := by
    intro g E hE
    rw [h_step_23817 E hE, h_step_23817 _ (hE.aux_decl_574 g), smul_comm g]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹)) ?_
    unfold AuxNs4689.zmodFinsetDef_15
    rw [eq_of_zmod_lem_330]
    refine aux_sym_2444.aux_eq_lem_16612 _ (fun u _ => ?_) _
    simp only [aux_sym_10020.aux_sym_4274]
    exact eq_of_zmod_prime_lem_14 (w.sys P h_step_7542) h_step_18157 g (h_step_51371 E hE) (ℓ u)
  have h_step_26231 : aux_sym_9833.AuxNs5949 sc.n (nnrealDef_33 h η r k₀) := by
    unfold nnrealDef_33
    refine of_nnreal_lem_445 (aux_sym_2427.aux_lem_32991 (k₀ := k₀) (k₁ := logDef_79 η) ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩ h η) hrn
    · intro a b hab
      dsimp only
      split_ifs with hb ha
      · exact le_rfl
      · exact absurd ⟨lt_of_le_of_lt hab hb.1, hb.2⟩ ha
      · simp
      · exact le_rfl
    · split_ifs <;> simp
    · exact if_neg fun hh => absurd hh.1 (not_lt.2 hj)
    · split_ifs at hjk with hh
      · exact hh.2
      · exact absurd rfl hjk
  have hle : ∀ l j μ, indicatorDef_6 h η β r k₀ i l j μ ≤
      ((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r) • fun _ : Fin (aux_sym_637 β r + 1) => nnrealDef_33 h η r k₀) l j μ := by
    intro l j μ
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using ExpLogNs25.nnreal_le_lem_33 hN i l j μ
  refine ⟨?_, ?_, h_step_4236, fun E hE => h_step_4236.aux_sym_35 hE⟩
  · intro E E' h_step_266
    simp only [eq_of_zmod_lem_190 P h_step_7542]
    exact key _ h_step_13727 h_step_29218 h_step_22929 h_step_6444 E E' h_step_266
  · intro E E' h_step_266
    have hZ' := h_step_51371 E' (aux_sym_1069.aux_sym_10511 h_step_266)
    have h_step_24489 : aux_sym_86.aux_sym_8110 (w := w) P sc.n (fun _ : Unit => fun _ => nnrealDef_33 h η r k₀) E' (some 0) =
        (((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r)⁻¹ • zmodDef_159 (w.sys P h_step_7542) sc.n
          ((((3 : ℕ) : ℝ≥0) * aux_sym_8043 h β r) • fun _ : Fin (aux_sym_637 β r + 1) => nnrealDef_33 h η r k₀)
          (fun o l => E' o ((), l)) (some 0) := by
      rw [eq_of_zmod_lem_190 P h_step_7542, eq_of_nnreal_lem_439 (w.sys P h_step_7542) (fun _ => h_step_26231) _ hZ', smul_smul, inv_mul_cancel₀ h_step_27146,
        one_smul]
    simp only [h_step_24489]
    exact key _ (fun l => AuxNs214.AuxNs6437.of_nnreal_lem_302 h_step_26231 _)
      (fun l j μ hμ => (h_step_29218 l j μ hμ).trans (hle l j μ)) (fun _ _ _ _ => rfl)
      (fun j μ hμ hj hc => (h_step_6444 j μ hμ hj hc).trans (NNReal.coe_le_coe.2 (hle 0 j μ))) E E' h_step_266

end aux_sym_10207.AuxNs200.AuxNs1422
