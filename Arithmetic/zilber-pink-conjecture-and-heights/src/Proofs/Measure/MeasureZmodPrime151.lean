module

public import Proofs.Measure.MeasureZmodPrime191
public import Proofs.Measure.MeasureZmodPrime153
public import Proofs.Measure.MeasureFilterDistLe15

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5947 (AuxNs4543 aux_eq_lem_14527 dist_le_lem_191 dist_le_lem_115 aux_eq_lem_12612 aux_eq_lem_11780)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5947 (aux_sym_459 aux_lem_12094 of_nnreal_lem_478 aux_le_lem_3726 log_card_le_lem_110 dist_le_lem_83)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5947 (aux_eq_lem_10843 aux_eq_lem_16666)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_716 aux_lem_5172 dist_le_of_nnreal_lem_48 of_nnreal_lem_120 dist_le_of_nnreal_lem_42 aux_lem_9289)
export _root_.aux_sym_4249.aux_sym_1256 (eq_of_nnreal_lem_503 aux_sym_10645 aux_eq_lem_9214 aux_eq_lem_11515)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2909 (H)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs1721

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ Δ : Type}

namespace AuxNs5947
open _root_.aux_sym_4249.aux_sym_1256.AuxNs5947
section auxDef_12235
variable {m : ℕ} [NeZero m] {E₁ E₂ : aux_sym_1797 → ZMod m}

omit [NeZero m] in
theorem aux_lem_12929 {Z : aux_sym_1797 → Δ} (h₁ : auxDef_10189 E₁ Z) (h₂ : auxDef_10189 E₂ Z) (s : ℤ) :
    auxDef_10189 (aux_decl_292 E₁ E₂ s) Z := by
  intro ω ω' h
  simp only [aux_decl_292, h₁ ω ω' h, h₂ ω ω' h]

theorem aux_lem_31063 (h : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) : AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ s) E₂) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
    { toFun := fun a => (a.1 + (s : ZMod m) * a.2, a.2)
      invFun := fun a => (a.1 - (s : ZMod m) * a.2, a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact aux_sym_1069.aux_lem_17925 h e

omit [NeZero m] in
theorem aux_lem_5398 {Z : aux_sym_1797 → Δ} (h : Indep (aux_sym_352 E₁ E₂) Z) (s : ℤ) :
    Indep (aux_sym_352 (aux_decl_292 E₁ E₂ s) E₂) Z :=
  h.mono (aux_lem_27302 (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) s) (aux_sym_2975 _ _)) (aux_lem_22342 Z)

omit [NeZero m] in
theorem of_zmod_lem_12 (V₁ V₂ : aux_sym_1797 → ZMod m) (s : ℤ) : aux_decl_292 (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => aux_decl_292 E₁ E₂ s ω + aux_decl_292 V₁ V₂ s ω := by
  funext ω
  simp only [aux_decl_292]
  ring

omit [NeZero m] in
theorem aux_eq_lem_11925 (g : auxDef_4947) (s : ℤ) : aux_decl_574 g (aux_decl_292 E₁ E₂ s) = aux_decl_292 (aux_decl_574 g E₁) (aux_decl_574 g E₂) s := rfl

end auxDef_12235

abbrev nnrealDef_28 (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := aux_sym_23 W θ (aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem of_nnreal_lem_312 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v)) (θ : ℝ≥0) :
    aux_sym_34 Z (nnrealDef_28 θ y) :=
  of_nnreal_lem_120 aux_sym_5944 (of_zmod_lem_33 (zmod_injective_lem hp) hy 6) θ

theorem eq_of_nnreal_lem_342 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v))
    (θ : ℝ≥0) (g : auxDef_4947) : g • nnrealDef_28 θ y = nnrealDef_28 θ fun v => g • y v := by
  rw [nnrealDef_28, eq_of_nnreal_lem_503 g ((of_zmod_lem_33 (zmod_injective_lem hp) hy 6).aux_lem_32935 aux_sym_5944), eq_of_zmod_lem_316 (zmod_injective_lem hp)]

theorem dist_sum_le_of_nnreal_lem_6 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, aux_sym_34 Z (y v)) (hy' : ∀ v, aux_sym_34 Z' (y' v)) (θ : ℝ≥0) :
    dist (nnrealDef_28 θ y) (nnrealDef_28 θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (dist_le_of_nnreal_lem_42 ((of_zmod_lem_33 (zmod_injective_lem hp) hy 6).aux_lem_32935 aux_sym_5944) ((of_zmod_lem_33 (zmod_injective_lem hp) hy' 6).aux_lem_32935 hZ')
    θ).trans (dist_sum_le_lem_22 p (zmod_injective_lem hp) y y' 6)

theorem dist_sum_le_of_nnreal_lem_4 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v))
    (θ : ℝ≥0) (g : auxDef_4947) : dist (g • nnrealDef_28 θ y) (nnrealDef_28 θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [eq_of_nnreal_lem_342 hp aux_sym_5944 hy]
  exact dist_sum_le_of_nnreal_lem_6 hp (aux_sym_5944.aux_decl_574 g) aux_sym_5944 (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem of_zmod_lem_267 [NeZero p] {n : ℕ} {lam η : ℝ} {T : AuxStruct14 W n lam η} {j : ℕ} (hj : j < n)
    {r : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    AuxStruct273 r ∧ Le r (aux_sym_9505 W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.aux_sym_7143 j hj, T.aux_sym_1246 j hj⟩, ⟨T.aux_sym_10068 (j + 1) hj, T.aux_sym_5971 (j + 1) hj⟩]

end AuxNs5947
open AuxNs5947

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : AuxStruct14 W n lam η}
theorem aux_sym_8446 (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F}
    (hr : r = T.f j ∨ r = T.G (j + 1)) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    {Z : aux_sym_1797 → Δ} (hi : Indep (aux_sym_352 E₁ E₂) Z) {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v)) (σ : auxDef_4947)
    {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ lam.toNNReal • T.G j E₂
    let aux_sym_7479 := aux_sym_23 W (nnrealDef_214 η lam) (aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) y 6)
    let Φ := T.q j (aux_decl_292 E₁ E₂ 6) ⊞₂ aux_sym_11024 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ aux_sym_7479)) (Φ ⊞₂ aux_sym_7479) ≤
      δ + 2 * √(2 * (∑ v, aux_sym_2804 (x v) + nnrealDef_214 η lam * √(H (aux_sym_352 E₁ E₂))) * aux_sym_2804 (aux_sym_10645 aux_sym_7479)) := by
  intro x aux_sym_7479 Φ hδ
  obtain ⟨hN, h_step_26491, hsplit⟩ := T.aux_sym_10704 j hj r hr E₁ E₂ hE
  have hinj := zmod_injective_lem hp
  have hG := T.aux_sym_10068 j hj.le
  have fx : ∀ v, aux_sym_34 (aux_sym_352 E₁ E₂) (x v) := fun v =>
    aux_sym_459 (of_nnreal_lem_478 (((of_zmod_lem_267 hj hr).1.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hE _)).1).mono
      (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) _)) _)
      (of_nnreal_lem_478 ((hG.eqv.aux_sym_35 (aux_sym_3104.1 hE).2.1).mono (aux_sym_2975 _ _)) _)
  have aux_sym_4002 := of_zmod_lem_33 hinj fx 6
  have aux_sym_10730 := of_zmod_lem_33 hinj hy 6
  set w := aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) x 6 ⊞₂ aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) y 6 with hw
  have aux_sym_7538 : aux_sym_34 (aux_sym_352 (aux_sym_352 E₁ E₂) Z) w :=
    aux_sym_459 (aux_sym_4002.mono (aux_sym_10186 _ _)) (aux_sym_10730.mono (aux_sym_2975 _ _))
  have hloc := hi.1.aux_sym_352 hi.2.1
  obtain ⟨h_step_16111, aux_sym_8753, aux_sym_9517⟩ := aux_sym_3104.1 (aux_lem_31063 hE 6)
  have hΦ : AuxNs3846 Φ := (aux_eq_lem_716 aux_sym_9517 ((T.fld_474 j hj).aux_sym_3123 _ h_step_16111) ((T.fld_474 j hj).eqv.aux_sym_35 h_step_16111)
    (of_nnreal_lem_478 (hG.eqv.aux_sym_35 aux_sym_8753) _)).2 ((hG.aux_sym_3123 _ aux_sym_8753).smul _)
  have hcb := dist_le_of_nnreal_lem_48 hE hi aux_sym_4002 aux_sym_10730 (nnrealDef_214 η lam) hN (h_step_26491 ▸ hΦ)
  rw [h_step_26491] at hcb
  have hε := (le_abs_self _).trans (Real.abs_le_sqrt (hcb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (sum_le_lem_52 p hinj x 6) le_rfl) zero_le_two)
    (aux_sym_6881 _))))
  set aux_sym_4323 := aux_sym_23 W (nnrealDef_214 η lam) w with h_step_19795
  have hσ : dist (σ • aux_sym_4323) aux_sym_4323 ≤ δ := by
    rw [h_step_19795, eq_of_nnreal_lem_503 σ (aux_sym_7538.aux_lem_32935 hloc)]
    refine (dist_le_of_nnreal_lem_42 ((aux_sym_7538.smul σ).aux_lem_32935 (hloc.aux_decl_574 σ)) (aux_sym_7538.aux_lem_32935 hloc) _).trans ?_
    rw [hw, ← hsplit Z y hi hy, eq_of_zmod_lem_316 hinj]
    exact (dist_sum_le_lem_22 p hinj _ _ 6).trans hδ
  have h4 := dist_triangle4 (σ • (Φ ⊞₂ aux_sym_7479)) (σ • aux_sym_4323) aux_sym_4323 (Φ ⊞₂ aux_sym_7479)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ aux_sym_7479)] at h4
  linarith

namespace AuxNs5947
open _root_.aux_sym_4249.aux_sym_1256.AuxNs5947
structure AuxNs149 (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  aux_sym_1683 : 0 ≤ lam
  aux_sym_5218 : 0 ≤ η
  aux_sym_6187 : η ≤ 1
  aux_sym_2300 : AuxNs4543 (ZMod m) τ κ
  aux_sym_3447 : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace AuxNs149
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : AuxNs149 m lam η τ κ ℓ)
include h
theorem aux_eq_lem_12677 : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.aux_sym_1683

theorem aux_eq_lem_5459 : (nnrealDef_214 η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.aux_sym_1683 (by linarith [h.aux_sym_6187]))

theorem aux_eq_lem_4430 : (aux_sym_11024 η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.aux_sym_1683 (by linarith [h.aux_sym_5218]))

theorem aux_le_lem_7223 : 0 ≤ κ := le_trans (by positivity) h.aux_sym_2300.2

theorem aux_sym_6003 : (aux_sym_11024 η lam : ℝ) ≤ 2 * lam := by
  rw [h.aux_eq_lem_4430]; nlinarith [h.aux_sym_1683, h.aux_sym_6187]

theorem aux_le_lem_4751 : (nnrealDef_214 η lam : ℝ) ≤ 2 * lam := by
  rw [h.aux_eq_lem_5459]; nlinarith [h.aux_sym_1683, h.aux_sym_5218]

theorem aux_eq_lem_15627 : nnrealDef_214 η lam + aux_sym_11024 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.aux_eq_lem_5459, h.aux_eq_lem_4430, h.aux_eq_lem_12677]; ring)

end AuxNs149

variable {τ κ ℓ : ℝ} (ok : AuxNs149 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem dist_le_of_zmod_lem_20 {r : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : aux_sym_1797 → ZMod (p ^ n)} (hA : AuxNs2909 (aux_sym_352 A₁ A₂)) {Z : aux_sym_1797 → Δ}
    (hi : Indep (aux_sym_352 A₁ A₂) Z) (hD : AuxNs2909 D) (aux_sym_8274 : auxDef_10189 D Z) {c : Fin 3 → W.M.F}
    (hc : ∀ v, aux_sym_34 Z (c v)) (σ : auxDef_4947) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ c v))
      (lam.toNNReal • r (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ c v) ≤ δ)
    {aux_sym_7479 : W.M.F} (aux_sym_3988 : aux_sym_7479 = nnrealDef_28 (nnrealDef_214 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π) :
    dist (σ • ((T.q j (aux_decl_292 A₁ A₂ 6) ⊞₂ aux_sym_11024 η lam • T.G j A₂) ⊞₂ aux_sym_7479))
      ((T.q j (aux_decl_292 A₁ A₂ 6) ⊞₂ aux_sym_11024 η lam • T.G j A₂) ⊞₂ aux_sym_7479) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  have hG := T.aux_sym_10068 j hj.le
  have hrn := of_zmod_lem_267 hj hr
  have aux_sym_9992 := of_nnreal_lem_478 ((hG.eqv.aux_sym_35 hD).mono aux_sym_8274) lam.toNNReal
  have key := aux_sym_8446 (δ := 3 * δ) hp hj hr hA hi (fun v => aux_sym_459 (hc v) aux_sym_9992) σ
  dsimp only at key
  subst aux_sym_3988
  have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.aux_sym_3447
  have hsum : ∀ a : ℝ, ∑ _v : Fin 3, a = 3 * a := fun a => by simp
  obtain ⟨-, aux_sym_9707, -⟩ := aux_sym_3104.1 hA
  refine (key ((Finset.sum_le_sum fun v _ => ?_).trans (hsum δ).le)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two))
  · obtain ⟨h_step_54936, -, h_step_1736⟩ := aux_sym_3104.1 (aux_lem_31063 hA (aux_sym_1186 v))
    rw [aux_eq_lem_14527 h_step_1736 (aux_lem_5398 hi _) ((hrn.1.aux_sym_3123 _ h_step_54936).smul _) (of_nnreal_lem_478 (hrn.1.eqv.aux_sym_35 h_step_54936) _)
      ((hG.aux_sym_3123 _ aux_sym_9707).smul _) (of_nnreal_lem_478 (hG.eqv.aux_sym_35 aux_sym_9707) _) (hc v) aux_sym_9992, aux_sym_5795]
    refine (dist_lem_19 _ _ _ _).trans ?_
    rw [← aux_sym_7451, smul_comm σ lam.toNNReal (T.G j A₂ ⊞₂ T.G j D), flat, dist_self, zero_add]
    exact move v
  have hnx : ∀ L E, AuxNs2909 L → AuxNs2909 E →
      aux_sym_2804 (lam.toNNReal • r L ⊞₂ lam.toNNReal • T.G j E) ≤ 2 * lam * ℓ := fun L E h_step_54936 aux_sym_1326 => by
    have a1 := mul_le_mul_of_nonneg_left ((log_card_le_lem_110 hrn.1 hrn.2 h_step_54936).trans ok.aux_sym_3447) ok.aux_sym_1683
    have a2 := mul_le_mul_of_nonneg_left ((log_card_le_lem_110 hG (T.aux_sym_5971 j hj.le) aux_sym_1326).trans ok.aux_sym_3447)
      ok.aux_sym_1683
    refine (aux_le_lem_3726 _ _).trans ?_
    rw [aux_eq_lem_14871, aux_eq_lem_14871, ok.aux_eq_lem_12677]
    linarith
  have hS := (Finset.sum_le_sum fun (v : Fin 3) _ =>
    hnx _ _ (aux_sym_3104.1 (aux_lem_31063 hA (aux_sym_1186 v))).1 aux_sym_9707).trans (hsum _).le
  have hc0 : (Fintype.card (ZMod (p ^ n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hH : √(H (aux_sym_352 A₁ A₂)) ≤ 3 / 2 * ℓ := Real.sqrt_le_iff.2 ⟨by linarith, by
    rw [AuxNs2909.H hA, Fintype.card_prod, Nat.cast_mul, Real.log_mul hc0 hc0]
    nlinarith [(Real.sqrt_le_iff.1 ok.aux_sym_3447).2]⟩
  have hθ := mul_le_mul ok.aux_le_lem_4751 hH (Real.sqrt_nonneg _) (by linarith [ok.aux_sym_1683])
  have aux_sym_5293 := (aux_sym_6881 _).trans hπ
  have h_step_256 := mul_le_mul (add_le_add hS hθ) hπ (aux_sym_6881 _) (by nlinarith [ok.aux_sym_1683])
  nlinarith [ok.aux_sym_1683, mul_nonneg (mul_nonneg ok.aux_sym_1683 hℓ) aux_sym_5293]

theorem of_zmod_dist_lem_2 {r : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : aux_sym_1797 → ZMod (p ^ n)} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hD : AuxNs2909 D) (aux_sym_8274 : auxDef_10189 D Z)
    (h_step_38188 : auxDef_10189 V Z) {c : Fin 3 → W.M.F} (hc : ∀ v, aux_sym_34 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, AuxNs2909 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + aux_decl_292 V D (aux_sym_1186 v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v)
        ≤ δ)
    {aux_sym_7479 : W.M.F} (aux_sym_3988 : aux_sym_7479 = nnrealDef_28 (nnrealDef_214 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π) {C : aux_sym_1797 → Γ} (hC : auxDef_10189 C Z) {f : Γ → ZMod (p ^ n)}
    (hf : aux_sym_297 (fun ω => aux_decl_292 V D 6 ω ≠ f (C ω)) ≤ τ) :
    AuxNs1023 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (aux_decl_921 C aux_sym_7479) := by
  have hG := T.aux_sym_10068 j hj.le
  have h_step_23624 := T.fld_474 j hj
  obtain ⟨A, h_step_1139, h_step_7981⟩ := aux_lem_9289 (ZMod (p ^ n) × ZMod (p ^ n)) aux_sym_5944
  set A₁ := fun ω => (A ω).1
  set A₂ := fun ω => (A ω).2
  have hA : AuxNs2909 (aux_sym_352 A₁ A₂) := h_step_1139
  have hi : Indep (aux_sym_352 A₁ A₂) Z := h_step_7981
  obtain ⟨σ, h₁, h₂, h_step_28405⟩ := aux_eq_lem_11780 hA hi h_step_38188 aux_sym_8274
  have hL : ∀ s, aux_decl_574 σ (aux_decl_292 A₁ A₂ s) = fun ω => aux_decl_292 A₁ A₂ s ω + aux_decl_292 V D s ω := fun s => by
    rw [aux_eq_lem_11925, h₁, h₂, of_zmod_lem_12]
  have aux_sym_9992 := of_nnreal_lem_478 ((hG.eqv.aux_sym_35 hD).mono aux_sym_8274) lam.toNNReal
  have h_step_44297 : aux_sym_34 Z aux_sym_7479 := aux_sym_3988 ▸ of_nnreal_lem_312 hp aux_sym_5944 (fun v => aux_sym_459 (hc v) aux_sym_9992) _
  obtain ⟨-, h_step_49254, -⟩ := aux_sym_3104.1 hA
  have flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D := by
    rw [aux_sym_5795, hG.eqv σ A₂ h_step_49254, hG.eqv σ D hD, h₂, aux_eq_lem_16666 h_step_28405 aux_sym_8274]
    exact T.fld_1174 j hj.le A₂ D (aux_sym_3104.2 ⟨h_step_49254, hD, hi.mono (aux_sym_2975 _ _) aux_sym_8274⟩)
  have hW := dist_le_of_zmod_lem_20 ok hp hj hr hA hi hD aux_sym_8274 hc σ flat (fun v => by
    obtain ⟨h_step_54936, -, -⟩ := aux_sym_3104.1 (aux_lem_31063 hA (aux_sym_1186 v))
    rw [aux_sym_5795, smul_comm σ lam.toNNReal, (of_zmod_lem_267 hj hr).1.eqv σ _ h_step_54936, hL, hc v σ h_step_28405]
    exact move v _ h_step_54936 ((aux_lem_5398 hi _).mono (aux_sym_10186 _ _) (aux_lem_22342 Z))) aux_sym_3988 hπ
  obtain ⟨h_step_16111, aux_sym_8753, aux_sym_9517⟩ := aux_sym_3104.1 (aux_lem_31063 hA 6)
  have iZ := (aux_lem_5398 hi 6).mono (aux_sym_10186 _ _) (aux_lem_22342 Z)
  have aux_sym_3082 := aux_lem_12929 h_step_38188 aux_sym_8274 6
  set P := aux_sym_352 (aux_decl_292 A₁ A₂ 6) Z
  have aux_sym_6520 : auxDef_10189 (aux_decl_574 σ P) P ∧ auxDef_10189 P (aux_decl_574 σ P) := by
    change auxDef_10189 (aux_sym_352 (aux_decl_574 σ (aux_decl_292 A₁ A₂ 6)) (aux_decl_574 σ Z)) P ∧
      auxDef_10189 P (aux_sym_352 (aux_decl_574 σ (aux_decl_292 A₁ A₂ 6)) (aux_decl_574 σ Z))
    rw [hL, h_step_28405]
    refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> simp only [P, aux_sym_352, Prod.mk.injEq] at e ⊢
    · rw [e.1, aux_sym_3082 ω ω' e.2]; exact ⟨rfl, e.2⟩
    · rw [aux_sym_3082 ω ω' e.2] at e; exact ⟨add_right_cancel e.1, e.2⟩
  have h_step_42434 := (dist_le_lem_115 aux_sym_6520.1 aux_sym_6520.2 _).trans hW
  have aux_sym_6294 : aux_decl_921 Z aux_sym_7479 = aux_sym_7479 := aux_eq_lem_16652 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) h_step_44297
  rw [aux_eq_lem_10843 aux_sym_9517 (aux_lem_5398 hi 6) (aux_lem_22342 Z) (h_step_23624.aux_sym_3123 _ h_step_16111) (h_step_23624.eqv.aux_sym_35 h_step_16111)
    ((hG.aux_sym_3123 _ aux_sym_8753).smul _) (of_nnreal_lem_478 (hG.eqv.aux_sym_35 aux_sym_8753) _) h_step_44297, aux_sym_6294, aux_sym_5795,
    h_step_23624.eqv σ _ h_step_16111, hL, h_step_44297 σ h_step_28405] at h_step_42434
  obtain ⟨τ', e₁, e₂⟩ :=
    aux_eq_lem_12612 (f := fun ω => f (C ω)) h_step_16111 iZ fun ω ω' e => congrArg f (hC ω ω' e)
  have u1 : AuxNs2909 fun ω => aux_decl_292 A₁ A₂ 6 ω + f (C ω) := e₁ ▸ h_step_16111.aux_decl_574 τ'
  have aux_sym_7635 : Indep (fun ω => aux_decl_292 A₁ A₂ 6 ω + f (C ω)) Z := by
    have := iZ.aux_decl_574 τ'; rwa [e₁, e₂] at this
  have h_step_26612 := ok.aux_sym_2300.aux_sym_8290 h_step_23624.eqv (T.aux_sym_2672 j hj) (hL 6 ▸ h_step_16111.aux_decl_574 σ) u1
    (by simpa only [ne_eq, add_right_inj] using hf)
  refine of_dist_lem_10 h_step_23624.eqv (aux_lem_12094 C aux_sym_7479) h_step_16111 (iZ.mono (aux_lem_22342 _) hC) ?_
  rw [← aux_eq_lem_11515 aux_sym_7635 hC (h_step_23624.aux_sym_3123 _ u1) (h_step_23624.eqv.aux_sym_35 u1) h_step_44297,
    ← aux_eq_lem_11515 iZ hC (h_step_23624.aux_sym_3123 _ h_step_16111) (h_step_23624.eqv.aux_sym_35 h_step_16111) h_step_44297,
    aux_eq_lem_9214 (Z' := aux_sym_352 (aux_decl_292 A₁ A₂ 6) C) (fun ω ω' e => by
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1, e.2], e.2⟩) (fun ω ω' e => by
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢; obtain ⟨e1, e2⟩ := e; rw [e2] at e1
      exact ⟨add_right_cancel e1, e2⟩)]
  refine (dist_le_lem_83 _ _ _).trans ((dist_triangle _ (T.q j (fun ω => aux_decl_292 A₁ A₂ 6 ω + aux_decl_292 V D 6 ω) ⊞₂ aux_sym_7479)
    _).trans ?_)
  have := (dist_le_lem_191 _ _ aux_sym_7479).trans h_step_26612
  rw [dist_comm] at this
  nlinarith [ok.aux_sym_6003, ok.aux_le_lem_7223]

end AuxNs5947
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
