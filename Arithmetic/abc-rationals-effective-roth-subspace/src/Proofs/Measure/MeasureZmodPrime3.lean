module

public import Proofs.Measure.MeasureZmodPrime21
public import Proofs.Measure.MeasureZmodPrime
public import Proofs.Measure.MeasureFilterDistLe3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs1721

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ Δ : Type}

namespace AuxNs5947
section auxDef_12235
variable {m : ℕ} [NeZero m] {E₁ E₂ : aux_sym_1797 → ZMod m}
omit [NeZero m] in
theorem aux_lem_12929 {Z : aux_sym_1797 → Δ} (h₁ : auxDef_10189 E₁ Z) (h₂ : auxDef_10189 E₂ Z) (s : ℤ) : auxDef_10189 (aux_decl_292 E₁ E₂ s) Z :=
  fun ω ω' e => by rw [aux_decl_292, aux_decl_292, h₁ ω ω' e, h₂ ω ω' e]
theorem aux_lem_31063 (h : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) : AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ s) E₂) := by
  obtain ⟨u₁, aux_sym_2424, i⟩ := aux_sym_3104.1 h
  obtain ⟨u, i'⟩ := shift (f := fun ω => (s : ZMod m) * E₂ ω) u₁ i fun _ _ e => congrArg _ e
  exact aux_lem_10183 u aux_sym_2424 i'
omit [NeZero m] in
theorem aux_lem_5398 {Z : aux_sym_1797 → Δ} (h : Indep (aux_sym_352 E₁ E₂) Z) (s : ℤ) : Indep (aux_sym_352 (aux_decl_292 E₁ E₂ s) E₂) Z :=
  aux_lem_28188 h (aux_lem_27302 (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) s) (aux_sym_2975 _ _))
omit [NeZero m] in
theorem of_zmod_lem_12 (V₁ V₂ : aux_sym_1797 → ZMod m) (s : ℤ) : aux_decl_292 (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => aux_decl_292 E₁ E₂ s ω + aux_decl_292 V₁ V₂ s ω := funext fun ω => by simp only [aux_decl_292]; ring
omit [NeZero m] in
theorem aux_eq_lem_11925 (g : auxDef_4947) (s : ℤ) : aux_decl_574 g (aux_decl_292 E₁ E₂ s) = aux_decl_292 (aux_decl_574 g E₁) (aux_decl_574 g E₂) s := rfl
end auxDef_12235

abbrev nnrealDef_28 (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := aux_sym_23 W θ (aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem of_nnreal_lem_312 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v)) (θ : ℝ≥0) :
    aux_sym_34 Z (nnrealDef_28 θ y) := of_nnreal_lem_120 aux_sym_5944 (of_zmod_lem_33 (zmod_injective_lem hp) hy 6) θ
theorem eq_of_nnreal_lem_342 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v)) (θ : ℝ≥0) (g : auxDef_4947) :
    g • nnrealDef_28 θ y = nnrealDef_28 θ fun v => g • y v := by
  rw [eq_of_nnreal_lem_503 g ((of_zmod_lem_33 (zmod_injective_lem hp) hy 6).aux_lem_32935 aux_sym_5944), eq_of_zmod_lem_316 (zmod_injective_lem hp)]
theorem dist_sum_le_of_nnreal_lem_6 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, aux_sym_34 Z (y v)) (hy' : ∀ v, aux_sym_34 Z' (y' v)) (θ : ℝ≥0) :
    dist (nnrealDef_28 θ y) (nnrealDef_28 θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (dist_le_of_nnreal_lem_42 ((of_zmod_lem_33 (zmod_injective_lem hp) hy 6).aux_lem_32935 aux_sym_5944) ((of_zmod_lem_33 (zmod_injective_lem hp) hy' 6).aux_lem_32935 hZ') θ).trans
    (dist_sum_le_lem_22 p (zmod_injective_lem hp) y y' 6)
theorem dist_sum_le_of_nnreal_lem_4 {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v)) (θ : ℝ≥0) (g : auxDef_4947) :
    dist (g • nnrealDef_28 θ y) (nnrealDef_28 θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [eq_of_nnreal_lem_342 hp aux_sym_5944 hy]
  exact dist_sum_le_of_nnreal_lem_6 hp (aux_sym_5944.aux_decl_574 g) aux_sym_5944 (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem of_zmod_lem_267 [NeZero p] {n : ℕ} {lam η : ℝ} {T : AuxStruct14 W n lam η} {j : ℕ} (hj : j < n)
    {r : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) : AuxStruct273 r ∧ Le r (aux_sym_9505 W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.aux_sym_7143 j hj, T.aux_sym_1246 j hj⟩, ⟨T.aux_sym_10068 _ hj, T.aux_sym_5971 _ hj⟩]
end AuxNs5947
open AuxNs5947

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : AuxStruct14 W n lam η}
theorem aux_sym_8446 (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {Z : aux_sym_1797 → Δ} (hi : Indep (aux_sym_352 E₁ E₂) Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v)) (σ : auxDef_4947) {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ lam.toNNReal • T.G j E₂
    let aux_sym_7479 := aux_sym_23 W (nnrealDef_214 η lam) (aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) y 6)
    let Φ := T.q j (aux_decl_292 E₁ E₂ 6) ⊞₂ aux_sym_11024 η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ aux_sym_7479)) (Φ ⊞₂ aux_sym_7479) ≤
      δ + 2 * √(2 * (∑ v, aux_sym_2804 (x v) + nnrealDef_214 η lam * √(H (aux_sym_352 E₁ E₂))) * aux_sym_2804 (aux_sym_10645 aux_sym_7479)) := by
  intro x aux_sym_7479 Φ hδ
  obtain ⟨nu, aux_sym_6311, add⟩ := T.aux_sym_10704 j hj r hr E₁ E₂ hE
  have h_step_46415 := (aux_sym_3104.1 hE).2.1
  have aux_sym_6904 : aux_sym_34 E₂ (T.G j E₂) := (T.aux_sym_10068 j hj.le).eqv.aux_sym_35 h_step_46415
  have fx : ∀ v, aux_sym_34 (aux_sym_352 E₁ E₂) (x v) := fun v => aux_sym_459
    (of_nnreal_lem_478 (((of_zmod_lem_267 hj hr).1.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hE _)).1).mono
      (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) _)) _) (of_nnreal_lem_478 (aux_sym_6904.mono (aux_sym_2975 _ _)) _)
  obtain ⟨h_step_54936, -, iL⟩ := aux_sym_3104.1 (aux_lem_31063 hE 6)
  have aux_sym_6063 : AuxNs3846 Φ := (aux_eq_lem_716 iL ((T.fld_474 j hj).aux_sym_3123 _ h_step_54936) ((T.fld_474 j hj).eqv.aux_sym_35 h_step_54936) (of_nnreal_lem_478 aux_sym_6904 _)).2
    (((T.aux_sym_10068 j hj.le).aux_sym_3123 _ h_step_46415).smul _)
  have move := (dist_sum_le_of_nnreal_lem_4 hp (hE.1.aux_sym_352 hi.2.1) (y := fun v => x v ⊞₂ y v)
    (fun v => aux_sym_459 ((fx v).mono (aux_sym_10186 _ _)) ((hy v).mono (aux_sym_2975 _ _))) (nnrealDef_214 η lam) σ).trans hδ
  have aux_sym_3679 := dist_le_of_nnreal_lem_48 hE hi (of_zmod_lem_33 (zmod_injective_lem hp) fx 6) (of_zmod_lem_33 (zmod_injective_lem hp) hy 6) (nnrealDef_214 η lam) nu (aux_sym_6311 ▸ aux_sym_6063)
  rw [← add Z y hi hy, aux_sym_6311] at aux_sym_3679
  set w := nnrealDef_28 (nnrealDef_214 η lam) fun v => x v ⊞₂ y v
  have aux_sym_827 : dist w (Φ ⊞₂ aux_sym_7479) ≤ √(2 * (∑ v, aux_sym_2804 (x v) + nnrealDef_214 η lam * √(H (aux_sym_352 E₁ E₂))) * aux_sym_2804 (aux_sym_10645 aux_sym_7479)) := by
    refine Real.le_sqrt_of_sq_le (aux_sym_3679.trans ?_)
    gcongr
    exacts [aux_sym_6881 _, sum_le_lem_52 p (zmod_injective_lem hp) x 6]
  have aux_sym_9805 := dist_triangle4 (σ • (Φ ⊞₂ aux_sym_7479)) (σ • w) w (Φ ⊞₂ aux_sym_7479)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ aux_sym_7479) w] at aux_sym_9805
  linarith

namespace AuxNs5947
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
theorem aux_sym_6003 : (aux_sym_11024 η lam : ℝ) ≤ 2 * lam := by rw [h.aux_eq_lem_4430]; nlinarith [h.aux_sym_1683, h.aux_sym_6187]
theorem aux_le_lem_4751 : (nnrealDef_214 η lam : ℝ) ≤ 2 * lam := by rw [h.aux_eq_lem_5459]; nlinarith [h.aux_sym_1683, h.aux_sym_5218]
theorem aux_eq_lem_15627 : nnrealDef_214 η lam + aux_sym_11024 η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.aux_eq_lem_5459, h.aux_eq_lem_4430, h.aux_eq_lem_12677]; ring)
end AuxNs149

variable {τ κ ℓ : ℝ} (ok : AuxNs149 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem dist_le_of_zmod_lem_20 {r : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : aux_sym_1797 → ZMod (p ^ n)} (hA : AuxNs2909 (aux_sym_352 A₁ A₂)) {Z : aux_sym_1797 → Δ} (hi : Indep (aux_sym_352 A₁ A₂) Z) (hD : AuxNs2909 D)
    (aux_sym_8274 : auxDef_10189 D Z) {c : Fin 3 → W.M.F} (hc : ∀ v, aux_sym_34 Z (c v)) (σ : auxDef_4947) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ c v))
      (lam.toNNReal • r (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ c v) ≤ δ)
    {aux_sym_7479 : W.M.F} (aux_sym_3988 : aux_sym_7479 = nnrealDef_28 (nnrealDef_214 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π) :
    dist (σ • ((T.q j (aux_decl_292 A₁ A₂ 6) ⊞₂ aux_sym_11024 η lam • T.G j A₂) ⊞₂ aux_sym_7479))
      ((T.q j (aux_decl_292 A₁ A₂ 6) ⊞₂ aux_sym_11024 η lam • T.G j A₂) ⊞₂ aux_sym_7479) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  subst aux_sym_3988
  have hG := T.aux_sym_10068 j hj.le
  obtain ⟨hr₁, hr₂⟩ := of_zmod_lem_267 hj hr
  have h_step_49254 := (aux_sym_3104.1 hA).2.1
  have aux_sym_9992 : aux_sym_34 Z (lam.toNNReal • T.G j D) := of_nnreal_lem_478 ((hG.eqv.aux_sym_35 hD).mono aux_sym_8274) _
  refine (aux_sym_8446 hp hj hr hA hi (fun v => aux_sym_459 (hc v) aux_sym_9992) σ (δ := 3 * δ) ?_).trans ?_
  · refine (Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp)
    obtain ⟨h_step_54936, -, iL⟩ := aux_sym_3104.1 (aux_lem_31063 hA (aux_sym_1186 v))
    rw [aux_eq_lem_14527 iL (aux_lem_5398 hi _) ((hr₁.aux_sym_3123 _ h_step_54936).smul _) (of_nnreal_lem_478 (hr₁.eqv.aux_sym_35 h_step_54936) _) ((hG.aux_sym_3123 _ h_step_49254).smul _)
      (of_nnreal_lem_478 (hG.eqv.aux_sym_35 h_step_49254) _) (hc v) aux_sym_9992, aux_sym_5795, ← aux_sym_7451, smul_comm σ, flat]
    exact (dist_lem_17 _ _ _).trans (move v)
  · have h0 := ok.aux_sym_1683
    have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.aux_sym_3447
    have aux_sym_5829 : ∀ v : Fin 3, aux_sym_2804 (lam.toNNReal • r (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ lam.toNNReal • T.G j A₂) ≤ 2 * lam * ℓ :=
      fun v => by
        have h₁ := (log_card_le_lem_110 hr₁ hr₂ (aux_sym_3104.1 (aux_lem_31063 hA (aux_sym_1186 v))).1).trans ok.aux_sym_3447
        have h₂ := (log_card_le_lem_110 hG (T.aux_sym_5971 j hj.le) h_step_49254).trans ok.aux_sym_3447
        refine (aux_le_lem_3726 _ _).trans ?_
        rw [aux_eq_lem_14871, aux_eq_lem_14871, ok.aux_eq_lem_12677]
        nlinarith
    have aux_sym_6188 : √(H (aux_sym_352 A₁ A₂)) ≤ 2 * ℓ := by
      have sq := Real.sqrt_le_iff.1 ok.aux_sym_3447
      rw [(aux_sym_3104.1 hA).2.2.H, (aux_sym_3104.1 hA).1.H, h_step_49254.H]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq.2]⟩
    have sum := Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => aux_sym_5829 v
    have aux_sym_5344 := mul_le_mul ok.aux_le_lem_4751 aux_sym_6188 (Real.sqrt_nonneg _) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
    gcongr 3 * δ + 2 * √(?_)
    exact mul_le_mul (by linarith) hπ (aux_sym_6881 _) (by positivity)

theorem of_zmod_dist_lem_2 {r : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : aux_sym_1797 → ZMod (p ^ n)} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) (hD : AuxNs2909 D) (aux_sym_8274 : auxDef_10189 D Z) (h_step_38188 : auxDef_10189 V Z)
    {c : Fin 3 → W.M.F} (hc : ∀ v, aux_sym_34 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, AuxNs2909 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + aux_decl_292 V D (aux_sym_1186 v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v) ≤ δ)
    {aux_sym_7479 : W.M.F} (aux_sym_3988 : aux_sym_7479 = nnrealDef_28 (nnrealDef_214 η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D) (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π)
    {C : aux_sym_1797 → Γ} (hC : auxDef_10189 C Z) {f : Γ → ZMod (p ^ n)} (hf : aux_sym_297 (fun ω => aux_decl_292 V D 6 ω ≠ f (C ω)) ≤ τ) :
    AuxNs1023 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (aux_decl_921 C aux_sym_7479) := by
  have hG := T.aux_sym_10068 j hj.le
  have hq := T.fld_474 j hj
  obtain ⟨A, hA, hi⟩ := aux_lem_9289 (ZMod (p ^ n) × ZMod (p ^ n)) aux_sym_5944
  set A₁ : aux_sym_1797 → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : aux_sym_1797 → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : AuxNs2909 (aux_sym_352 A₁ A₂) := hA
  replace hi : Indep (aux_sym_352 A₁ A₂) Z := hi
  obtain ⟨σ, σ₁, σ₂, h_step_20707⟩ := aux_eq_lem_11780 hA hi h_step_38188 aux_sym_8274
  have h_step_49254 := (aux_sym_3104.1 hA).2.1
  have h_step_54936 : ∀ s, AuxNs2909 (aux_decl_292 A₁ A₂ s) := fun s => (aux_sym_3104.1 (aux_lem_31063 hA s)).1
  have iL : ∀ s, Indep (aux_decl_292 A₁ A₂ s) Z := fun s => aux_lem_28188 (aux_lem_5398 hi s) (aux_sym_10186 _ _)
  have h_step_36836 : ∀ s, aux_decl_574 σ (aux_decl_292 A₁ A₂ s) = fun ω => aux_decl_292 A₁ A₂ s ω + aux_decl_292 V D s ω := fun s => by rw [aux_eq_lem_11925, σ₁, σ₂, of_zmod_lem_12]
  have h_step_44297 : aux_sym_34 Z aux_sym_7479 := aux_sym_3988 ▸ of_nnreal_lem_312 hp aux_sym_5944 (fun v => aux_sym_459 (hc v) (of_nnreal_lem_478 ((hG.eqv.aux_sym_35 hD).mono aux_sym_8274) _)) _
  have main := dist_le_of_zmod_lem_20 ok hp hj hr hA hi hD aux_sym_8274 hc σ (δ := δ) ?_ (fun v => ?_) aux_sym_3988 hπ
  rotate_left
  · rw [aux_sym_5795, hG.eqv σ _ h_step_49254, hG.eqv σ _ hD, σ₂, aux_eq_lem_16666 h_step_20707 aux_sym_8274]
    exact T.fld_1174 j hj.le _ _ (aux_lem_10183 h_step_49254 hD (aux_lem_22720 (aux_lem_28188 hi (aux_sym_2975 _ _)) aux_sym_8274))
  · rw [aux_sym_5795, smul_comm σ, (of_zmod_lem_267 hj hr).1.eqv σ _ (h_step_54936 _), h_step_36836, hc v σ h_step_20707]
    exact move v _ (h_step_54936 _) (iL _)
  rw [aux_sym_5795, aux_sym_5795, hq.eqv σ _ (h_step_54936 _), h_step_36836, smul_comm σ, hG.eqv σ _ h_step_49254, σ₂, h_step_44297 σ h_step_20707] at main
  have aux_sym_5426 : auxDef_10189 (f ∘ C) Z := fun ω ω' e => congrArg f (hC ω ω' e)
  obtain ⟨u', i'⟩ := shift (f := aux_sym_352 (f ∘ C) D) (aux_lem_31063 hA 6) (aux_lem_5398 hi 6) (aux_lem_27302 aux_sym_5426 aux_sym_8274)
  replace u' : AuxNs2909 (aux_sym_352 (fun ω => aux_decl_292 A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) := u'
  replace i' : Indep (aux_sym_352 (fun ω => aux_decl_292 A₁ A₂ 6 ω + f (C ω)) fun ω => A₂ ω + D ω) Z := i'
  obtain ⟨u₁, aux_sym_2424, i₁₂⟩ := aux_sym_3104.1 u'
  have aux_sym_4185 : dist (T.q j fun ω => aux_decl_292 A₁ A₂ 6 ω + f (C ω)) (T.q j fun ω => aux_decl_292 A₁ A₂ 6 ω + aux_decl_292 V D 6 ω) ≤
      2 * lam * κ := (ok.aux_sym_2300.aux_sym_8290 hq.eqv (T.aux_sym_2672 j hj) u₁ (h_step_36836 6 ▸ (h_step_54936 6).aux_decl_574 σ)
    ((aux_le_lem_3747 fun ω h (e : aux_decl_292 V D 6 ω = f (C ω)) => h (by rw [e])).trans hf)).trans
    (mul_le_mul_of_nonneg_right ok.aux_sym_6003 ok.aux_le_lem_7223)
  refine of_dist_lem_10 hq.eqv (aux_lem_12094 C aux_sym_7479) (h_step_54936 6) (aux_lem_22720 (iL 6) hC) ?_
  rw [← aux_eq_lem_10843 i₁₂ i' hC (hq.aux_sym_3123 _ u₁) (hq.eqv.aux_sym_35 u₁) ((hG.aux_sym_3123 _ aux_sym_2424).smul (aux_sym_11024 η lam))
      (of_nnreal_lem_478 (hG.eqv.aux_sym_35 aux_sym_2424) _) h_step_44297,
    ← aux_eq_lem_10843 (aux_sym_3104.1 (aux_lem_31063 hA 6)).2.2 (aux_lem_5398 hi 6) hC (hq.aux_sym_3123 _ (h_step_54936 6)) (hq.eqv.aux_sym_35 (h_step_54936 6))
      ((hG.aux_sym_3123 _ h_step_49254).smul (aux_sym_11024 η lam)) (of_nnreal_lem_478 (hG.eqv.aux_sym_35 h_step_49254) _) h_step_44297,
    aux_eq_lem_9214 (Z' := aux_sym_352 (aux_decl_292 A₁ A₂ 6) C) (by aux_lem_18450) ?_]
  · rw [add_comm _ (2 * lam * κ)]
    exact (dist_le_lem_83 _ _ _).trans ((dist_triangle _ _ _).trans
      (add_le_add (((dist_le_lem_191 _ _ _).trans (dist_le_lem_191 _ _ _)).trans aux_sym_4185) main))
  · intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (by rw [e₂]))) e₂

end AuxNs5947
end aux_sym_4249.aux_sym_1256
