module

public import Proofs.Measure.MeasureZmodPrime166

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5947 (aux_eq_lem_8637)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_le_lem_7037 le_of_nnreal_lem_94)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs5947
open aux_sym_10020 AuxNs1721

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem dist_le_of_nnreal_lem_22 [Fintype Γ] [AddCommGroup Γ] {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • aux_sym_9505 W E) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) {y : W.M.F} (hy : aux_sym_34 E y)
    {β γ Q : ℝ} (low : AuxNs1023 β x E id y) (high : distDef_23 β (auxDef_13770 E y) x)
    (hγ : aux_sym_2804 (aux_sym_10645 y) + β ≤ γ) (hQ : aux_sym_2804 (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := aux_eq_lem_10563 hE hy
  have hb := aux_le_lem_7037 eqv hx high hE
  rw [base] at hb
  have ha := le_of_nnreal_lem_94 hx h hE.1 (f := id) hE hy low
  rw [Function.id_comp, aux_sym_876] at ha
  obtain ⟨E', h_step_42058, i'⟩ := aux_lem_9289 Γ hE.1
  have hβ : 0 ≤ β := dist_nonneg.trans (low E' h_step_42058 i')
  have hd := dist_lem y (x E)
  have h₀ := aux_sym_6881 (x E)
  have h₁ := aux_sym_6881 (aux_sym_10645 y)
  have sq := pow_le_pow_left₀ (aux_sym_6881 y) (hb.trans (by linarith : _ ≤ aux_sym_2804 (x E) + γ)) 2
  rw [← Real.sqrt_sq dist_nonneg]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : (0 : ℝ) ≤ γ)])

section AuxNs1832
variable {lam η τ κ ℓ δ π : ℝ} {T : AuxStruct14 W n lam η} (ok : AuxNs149 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p)
  {j : ℕ} (hj : j < n) {yh : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (mid : aux_sym_7899 T j δ yh)
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {aux_sym_7479 : W.M.F}
  (aux_sym_3988 : aux_sym_7479 = nnrealDef_28 (nnrealDef_214 η lam) fun v => yh (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π)
include mid hE
omit [W.IsDense] in
theorem aux_lem_27175 (v : ℤ) : aux_sym_34 (aux_sym_352 E₁ E₂) (yh (aux_decl_292 E₁ E₂ v)) :=
  (mid.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hE v)).1).mono
    (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) v)

include ok hp hj aux_sym_3988 hπ
theorem aux_lem_27767 (hτ : 0 ≤ τ) :
    AuxNs1023 (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (aux_decl_292 E₁ E₂ 6) id
      (aux_decl_921 (aux_decl_292 E₁ E₂ 6) aux_sym_7479) := by
  refine of_zmod_dist_lem_2 ok hp hj (.inr rfl) hE.1 (aux_sym_3104.1 hE).2.1 (aux_sym_2975 _ _) (aux_sym_10186 _ _)
    (c := fun v => yh (aux_decl_292 E₁ E₂ (aux_sym_1186 v))) (fun v => aux_lem_27175 mid hE _) (fun v L hL iL => ?_) aux_sym_3988 hπ
    (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) 6) ((aux_eq_zero_lem_490 fun _ h => h rfl).trans_le hτ)
  have lv := aux_lem_12929 (aux_sym_10186 E₁ E₂) (aux_sym_2975 E₁ E₂) (aux_sym_1186 v)
  exact mid.low L _ (aux_lem_10183 hL (aux_sym_3104.1 (aux_lem_31063 hE (aux_sym_1186 v))).1 (aux_lem_22720 iL lv))

theorem aux_lem_30233 :
    distDef_23 (3 * δ + 2 * √(20 * lam * ℓ * π)) (auxDef_13770 (aux_decl_292 E₁ E₂ 6) (aux_decl_921 (aux_decl_292 E₁ E₂ 6) aux_sym_7479))
      (T.q j) := by
  have hG := T.aux_sym_10068 j hj.le
  have hq := T.fld_474 j hj
  obtain ⟨A, hA, hi⟩ := aux_lem_9289 (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : aux_sym_1797 → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : aux_sym_1797 → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : AuxNs2909 (aux_sym_352 A₁ A₂) := hA
  replace hi : Indep (aux_sym_352 E₁ E₂) (aux_sym_352 A₁ A₂) := hi.symm
  obtain ⟨σ, σ₁, σ₂, σA⟩ := aux_eq_lem_11780 hE hi (aux_sym_10186 A₁ A₂) (aux_sym_2975 A₁ A₂)
  have lE := aux_lem_12929 (aux_sym_10186 E₁ E₂) (aux_sym_2975 E₁ E₂)
  have aux_sym_966 := aux_lem_12929 (aux_sym_10186 A₁ A₂) (aux_sym_2975 A₁ A₂)
  have aux_sym_1326 := fun s => (aux_sym_3104.1 (aux_lem_31063 hE s)).1
  have aux_sym_9707 := fun s => (aux_sym_3104.1 (aux_lem_31063 hA s)).1
  have h_step_13359 := fun s => aux_lem_10183 (aux_sym_1326 s) (aux_sym_9707 s) (aux_lem_22720 (aux_lem_28188 hi (lE s)) (aux_sym_966 s))
  have h_step_49254 := (aux_sym_3104.1 hA).2.1
  have h_step_46415 := (aux_sym_3104.1 hE).2.1
  have h_step_12132 : ∀ s, aux_decl_574 σ (aux_decl_292 E₁ E₂ s) = fun ω => aux_decl_292 E₁ E₂ s ω + aux_decl_292 A₁ A₂ s ω := fun s => by
    rw [aux_eq_lem_11925, σ₁, σ₂, of_zmod_lem_12]
  have h_step_36836 : ∀ s, aux_decl_574 σ (aux_decl_292 A₁ A₂ s) = aux_decl_292 A₁ A₂ s := fun s => aux_eq_lem_16666 σA (aux_sym_966 s)
  have main := dist_le_of_zmod_lem_20 ok hp hj (.inl rfl) hA hi.symm h_step_46415 (aux_sym_2975 _ _)
    (c := fun v => yh (aux_decl_292 E₁ E₂ (aux_sym_1186 v))) (fun v => aux_lem_27175 mid hE _) σ (δ := δ) ?_ (fun v => ?_)
    aux_sym_3988 hπ
  rotate_left
  · rw [aux_sym_5795, hG.eqv σ _ h_step_49254, hG.eqv σ _ h_step_46415, aux_eq_lem_16666 σA (aux_sym_2975 _ _), σ₂, aux_sym_7494,
      T.fld_1174 j hj.le _ _ (aux_lem_10183 h_step_46415 h_step_49254 (aux_lem_22720 (aux_lem_28188 hi (aux_sym_2975 _ _))
        (aux_sym_2975 _ _))), aux_sym_7494]
  · rw [aux_sym_5795, smul_comm σ, (T.aux_sym_7143 j hj).eqv σ _ (aux_sym_9707 _), h_step_36836, mid.eqv σ _ (aux_sym_1326 _), h_step_12132]
    simpa only [aux_sym_7494] using mid.high _ _ (h_step_13359 (aux_sym_1186 v))
  have h_step_44297 : aux_sym_34 (aux_sym_352 E₁ E₂) aux_sym_7479 := aux_sym_3988 ▸ of_nnreal_lem_312 hp hE.1
    (fun v => aux_sym_459 (aux_lem_27175 mid hE _) (of_nnreal_lem_478 ((hG.eqv.aux_sym_35 h_step_46415).mono (aux_sym_2975 _ _)) _)) _
  have aux_sym_8277 : σ • T.q j (aux_decl_292 A₁ A₂ 6) = T.q j (aux_decl_292 A₁ A₂ 6) := by rw [hq.eqv σ _ (aux_sym_9707 6), h_step_36836]
  have part : aux_decl_574 σ (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6)) =
      aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_574 σ (aux_decl_292 E₁ E₂ 6)) := funext fun ω => Prod.ext (congrFun (h_step_36836 6) ω) rfl
  have key : aux_decl_921 (aux_decl_292 E₁ E₂ 6) aux_sym_7479 ⊞₂ T.q j (aux_decl_292 A₁ A₂ 6) = aux_decl_921 (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6))
      ((T.q j (aux_decl_292 A₁ A₂ 6) ⊞₂ aux_sym_11024 η lam • T.G j A₂) ⊞₂ aux_sym_7479) := by
    rw [aux_sym_7494, aux_eq_lem_10843 (aux_sym_3104.1 (aux_lem_31063 hA 6)).2.2 (aux_lem_5398 hi.symm 6)
      (lE 6) (hq.aux_sym_3123 _ (aux_sym_9707 6)) (hq.eqv.aux_sym_35 (aux_sym_9707 6)) ((hG.aux_sym_3123 _ h_step_49254).smul _)
      (of_nnreal_lem_478 (hG.eqv.aux_sym_35 h_step_49254) _) h_step_44297]
  obtain ⟨eqv, base⟩ := aux_eq_lem_10563 (aux_sym_1326 6) (aux_lem_12094 (aux_decl_292 E₁ E₂ 6) aux_sym_7479)
  refine of_dist_lem_5 eqv hq.eqv (h_step_13359 6) ?_
  rw [← h_step_12132, aux_eq_lem_8032 (aux_lem_12094 _ aux_sym_7479), base, ← aux_sym_8277, ← aux_sym_5795, aux_sym_8277, key]
  refine (dist_le_lem_115 (part ▸ fun ω ω' e => ?_) (part ▸ fun ω ω' e => ?_) _).trans main
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (by rw [h_step_12132]; simp only [e₁, e₂])
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [h_step_12132] at e₂
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

end AuxNs1832

variable {s : Sc} {T : AuxStruct14 W n s.lam s.aux_sym_36} {κ ℓ δ : ℝ}
  (ok : AuxNs149 (p ^ n) s.lam s.aux_sym_36 (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : AuxNs6858 s (p ^ n) q q')
  {yh : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (mid : aux_sym_7899 T j δ yh)
include ok hj mid
omit hp in
theorem dist_le_of_zmod_lem_14 {E₁ E₂ E₁' E₂' : aux_sym_1797 → ZMod (p ^ n)} {V₁ V₂ : aux_sym_1797 → ℤ} (h₁ : aux_sym_7357 s E₁ V₁)
    (h₂ : aux_sym_7357 s E₂ V₂) (h₁' : aux_sym_7357 s E₁' V₁) (h₂' : aux_sym_7357 s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂) (yh E₁' ⊞₂ s.aux_sym_9989 • T.G j E₂') ≤
      2 * δ + 2 * (s.lam * κ) := by
  have a := ok.aux_sym_2300.aux_sym_3679 mid.eqv mid.up h₁.1 h₁'.1 (le_of_zmod_lem_28 h₁ h₁')
  have b := dist_le_of_zmod_lem_7 (T := T) ok hj h₂ h₂'
  rw [ok.aux_eq_lem_12677] at a
  linarith [dist_lem_19 (yh E₁) (s.aux_sym_9989 • T.G j E₂) (yh E₁') (s.aux_sym_9989 • T.G j E₂')]

include sz in
omit hp in
theorem dist_le_of_zmod_lem_12 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (h₁ : aux_sym_7357 s E₁ (aux_sym_1850 B.X))
    (h₂ : aux_sym_7357 s E₂ (aux_sym_1850 B.Y)) :
    ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧ ∀ E₁' E₂', aux_sym_7357 s E₁' (aux_sym_1850 B.X) → aux_sym_7357 s E₂' (aux_sym_1850 B.Y) →
      dist z (yh E₁' ⊞₂ s.aux_sym_9989 • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have loc : Loc (aux_sym_352 B.X B.Y) := (B.aux_sym_4795 sz.two sz.aux_sym_4175).1
  set u := yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂
  refine ⟨aux_decl_921 (aux_sym_352 B.X B.Y) u, aux_lem_12094 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have aux_sym_3679 : dist u (aux_decl_921 (aux_sym_352 B.X B.Y) u) ≤ 2 * δ + 2 * (s.lam * κ) :=
    dist_le_lem_79 _ u fun g hg => by
      rw [aux_sym_5795, smul_comm g, mid.eqv g _ h₁.1, (T.aux_sym_10068 j hj.le).eqv g _ h₂.1]
      exact dist_le_of_zmod_lem_14 ok hj mid (of_zmod_lem_5 h₁ loc (by aux_lem_18450) hg) (of_zmod_lem_5 h₂ loc (by aux_lem_18450) hg)
        h₁ h₂
  linarith [dist_le_of_zmod_lem_14 ok hj mid h₁ h₂ h₁' h₂', dist_triangle_left (aux_decl_921 (aux_sym_352 B.X B.Y) u)
    (yh E₁' ⊞₂ s.aux_sym_9989 • T.G j E₂') u]

include hp sz
theorem dist_le_lem_163 : ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
    (∀ E₁ E₂, aux_sym_7357 s E₁ (aux_sym_1850 B.X) → aux_sym_7357 s E₂ (aux_sym_1850 B.Y) →
      dist z (yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) ≤ π →
      aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ →
      2 * s.lam * √(n + 1) ≤ Q → ∀ E, aux_sym_7357 s E (aux_sym_1850 B.aux_sym_9640) →
        dist (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) (T.q j E) ≤
          3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.aux_sym_4795 sz.two sz.aux_sym_4175
  obtain ⟨h_step_16111, h_step_16412, h_step_34205⟩ := aux_sym_3104.1 (sz.aux_lem_10075 B 6)
  have J₀ := sz.aux_le_lem_1687
  have J₁ := sz.share
  obtain ⟨F₀, h_step_16146, h_step_18839⟩ := sz.aux_sym_1480 _ h_step_16111
  obtain ⟨F, aux_sym_6147, h_step_43354, aux_sym_6514⟩ := aux_lem_16378 (V := aux_sym_4713 _ (aux_sym_1850 (aux_sym_3073 B 6))) h_step_34205
    (fun ω ω' e => by simp only [aux_sym_4713, aux_sym_1850, e]) h_step_16146
  obtain ⟨G₀, h_step_37221, h_step_14545⟩ := sz.aux_sym_531 _ h_step_16412
  obtain ⟨E₂, h_step_46415, h_step_27429, h_step_52526⟩ := aux_lem_16378 (V := aux_sym_4713 _ (aux_sym_1850 B.Y)) h_step_43354.symm (by aux_lem_18450) h_step_37221
  replace aux_sym_6514 := aux_sym_6514.trans h_step_18839
  replace h_step_52526 := h_step_52526.trans h_step_14545
  have h_step_14176 : Indep E₂ (aux_sym_352 F B.aux_sym_9640) := aux_lem_28188 h_step_27429 (aux_sym_10186 _ _)
  set E₁ := aux_decl_292 F E₂ (-6)
  have hE : AuxNs2909 (aux_sym_352 E₁ E₂) :=
    aux_lem_31063 (aux_lem_10183 aux_sym_6147 h_step_46415 (aux_lem_22720 h_step_14176 (aux_sym_10186 _ _)).symm) _
  have L₆ : aux_decl_292 E₁ E₂ 6 = F := funext fun ω => by simp only [E₁, aux_decl_292]; push_cast; ring
  have p₁ : aux_sym_297 (fun ω => E₁ ω ≠ aux_sym_4713 _ (aux_sym_1850 B.X) ω) ≤ 5 * s.J⁻¹ ^ 5 :=
    (sz.aux_lem_4899 B aux_sym_6514 h_step_52526).trans_eq (by ring)
  have h_step_4021 : aux_sym_7357 s E₁ (aux_sym_1850 B.X) := ⟨(aux_sym_3104.1 hE).1, by linarith⟩
  have h_step_4948 : aux_sym_7357 s E₂ (aux_sym_1850 B.Y) := ⟨h_step_46415, by linarith⟩
  have h_step_49946 : ∀ v : Fin 3, aux_sym_7357 s (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) (aux_sym_1850 (aux_sym_3073 B (aux_sym_1186 v))) := fun v =>
    ⟨(aux_sym_3104.1 (aux_lem_31063 hE _)).1, by linarith [sz.le_of_zmod_lem_77 B p₁ h_step_52526 (aux_le_lem_6910 v)]⟩
  obtain ⟨z, aux_sym_403, aux_sym_3679⟩ := dist_le_of_zmod_lem_12 ok hj B sz mid h_step_4021 h_step_4948
  refine ⟨z, aux_sym_403, aux_sym_3679, fun π e γ Q he hπ h_step_53886 hγ hQ E hat => ?_⟩
  set u := aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z
  set aux_sym_7479 := nnrealDef_28 (nnrealDef_214 s.aux_sym_36 s.lam) fun v => yh (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ s.aux_sym_9989 • T.G j E₂ with aux_sym_3988
  have fl : ∀ v : Fin 3, aux_sym_34 (aux_sym_352 E₁ E₂) (yh (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ s.aux_sym_9989 • T.G j E₂) := fun v =>
    aux_sym_459 (aux_lem_27175 mid hE _) (of_nnreal_lem_478 (((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 h_step_46415).mono (aux_sym_2975 _ _)) _)
  have aux_sym_805 : ∀ v : Fin 3, dist (yh (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ s.aux_sym_9989 • T.G j E₂) (B.g (aux_sym_1186 v) • z) ≤ e :=
    fun v => by
      have d := (aux_sym_3679 _ _ (sz.of_zmod_lem_56 B (h_step_49946 v)) (sz.of_zmod_lem_197 B h_step_4948 (aux_sym_1186 v))).trans he
      rw [← _root_.dist_smul (B.g (aux_sym_1186 v)), aux_sym_5795, smul_comm (B.g _), mid.eqv _ _ ((h_step_49946 v).1.aux_decl_574 _),
        (T.aux_sym_10068 j hj.le).eqv _ _ (h_step_46415.aux_decl_574 _), aux_eq_lem_14362, aux_eq_lem_14362, dist_comm] at d
      exact d
  have close : dist aux_sym_7479 u ≤ 3 * e := (dist_sum_le_of_nnreal_lem_6 hp hE.1 uXY.1 fl (fun v => aux_lem_5130 B aux_sym_403 _) _).trans
    ((Finset.sum_le_sum fun v _ => aux_sym_805 v).trans_eq (by simp))
  have proj := (dist_le_lem_83 (aux_sym_352 F B.aux_sym_9640) aux_sym_7479 u).trans close
  rw [aux_eq_lem_8637 h_step_14176 (aux_sym_10186 _ _) ((of_nnreal_lem_312 hp hE.1 fl _).mono
      (aux_lem_27302 (aux_lem_12929 (aux_sym_2975 _ _) (aux_sym_10186 _ _) _) (aux_sym_10186 _ _))),
    aux_eq_lem_8637 (Z := aux_sym_352 F B.aux_sym_9640) (E := B.aux_sym_9640) (u := u) h_step_43354.symm (aux_sym_2975 _ _)
      ((of_nnreal_lem_312 hp uXY.1 (fun v => aux_lem_5130 B aux_sym_403 _) _).mono (aux_lem_15124 B 6))] at proj
  have h_step_52137 : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π + 3 * e := (aux_le_lem_2125 _ _).trans (add_le_add hπ close)
  have low := aux_lem_27767 ok hp hj mid hE aux_sym_3988 h_step_52137 (by positivity)
  have high := aux_lem_30233 ok hp hj mid hE aux_sym_3988 h_step_52137
  rw [L₆] at low high
  have aux_sym_4185 : 0 ≤ 2 * s.lam * κ := mul_nonneg (mul_nonneg zero_le_two ok.aux_sym_1683) ok.aux_le_lem_7223
  have main := dist_le_of_nnreal_lem_22 (γ := γ) (Q := Q) (T.fld_474 j hj) (T.aux_sym_2672 j hj) aux_sym_6147 (aux_lem_12094 F aux_sym_7479)
    low (fun X X' h => (high X X' h).trans (le_add_of_nonneg_right aux_sym_4185))
    (by linarith [aux_le_lem_2125 (aux_decl_921 F aux_sym_7479) (aux_decl_921 B.aux_sym_9640 u)]) ((T.fld_686 j hj F aux_sym_6147).trans hQ)
  have last := (ok.aux_sym_2300.aux_sym_8290 (T.fld_474 j hj).eqv (T.aux_sym_2672 j hj) aux_sym_6147 hat.1
    (le_of_zmod_lem_28 ⟨aux_sym_6147, aux_sym_6514.trans (by linarith)⟩ hat)).trans
      (mul_le_mul_of_nonneg_right ok.aux_sym_6003 ok.aux_le_lem_7223)
  linarith [dist_triangle4 (aux_decl_921 B.aux_sym_9640 u) (aux_decl_921 F aux_sym_7479) (T.q j F) (T.q j E),
    dist_comm (aux_decl_921 F aux_sym_7479) (aux_decl_921 B.aux_sym_9640 u)]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
