module

public import Proofs.Measure.MeasureZmodEventuallyDefs9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : aux_sym_25 s n C₀ p) {T : AuxStruct14 W n s.lam s.aux_sym_36} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q]
  [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (aux_sym_1797 → ZMod q) → W.M.F}
  (hS : AuxStruct242 T j δ yo) (hP : AuxStruct325 T s j δ q' yo)
  (aux_sym_1480 : ∀ Y : aux_sym_1797 → ZMod q', AuxNs2909 Y →
    ∃ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)

omit [NeZero p] in
private theorem aux_eq_lem_14114 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (hi : Indep Z Z') {x y y' : W.M.F}
    (hN : AuxNs3846 x) (hx : aux_sym_34 Z x) (hy : aux_sym_34 Z' y) (hy' : aux_sym_34 Z' y') :
    (y ⊞₂ x) ⊞₂ y' = y ⊞₂ (x ⊞₂ y') := by
  rw [aux_sym_7494 y x, ← (dist_eq_lem_62 hi hN hx hy hy').2, aux_eq_lem_14527 hi hN hx hy hy']

include h hq hS hP aux_sym_1480
theorem zmod_dist_le_lem_12 {Δ : Type} {X₁ : aux_sym_1797 → ZMod q} {A : aux_sym_1797 → Δ} {Z : aux_sym_1797 → ℤ} (hX : AuxNs2909 X₁)
    (hi : Indep X₁ A) (aux_sym_5944 : auxDef_10189 Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m)
    (aux_sym_1714 : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : aux_sym_1797 → ZMod q) (E : aux_sym_1797 → ZMod (p ^ n)), AuxNs2909 X ∧ AuxNs2909 E ∧ Indep X (aux_sym_352 E A) ∧
      Indep E (aux_sym_352 X₁ A) ∧
      dist (yo (aux_sym_76 X₁ fun ω => p * Z ω) ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j (aux_sym_76 E Z))
        (yo X ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j (aux_sym_76 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E) (yo X ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E) ≤ δ := by
  obtain ⟨⟨s0, aux_sym_4813⟩, ⟨-, aux_sym_9858⟩, ⟨-, aux_sym_7098⟩⟩ := And.intro (h.aux_sym_182 4) (And.intro (h.aux_sym_182 3) (h.aux_sym_182 2))
  obtain ⟨Y, h_step_16412, iY⟩ := aux_lem_9289 (ZMod q') (hi.1.aux_sym_352 hi.2.1)
  obtain ⟨E₀, h_step_26637, h_step_35869⟩ := aux_sym_1480 Y h_step_16412
  obtain ⟨E, aux_sym_1326, h_step_2348, hE⟩ := aux_lem_16378 iY (V := aux_sym_4713 (p ^ n) (aux_sym_1850 Y)) (by aux_lem_18450) h_step_26637
  have h_step_25425 : Indep Y A := aux_lem_28188 (aux_lem_22720 h_step_2348 (aux_sym_2975 X₁ A)) (aux_sym_2975 E Y)
  have h_step_107 : Indep E (aux_sym_352 X₁ A) := aux_lem_28188 h_step_2348 (aux_sym_10186 E Y)
  have aux_sym_4598 : auxDef_10189 (aux_sym_76 Y Z) (aux_sym_352 (aux_sym_352 E Y) A) := fun ω ω' e => by
    have e1 : Y ω = Y ω' := congrArg (fun x => x.1.2) e
    simp only [aux_sym_76, e1, aux_sym_5944 ω ω' (congrArg Prod.snd e)]
  set X := aux_sym_76 X₁ fun ω => -(p * aux_sym_1850 Y ω) with hX'
  obtain ⟨h_step_15480, iX⟩ := of_zmod_lem_109 (V := fun ω => -(p * aux_sym_1850 Y ω)) hX
    (aux_lem_9066 (aux_lem_22720 h_step_2348 (aux_lem_27302 (aux_sym_2975 _ _) (aux_sym_10186 _ _))) hi.symm) (by aux_lem_18450)
  have wrap := aux_le_lem_4354 h_step_16412 (aux_lem_22720 h_step_25425 aux_sym_5944) hm
  have h_step_41739 : aux_sym_7357 s (aux_sym_76 E Z) (aux_sym_1850 (aux_sym_76 Y Z)) := by
    refine ⟨(of_zmod_lem_109 aux_sym_1326 (aux_lem_22720 h_step_107 (aux_sym_2975 X₁ A)) aux_sym_5944).1,
      (aux_le_lem_2945 (hE.trans h_step_35869) wrap fun ω hB hC => ?_).trans (by linarith)⟩
    simp only [not_not] at hB hC ⊢
    rw [show aux_sym_76 E Z ω = E ω + (Z ω : ZMod (p ^ n)) from rfl, hB,
      show aux_sym_4713 (p ^ n) (aux_sym_1850 (aux_sym_76 Y Z)) ω = ((aux_sym_1850 (aux_sym_76 Y Z) ω : ℤ) : ZMod (p ^ n)) from rfl, hC]
    simp [aux_sym_4713]
  have u1 := (of_zmod_lem_109 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [aux_sym_5944 ω ω' e]).1
  have aux_sym_8753 := (of_zmod_lem_109 (V := fun ω => p * aux_sym_1850 (aux_sym_76 Y Z) ω) h_step_15480 (aux_lem_22720 iX aux_sym_4598)
    fun ω ω' e => by simp only [aux_sym_1850, e]).1
  have aux_sym_10648 := aux_sym_3679 h.aux_le_lem_2037 hq hS.eqv hS.up u1 aux_sym_8753 <| (aux_le_lem_3747 fun ω aux_sym_8036 hC => aux_sym_8036 (by
    simp only [aux_sym_76]; rw [hC]; push_cast; ring)).trans (wrap.trans (by linarith))
  refine ⟨X, E, h_step_15480, aux_sym_1326, aux_lem_22720 iX (aux_lem_27302 (aux_lem_5839 (aux_sym_10186 E Y) (aux_sym_10186 _ A))
    (aux_sym_2975 _ A)), h_step_107, ((dist_triangle _ _ _).trans
    (add_le_add ((dist_lem_17 _ _ _).trans aux_sym_10648)
    (hP X _ _ (aux_lem_10183 h_step_15480 (of_zmod_lem_109 h_step_16412 h_step_25425 aux_sym_5944).1 (aux_lem_22720 iX aux_sym_4598)) h_step_41739))).trans ?_, ?_⟩
  · linarith [h.aux_le_lem_2674 h.aux_le_lem_9615.2]
  · have k := hP X Y E (aux_lem_10183 h_step_15480 h_step_16412 (aux_lem_22720 iX (aux_lem_5839 (aux_sym_2975 E Y)
      (aux_sym_10186 _ A)))) ⟨aux_sym_1326, (hE.trans h_step_35869).trans (by linarith)⟩
    rwa [show (aux_sym_76 X fun ω => p * aux_sym_1850 Y ω) = X₁ by
      funext ω; simp only [hX', aux_sym_76]; push_cast; ring] at k

include hj
theorem dist_le_of_zmod_lem_15 {m : ℝ} (aux_sym_1714 : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ}
    (hX : AuxNs2909 X₁) (hi : Indep X₁ V) (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) :
    dist (yo (aux_sym_76 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : ∀ ω, (p : ℤ) ∣ V ω := fun ω => (dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1
  obtain ⟨X, E, h_step_15480, aux_sym_1326, -, h_step_38355, h1, h2⟩ := zmod_dist_le_lem_12 h hq hS hP aux_sym_1480 (Z := fun ω => V ω / p) hX hi
    (fun ω ω' e => by simp only [e])
    (fun ω => le_trans (by exact_mod_cast Int.abs_ediv_le_abs _ _) (hV ω).2) aux_sym_1714
  have h_step_8013 := (of_zmod_lem_109 (V := fun ω => V ω / p) aux_sym_1326 (aux_lem_22720 h_step_38355 (aux_sym_2975 X₁ V))
    fun ω ω' e => by simp only [e]).1
  have h_step_37178 : T.G j (aux_sym_76 E fun ω => V ω / p) = T.G j E := T.zmod_fld_2 j hj.le _ _ h_step_8013 aux_sym_1326 fun ω => by
    obtain ⟨k, hk⟩ := (hV ω).1
    refine ⟨(k : ZMod (p ^ n)), ?_⟩
    rw [show aux_sym_76 E (fun ω => V ω / p) ω - E ω = ((V ω / p : ℤ) : ZMod (p ^ n)) by simp [aux_sym_76], hk,
      show (p : ℤ) ^ (j + 1) * k = p * (p ^ j * k) by ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]
    push_cast
    ring
  rw [congrArg (aux_sym_76 X₁) (funext fun ω => Int.mul_ediv_cancel' (hp ω)), h_step_37178] at h1
  have aux_sym_2841 := T.aux_sym_10068 j hj.le
  rw [← (dist_eq_lem_62 h_step_38355 ((aux_sym_2841.aux_sym_3123 E aux_sym_1326).smul _) (of_nnreal_lem_320 aux_sym_2841.eqv aux_sym_1326 (aux_lem_22342 _) _)
    ((hS.eqv.aux_sym_35 (of_zmod_lem_109 hX hi (aux_lem_22342 V)).1).mono (by aux_lem_18450))
    ((hS.eqv.aux_sym_35 hX).mono (aux_sym_10186 _ _))).1, aux_sym_7494 _ (yo (aux_sym_76 X₁ V)), aux_sym_7494 _ (yo X₁)]
  exact ((dist_triangle_right _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

theorem dist_le_of_zmod_lem_21 (aux_sym_1714 : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : aux_sym_1797 → ZMod q}
    {E' : aux_sym_1797 → ZMod (p ^ n)} (hu : AuxNs2909 (aux_sym_352 X₁ E')) :
    dist (yo (aux_sym_76 X₁ fun ω => -(p * aux_sym_1850 E' ω)) ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E')
      (yo X₁ ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨h_step_33123, h_step_8013, h_step_22336⟩ := aux_sym_3104.1 hu
  obtain ⟨X, E, h_step_15480, aux_sym_1326, iX, h_step_38355, h1, h2⟩ := zmod_dist_le_lem_12 h hq hS hP aux_sym_1480 (Z := fun ω => -aux_sym_1850 E' ω) h_step_33123
    h_step_22336 (by aux_lem_18450) (fun ω => by simpa using le_of_zmod_lem_42 E' ω) aux_sym_1714
  simp only [mul_neg] at h1
  set D := aux_sym_76 E fun ω => -aux_sym_1850 E' ω with hD
  have aux_sym_2841 := T.aux_sym_10068 j hj.le
  have aux_sym_10537 := of_zmod_lem_109 (V := fun ω => -aux_sym_1850 E' ω) aux_sym_1326 h_step_38355 (by aux_lem_18450)
  have h_step_25559 : Indep D (aux_sym_352 X E') :=
    aux_lem_9066 (aux_lem_22720 iX (by rw [hD]; aux_lem_18450)) (aux_lem_22720 aux_sym_10537.2 (aux_sym_2975 _ _)).symm
  have h_step_5420 : Indep E (aux_sym_352 X E') :=
    aux_lem_9066 (aux_lem_22720 iX (by aux_lem_18450)) (aux_lem_22720 h_step_38355 (aux_sym_2975 X₁ E')).symm
  have aux_sym_7388 := (aux_sym_2841.aux_sym_3123 E aux_sym_1326).smul (aux_sym_11024 s.aux_sym_36 s.lam)
  have aux_sym_4206 := (aux_sym_2841.aux_sym_3123 D aux_sym_10537.1).smul (aux_sym_11024 s.aux_sym_36 s.lam)
  have aux_sym_9634 := of_nnreal_lem_320 aux_sym_2841.eqv aux_sym_1326 (aux_lem_22342 _) (aux_sym_11024 s.aux_sym_36 s.lam)
  have aux_sym_9992 := of_nnreal_lem_320 aux_sym_2841.eqv aux_sym_10537.1 (aux_lem_22342 _) (aux_sym_11024 s.aux_sym_36 s.lam)
  have f1 := (of_nnreal_lem_320 aux_sym_2841.eqv h_step_8013 (aux_lem_22342 _) (aux_sym_11024 s.aux_sym_36 s.lam)).mono (aux_sym_2975 X₁ E')
  have f2 := (of_nnreal_lem_320 aux_sym_2841.eqv h_step_8013 (aux_lem_22342 _) (aux_sym_11024 s.aux_sym_36 s.lam)).mono (aux_sym_2975 X E')
  have fa := (hS.eqv.aux_sym_35 (of_zmod_lem_109 (V := fun ω => -(p * aux_sym_1850 E' ω)) h_step_33123 h_step_22336 (by aux_lem_18450)).1).mono
    (by aux_lem_18450 : auxDef_10189 (aux_sym_76 X₁ fun ω => -(p * aux_sym_1850 E' ω)) (aux_sym_352 X₁ E'))
  have fb := (hS.eqv.aux_sym_35 h_step_15480).mono (aux_sym_10186 X E')
  have aux_sym_3081 := (hS.eqv.aux_sym_35 h_step_33123).mono (aux_sym_10186 X₁ E')
  have fl : aux_sym_11024 s.aux_sym_36 s.lam • T.G j D ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E' =
      aux_sym_11024 s.aux_sym_36 s.lam • T.G j E ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E' := by
    rw [← aux_sym_7451, ← aux_sym_7451,
      ← T.fld_1174 j hj.le D E' (aux_lem_10183 aux_sym_10537.1 h_step_8013 (aux_lem_22720 aux_sym_10537.2 (aux_sym_2975 _ _)))]
    congr 3
    funext ω
    simp [hD, aux_sym_76, zmod_eq_lem_6]
  have aux_sym_5336 := dist_lem_17 (yo (aux_sym_76 X₁ fun ω => -(p * aux_sym_1850 E' ω)) ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j D)
    (yo X ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j D) (aux_sym_11024 s.aux_sym_36 s.lam • T.G j E')
  rw [aux_eq_lem_14114 aux_sym_10537.2 aux_sym_4206 aux_sym_9992 fa f1, aux_eq_lem_14114 h_step_25559 aux_sym_4206 aux_sym_9992 fb f2, fl] at aux_sym_5336
  have aux_sym_5555 := dist_lem_17 (yo X₁ ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E)
    (yo X ⊞₂ aux_sym_11024 s.aux_sym_36 s.lam • T.G j E) (aux_sym_11024 s.aux_sym_36 s.lam • T.G j E')
  rw [aux_eq_lem_14114 h_step_38355 aux_sym_7388 aux_sym_9634 aux_sym_3081 f1, aux_eq_lem_14114 h_step_5420 aux_sym_7388 aux_sym_9634 fb f2] at aux_sym_5555
  rw [← (dist_eq_lem_62 h_step_38355 aux_sym_7388 aux_sym_9634 (aux_sym_459 fa f1) (aux_sym_459 aux_sym_3081 f1)).1, aux_eq_lem_14527 h_step_38355 aux_sym_7388 aux_sym_9634 fa f1,
    aux_eq_lem_14527 h_step_38355 aux_sym_7388 aux_sym_9634 aux_sym_3081 f1]
  exact ((dist_triangle_right _ _ _).trans (add_le_add (aux_sym_5336.trans h1) (aux_sym_5555.trans h2))).trans
    (by linarith)

end aux_sym_4249.aux_sym_1256.AuxNs1721
