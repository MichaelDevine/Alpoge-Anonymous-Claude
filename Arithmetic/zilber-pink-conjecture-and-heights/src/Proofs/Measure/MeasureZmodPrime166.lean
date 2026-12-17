module

public import Proofs.Measure.MeasureZmodEventuallyDefs11

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5947 (dist_lem_17 dist_eq_lem_71 of_nnreal_lem_157 aux_lem_28708 aux_lem_14674 of_dist_lem_5)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5947 (aux_lem_21220 aux_le_lem_2125 aux_lem_3356 aux_eq_lem_14362)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5947
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (dist_eq_lem_62 eq_of_nnreal_lem_38 dist_le_lem_79 aux_lem_13833 aux_lem_10197 aux_eq_lem_10587)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_10563 eq_of_nnreal_lem_301 aux_sym_358)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs1721 AuxNs5947

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {Γ Δ : Type} {n : ℕ}

theorem AuxStruct242.aux_sym_3679 {lam η : ℝ} {T : AuxStruct14 W n lam η} {q : ℕ} [NeZero q] {j δ e}
    {yo h_step_1719 : (aux_sym_1797 → ZMod q) → W.M.F} (h : AuxStruct242 T j δ yo) (h' : Eqv h_step_1719) {X : aux_sym_1797 → ZMod q}
    (hX : AuxNs2909 X) (hd : dist (yo X) (h_step_1719 X) ≤ e) : AuxStruct242 T j (δ + 2 * e) h_step_1719 := by
  have d : ∀ X', AuxNs2909 X' → dist (yo X') (h_step_1719 X') ≤ e := fun X' hX' =>
    (dist_eq_lem_71 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · set a := T.q j fun ω => E ω + ((X' ω).val : ZMod (p ^ n))
    linarith [h.aux_sym_9054 X' hX' E hE hi, dist_triangle4 (a ⊞₂ h_step_1719 X') (a ⊞₂ yo X') (T.q j E ⊞₂ yo X')
      (T.q j E ⊞₂ h_step_1719 X'), dist_lem_17 a (h_step_1719 X') (yo X'),
      dist_lem_17 (T.q j E) (yo X') (h_step_1719 X'), d X' hX', dist_comm (yo X') (h_step_1719 X')]
  · set F := aux_sym_11024 η lam • aux_sym_9505 W E'
    set y := yo fun ω => E ω + E' ω
    linarith [h.up E E' hE, dist_triangle4 (h_step_1719 (fun ω => E ω + E' ω) ⊞₂ F) (y ⊞₂ F) (yo E ⊞₂ F)
      (h_step_1719 E ⊞₂ F), dist_le_lem_191 (h_step_1719 fun ω => E ω + E' ω) y F, dist_le_lem_191 (yo E) (h_step_1719 E) F,
      d _ (aux_lem_3356 hE), d E (aux_sym_3104.1 hE).1, dist_comm y (h_step_1719 fun ω => E ω + E' ω)]

namespace AuxNs5947
open _root_.aux_sym_4249.aux_sym_1256.AuxNs5947
variable [W.IsDense]
private theorem aux_sym_6762 {q q' m : ℕ} (B : Box q q') (E : aux_sym_1797 → ZMod m) :
    (∀ v, auxDef_10189 (aux_sym_3073 B v) (aux_sym_352 B.X (aux_sym_352 E B.Y))) ∧ auxDef_10189 E (aux_sym_352 B.X (aux_sym_352 E B.Y)) :=
  ⟨aux_lem_23913 B (aux_sym_10186 _ _) fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2,
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩

omit [NeZero p] in
theorem eq_of_nnreal_lem_508 [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (h_step_2350 : θ + ϱ = 3 * l)
    {X₀ C : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (h₀ : AuxNs2909 X₀) (hi : Indep X₀ Z) (hC : auxDef_10189 C Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v)) {g : auxDef_4947} (g₀ : aux_decl_574 g X₀ = X₀)
    (aux_sym_2037 : aux_decl_574 g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • aux_sym_9505 W X₀ ⊞₂ y v) = l • aux_sym_9505 W X₀ ⊞₂ y v) :
    g • aux_decl_921 C (nnrealDef_28 θ y) ⊞₂ ϱ • aux_sym_9505 W X₀ = aux_decl_921 C (nnrealDef_28 θ y) ⊞₂ ϱ • aux_sym_9505 W X₀ := by
  have key : g • (ϱ • aux_sym_9505 W X₀ ⊞₂ nnrealDef_28 θ y) = ϱ • aux_sym_9505 W X₀ ⊞₂ nnrealDef_28 θ y := by
    have split : nnrealDef_28 θ (fun v => l • aux_sym_9505 W X₀ ⊞₂ y v) = ϱ • aux_sym_9505 W X₀ ⊞₂ nnrealDef_28 θ y := by
      rw [nnrealDef_28, nnreal_eq_of_zmod_lem_4 (zmod_injective_lem hp) h₀ hi hy, Nat.cast_ofNat, eq_of_nnreal_lem_38 h₀ hi (of_zmod_lem_33 (zmod_injective_lem hp) hy 6)
        (by rw [← h_step_2350]; exact le_self_add), ← h_step_2350, add_tsub_cancel_left]
    rw [← split, eq_of_nnreal_lem_342 hp (h₀.1.aux_sym_352 hi.2.1) fun v =>
      aux_sym_459 (of_nnreal_lem_478 ((aux_sym_9660 h₀.1).mono (aux_sym_10186 _ _)) _) ((hy v).mono (aux_sym_2975 _ _))]
    simp only [gy]
  have proj := aux_eq_lem_11515 hi hC ((aux_lem_13361 h₀.1).smul ϱ) (of_nnreal_lem_478 (aux_sym_9660 h₀.1) ϱ)
    (of_nnreal_lem_312 hp hi.2.1 hy θ)
  have e := congrArg (g • ·) proj
  rw [aux_eq_lem_10587, key, show aux_decl_574 g (aux_sym_352 X₀ C) = aux_sym_352 (aux_decl_574 g X₀) (aux_decl_574 g C) from rfl, g₀, aux_sym_2037,
    aux_eq_lem_9214 (Z' := aux_sym_352 X₀ C) ?_ ?_, proj, aux_sym_5795, smul_comm g ϱ, aux_sym_7913 g h₀.1, g₀] at e
  · rw [aux_sym_7494, ← e, aux_sym_7494]
  · aux_lem_18450
  · intro ω ω' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    simp only [aux_sym_352, h₁] at h₂ ⊢
    rw [add_right_cancel h₂]

variable {s : Sc} {T : AuxStruct14 W n s.lam s.aux_sym_36} {κ ℓ : ℝ}
  (ok : AuxNs149 (p ^ n) s.lam s.aux_sym_36 (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : AuxNs6858 s (p ^ n) q q')
include ok hj
omit hp in
theorem dist_le_of_zmod_lem_7 {E E' : aux_sym_1797 → ZMod (p ^ n)} {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V) (h' : aux_sym_7357 s E' V) :
    dist (s.aux_sym_9989 • T.G j E) (s.aux_sym_9989 • T.G j E') ≤ s.lam * κ := by
  have := ok.aux_sym_2300.aux_sym_8290 (of_nnreal_lem_157 (T.aux_sym_10068 j hj.le).eqv s.aux_sym_9989) ((T.aux_sym_5971 j hj.le).smul s.aux_sym_9989) h.1 h'.1
    (le_of_zmod_lem_28 h h')
  rwa [Sc.aux_sym_9989, ok.aux_eq_lem_12677] at this

include hp sz
section AuxNs1832
variable {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (hi : Indep B.X (aux_sym_352 E B.Y)) {aux_sym_7479 : W.M.F}
  (aux_sym_3988 : aux_sym_7479 = nnrealDef_28 (nnrealDef_214 s.aux_sym_36 s.lam) fun v => s.aux_sym_9989 • aux_sym_9505 W (aux_sym_3073 B (aux_sym_1186 v)) ⊞₂ s.aux_sym_9989 • T.G j E)
include hE hi aux_sym_3988
theorem zmod_lem_140 (h_step_38122 : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π) :
    AuxNs1023 (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (aux_sym_3073 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (aux_decl_921 (aux_sym_3073 B 6) aux_sym_7479) := by
  obtain ⟨h_step_12402, hD⟩ := aux_sym_6762 B E
  have hV : auxDef_10189 (aux_sym_4713 (p ^ n) (aux_sym_1850 B.X)) (aux_sym_352 B.X (aux_sym_352 E B.Y)) := fun _ _ e => by
    simp only [aux_sym_4713, aux_sym_1850, (Prod.mk.inj e).1]
  have tau : ∀ v : ℕ, v ≤ 6 →
      aux_sym_297 (fun ω => aux_decl_292 (aux_sym_4713 (p ^ n) (aux_sym_1850 B.X)) E v ω ≠ aux_sym_4713 (p ^ n) (aux_sym_1850 (aux_sym_3073 B v)) ω) ≤ 2 * s.J⁻¹ ^ 4 :=
    fun v aux_sym_6589 => by
    linarith [sz.le_of_zmod_lem_77 B (E₁ := aux_sym_4713 (p ^ n) (aux_sym_1850 B.X)) (a := 0) (by simp [aux_sym_297]) h_step_38122 aux_sym_6589, sz.share,
      sz.aux_le_lem_1687]
  refine of_zmod_dist_lem_2 ok hp hj (.inl rfl) (hi.1.aux_sym_352 hi.2.1) hE hD hV
    (c := fun v => s.aux_sym_9989 • aux_sym_9505 W (aux_sym_3073 B (aux_sym_1186 v))) (δ := s.lam * κ)
    (fun v => of_nnreal_lem_478 ((aux_sym_9660 (aux_sym_3104.1 (sz.aux_lem_10075 B _)).1.1).mono (h_step_12402 _)) _)
    (fun v L hL h_step_52682 => ?_) aux_sym_3988 hπ (h_step_12402 6) ?_
  rotate_left
  · have h_step_54483 := tau 6 le_rfl
    simp only [Nat.cast_ofNat] at h_step_54483
    exact (aux_le_lem_3747 fun ω h e => h (by rw [e]; simp [aux_sym_4713, aux_sym_1850])).trans h_step_54483
  have hx := of_nnreal_lem_157 (T.aux_sym_7143 j hj).eqv s.aux_sym_9989
  have hl := (T.aux_sym_1246 j hj).smul s.aux_sym_9989
  have aux_sym_6682 := eq_of_nnreal_lem_301 hx hl hL (aux_lem_22720 h_step_52682 (h_step_12402 (aux_sym_1186 v))) fun x => (x.val : ZMod (p ^ n))
  have aux_sym_2300 := ok.aux_sym_2300.aux_sym_8290 hx hl (shift hL h_step_52682 (aux_lem_12929 hV hD (aux_sym_1186 v))).1
    (shift (f := fun ω => ((aux_sym_3073 B (aux_sym_1186 v) ω).val : ZMod (p ^ n))) hL h_step_52682 fun ω ω' e => by
      simp only [h_step_12402 (aux_sym_1186 v) ω ω' e]).1
    ((aux_le_lem_3747 fun ω h e => h (by rw [e]; simp [aux_sym_4713, aux_sym_1850])).trans (tau _ (aux_le_lem_6910 v)))
  simp only [Sc.aux_sym_9989, ok.aux_eq_lem_12677] at aux_sym_6682 aux_sym_2300 ⊢
  rw [← aux_sym_6682]
  exact (dist_le_lem_191 _ _ _).trans aux_sym_2300

theorem aux_lem_14309 : distDef_23 0 (auxDef_13770 (aux_sym_3073 B 6) (aux_decl_921 (aux_sym_3073 B 6) aux_sym_7479)) fun X => aux_sym_11024 s.aux_sym_36 s.lam • aux_sym_9505 W X := by
  obtain ⟨h_step_12402, hD⟩ := aux_sym_6762 B E
  have hG := T.aux_sym_10068 j hj.le
  have aux_sym_6921 : ∀ v, AuxNs2909 (aux_sym_3073 B v) := fun v => (aux_sym_3104.1 (sz.aux_lem_10075 B v)).1
  obtain ⟨hx, h₆⟩ := aux_eq_lem_10563 (aux_sym_6921 6) (aux_lem_12094 (aux_sym_3073 B 6) aux_sym_7479)
  obtain ⟨X₀, u₀, i₀⟩ := aux_lem_9289 (ZMod q) (hi.1.aux_sym_352 hi.2.1)
  obtain ⟨g, aux_sym_3776, aux_sym_2350⟩ := aux_eq_lem_12612 (aux_sym_3104.1 (B.aux_sym_4795 sz.two sz.aux_sym_4175)).1
    (aux_lem_14674 hi i₀.symm) (aux_sym_2975 _ _)
  have aux_sym_10943 := eq_of_zmod_lem_72 B aux_sym_3776 (funext fun ω => congrArg (·.1.2) (congrFun aux_sym_2350 ω))
  have g₀ : aux_decl_574 g X₀ = X₀ := funext fun ω => congrArg Prod.snd (congrFun aux_sym_2350 ω)
  have key := eq_of_nnreal_lem_508 hp (l := s.aux_sym_9989) ok.aux_eq_lem_15627 u₀ i₀ (h_step_12402 6)
    (fun v => aux_sym_459 (of_nnreal_lem_478 ((aux_sym_9660 (aux_sym_6921 (aux_sym_1186 v)).1).mono (h_step_12402 _)) s.aux_sym_9989)
      (of_nnreal_lem_478 ((hG.eqv.aux_sym_35 hE).mono hD) s.aux_sym_9989)) g₀ (aux_sym_10943 6) fun v => by
    rw [(dist_eq_lem_62 (aux_lem_22720 i₀ (aux_lem_27302 (h_step_12402 _) hD)) ((aux_lem_13361 u₀.1).smul _)
      (of_nnreal_lem_478 (aux_sym_9660 u₀.1) _) (of_nnreal_lem_478 ((aux_sym_9660 (aux_sym_6921 _).1).mono (aux_sym_10186 _ _)) _)
      (of_nnreal_lem_478 ((hG.eqv.aux_sym_35 hE).mono (aux_sym_2975 _ _)) _)).2, aux_sym_5795, aux_sym_5795, smul_comm g _ (aux_sym_9505 W X₀),
      aux_sym_7913 g u₀.1, g₀, smul_comm g _ (aux_sym_9505 W _), aux_sym_7913 g (aux_sym_6921 _).1, aux_sym_10943, smul_comm g _ (T.G j E),
      hG.eqv g E hE, show aux_decl_574 g E = E from funext fun ω => congrArg (·.1.1) (congrFun aux_sym_2350 ω),
      aux_sym_7494 (_ • aux_sym_9505 W X₀), ((aux_lem_10197 (W := W) (Γ := ZMod q)).smul s.aux_sym_9989) _ X₀
        (aux_lem_10183 (aux_sym_6921 _) u₀ (aux_lem_22720 i₀ (h_step_12402 _)).symm)]
    exact congrArg (· ⊞₂ _) (aux_sym_7494 _ _)
  rw [← aux_sym_3988] at key
  refine of_dist_lem_5 hx (of_nnreal_lem_157 aux_lem_13833 _) (aux_lem_10183 (aux_sym_6921 6) u₀ (aux_lem_22720 i₀ (h_step_12402 6)).symm) ?_
  rw [← aux_sym_10943, ← hx g _ (aux_sym_6921 6), h₆, key, dist_self]

theorem aux_lem_12740 (h_step_38122 : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π) :
    AuxStruct242 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (auxDef_13770 (aux_sym_3073 B 6) (aux_decl_921 (aux_sym_3073 B 6) aux_sym_7479)) := by
  have u₆ : AuxNs2909 (aux_sym_3073 B 6) := (aux_sym_3104.1 (sz.aux_lem_10075 B 6)).1
  obtain ⟨hx, h₆⟩ := aux_eq_lem_10563 u₆ (aux_lem_12094 (aux_sym_3073 B 6) aux_sym_7479)
  refine ⟨hx, fun X hX => ?_, fun E₁ E₂ h => (aux_lem_14309 ok hp hj B sz hE hi aux_sym_3988 E₁ E₂ h).trans
    (by linarith [mul_nonneg ok.aux_sym_1683 ok.aux_le_lem_7223, Real.sqrt_nonneg (20 * s.lam * ℓ * π)])⟩
  obtain ⟨g, rfl⟩ := aux_lem_28708 u₆ hX
  have aux_sym_9054 := aux_lem_21220 (T.fld_474 j hj).eqv (zmod_lem_140 ok hp hj B sz hE hi aux_sym_3988 h_step_38122 hπ) g
  rw [← hx g _ u₆, h₆]
  exact fun E' h_step_42058 hi' => (aux_sym_9054 E' h_step_42058 hi').trans (le_of_eq (by ring))

end AuxNs1832

theorem dist_le_lem_325 : ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
    (∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist z (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) ≤ π →
      AuxStruct242 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (auxDef_13770 B.aux_sym_9640 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z))) := by
  rw [show B.aux_sym_9640 = aux_sym_3073 B 6 from rfl]
  have uXY := B.aux_sym_4795 sz.two sz.aux_sym_4175
  obtain ⟨h_step_15480, h_step_16412, h_step_13414⟩ := aux_sym_3104.1 uXY
  have hG := T.aux_sym_10068 j hj.le
  obtain ⟨E₀, u₀, p₀⟩ := sz.aux_sym_531 B.Y h_step_16412
  obtain ⟨E, hE, hi, pE⟩ := aux_lem_16378 (V := aux_sym_4713 (p ^ n) (aux_sym_1850 B.Y)) h_step_13414.symm
    (fun _ _ e => by simp only [aux_sym_4713, aux_sym_1850, e]) u₀
  have hat : aux_sym_7357 s E (aux_sym_1850 B.Y) := ⟨hE, by linarith [pE.trans p₀, sz.share, sz.aux_le_lem_1687]⟩
  set u := s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E
  have aux_sym_3679 : ∀ E', aux_sym_7357 s E' (aux_sym_1850 B.Y) →
      dist (aux_decl_921 (aux_sym_352 B.X B.Y) u) (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' h_step_42058 => ((dist_triangle_left _ _ u).trans (add_le_add
    (dist_le_lem_79 _ u fun g hg => by
      rw [aux_sym_5795, smul_comm g, aux_sym_7913 g h_step_15480.1, aux_eq_lem_16666 hg (aux_sym_10186 _ _), smul_comm g,
        hG.eqv g E hE]
      exact (dist_lem_17 _ _ _).trans (dist_le_of_zmod_lem_7 ok hj (of_zmod_lem_5 hat uXY.1 (by aux_lem_18450) hg) hat))
    ((dist_lem_17 _ _ _).trans (dist_le_of_zmod_lem_7 (T := T) ok hj hat h_step_42058)))).trans_eq (two_mul _).symm
  refine ⟨_, aux_lem_12094 _ _, aux_sym_3679, fun π hπ => ?_⟩
  obtain ⟨h_step_12402, hD⟩ := aux_sym_6762 B E
  set aux_sym_7479 := nnrealDef_28 (nnrealDef_214 s.aux_sym_36 s.lam) fun v => s.aux_sym_9989 • aux_sym_9505 W (aux_sym_3073 B (aux_sym_1186 v)) ⊞₂ s.aux_sym_9989 • T.G j E with aux_sym_3988
  have close : dist aux_sym_7479 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B (aux_decl_921 (aux_sym_352 B.X B.Y) u)) ≤ 6 * (s.lam * κ) :=
    (dist_sum_le_of_nnreal_lem_6 hp (hi.2.1.aux_sym_352 hi.1) uXY.1 (fun v => aux_sym_459
      (of_nnreal_lem_478 ((aux_sym_9660 (aux_sym_3104.1 (sz.aux_lem_10075 B _)).1.1).mono (h_step_12402 _)) _)
      (of_nnreal_lem_478 ((hG.eqv.aux_sym_35 hE).mono hD) _)) (fun v => aux_lem_5130 B (aux_lem_12094 _ _) _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => by
        have := aux_sym_3679 _ (sz.of_zmod_lem_197 B hat (aux_sym_1186 v))
        rwa [← _root_.dist_smul (B.g (aux_sym_1186 v)), aux_sym_5795, smul_comm (B.g _), smul_comm (B.g _),
          aux_sym_7913 _ h_step_15480.1, hG.eqv _ _ (hE.aux_decl_574 _), aux_eq_lem_14362, dist_comm] at this).trans_eq (by simp; ring))
  have u₆ : AuxNs2909 (aux_sym_3073 B 6) := (aux_sym_3104.1 (sz.aux_lem_10075 B 6)).1
  have e₁ := aux_eq_lem_10563 u₆ (aux_lem_12094 _ aux_sym_7479)
  have e₂ := aux_eq_lem_10563 u₆ (aux_lem_12094 (aux_sym_3073 B 6) (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B (aux_decl_921 (aux_sym_352 B.X B.Y) u)))
  refine ((aux_lem_12740 ok hp hj B sz hE hi.symm aux_sym_3988 (pE.trans p₀) ((aux_le_lem_2125 _ _).trans
    (add_le_add hπ close))).aux_sym_3679 e₂.1 u₆ (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [e₁.2, e₂.2]
  exact (dist_le_lem_83 _ _ _).trans close

end AuxNs5947
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
