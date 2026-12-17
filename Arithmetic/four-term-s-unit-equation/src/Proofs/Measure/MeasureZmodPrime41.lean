module

public import Proofs.Measure.MeasureZmodEventuallyDefs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs1721 AuxNs5947

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {Γ Δ : Type} {n : ℕ}

theorem AuxStruct242.aux_sym_3679 {lam η : ℝ} {T : AuxStruct14 W n lam η} {q : ℕ} [NeZero q] {j δ e} {yo h_step_1719 : (aux_sym_1797 → ZMod q) → W.M.F}
    (h : AuxStruct242 T j δ yo) (h' : Eqv h_step_1719) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) (hd : dist (yo X) (h_step_1719 X) ≤ e) :
    AuxStruct242 T j (δ + 2 * e) h_step_1719 := by
  have all : ∀ X', AuxNs2909 X' → dist (yo X') (h_step_1719 X') ≤ e := fun X' hX' => (dist_eq_lem_71 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_lem_17 _ _ _).trans
      (dist_comm (yo X') _ ▸ all X' hX')) (h.aux_sym_9054 X' hX' E hE hi)
      ((dist_lem_17 _ _ _).trans (all X' hX'))).trans_eq ?_)
    ring
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_le_lem_191 _ _ _).trans
      (dist_comm (yo _) _ ▸ all _ (aux_lem_3356 hE))) (h.up E E' hE)
      ((dist_le_lem_191 _ _ _).trans (all E (aux_sym_3104.1 hE).1))).trans_eq ?_)
    ring

namespace AuxNs5947
variable [W.IsDense]
omit [NeZero p] in
theorem eq_of_nnreal_lem_508 [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (h_step_2350 : θ + ϱ = 3 * l) {X₀ C : aux_sym_1797 → Γ}
    {Z : aux_sym_1797 → Δ} (h₀ : AuxNs2909 X₀) (hi : Indep X₀ Z) (hC : auxDef_10189 C Z) {y : Fin 3 → W.M.F} (hy : ∀ v, aux_sym_34 Z (y v))
    {g : auxDef_4947} (g₀ : aux_decl_574 g X₀ = X₀) (aux_sym_2037 : aux_decl_574 g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • aux_sym_9505 W X₀ ⊞₂ y v) = l • aux_sym_9505 W X₀ ⊞₂ y v) :
    g • aux_decl_921 C (nnrealDef_28 θ y) ⊞₂ ϱ • aux_sym_9505 W X₀ = aux_decl_921 C (nnrealDef_28 θ y) ⊞₂ ϱ • aux_sym_9505 W X₀ := by
  have aux_sym_5389 : ∀ c : ℝ≥0, aux_sym_34 X₀ (c • aux_sym_9505 W X₀) := of_nnreal_lem_478 (aux_sym_9660 h₀.1)
  have split : (nnrealDef_28 θ fun v => l • aux_sym_9505 W X₀ ⊞₂ y v) = ϱ • aux_sym_9505 W X₀ ⊞₂ nnrealDef_28 θ y := by
    rw [nnrealDef_28, nnreal_eq_of_zmod_lem_4 (zmod_injective_lem hp) h₀ hi hy, Nat.cast_ofNat, ← h_step_2350, eq_of_nnreal_lem_38 h₀ hi (of_zmod_lem_33 (zmod_injective_lem hp) hy 6) le_self_add,
      add_tsub_cancel_left]
  have keep := eq_of_nnreal_lem_342 hp (h₀.1.aux_sym_352 hi.2.1) (y := fun v => l • aux_sym_9505 W X₀ ⊞₂ y v)
    (fun v => aux_sym_459 ((aux_sym_5389 l).mono (aux_sym_10186 _ _)) ((hy v).mono (aux_sym_2975 _ _))) θ g
  simp only [gy, split] at keep
  have part : aux_decl_574 g (aux_sym_352 X₀ C) = aux_sym_352 X₀ fun ω => C ω + X₀ ω := 
    funext fun ω => Prod.ext (congrFun g₀ ω) (congrFun aux_sym_2037 ω)
  have := dist_le_lem_115 (g := g) (Z := aux_sym_352 X₀ C) (part ▸ by aux_lem_18450) (part ▸ fun ω ω' e => ?_)
    (ϱ • aux_sym_9505 W X₀ ⊞₂ nnrealDef_28 θ y)
  · rw [keep, dist_self, dist_le_zero, aux_eq_lem_11515 hi hC ((aux_lem_13361 h₀.1).smul ϱ) (aux_sym_5389 ϱ) (of_nnreal_lem_312 hp hi.2.1 hy θ),
      aux_sym_5795, aux_sym_5389 ϱ g g₀] at this
    rw [aux_sym_7494, this, aux_sym_7494]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

variable {s : Sc} {T : AuxStruct14 W n s.lam s.aux_sym_36} {κ ℓ : ℝ} (ok : AuxNs149 (p ^ n) s.lam s.aux_sym_36 (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : AuxNs6858 s (p ^ n) q q')
include ok hj
omit hp in
theorem dist_le_of_zmod_lem_7 {E E' : aux_sym_1797 → ZMod (p ^ n)} {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V) (h' : aux_sym_7357 s E' V) :
    dist (s.aux_sym_9989 • T.G j E) (s.aux_sym_9989 • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.aux_sym_9989, ok.aux_eq_lem_12677] using ok.aux_sym_2300.aux_sym_8290 (of_nnreal_lem_157 (T.aux_sym_10068 j hj.le).eqv s.aux_sym_9989)
    ((T.aux_sym_5971 j hj.le).smul s.aux_sym_9989) h.1 h'.1 (le_of_zmod_lem_28 h h')

include hp sz
section AuxNs1832
variable {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (hi : Indep B.X (aux_sym_352 E B.Y)) {aux_sym_7479 : W.M.F}
  (aux_sym_3988 : aux_sym_7479 = nnrealDef_28 (nnrealDef_214 s.aux_sym_36 s.lam) fun v => s.aux_sym_9989 • aux_sym_9505 W (aux_sym_3073 B (aux_sym_1186 v)) ⊞₂ s.aux_sym_9989 • T.G j E)
include hE hi aux_sym_3988
theorem zmod_lem_140 (h_step_38122 : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π) :
    AuxNs1023 (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (aux_sym_3073 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (aux_decl_921 (aux_sym_3073 B 6) aux_sym_7479) := by
  have h_step_46414 := aux_lem_23913 B (aux_sym_10186 B.X (aux_sym_352 E B.Y)) (aux_lem_5839 (aux_sym_2975 _ _) (aux_sym_2975 _ _))
  have h_step_27847 : auxDef_10189 E (aux_sym_352 B.X (aux_sym_352 E B.Y)) := by aux_lem_18450
  have h_step_33237 : auxDef_10189 (aux_sym_4713 (p ^ n) (aux_sym_1850 B.X)) (aux_sym_352 B.X (aux_sym_352 E B.Y)) := by aux_lem_18450
  have small : ∀ v : ℕ, v ≤ 6 →
      aux_sym_297 (fun ω => aux_decl_292 (aux_sym_4713 _ (aux_sym_1850 B.X)) E v ω ≠ ((aux_sym_3073 B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v aux_sym_6589 => by
    have := sz.le_of_zmod_lem_77 B (aux_eq_zero_lem_490 (A := fun ω => aux_sym_4713 (p ^ n) (aux_sym_1850 B.X) ω ≠ _) fun _ h => h rfl).le h_step_38122 aux_sym_6589
    simp only [aux_sym_4713, aux_sym_1850, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.aux_le_lem_1687]
  have h_step_42375 := small 6 le_rfl
  rw [Nat.cast_ofNat] at h_step_42375
  refine of_zmod_dist_lem_2 ok hp hj (.inl rfl) (hi.1.aux_sym_352 hi.2.1) hE h_step_27847 h_step_33237 (c := fun v => s.aux_sym_9989 • aux_sym_9505 W (aux_sym_3073 B (aux_sym_1186 v)))
    (fun v => of_nnreal_lem_478 ((aux_sym_9660 (hi.1.aux_decl_574 _)).mono (h_step_46414 _)) _) (fun v L hL iL => ?_) aux_sym_3988 hπ (h_step_46414 6) h_step_42375
  have hf := of_nnreal_lem_157 (T.aux_sym_7143 j hj).eqv s.aux_sym_9989
  have le := (T.aux_sym_1246 j hj).smul s.aux_sym_9989
  have aux_sym_1530 := eq_of_nnreal_lem_301 hf le hL (aux_lem_22720 iL (h_step_46414 (aux_sym_1186 v))) fun x => (x.val : ZMod (p ^ n))
  have aux_sym_4185 := ok.aux_sym_2300.aux_sym_8290 hf le (shift hL iL (aux_lem_12929 h_step_33237 h_step_27847 (aux_sym_1186 v))).1
    (shift (f := fun ω => ((aux_sym_3073 B (aux_sym_1186 v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [h_step_46414 _ _ _ e]).1
    ((aux_le_lem_3747 fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (aux_le_lem_6910 v)))
  rw [show (s.aux_sym_9989 : ℝ) = s.lam from ok.aux_eq_lem_12677] at aux_sym_4185
  exact le_trans (aux_sym_1530 ▸ dist_le_lem_191 _ _ _) aux_sym_4185

theorem aux_lem_14309 : distDef_23 0 (auxDef_13770 (aux_sym_3073 B 6) (aux_decl_921 (aux_sym_3073 B 6) aux_sym_7479)) fun X => aux_sym_11024 s.aux_sym_36 s.lam • aux_sym_9505 W X := by
  have h_step_46414 := aux_lem_23913 B (aux_sym_10186 B.X (aux_sym_352 E B.Y)) (aux_lem_5839 (aux_sym_2975 _ _) (aux_sym_2975 _ _))
  have h_step_15480 : ∀ v, AuxNs2909 (aux_sym_3073 B v) := fun v => (aux_sym_3104.1 (sz.aux_lem_10075 B v)).1
  have aux_sym_5389 : ∀ v, aux_sym_34 (aux_sym_352 B.X (aux_sym_352 E B.Y)) (s.aux_sym_9989 • aux_sym_9505 W (aux_sym_3073 B v)) := fun v =>
    of_nnreal_lem_478 ((aux_sym_9660 (h_step_15480 v).1).mono (h_step_46414 v)) _
  have aux_sym_6904 : aux_sym_34 (aux_sym_352 B.X (aux_sym_352 E B.Y)) (s.aux_sym_9989 • T.G j E) :=
    of_nnreal_lem_478 (((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 hE).mono (by aux_lem_18450)) _
  obtain ⟨X₀, h₀, i₀⟩ := aux_lem_9289 (ZMod q) (hi.1.aux_sym_352 hi.2.1)
  obtain ⟨g, aux_sym_3776, aux_sym_3946⟩ := aux_eq_lem_12612 (f := X₀) (aux_sym_3104.1 (B.aux_sym_4795 sz.two sz.aux_sym_4175)).1 (i₀.aux_lem_58 hi).2
    (aux_sym_10186 _ _)
  have g₀ : aux_decl_574 g X₀ = X₀ := aux_eq_lem_16666 aux_sym_3946 (aux_sym_10186 _ _)
  have aux_sym_3303 : aux_decl_574 g E = E := aux_eq_lem_16666 aux_sym_3946 (by aux_lem_18450)
  have aux_sym_10943 := eq_of_zmod_lem_72 B aux_sym_3776 (aux_eq_lem_16666 aux_sym_3946 (by aux_lem_18450))
  have h_step_23240 : ∀ v, AuxNs2909 (aux_sym_352 (aux_sym_3073 B v) X₀) := fun v => aux_lem_10183 (h_step_15480 v) h₀ (aux_lem_22720 i₀ (h_step_46414 v)).symm
  have keep := eq_of_nnreal_lem_508 hp ok.aux_eq_lem_15627 h₀ i₀ (h_step_46414 6) (fun v => aux_sym_459 (aux_sym_5389 (aux_sym_1186 v)) aux_sym_6904) g₀ (aux_sym_10943 6) fun v => by
    rw [(dist_eq_lem_62 i₀ ((aux_lem_13361 h₀.1).smul _) (of_nnreal_lem_478 (aux_sym_9660 h₀.1) _) (aux_sym_5389 _) aux_sym_6904).2, aux_sym_5795, Sc.aux_sym_9989, ← aux_sym_7451,
      smul_comm g, smul_comm g, aux_sym_5795, aux_sym_7913 g h₀.1, aux_sym_7913 g (h_step_15480 _).1, (T.aux_sym_10068 j hj.le).eqv g _ hE, g₀, aux_sym_3303, aux_sym_10943,
      aux_sym_7494 (aux_sym_9505 W X₀), aux_lem_10197 _ _ (h_step_23240 _), aux_sym_7494 (aux_sym_9505 W X₀)]
  obtain ⟨eqv, base⟩ := aux_eq_lem_10563 (h_step_15480 6) (aux_lem_12094 (aux_sym_3073 B 6) aux_sym_7479)
  refine of_dist_lem_5 eqv (of_nnreal_lem_157 aux_lem_13833 _) (h_step_23240 6) ?_
  rw [← aux_sym_10943, aux_eq_lem_8032 (aux_lem_12094 _ aux_sym_7479), base, aux_sym_3988, keep, dist_self]

theorem aux_lem_12740 (h_step_38122 : aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π) :
    AuxStruct242 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (auxDef_13770 (aux_sym_3073 B 6) (aux_decl_921 (aux_sym_3073 B 6) aux_sym_7479)) := by
  have h_step_15480 := (aux_sym_3104.1 (sz.aux_lem_10075 B 6)).1
  refine ⟨(aux_eq_lem_10563 h_step_15480 (aux_lem_12094 _ aux_sym_7479)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (aux_lem_14309 ok hp hj B sz hE hi aux_sym_3988 X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := aux_lem_28708 h_step_15480 hX'
    rw [aux_eq_lem_8032 (aux_lem_12094 _ aux_sym_7479)]
    exact (aux_lem_21220 (T.fld_474 j hj).eqv (zmod_lem_140 ok hp hj B sz hE hi aux_sym_3988 h_step_38122 hπ) g L hL iL).trans_eq (by ring)
  · have := ok.aux_sym_1683
    have := ok.aux_le_lem_7223
    positivity
end AuxNs1832

theorem dist_le_lem_325 : ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
    (∀ E, aux_sym_7357 s E (aux_sym_1850 B.Y) → dist z (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z)) ≤ π →
      AuxStruct242 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (auxDef_13770 B.aux_sym_9640 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z))) := by
  have uXY := B.aux_sym_4795 sz.two sz.aux_sym_4175
  obtain ⟨h_step_15480, h_step_16412, h_step_13414⟩ := aux_sym_3104.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.aux_sym_531 B.Y h_step_16412
  obtain ⟨E, hE, hi, pE⟩ := aux_lem_16378 (V := aux_sym_4713 _ (aux_sym_1850 B.Y)) h_step_13414.symm (by aux_lem_18450) h₀
  have hat : aux_sym_7357 s E (aux_sym_1850 B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.aux_le_lem_1687])⟩
  set z := aux_decl_921 (aux_sym_352 B.X B.Y) (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E)
  have aux_sym_403 : aux_sym_34 (aux_sym_352 B.X B.Y) z := aux_lem_12094 _ _
  have aux_sym_3679 : ∀ E', aux_sym_7357 s E' (aux_sym_1850 B.Y) → dist z (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' h_step_42058 => by
      have h₁ := dist_le_lem_79 (aux_sym_352 B.X B.Y) (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [aux_sym_5795, of_nnreal_lem_478 (aux_sym_9660 h_step_15480.1) _ g (aux_eq_lem_16666 hg (aux_sym_10186 _ _)), smul_comm g,
          (T.aux_sym_10068 j hj.le).eqv g _ hE]
        exact (dist_lem_17 _ _ _).trans (dist_le_of_zmod_lem_7 ok hj (of_zmod_lem_5 hat uXY.1 (by aux_lem_18450) hg) hat)
      have h₂ := (dist_lem_17 (s.aux_sym_9989 • aux_sym_9505 W B.X) _ _).trans (dist_le_of_zmod_lem_7 (T := T) ok hj hat h_step_42058)
      linarith [dist_triangle_left z (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E') (s.aux_sym_9989 • aux_sym_9505 W B.X ⊞₂ s.aux_sym_9989 • T.G j E)]
  refine ⟨z, aux_sym_403, aux_sym_3679, fun π hπ => ?_⟩
  set aux_sym_7479 := nnrealDef_28 (nnrealDef_214 s.aux_sym_36 s.lam) fun v => s.aux_sym_9989 • aux_sym_9505 W (aux_sym_3073 B (aux_sym_1186 v)) ⊞₂ s.aux_sym_9989 • T.G j E with aux_sym_3988
  have h_step_17328 := (aux_sym_3104.1 (sz.aux_lem_10075 B 6)).1
  have close : dist aux_sym_7479 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (dist_sum_le_of_nnreal_lem_6 hp (uXY.1.aux_sym_352 hE.1) uXY.1 (fun v => aux_sym_459 (of_nnreal_lem_478 ((aux_sym_9660 (h_step_15480.1.aux_decl_574 _)).mono
      (aux_lem_5839 (aux_lem_23913 B (aux_sym_10186 _ _) (aux_sym_2975 _ _) _) (aux_sym_10186 _ _))) _)
      (of_nnreal_lem_478 (((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 hE).mono (aux_sym_2975 _ _)) _)) (fun v => aux_lem_5130 B aux_sym_403 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := aux_sym_3679 _ (sz.of_zmod_lem_197 B hat (aux_sym_1186 v))
    rwa [← _root_.dist_smul (B.g (aux_sym_1186 v)), aux_sym_5795, smul_comm (B.g _), smul_comm (B.g _), aux_sym_7913 _ h_step_15480.1,
      (T.aux_sym_10068 j hj.le).eqv _ _ (hE.aux_decl_574 _), aux_eq_lem_14362, dist_comm] at this
  have main := aux_lem_12740 ok hp hj B sz hE hi.symm aux_sym_3988 (pE.trans p₀) ((aux_le_lem_2125 _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := aux_eq_lem_10563 h_step_17328 (aux_lem_12094 (aux_sym_3073 B 6) (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B z))
  refine (main.aux_sym_3679 eqv h_step_17328 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (aux_eq_lem_10563 h_step_17328 (aux_lem_12094 _ aux_sym_7479)).2]
  exact (dist_le_lem_83 _ _ _).trans close

end AuxNs5947
end aux_sym_4249.aux_sym_1256
