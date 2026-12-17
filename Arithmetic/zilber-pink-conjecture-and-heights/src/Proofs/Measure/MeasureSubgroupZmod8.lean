module

public import Proofs.Measure.MeasurePrimeEventuallyLe6
import Proofs.Measure.MeasureSubgroupEventually2
import Proofs.Measure.MeasureZmodPrimeEq68
import Proofs.Measure.MeasureZmodFilterLe30
import Proofs.Measure.MeasureFilterEnnrealEq10
import Proofs.Measure.MeasureIntegrableIntegralLe42

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxNs2627 finset_lem_55 dist_le_lem_184 eventually_dist_le_lem_2 eventually_lt_lem_8 aux_iff_lem_2107)
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_17726 aux_eq_lem_7493 aux_sym_8061 aux_lem_15041 of_finset_lem_193 aux_eq_lem_8332)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_8263)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2627
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2627 (hat)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2627
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Lift
export _root_.aux_sym_4249.aux_sym_1256.Lift (eventually_filter_le_lem_116 of_finset_lem_45 subgroup_eventually_le_lem subgroupDef_10 dist_le_of_subgroup_lem subgroupFinsetDef_8)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Lift
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1721
export _root_.aux_sym_4249.aux_sym_1256.AuxNs1721 (aux_le_lem_2945)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1721
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6603
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6603 (aux_sym_3478 mono)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6603
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_4191
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_4191 (aux_lem_200)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_4191
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

abbrev AuxStruct302 (A : aux_sym_279) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : aux_sym_4191 C₀ s.J, AuxNs2966 (p := p.1) (A.res p.1) n s.lam s.aux_sym_36
def AuxNs1031 {s : Sc} (𝒮 : AuxStruct302 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : aux_sym_4191 C₀ s.J, (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : aux_sym_1797 → ℤ) : Prop :=
  AuxNs6603 ς fun p => ∀ E, aux_sym_7357 s E V → dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {lam η : ℝ} (S : AuxNs2966 aux_sym_1473 n lam η)
theorem AuxNs2966.dist_eq_lem_118 (x y : S.W.M.F) : dist (S.aux_decl_62 x) (S.aux_decl_62 y) = dist x y :=
  (aux_sym_3844.aux_lem_16599 S.φ S.aux_sym_6360).dist_eq x y
theorem AuxNs2966.aux_eq_lem_1073 (x y : S.W.M.F) : S.aux_decl_62 (x ⊞₂ y) = S.aux_decl_62 x ⊞₂ S.aux_decl_62 y :=
  aux_sym_3844.aux_sym_1736 _ _ x y
theorem AuxNs2966.eq_of_nnreal_lem_250 (c : ℝ≥0) (x : S.W.M.F) : S.aux_decl_62 (c • x) = c • S.aux_decl_62 x :=
  aux_sym_3844.aux_sym_10195 _ _ c x
theorem AuxNs2966.aux_eq_lem_13208 (g : auxDef_4947) (x : S.W.M.F) : S.aux_decl_62 (g • x) = g • S.aux_decl_62 x :=
  S.aux_sym_5140 g x
theorem AuxNs2966.eq_of_nnreal_lem_210 (a : ℝ≥0) (x : S.W.M.F) : S.aux_decl_62 (x.aux_decl_133 a) = (S.aux_decl_62 x).aux_decl_133 a :=
  aux_sym_3844.aux_eq_lem_10418 _ _ a x
theorem AuxNs2966.aux_eq_lem_14053 (x : S.W.M.F) : (S.aux_decl_62 x).aux_sym_181 = x.aux_sym_181 ∧ aux_sym_2804 (S.aux_decl_62 x) = aux_sym_2804 x :=
  ⟨aux_sym_3844.aux_eq_lem_761 _ _ x, aux_eq_lem_7493 _ _ x⟩
theorem AuxNs2966.aux_eq_zero_lem_633 : S.aux_decl_62 0 = 0 :=
  aux_sym_3844.aux_eq_zero_lem_1355 _ _
theorem AuxNs2966.aux_eq_lem_12468 {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) : S.aux_decl_62 (aux_sym_9505 S.W Z) = aux_sym_9505 aux_sym_1473 Z :=
  S.fld_208 _ (aux_lem_15041 h)
theorem AuxNs2966.eq_of_finset_lem_386 (I : Finset aux_sym_247) : S.aux_decl_62 (finsetDef_215 S.W I) = finsetDef_215 aux_sym_1473 I :=
  S.fld_208 _ (of_finset_lem_193 I)
theorem AuxNs2966.eq_of_subgroup_lem_30 (Γ : Subgroup auxDef_4947) [Finite Γ] (x : S.W.M.F) :
    S.aux_decl_62 (AuxNs355.proj {y | ∀ g ∈ Γ, g • y = y} x) =
      AuxNs355.proj {y | ∀ g ∈ Γ, g • y = y} (S.aux_decl_62 x) := by
  have := Fintype.ofFinite Γ
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g : Γ => isometry_smul _ (g : auxDef_4947)⟩
  have : IsIsometricSMul Γ aux_sym_1473.M.F := ⟨fun g : Γ => isometry_smul _ (g : auxDef_4947)⟩
  have e : ∀ (X : Type) [MulAction auxDef_4947 X],
      {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    fun _ _ => Set.ext fun y => ⟨fun h g => h g.1 g.2, fun h g hg => h ⟨g, hg⟩⟩
  have h1 : ∑ _g ∈ (Finset.univ : Finset Γ), (1 / Fintype.card Γ : ℝ) = 1 := by simp
  rw [e, e, ← AuxNs355.finset_card_lem_3 x, ← AuxNs355.finset_card_lem_3 (S.aux_decl_62 x)]
  refine (AuxNs355.aux_eq_lem_14478 _ _ _ (fun _ _ => by positivity) h1
    (aux_sym_3844.aux_lem_16599 S.φ S.aux_sym_6360)).trans ?_
  congr 1
  funext g
  exact S.aux_sym_5140 (g : auxDef_4947) x
theorem AuxNs2966.eq_of_zmod_lem_85 {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.aux_decl_62 (aux_sym_5944 p c z s) = aux_sym_5944 p c (fun v => S.aux_decl_62 (z v)) s :=
  (aux_eq_lem_5917 p hc S.φ S.aux_sym_6360 z s).symm
end Inc

namespace AuxNs1031
variable {s : Sc} {𝒮 : AuxStruct302 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : aux_sym_4191 C₀ s.J, (aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : aux_sym_1797 → ℤ}
theorem mono (h : AuxNs1031 𝒮 ς e y x V) {h_step_23893 e' : ℝ} (h_step_43546 : ς ≤ h_step_23893) (he : e ≤ e') :
    AuxNs1031 𝒮 h_step_23893 e' y x V :=
  AuxNs6603.mono h h_step_43546 fun _ hp E hE => (hp E hE).trans he
theorem g (h : AuxNs1031 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : auxDef_4947) :
    AuxNs1031 𝒮 ς e (g • y) x (aux_decl_574 g V) :=
  AuxNs6603.mono h le_rfl fun p hp E hE => by
    have hat : aux_sym_7357 s (aux_decl_574 g⁻¹ E) V := by simpa only [AuxNs5947.aux_eq_lem_908] using hE.aux_decl_574 (hV.aux_decl_574 g) g⁻¹
    rw [← AuxNs5947.aux_eq_lem_14362 g E, ← hx p g _ hat.1, AuxNs2966.aux_eq_lem_13208, aux_eq_lem_8263, _root_.dist_smul]
    exact hp _ hat
end AuxNs1031
private theorem zmod_eventually_le_lem_3 (n C₀ : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [aux_lem_1510 1, aux_lem_28924 (n * (C₀ + 1)) 1, eventually_le_lem_51 1 1, eventually_le_lem_14 1] with s ht hl aux_sym_5952 hJ1 p
  have h_step_35628 : 0 < s.J := by linarith
  have lp : Real.log (p.1 : ℕ) ≤ Real.log 2 + C₀ * s.t := by
    rw [Sc.t, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
set_option linter.unusedVariables false in
theorem eventually_le_lem_57 (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (ς e : ℝ)
    (y : A.M.F) x (V V' : aux_sym_1797 → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (aux_sym_9505 (𝒮 p).W)) → AuxNs2627 s n C₀ V' →
    aux_sym_297 (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → AuxNs1031 𝒮 ς e y x V →
    AuxNs1031 𝒮 ς (e + s.aux_sym_1530 c) y x V' := by
  filter_upwards [eventually_le_lem_14 4, eventually_le_lem_19 4, eventually_le_lem_22 (c + 1), zmod_eventually_le_lem_3 n C₀, eventually_lt_lem_7] with
    s aux_sym_5952 hl aux_sym_2300 card ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx hV' h_step_14616 h
  refine AuxNs6603.mono h le_rfl fun p hp E hE => ?_
  obtain ⟨E₁, u₁, h₁⟩ := hV'.2 p
  have i : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) aux_sym_5952
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  have k : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by rw [pow_succ]; nlinarith [pow_nonneg i0 4]
  have hat : aux_sym_7357 s E₁ V :=
    ⟨u₁, (AuxNs1721.aux_le_lem_2945 h₁ h_step_14616 fun ω a b => by simp_all [aux_sym_4713]).trans (by linarith)⟩
  have F : AuxNs5947.AuxNs4543 (ZMod ((p.1 : ℕ) ^ n)) (2 * s.J⁻¹ ^ 4) (s.aux_sym_1530 c) :=
    ⟨by nlinarith [pow_le_pow_left₀ i0 i 4], (mul_le_mul_of_nonneg_right
      (hl.trans (le_self_pow₀ (by linarith) (by omega))) (Real.sqrt_nonneg _)).trans
      ((aux_sym_2300 _ _ (by positivity) (by rw [pow_succ]; nlinarith [pow_nonneg i0 3]) (card p)).trans
        (anti (by omega)))⟩
  have := F.aux_sym_8290 (ϱ := 1) (hx p).1 (by simpa only [one_smul] using (hx p).2) u₁ hE.1
    (AuxNs5947.le_of_zmod_lem_28 ⟨u₁, h₁.trans (by linarith [pow_nonneg i0 5])⟩ hE)
  rw [NNReal.coe_one, one_mul] at this
  linarith [dist_triangle (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (x p E₁)) ((𝒮 p).aux_decl_62 (x p E)),
    AuxNs2966.dist_eq_lem_118 (𝒮 p) (x p E₁) (x p E), hp E₁ hat]
variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_eq_zero_lem_3 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x
    (V : aux_sym_1797 → ℤ), (∀ p E, AuxNs2909 E → AuxNs3858 (x p E) ∧ aux_sym_2804 (x p E) ≤ 1 ∧ (x p E).aux_sym_181 = 0) →
    AuxNs2627 s n C₀ V → ς < 1 → e ≤ 1 / 2 → IsRat d y R B → AuxNs1031 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ AuxNs1031 𝒮 ς (e + s.aux_sym_1530 c) y' x V := by
  filter_upwards [eventually_lem_13, aux_lem_1510 100, eventually_le_lem_19 2, eventually_dist_le_lem_2 (c + 1), AuxNs2627.hat, eventually_lt_lem_8 h₀,
    eventually_lt_lem_7] with
    s ⟨_, aux_sym_3877, _⟩ h_step_40367 aux_sym_7560 clip aux_sym_1480 aux_sym_8061 ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx hV h_step_43546 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have t1 : s.aux_sym_1530 (c + 1) ≤ 1 / 2 := (anti (by omega : 1 ≤ c + 1)).trans
    (by rw [Sc.aux_sym_1530, pow_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have h_step_21469 : 10 ≤ √s.t := (Real.le_sqrt' (by norm_num)).2 (by norm_num; linarith)
  have step : ∀ p E, aux_sym_7357 s E V → dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (x p E)) ≤ e →
      dist (A.auxDef_6224 p.1 (y.aux_decl_133 a).aux_sym_2728) ((𝒮 p).aux_decl_62 (x p E)) ≤ e + s.aux_sym_1530 (c + 1) ∧
        |(y.aux_decl_133 a).aux_sym_181| ≤ e + s.aux_sym_1530 (c + 1) := by
    intro p E hE hd
    obtain ⟨sg, n1, m0⟩ := hx p E hE.1
    have k := dist_le_lem_184 (show aux_sym_127 ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
      ((A.auxDef_6224 p.1 y).aux_decl_133 a) ((((𝒮 p).aux_eq_lem_14053 _).1).trans m0)
    have q := clip (x p E) a sg
      (by rw [ha, pow_succ]; nlinarith [one_le_pow₀ (by linarith : 1 ≤ s.lam) (n := c)])
      (by rw [ha]; nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ s.t), aux_sym_6881 (x p E)])
    rw [← AuxNs2966.dist_eq_lem_118 (𝒮 p), AuxNs2966.eq_of_nnreal_lem_210, dist_comm] at q
    have l := (aux_sym_6440.of_nnreal_lem_366 a).dist_le_mul (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (x p E))
    rw [Lift.aux_eq_lem_12875, aux_sym_279.eq_of_nnreal_lem_417, ← (aux_eq_lem_3563 p.1 (y.aux_decl_133 a)).1, aux_sym_279.eq_of_nnreal_lem_417]
    simp only [NNReal.coe_one, one_mul] at l
    constructor <;> linarith [k.1, k.2,
      dist_triangle ((A.auxDef_6224 p.1 y).aux_decl_133 a) (((𝒮 p).aux_decl_62 (x p E)).aux_decl_133 a) ((𝒮 p).aux_decl_62 (x p E))]
  obtain ⟨p, hp⟩ := AuxNs6603.aux_sym_3478 h h_step_43546 aux_sym_8061
  obtain ⟨E, hE⟩ := aux_sym_1480 hV p
  have := (step p E hE (hp E hE)).2
  exact ⟨_, (hy.aux_decl_133 hA a).mono (by rw [ha]; linarith) le_rfl, AuxNs6603.mono h le_rfl fun p hp E hE =>
    (step p E hE (hp E hE)).1.trans (by linarith [anti (by omega : c ≤ c + 1)])⟩
theorem eventually_dist_le_lem_13 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) {Γ : Type} (Z : aux_sym_1797 → Γ)
    (v : A.M.F) (R B : ℝ) (aux_sym_2231 : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c →
    B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (aux_decl_921 Z v) ≤ s.aux_sym_1530 c ∧ AuxNs6603 (s.aux_sym_1530 c) fun p =>
      dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 Z (aux_sym_2231 p))) ≤
        dist (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 (aux_sym_2231 p)) + s.aux_sym_1530 c := by
  obtain ⟨C', hC'⟩ := Lift.subgroup_eventually_le_lem hA h₀ (c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_lem_19 1, eventually_le_lem_50 3 0 c, eventually_lt_lem_7] with
    s mean hl aux_sym_9222 ⟨_, _, pos, anti⟩ 𝒮 Γ Z v R B aux_sym_2231 aux_sym_5944 aux_sym_6589 hR hB
  have := aux_sym_4191.aux_lem_200 C₀ s.J
  obtain ⟨I, hI, hIp⟩ := ((Lift.eventually_filter_le_lem_116 aux_sym_5944 v (pos (c + 2))).and
    (Filter.eventually_all.2 fun p => Lift.eventually_filter_le_lem_116 aux_sym_5944 (aux_sym_2231 p) (pos (c + 2)))).exists
  have := Lift.of_finset_lem_45 Z I
  obtain ⟨w, hw, d₁, aux_sym_1167⟩ :=
    mean (Lift.subgroupFinsetDef_8 Z I) v R B aux_sym_6589 (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [pow_zero, mul_one, add_zero] at aux_sym_9222
  have := anti (by omega : c + 1 ≤ c + 2)
  refine ⟨w, hw, by linarith [dist_triangle w (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) v) (aux_decl_921 Z v)],
    aux_sym_1167.mono (by linarith [pos (c + 1)]) fun p hp => ?_⟩
  have := hIp p
  rw [← AuxNs2966.dist_eq_lem_118 (𝒮 p), AuxNs2966.eq_of_subgroup_lem_30] at this
  linarith [Lift.dist_le_of_subgroup_lem (Lift.subgroupFinsetDef_8 Z I) (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 (aux_sym_2231 p)),
    dist_triangle4 (A.auxDef_6224 p.1 w)
    (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) (A.auxDef_6224 p.1 v)) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) ((𝒮 p).aux_decl_62 (aux_sym_2231 p)))
    ((𝒮 p).aux_decl_62 (aux_decl_921 Z (aux_sym_2231 p)))]
theorem aux_sym_1175 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (v : A.M.F) (R B : ℝ)
    (aux_sym_2231 : ∀ p, (𝒮 p).W.M.F), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    AuxNs6603 (s.aux_sym_1530 c) fun p =>
      aux_sym_2804 (aux_sym_10645 (aux_sym_2231 p)) ≤ dist (A.auxDef_6224 p.1 v) ((𝒮 p).aux_decl_62 (aux_sym_2231 p)) + s.aux_sym_1530 c := by
  obtain ⟨C', hC'⟩ := eventually_dist_le_lem_13 hA h₀ (c + 1)
  filter_upwards [hC', eventually_le_lem_19 1, eventually_le_lem_50 2 0 c, eventually_lt_lem_7] with
    s op hl t2 ⟨_, _, pos, _⟩ 𝒮 v R B aux_sym_2231 aux_sym_6589 hR hB
  simp only [pow_zero, mul_one, add_zero] at t2
  obtain ⟨w, -, d₁, aux_sym_1167⟩ := op 𝒮 (fun _ => ()) v R B aux_sym_2231 ⟨∅, fun _ _ _ => rfl⟩ aux_sym_6589
    (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [aux_eq_lem_8332] at d₁ aux_sym_1167
  rw [(aux_iff_lem_2107 v).1 (aux_lem_17726 aux_sym_6589.mean)] at d₁
  refine aux_sym_1167.mono (by linarith [pos (c + 1)]) fun p hp => ?_
  have h1 := dist_triangle ((𝒮 p).aux_decl_62 (aux_sym_10645 (aux_sym_2231 p))) (A.auxDef_6224 p.1 w) 0
  have h2 := (aux_eq_lem_3563 p.1 w).2
  rw [← ((𝒮 p).aux_eq_lem_14053 _).2]
  unfold aux_sym_2804 at h2 ⊢
  rw [dist_comm] at hp
  linarith
theorem eventually_dist_le_lem_12 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R D : ℝ) (aux_sym_2814 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, aux_sym_34 (aux_sym_352 B.X B.Y) (aux_sym_2814 p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧
      dist w (aux_decl_921 B.X w) ≤ s.aux_sym_1530 c ∧
      aux_sym_2804 w ≤ 3 * aux_sym_2804 z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ AuxNs6603 (s.aux_sym_1530 c) fun p =>
        let e := 3 * dist (A.auxDef_6224 p.1 z) ((𝒮 p).aux_decl_62 (aux_sym_2814 p)) + 20
        let u := aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B (aux_sym_2814 p)
        dist (B.g 6 • A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 B.aux_sym_9640 u)) ≤ e ∧ aux_sym_2804 (aux_sym_10645 u) ≤ e ∧
          aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 u)) ≤ e := by
  obtain ⟨C₁, aux_sym_843⟩ := Lift.zmod_eventually_le_lem_2 hA h₀ (c + 4)
  obtain ⟨C₂, proj⟩ := eventually_dist_le_lem_13 hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + 1, ?_⟩
  filter_upwards [aux_sym_843, proj, aux_sym_1175 hA h₀ (c + 4), AuxNs5947.eventually_le_lem_65 h₀, eventually_lem_13, eventually_le_lem_19 23,
    eventually_le_lem_51 1 (C₁ + C₂), eventually_le_lem_14 3, eventually_le_lem_50 18 0 c, eventually_lt_lem_7] with
    s aux_sym_843 proj co prime ⟨aux_sym_4050, aux_sym_3877, _⟩ hl h_step_45809 aux_sym_9446 h_step_52027
    ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D aux_sym_2814 hq hq' hH hz hR hD hfix
  simp only [pow_zero, mul_one, one_mul, add_zero] at h_step_52027 h_step_45809
  have h1 : (1 : ℝ) ≤ s.lam := by linarith
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ h1 h
  have := anti (by omega : c + 1 ≤ c + 4)
  have t1 : s.aux_sym_1530 (c + 4) ≤ 1 := by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le (c + 4))
  have := pos (c + 4)
  have p2 := pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) C₂
  have aux_sym_7269 : 3 * R + 2 * s.lam * s.t ^ 2 + 18 ≤ s.lam ^ (c + 4) := by
    rw [pow_succ s.lam (c + 3)]
    have := one_le_pow₀ (n := c + 3) h1
    have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s.lam ^ (c + 3))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) aux_sym_3877 2)
      (by linarith : 0 ≤ s.lam)
    nlinarith [aux_sym_9569 (by omega : c ≤ c + 3), aux_sym_9569 (by omega : 3 ≤ c + 3)]
  have aux_sym_1323 := aux_sym_9569 (by omega : C₁ ≤ C₁ + C₂)
  have aux_sym_1492 := aux_sym_9569 (by omega : C₂ ≤ C₁ + C₂)
  have aux_sym_9057 : 3 * D + s.lam ^ C₁ + s.lam ^ C₂ + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by nlinarith
  obtain ⟨w₀, r₀, n₀, m₀⟩ := aux_sym_843 (fun v => B.g (aux_sym_1186 v) • z) R D B.I (nnrealDef_214 s.aux_sym_36 s.lam)
    (fun v => hz.g hA _)
    (hR.trans (aux_sym_9569 (by omega))) hD (by rwa [Lift.log_eq_lem_13 B hq hq']) (Lift.aux_le_lem_6638 (by linarith))
  obtain ⟨w₂, r₂, d₂, m₂⟩ := proj 𝒮 (aux_sym_9859 B.I) w₀ _ _ (fun p => aux_sym_5944 (p.1 : ℕ) (fun v => (aux_sym_1186 v : ℤ))
    (fun v => B.g (aux_sym_1186 v) • aux_sym_2814 p) 6 ⊞₂ nnrealDef_214 s.aux_sym_36 s.lam • finsetDef_215 (𝒮 p).W B.I) (of_finset_lem_335 B.I).1 r₀
    (by linarith) (by linarith)
  obtain ⟨w, r, d, m₃⟩ := proj 𝒮 B.X ((B.g 6)⁻¹ • w₂) _ _
    (fun p => (B.g 6)⁻¹ • aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B (aux_sym_2814 p))
    ⟨_, finset_lem_55 _ _⟩ (r₂.g hA _) (by linarith) (by linarith)
  have m₄ := co 𝒮 w₂ _ _ (fun p => aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B (aux_sym_2814 p)) r₂ (by linarith) (by linarith)
  have h_step_46514 := co 𝒮 (B.g 6 • w) _ _ (fun p => aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 s.aux_sym_36 s.lam) B (aux_sym_2814 p))) (r.g hA _)
    (by linarith) (by linarith)
  have aux_sym_6568 : ∀ (g : auxDef_4947) (u : A.M.F), aux_sym_2804 (g • u) = aux_sym_2804 u := fun g u => by
    rw [aux_sym_2804, aux_sym_2804, ← _root_.dist_smul g u 0, aux_sym_9332]
  have aux_sym_4257 : 3 * s.lam ^ (C₁ + C₂) ≤ s.lam ^ (C₁ + C₂ + 1) := by rw [pow_succ]; nlinarith
  refine ⟨w, r.mono (by nlinarith [pow_le_pow_left₀ (by norm_num) aux_sym_4050 2]) (by linarith), ?_, ?_, ?_⟩
  · exact (AuxNs355.dist_le_lem_261 ((aux_lem_5172 B.X).1.aux_sym_571 (aux_lem_5172 B.X).2) w
      (AuxNs5947.aux_lem_12094 B.X ((B.g 6)⁻¹ • w₂))).trans (d.trans (by linarith))
  · have := Lift.aux_le_lem_8409 (aux_sym_9859 B.I) w₀
    have := Lift.aux_le_lem_8409 B.X ((B.g 6)⁻¹ • w₂)
    simp only [Fin.sum_univ_three, aux_sym_6568, Lift.log_eq_lem_13 B hq hq'] at n₀ this
    unfold aux_sym_2804 at *
    linarith [dist_triangle w (aux_decl_921 B.X ((B.g 6)⁻¹ • w₂)) 0, dist_triangle w₂ (aux_decl_921 (aux_sym_9859 B.I) w₀) 0]
  · refine ((((m₀.aux_decl_400 m₂).aux_decl_400 m₃).aux_decl_400 m₄).aux_decl_400 h_step_46514).mono (by linarith)
      fun p ⟨⟨⟨⟨h₀', h₂⟩, h₃⟩, h₄⟩, h₅⟩ => ?_
    rw [← Lift.of_nnreal_lem_339 B hq hq' (prime p) _ (hfix p), AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250,
      AuxNs2966.eq_of_zmod_lem_85 _ (zmod_injective_lem (prime p)), AuxNs2966.eq_of_finset_lem_386] at h₂
    have := h₀' fun v => (𝒮 p).aux_decl_62 (B.g (aux_sym_1186 v) • aux_sym_2814 p)
    simp only [aux_eq_lem_8263, AuxNs2966.aux_eq_lem_13208, _root_.dist_smul, Fin.sum_univ_three] at this h₂ h₃ h₅
    rw [← _root_.dist_smul (B.g 6) (A.auxDef_6224 p.1 w), ← AuxNs2966.aux_eq_lem_13208, aux_eq_lem_10587, smul_inv_smul] at h₃
    dsimp only [Box.aux_sym_9640] at h₅ ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
