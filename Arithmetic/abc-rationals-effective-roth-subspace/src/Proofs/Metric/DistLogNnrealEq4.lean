import Proofs.Metric.TraceDistExpDefs
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasurePolyFilter
import Proofs.Measure.MeasureFilterDistLe10
import Proofs.Measure.MeasureTendstoEventuallyLe5
import Proofs.Measure.MeasureIntegralNnreal
import Proofs.Prime.PrimeCoprimeLogEq
import Proofs.Measure.MeasureIntegrableIntegralDefs
import Proofs.Measure.MeasurableMeasureIntegrableEq11
import Proofs.Measure.MeasureIntegralTendstoEq3
import Proofs.Measure.MeasureFilterEnnrealLe3
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.General.AuxLemmas1317

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem aux_eq_lem_4237 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) : u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433,
    aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

private theorem aux_le_lem_4817 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e)
    (e1 : e ≤ 1) (aux_sym_5270 : 0 ≤ k) (δ0 : 0 ≤ δ) (aux_sym_3543 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s))
    (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have aux_sym_6589 : v ≤ a + k * e := by nlinarith [mul_nonneg aux_sym_5270 e0, mul_le_mul_of_nonneg_left hcs aux_sym_5270]
  have aux_sym_8524 : k * e ≤ k := mul_le_of_le_one_right aux_sym_5270 e1
  have aux_sym_5187 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_step_29792 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem log_le_of_dist_nnreal_lem {A : aux_sym_279} (d : AuxNs273 A) {C J δ X Y : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {x : A.M.F} {T : A.M.Sub Unit} {R k : ℕ} (hC : d.logDef_47 C) (hR : 1 ≤ R)
    (hk : k ≤ R) (hx : A.AuxNs1526 x) (hxR : aux_sym_10033.AuxNs2652 x R) (hT : A.AuxNs457 T)
    (hΛ : (A.pl q).aux_sym_10069 Λ = 0) (hp : (A.pl q).aux_sym_10069 p = 0) (aux_sym_5952 : 0 ≤ J) (hδ : 0 ≤ δ)
    (hdist : Real.log (q : ℕ) * dist p Λ ≤ J * (aux_sym_2804 x.aux_sym_2728 + δ))
    (h_step_45986 : Real.log (q : ℕ) * (A.pl q).b x Λ + J * aux_sym_6129 x.aux_sym_2728 x.aux_sym_2728 - δ * J * aux_sym_2804 x.aux_sym_2728 ≤
      Real.log (q : ℕ) * (A.pl q).b x p)
    (hX : -AuxNs4466.logDef_98 d q Λ (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ X) (hY :
        AuxNs4466.logDef_98 d q Λ x ≤ Y) :
    k * AuxNs4466.auxDef_9464 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
      J * (k * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 + (k : ℝ) ^ 2 / 2 + δ * (2 * aux_sym_2804 x.aux_sym_2728 + k)) := by
  rw [aux_sym_2604] at h_step_45986
  set V := x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T
  have hIR : aux_sym_10033.AuxNs2652 ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) R :=
    ((AuxNs1028.MeasureFilterNs27.aux_lem_7496 T).smul k).mono (by simpa using hk)
  have aux_sym_903 := (AuxNs4466.aux_lem_27171.aux_sym_5842 A d q p hp).2 C x _ R hC hR hx ((aux_sym_279.AuxNs1526.aux_sym_294
      hT).smul _) hxR hIR
  rw [(AuxNs4466.aux_lem_27171.aux_sym_5842 A d q p hp).1 T (k : ℝ≥0), NNReal.coe_natCast] at aux_sym_903
  have hlip := (abs_le.1 ((AuxNs4466.aux_lem_27171.lipschitz A d q p Λ hp hΛ).2.1 V)).1
  have hxp : AuxNs4466.logDef_98 d q p x = AuxNs4466.logDef_98 d q Λ x + Real.log q * ((A.pl
      q).b x Λ - (A.pl q).b x p) := by
    unfold AuxNs4466.logDef_98; ring
  have e1 : aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ 1 := by
    simpa using AuxNs2728.aux_le_lem_2853 (AuxNs1028.MeasureFilterNs27.aux_lem_7496 (M := A.M) T)
  have aux_sym_3543 : aux_sym_2804 V.aux_sym_2728 ^ 2 = aux_sym_2804 x.aux_sym_2728 ^ 2 + (k : ℝ) ^ 2 * aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ^ 2 +
      2 * ((k : ℝ) * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728) := by
    rw [← aux_eq_lem_4237, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 x.aux_sym_2728,
      NNReal.coe_natCast, mul_pow]
  have hcs : aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 ≤ aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 * aux_sym_2804 x.aux_sym_2728 :=
    (le_abs_self _).trans (aux_le_lem_2748 _ _)
  have key := mul_le_mul_of_nonneg_left (aux_le_lem_4817 (aux_sym_6881 _)
    (aux_sym_6881 _) e1 (Nat.cast_nonneg k) hδ aux_sym_3543 hcs) aux_sym_5952
  have h_step_37899 := mul_le_mul_of_nonneg_left hdist (aux_sym_6881 V.aux_sym_2728)
  linarith

private theorem aux_eq_lem_1137 {A : aux_sym_279} (g : aux_sym_4202) (T : A.M.Sub Unit) :
    A.toAuxStruct53.aux_sym_192 g (aux_sym_6440.aux_sym_294 T) = aux_sym_6440.aux_sym_294 (AuxNs4466.auxDef_12378 A g T) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [A.toAuxStruct53.aux_sym_4406]
  simp only [aux_sym_6440.aux_sym_4019]
  split_ifs <;> simp [AuxNs4466.auxDef_12378]

private theorem aux_eq_lem_4010 {A : aux_sym_279} (g : aux_sym_4202) (y : A.M.F) :
    A.toAuxStruct53.aux_sym_192 g y.aux_sym_2728 = (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 := by
  change A.toAuxStruct53.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181)) =
    (A.toAuxStruct53.aux_sym_192 g y).aux_sym_366 (-(A.toAuxStruct53.aux_sym_192 g y).aux_sym_181)
  rw [A.toAuxStruct53.aux_eq_lem_2644, A.toAuxStruct53.aux_eq_lem_14757]

private theorem aux_eq_lem_15954 {A : aux_sym_279} (g : aux_sym_4202) (S : A.M.Sub Unit) :
    AuxNs4466.auxDef_12378 A g (AuxNs4466.auxDef_12378 A g⁻¹ S) = S := by
  simp only [AuxNs4466.auxDef_12378]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem aux_le_lem_4832 {A : aux_sym_279} (d : AuxNs273 A) {J c aux_sym_1384 eL eg : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {g : aux_sym_4202} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.AuxNs457 S) (hK : A.AuxNs457 K)
    (hp : (A.pl q).aux_sym_10069 p = 0) (aux_sym_5952 : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K) (h_step_15048 : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → AuxNs4466.auxDef_9464 d q p T ≤ J * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728
        + aux_sym_1384)
    (hL : ∀ T, AuxNs4466.auxDef_9464 d q Λ T + J * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 - eL ≤
        AuxNs4466.auxDef_9464 d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    AuxNs4466.logDef_102 A q S K ≤ J * c * AuxStruct315.rel S K - AuxNs4466.auxDef_9464 d q (g • Λ) S -
        AuxNs4466.auxDef_9464 d q Λ K + 4 + 2 * aux_sym_1384 +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have aux_sym_10652 := aux_eq_lem_15954 g S
  have hS' : A.AuxNs457 (AuxNs4466.auxDef_12378 A g⁻¹ S) := hS.aux_sym_47 g⁻¹
  have hsup := (AuxNs4466.aux_lem_27171.fld_2569 A d q p S K hS hK).2
  have h_step_23497 := (AuxNs4466.aux_lem_27171.aux_sym_1397 A d q g p).2.1 _ hS'
  have h_step_6515 := (AuxNs4466.aux_lem_27171.aux_sym_1397 A d q g Λ).2.1 _ hS'
  rw [aux_sym_10652] at h_step_23497 h_step_6515
  have hgp : (A.pl q).aux_sym_10069 (g • p) = 0 := by rw [(A.aux_eq_lem_12039 q g p).1]; exact hp
  have t2 := (abs_le.1 ((AuxNs4466.aux_lem_27171.lipschitz A d q (g • p) p hgp hp).1 S)).2
  have e1 (T : A.M.Sub Unit) : aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 = aux_sym_6129 (aux_sym_6440.aux_sym_294 T) x - val T * x.aux_sym_181 := by
    rw [aux_sym_6440.aux_eq_lem_6867 hm, aux_sym_6440.aux_eq_lem_8348]
  have aux_sym_5370 : aux_sym_6129 (aux_sym_6440.aux_sym_294 (AuxNs4466.auxDef_12378 A g⁻¹ S)).aux_sym_2728 x.aux_sym_2728 = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (g • x) - val S
      * x.aux_sym_181 := by
    rw [← A.toAuxStruct53.aux_eq_lem_13580 g, aux_eq_lem_4010, aux_eq_lem_4010, aux_eq_lem_1137, aux_sym_10652, aux_sym_6440.aux_eq_lem_6867 hm, aux_sym_6440.aux_eq_lem_8348,
      A.toAuxStruct53.aux_eq_lem_14757]
    rfl
  have aux_sym_6393 := aux_sym_6440.aux_le_lem_5400 (le_sup_right : K ≤ S ⊔ K) hSK
  have aux_sym_6622 := aux_sym_6440.aux_le_lem_8477 (inf_le_left : S ⊓ K ≤ S) h_step_15048
  have n1 := dist_le_lem_5 (aux_sym_6440.aux_sym_294 S) x' x
  have aux_sym_6544 := dist_le_lem_5 (aux_sym_6440.aux_sym_294 (S ⊓ K)) x x'
  have aux_sym_1186 := dist_le_lem_5 (aux_sym_6440.aux_sym_294 S) x (g • x)
  have aux_sym_8407 := aux_sym_4249.aux_sym_1256.AuxNs6519.aux_le_lem_3759 hm S
  have aux_sym_6691 := aux_sym_4249.aux_sym_1256.AuxNs6519.aux_le_lem_3759 hm (S ⊓ K)
  have d1 : aux_sym_2804 (aux_sym_6440.aux_sym_294 S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg aux_sym_8407
  have d2 : aux_sym_2804 (aux_sym_6440.aux_sym_294 (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg aux_sym_6691
  have d3 : aux_sym_2804 (aux_sym_6440.aux_sym_294 S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg aux_sym_8407
  have aux_sym_3024 : val (S ⊔ K) * x.aux_sym_181 + val (S ⊓ K) * x.aux_sym_181 = val S * x.aux_sym_181 + val K * x.aux_sym_181 := by
    rw [← add_mul, ← add_mul, AuxStruct315.aux_sym_4634]
  have hB : aux_sym_6129 (aux_sym_6440.aux_sym_294 (S ⊔ K)).aux_sym_2728 x.aux_sym_2728 + aux_sym_6129 (aux_sym_6440.aux_sym_294 (S ⊓ K)).aux_sym_2728 x.aux_sym_2728 -
      aux_sym_6129 (aux_sym_6440.aux_sym_294 K).aux_sym_2728 x.aux_sym_2728 - aux_sym_6129 (aux_sym_6440.aux_sym_294 (AuxNs4466.auxDef_12378 A g⁻¹ S)).aux_sym_2728 x.aux_sym_2728 ≤
      c * AuxStruct315.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, aux_sym_5370, AuxStruct315.aux_eq_lem_12754 S K]
    linarith
  linarith [mul_le_mul_of_nonneg_left hB aux_sym_5952, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (AuxNs4466.auxDef_12378 A g⁻¹ S)]

end aux_sym_4781.AuxStruct286
