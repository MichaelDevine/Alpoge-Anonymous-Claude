import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasurePolyFilter
import Proofs.Measure.MeasureFilterDistLe10
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegralFilterEq
import Proofs.Measure.MeasureIntegrableIntegralDefs
import Proofs.Measure.MeasurableMeasureIntegrableEq11
import Proofs.Measure.MeasureIntegralTendstoEq3
import Proofs.Measure.MeasureFilterEnnrealLe3
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Measure.MeasureTendstoEventuallyLe5
import Proofs.Measure.MeasureIntegralNnreal
import Proofs.General.AuxLemmas511
import Proofs.Measure.MeasurableMeasureSubgroup

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477)

namespace AuxNs6246

structure AuxNs3481 (A : AuxStruct6) (n : ℕ) where
  V : Type
  R : Type
  fld_298 : Fintype V
  fld_386 : DecidableEq V
  aux_sym_618 : Fintype R
  fld_2466 : DecidableEq R
  Z : V → auxDef_263
  z : V → ℝ
  w : R → V → A.AuxStruct4
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] AuxNs3481.fld_298 AuxNs3481.fld_386 AuxNs3481.aux_sym_618 AuxNs3481.fld_2466

variable {A : AuxStruct6} {n : ℕ}

def auxDef_892 (K : aux_sym_190 A n) (s : AuxNs3481 A n) (p : aux_sym_4202 × (s.V → auxDef_263)) : Prop :=
  AuxNs6477 (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.aux_sym_8586 (Sum.elim s.Z p.2) (aux_sym_3491 s.w s.w) (aux_sym_3343 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    aux_sym_1573 K.S (aux_sym_3343 s.a s.a) 0 = √2 * aux_sym_1573 K.S s.a 0

open Classical in
def aux_sym_357 (K : aux_sym_190 A n) (s : AuxNs3481 A n) : aux_sym_4202 × (s.V → auxDef_263) :=
  if h : ∃ p, auxDef_892 K s p then h.choose else (1, s.Z)

theorem aux_lem_26416 {K : aux_sym_190 A n} {s : AuxNs3481 A n} (h : ∃ p, auxDef_892 K s p) :
    auxDef_892 K s (aux_sym_357 K s) := by
  unfold aux_sym_357
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : aux_sym_190 A n) (s : AuxNs3481 A n) : AuxNs3481 A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  fld_298 := inferInstance
  fld_386 := inferInstance
  aux_sym_618 := inferInstance
  fld_2466 := inferInstance
  Z := Sum.elim s.Z (aux_sym_357 K s).2
  z := Sum.elim s.z s.z
  w := aux_sym_3491 s.w s.w
  a := aux_sym_3343 s.a s.a
  y := s.y ⊞₂ (aux_sym_357 K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def aux_sym_8607 (K : aux_sym_190 A n) (s₀ : AuxNs3481 A n) : ℕ → AuxNs3481 A n
  | 0 => s₀
  | l + 1 => next K (aux_sym_8607 K s₀ l)

structure CardStruct3 (K : aux_sym_190 A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : AuxNs3481 A n) : Prop where
  aux_sym_662 : AuxNs6477 s.Z s.z 0
  size : ∀ α, K.aux_sym_10236 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.aux_sym_8586 s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.aux_sym_5656 60 + 1)
  aux_sym_4293 : s.c + 1 = 2 ^ (l + 1)
  gram : aux_sym_1573 K.S s.a 0 = √2 ^ l * g

theorem aux_sym_1341 {K : aux_sym_190 A n} (hK : K.AuxNs2514) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem aux_lem_30885 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (hD : AuxNs3774) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : AuxNs3481 A n} (hl : l < K.j₀) (I : CardStruct3 K N g l s) :
    CardStruct3 K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := aux_sym_1341 hK hl
    have h₂ := hK.aux_le_lem_7539 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.aux_sym_4293]
  obtain ⟨g', Z', h_step_36678, hrep, h_step_8739⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.aux_sym_662 I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := aux_lem_26416 ⟨(g', Z'), h_step_36678, hrep, h_step_8739⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.aux_sym_5656 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.aux_sym_4293]
  · change aux_sym_1573 K.S (aux_sym_3343 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem aux_le_lem_3196 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (hD : AuxNs3774) {N : ℕ} {g : ℝ} {s₀ : AuxNs3481 A n}
    (h₀ : CardStruct3 K N g 0 s₀) : ∀ l ≤ K.j₀, CardStruct3 K N g l (aux_sym_8607 K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => aux_lem_30885 hK hD hl (aux_le_lem_3196 hK hD h₀ l (Nat.le_of_succ_le hl))

theorem aux_le_lem_4329 {K : aux_sym_190 A n} (hK : K.AuxNs2514) (hM : AuxNs2823) (hB : AuxNs2765) (hR : distNnrealDef)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : AuxNs3481 A n} (hl : l ≤ K.j₀)
    (I : CardStruct3 K N g l s) :
    K.AuxNs1457 (K.Q ^ 43) s.y ∧ aux_sym_2804 s.y.aux_sym_2728 ≤ √2 ^ l * g + 2 ^ l * (2 * K.aux_sym_5656 60) := by
  have h₄ := aux_sym_1341 hK hl
  have h_step_9818 := hK.aux_le_lem_7539 (i := 42) (j := 43) (by norm_num)
  have h_step_45870 := hK.aux_le_lem_7539 (i := 42) (j := 59) (by norm_num)
  have h_step_13184 := hK.aux_le_lem_7539 (i := 57) (j := 60) (by norm_num)
  have h_step_45713 := I.aux_sym_4293
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have aux_sym_9871 := ((hB K hK).1 s.Z s.z 10 I.aux_sym_662 I.size hcard (by norm_num)).1
  have h_step_14260 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c aux_sym_9871 I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have aux_sym_3326 := hK.aux_le_lem_8983 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left aux_sym_3326 h2
  have h_step_1806 := I.err
  rw [I.gram] at h_step_14260
  linarith [(abs_sub_le_iff.1 h_step_14260).1]

end AuxNs6246

open AuxNs6246 in
theorem aux_lem_10707 : AuxNs6822 := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y h_step_36678 hsize hcard hrep
  let s₀ : AuxNs3481 A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.aux_sym_5656 60, 1⟩
  have h₀ : CardStruct3 K (K.Q ^ 15 * 2 ^ K.r) (aux_sym_1573 K.S a 0) 0 s₀ :=
    ⟨h_step_36678, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (aux_sym_8607 K s₀ l).y, fun l => (aux_sym_357 K (aux_sym_8607 K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact aux_le_lem_4329 hK hM hB hR le_rfl hl (aux_le_lem_3196 hK hD h₀ l hl)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 aux_sym_387)
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_4249 aux_sym_10020

private theorem aux_eq_lem_1875 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) : u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

private theorem aux_le_lem_4817 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (aux_sym_5270 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (aux_sym_3543 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have aux_sym_1427 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs aux_sym_5270
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have aux_sym_6643 : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg aux_sym_5270 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have aux_sym_8524 : k * e ≤ k := mul_le_of_le_one_right aux_sym_5270 e1
  have aux_sym_5187 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have h_step_29792 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem aux_lem_16101 : auxDef_8863 := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp aux_sym_5952 hδ hdist hb hX hY
  show (k : ℝ) * A.AuxNs3026 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 + (k : ℝ) ^ 2 / 2 + δ * (2 * aux_sym_2804 x.aux_sym_2728 + k))
  have hX' : -A.logDef_120 q Λ (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ X := hX
  have hY' : A.logDef_120 q Λ x ≤ Y := hY
  have h_step_33741 : Real.log q * dist p Λ ≤ J * (aux_sym_2804 x.aux_sym_2728 + δ) := hdist
  have hb' : Real.log q * (A.aux_sym_68 q).b x Λ + J * aux_sym_2804 x.aux_sym_2728 ^ 2 - δ * J * aux_sym_2804 x.aux_sym_2728 ≤
      Real.log q * (A.aux_sym_68 q).b x p := by
    rw [← aux_sym_2604]; exact hb
  have hI : A.AuxNs1526 ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) := (AuxStruct6.AuxNs1526.aux_sym_294 hT).smul _
  have hIR : aux_sym_10033.AuxNs2652 ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) R :=
    ((AuxNs1028.MeasureFilterNs27.aux_lem_7496 T).smul k).mono (by simpa using hk)
  have hind : A.logDef_120 q p ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) = -((k : ℝ) * A.AuxNs3026 q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have aux_sym_903 : A.logDef_120 q p (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤
      A.logDef_120 q p x + A.logDef_120 q p ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) R hp hR hx hI hxR hIR
  have hlip : |A.logDef_120 q p (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) - A.logDef_120 q Λ (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T)| ≤
      Real.log q * (aux_sym_2804 (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728 * dist p Λ) :=
    (hB.aux_sym_10973 q p Λ hp hΛ).2.1 _
  have h_step_42919 := (abs_le.1 hlip).1
  have hxp : A.logDef_120 q p x = A.logDef_120 q Λ x + Real.log q * ((A.aux_sym_68 q).b x Λ - (A.aux_sym_68 q).b x p) := by
    unfold AuxStruct6.logDef_120; ring
  have e1 : aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ 1 := by
    have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
    have aux_sym_7862 := (AuxNs1028.MeasureFilterNs27.aux_lem_7496 (M := A.M) T).aux_sym_7862.aux_sym_9458
        (Nat.cast_nonneg _) hm.le
    exact (aux_sym_6440.aux_le_lem_2853 hm _).trans (by simpa using aux_sym_7862)
  have hV : (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728 = x.aux_sym_2728 ⊞₂ (k : ℝ≥0) • (aux_sym_6440.aux_sym_294 T).aux_sym_2728 := by
    rw [← aux_eq_lem_1875, aux_sym_6440.eq_of_nnreal_lem_268]
  have aux_sym_3543 : aux_sym_2804 (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728 ^ 2 =
      aux_sym_2804 x.aux_sym_2728 ^ 2 + (k : ℝ) ^ 2 * aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ^ 2 + 2 *
              ((k : ℝ) * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728) := by
    rw [hV, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 x.aux_sym_2728, NNReal.coe_natCast, mul_pow]
  have hcs : aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 ≤ aux_sym_2804 x.aux_sym_2728 * aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 :=
    (le_abs_self _).trans ((aux_le_lem_2748 _ _).trans_eq (mul_comm _ _))
  set a := aux_sym_2804 x.aux_sym_2728
  set v := aux_sym_2804 (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728
  set e := aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728
  set s := aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728
  have a0 : 0 ≤ a := aux_sym_6881 _
  have v0 : 0 ≤ v := aux_sym_6881 _
  have e0 : 0 ≤ e := aux_sym_6881 _
  have aux_sym_5270 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := aux_le_lem_4817 a0 v0 e0 e1 aux_sym_5270 hδ aux_sym_3543 (by rw [mul_comm]; exact hcs)
  have h_step_32695 := mul_le_mul_of_nonneg_left key aux_sym_5952
  have h_step_37899 := mul_le_mul_of_nonneg_left h_step_33741 v0
  have h_step_55359 : A.logDef_120 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have h_step_29619 : -A.logDef_120 q p (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ X + v * (J * (a + δ)) := by linarith
  have h_step_17488 : (k : ℝ) * A.AuxNs3026 q p T ≤
      A.logDef_120 q p x - A.logDef_120 q p (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) + C * R * Real.log (2 * R) := by
        linarith
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 aux_sym_387)
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem aux_eq_lem_7804 {A : AuxStruct6} (g : aux_sym_4202) (T : A.M.Sub Unit) :
    A.toAuxStruct53.aux_sym_192 g (aux_sym_6440.aux_sym_294 T) = aux_sym_6440.aux_sym_294 (A.aux_decl_657 g T) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [A.toAuxStruct53.aux_sym_4406]
  simp only [aux_sym_6440.aux_sym_4019]
  split_ifs <;> simp [AuxStruct6.aux_decl_657]

private theorem aux_eq_lem_11134 {A : AuxStruct6} (g : aux_sym_4202) (y : A.M.F) :
    A.toAuxStruct53.aux_sym_192 g y.aux_sym_2728 = (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 := by
  show A.toAuxStruct53.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181)) =
    (A.toAuxStruct53.aux_sym_192 g y).aux_sym_366 (-(A.toAuxStruct53.aux_sym_192 g y).aux_sym_181)
  rw [A.toAuxStruct53.aux_eq_lem_2644, A.toAuxStruct53.aux_eq_lem_14757]

private theorem aux_eq_lem_15954 {A : AuxStruct6} (g : aux_sym_4202) (S : A.M.Sub Unit) : A.aux_decl_657 g (A.aux_decl_657 g⁻¹ S) = S := by
  simp only [AuxStruct6.aux_decl_657]
  rw [← A.aux_sym_47.mul g g⁻¹ Unit S, mul_inv_cancel, A.aux_sym_47.one]

theorem aux_lem_18784 : auxDef_11262 := by
  intro A C J c aux_sym_1384 eL eg q Λ p g x x' S K aux_sym_8248 hS hK hp aux_sym_5952 hc hx' hU hL hg
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have aux_sym_10652 : A.aux_decl_657 g (A.aux_decl_657 g⁻¹ S) = S := aux_eq_lem_15954 g S
  have h_step_31219 : A.AuxNs457 (A.aux_decl_657 g⁻¹ S) := hS.aux_sym_47 g⁻¹
  have aux_sym_8421 := (aux_sym_8248.aux_sym_9525 q p S K hS hK).2
  have h_step_13797 := hU (S ⊔ K) (Or.inl rfl)
  have h_step_50460 := hU (S ⊓ K) (Or.inr rfl)
  have h_step_55577 := hL K
  have h_step_52725 := hL (A.aux_decl_657 g⁻¹ S)
  have h_step_23497 := (aux_sym_8248.inv q g p).1 _ h_step_31219
  have h_step_6515 := (aux_sym_8248.inv q g Λ).1 _ h_step_31219
  rw [aux_sym_10652] at h_step_23497 h_step_6515
  have hgp : (A.aux_sym_68 q).aux_sym_10069 (g • p) = 0 := by rw [(A.aux_eq_lem_12039 q g p).1]; exact hp
  have t2 := (aux_sym_8248.aux_sym_10973 q (g • p) p hgp hp).1 S
  have h_step_41731 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 = aux_sym_6129 (aux_sym_6440.aux_sym_294 T) x - val T * x.aux_sym_181 :=
      fun T => by
    rw [aux_sym_6440.aux_eq_lem_6867 hm, aux_sym_6440.aux_eq_lem_8348]
  have h_step_29712 : aux_sym_6129 (aux_sym_6440.aux_sym_294 (A.aux_decl_657 g⁻¹ S)).aux_sym_2728 x.aux_sym_2728 = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (g • x) - val S * x.aux_sym_181 := by
    rw [← A.toAuxStruct53.aux_eq_lem_13580 g, aux_eq_lem_11134, aux_eq_lem_11134, aux_eq_lem_7804, aux_sym_10652, aux_sym_6440.aux_eq_lem_6867 hm,
        aux_sym_6440.aux_eq_lem_8348,
      A.toAuxStruct53.aux_eq_lem_14757]
    rfl
  have aux_sym_6393 := aux_sym_6440.aux_le_lem_5400 (le_sup_right : K ≤ S ⊔ K) hc
  have aux_sym_6622 := aux_sym_6440.aux_le_lem_8477 (inf_le_left : S ⊓ K ≤ S) hx'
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
  have hrel := AuxStruct315.aux_eq_lem_12754 S K
  have hB : aux_sym_6129 (aux_sym_6440.aux_sym_294 (S ⊔ K)).aux_sym_2728 x.aux_sym_2728 + aux_sym_6129 (aux_sym_6440.aux_sym_294 (S ⊓ K)).aux_sym_2728 x.aux_sym_2728 - aux_sym_6129
      (aux_sym_6440.aux_sym_294 K).aux_sym_2728 x.aux_sym_2728 -
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (A.aux_decl_657 g⁻¹ S)).aux_sym_2728 x.aux_sym_2728 ≤
               c * AuxStruct315.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, h_step_29712, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB aux_sym_5952
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 AuxNs6477 AuxNs1531)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_sym_5486 {β : Type} [Fintype β] {V : β → auxDef_263} {w : β → ℝ} {I : Finset aux_sym_247}
    (h : AuxNs1531 V w I) : AuxNs6477 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, eq_zero_of_measure_lem_2])⟩

private theorem aux_le_lem_2852 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.aux_sym_10236 ≤ z α) (l : σ × K.C) : K.aux_sym_10236 ≤ K.aux_decl_311 z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ finsetCardDef K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.aux_sym_9445.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem aux_lem_29682 : auxDef_685 := by
  intro aux_sym_9492 aux_sym_9976 aux_sym_8396 aux_sym_5050 A n ι _ _ K dep τ h_step_33362 h_step_19888
  obtain ⟨aux_sym_488, -, -, -, -, -, -, aux_sym_1449, aux_sym_1328, -⟩ := aux_sym_5167.E.aux_lem_24737
  have aux_sym_8186 := aux_sym_9492 K dep τ h_step_33362.num h_step_19888
  obtain ⟨h_step_27968, I₁, -, h_step_5869⟩ := aux_sym_1449 (∅ : Finset aux_sym_247) (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inl))
  obtain ⟨h_step_39115, I₂, hdisj, h_step_45425⟩ := aux_sym_1449 I₁ (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inr))
  have h_step_8158 := aux_sym_1328 h_step_27968 (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inl)) 0 0 h_step_39115 (fun _ _ => 0)
    (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ h_step_45425 hdisj (by intro b x y h; rfl) h_step_5869.1
    (aux_sym_5486 h_step_5869) (fun _ => le_rfl) (by simp [aux_sym_4249.aux_sym_1256.aux_sym_297])
  set Z : aux_sym_6119 K dep × K.C → auxDef_263 := Sum.elim h_step_27968 h_step_39115 ∘ Equiv.sumProdDistrib _ _ _ with aux_sym_5944
  have h_step_36678 : AuxNs6477 Z (K.aux_decl_311 (aux_decl_53 K dep)) 0 := by
    have := aux_sym_488 _ _ _ h_step_8158 (Equiv.sumProdDistrib (aux_sym_404 K dep) (AuxStruct196 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [aux_sym_5944]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have h_step_52002 : AuxNs6477 (Z ∘ Prod.map Sum.inl id) (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inl)) 0 :=
    aux_sym_488 _ _ _ h_step_36678 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have h_step_2228 : AuxNs6477 (Z ∘ Prod.map (aux_sym_363 K dep τ) id) (K.aux_decl_311 (aux_decl_53 K dep ∘ aux_sym_363 K dep τ)) 0 :=
    aux_sym_488 _ _ _ h_step_36678 ⟨Prod.map (aux_sym_363 K dep τ) id, aux_sym_8186.aux_sym_11033.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := aux_sym_9976 K h_step_33362 (Z ∘ Prod.map Sum.inl id) (aux_decl_53 K dep ∘ Sum.inl) (aux_sym_10625 K dep τ)
    h_step_52002 (fun x => (aux_sym_8186.size (.inl x)).1) aux_sym_8186.card.2.1 aux_sym_8186.sum.1
  obtain ⟨yp, h_step_10209, hyp, -⟩ := aux_sym_9976 K h_step_33362 Z (aux_decl_53 K dep) (aux_sym_7430 K dep τ) h_step_36678
    (fun x => (aux_sym_8186.size x).1) aux_sym_8186.card.1 aux_sym_8186.sum.2.1
  have h_step_21661 : ∀ α : AuxStruct196 dep, K.AuxNs32 (AuxNs75.int α) ((aux_decl_53 K dep ∘ aux_sym_363 K dep τ) α) := fun α => by
    rw [← aux_sym_8186.kind.2 α]
    exact (aux_sym_8186.size _).1
  choose Θ hΘ using fun ω => aux_sym_9976 K h_step_33362 (Z ∘ Prod.map (aux_sym_363 K dep τ) id) (aux_decl_53 K dep ∘ aux_sym_363 K dep τ)
    (aux_sym_5344 K dep τ ω) h_step_2228 h_step_21661 aux_sym_8186.card.2.2 (aux_sym_8186.sum.2.2 ω)
  have ha0 : ∀ x : aux_sym_6119 K dep × Fin n, x.1 ∉ Set.range Sum.inl → aux_decl_275 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have h_step_34729 : K.aux_sym_8586 Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ) y₀ (K.aux_sym_5656 60) 100 1 :=
    aux_sym_8396 K h_step_33362.num Sum.inl Z _ _ _ _ _ _ h_step_36678.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (aux_sym_6119 K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ aux_sym_8186.card.1
  obtain ⟨U, h, hU⟩ := aux_sym_5050 K h_step_33362.num Z (K.aux_decl_311 (aux_decl_53 K dep)) (K.aux_sym_6674 _) (aux_decl_275 K dep τ) y₀ h_step_36678
    (aux_le_lem_2852 h_step_33362.num fun x => (aux_sym_8186.size x).2) hcard h_step_34729
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    aux_sym_9193 := hdisj
    fld_878 := fun x c => h_step_5869.1 (x, c)
    fld_2982 := fun x c => h_step_45425.1 (x, c)
    aux_sym_662 := h_step_36678
    fld_1525 := h_step_2228
    aux_sym_4390 := hy₀
    fld_1797 := h_step_34729
    aux_sym_4476 := ⟨h_step_10209, hyp⟩
    fld_2 := fun ω => (hΘ ω).2.1
    fld_2411 := fun ω => aux_sym_8396 K h_step_33362.num (aux_sym_363 K dep τ) Z _ _ _ _ _ _ h_step_36678.1 aux_sym_8186.aux_sym_11033
      aux_sym_8186.kind.2 (aux_sym_8186.fld_2426 ω).1 (aux_sym_8186.fld_2426 ω).2 (hΘ ω).2.1
    aux_sym_5050 := hU }⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
