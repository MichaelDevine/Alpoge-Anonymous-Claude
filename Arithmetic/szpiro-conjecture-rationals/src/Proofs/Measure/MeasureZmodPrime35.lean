module

public import Proofs.Measure.MeasureZmodEventuallyDefs2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

section Defs
variable {K : Type} [Field K] {W : AuxStruct53 K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (aux_sym_1797 → ZMod q) → W.M.F)

def aux_sym_10153 (X : aux_sym_1797 → ZMod q) (E : aux_sym_1797 → ZMod P) : W.M.F := ρ • yo (aux_sym_76 X fun ω => -aux_sym_1850 E ω) ⊞₂ l • aux_sym_9505 W X
open Classical in
def auxDef_9476 (E : aux_sym_1797 → ZMod P) : W.M.F :=
  if h : ∃ X : aux_sym_1797 → ZMod q, AuxNs2909 (aux_sym_352 X E) then aux_decl_921 E (aux_sym_10153 l ρ yo h.choose E) else 0

variable {yo} (hy : Eqv yo) {X : aux_sym_1797 → ZMod q} {E : aux_sym_1797 → ZMod P}
theorem aux_lem_4598 (hu : AuxNs2909 (aux_sym_352 X E)) : AuxNs2909 (aux_sym_76 X fun ω => -aux_sym_1850 E ω) :=
  let ⟨hX, _, hi⟩ := aux_sym_3104.1 hu
  (of_zmod_lem_109 hX hi (by aux_lem_18450)).1
include hy
theorem aux_eq_lem_10857 (hu : AuxNs2909 (aux_sym_352 X E)) (g : auxDef_4947) : g • aux_sym_10153 l ρ yo X E = aux_sym_10153 l ρ yo (aux_decl_574 g X) (aux_decl_574 g E) := by
  rw [aux_sym_10153, aux_sym_5795, smul_comm, hy g _ (aux_lem_4598 hu), smul_comm, aux_sym_7913 g (aux_sym_3104.1 hu).1.1]
  rfl
theorem aux_lem_20144 (hu : AuxNs2909 (aux_sym_352 X E)) : aux_sym_34 (aux_sym_352 X E) (aux_sym_10153 l ρ yo X E) :=
  aux_sym_459 (of_nnreal_lem_320 hy (aux_lem_4598 hu) (by aux_lem_18450) ρ) (of_nnreal_lem_320 aux_lem_13833 (aux_sym_3104.1 hu).1 (aux_sym_10186 _ _) l)
theorem aux_eq_lem_5361 (hu : AuxNs2909 (aux_sym_352 X E)) : auxDef_9476 l ρ yo E = aux_decl_921 E (aux_sym_10153 l ρ yo X E) := by
  have ex : ∃ X : aux_sym_1797 → ZMod q, AuxNs2909 (aux_sym_352 X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (aux_lem_22646 ex.choose_spec hu)
  have aux_sym_3776 : aux_decl_574 g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have aux_sym_3303 : aux_decl_574 g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [auxDef_9476, dite_eq_left ex, ← aux_lem_12094 E _ g aux_sym_3303, aux_eq_lem_10587, aux_eq_lem_10857 l ρ hy ex.choose_spec, aux_sym_3776, aux_sym_3303]
theorem zmod_lem_102 : Eqv (auxDef_9476 l ρ yo : (aux_sym_1797 → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := aux_lem_9289 (ZMod q) hE.1
  have hu := aux_lem_10183 hX hE hi
  rw [aux_eq_lem_5361 l ρ hy hu, aux_eq_lem_10587, aux_eq_lem_10857 l ρ hy hu, aux_eq_lem_5361 l ρ hy (X := aux_decl_574 g X) (E := aux_decl_574 g E) (hu.aux_decl_574 g)]
theorem aux_eq_lem_15502 [W.IsDense] {Γ : Type} {Z : aux_sym_1797 → Γ} (hu : AuxNs2909 (aux_sym_352 X E)) (hi : Indep Z (aux_sym_352 X E)) {a : W.M.F}
    (hN : AuxNs3846 a) (ha : aux_sym_34 Z a) : a ⊞₂ auxDef_9476 l ρ yo E = aux_decl_921 (aux_sym_352 Z E) (a ⊞₂ aux_sym_10153 l ρ yo X E) := by
  rw [aux_eq_lem_11515 hi (aux_sym_2975 _ _) hN ha (aux_lem_20144 l ρ hy hu), aux_eq_lem_5361 l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : AuxStruct14 W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (aux_sym_1797 → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : AuxNs2375 T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem dist_le_of_zmod_lem_22 {Δ : Type} {X : aux_sym_1797 → ZMod q} {A : aux_sym_1797 → Δ} {V : aux_sym_1797 → ℤ} {E : aux_sym_1797 → ZMod (p ^ n)} (hX : AuxNs2909 X)
    (hi : Indep X A) (hV : auxDef_10189 V A) (hE : auxDef_10189 E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (aux_sym_76 X fun ω => V ω - aux_sym_1850 E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (aux_lem_22720 hi fun ω ω' e => by simp only [aux_sym_1850, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, zmod_eq_lem_6, sub_self]
  · have h₁ := le_of_zmod_lem_53 E ω
    have h₂ : (aux_sym_1850 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast le_of_zmod_lem_32 E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
theorem zmod_lem_13 : distDef_23 (ρ * δ) (auxDef_9476 l ρ yo : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F) fun E => l • aux_sym_9505 W E := fun E E₀ hu => by
  obtain ⟨aux_sym_1326, h_step_26637, h_step_38355⟩ := aux_sym_3104.1 hu
  obtain ⟨X, h_step_15480, iX⟩ := aux_lem_9289 (ZMod q) hu.1
  obtain ⟨h_step_31261, h_step_28884⟩ := of_zmod_lem_109 (V := aux_sym_1850 E₀) h_step_15480 iX (by aux_lem_18450)
  obtain ⟨h_step_8013, h_step_47024⟩ := shift aux_sym_1326 h_step_38355 (aux_lem_22342 E₀)
  obtain ⟨h_step_22887, aux_sym_10936⟩ := of_zmod_lem_109 (V := fun ω => -aux_sym_1850 E ω) h_step_15480 iX (by aux_lem_18450)
  set E' := fun ω => E ω + E₀ ω with h_step_42058
  have i₀ : Indep E₀ (aux_sym_352 X E) := aux_lem_9066 iX h_step_38355
  have h_step_40713 : Indep (aux_sym_76 X (aux_sym_1850 E₀)) (aux_sym_352 E' E₀) := aux_lem_22720 h_step_28884 (by rw [h_step_42058]; aux_lem_18450)
  have i₁ : Indep E₀ (aux_sym_352 (aux_sym_76 X (aux_sym_1850 E₀)) E') := aux_lem_9066 h_step_40713 h_step_47024
  have p₀ := aux_lem_10183 h_step_15480 aux_sym_1326 (aux_lem_22720 iX (aux_sym_10186 _ _))
  have p₁ := aux_lem_10183 h_step_31261 h_step_8013 (aux_lem_22720 h_step_40713 (aux_sym_10186 _ _))
  have h_step_46425 := (aux_lem_13361 (W := W) h_step_26637.1).smul l
  have aux_sym_5389 : aux_sym_34 E₀ (l • aux_sym_9505 W E₀) := of_nnreal_lem_478 (aux_sym_9660 h_step_26637.1) l
  have part : auxDef_10189 (aux_sym_352 E₀ E') (aux_sym_352 E₀ E) ∧ auxDef_10189 (aux_sym_352 E₀ E) (aux_sym_352 E₀ E') := by
    refine ⟨by rw [h_step_42058]; aux_lem_18450, fun ω ω' e => ?_⟩
    simp only [aux_sym_352, Prod.mk.injEq, h_step_42058] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [aux_sym_7494 _ (l • aux_sym_9505 W E₀), aux_sym_7494 _ (l • aux_sym_9505 W E₀), aux_eq_lem_15502 l ρ hy p₁ i₁ h_step_46425 aux_sym_5389, aux_eq_lem_15502 l ρ hy p₀ i₀ h_step_46425 aux_sym_5389,
    aux_eq_lem_9214 part.1 part.2]
  refine (dist_le_lem_83 _ _ _).trans ?_
  have merge : ∀ {Y : aux_sym_1797 → ZMod q} {L : aux_sym_1797 → ZMod (p ^ n)}, AuxNs2909 (aux_sym_352 Y L) → Indep E₀ (aux_sym_352 Y L) →
      l • aux_sym_9505 W E₀ ⊞₂ aux_sym_10153 l ρ yo Y L = ρ • yo (aux_sym_76 Y fun ω => -aux_sym_1850 L ω) ⊞₂ l • aux_sym_9505 W (aux_sym_352 E₀ Y) := fun {Y L} hY hi => by
    rw [aux_sym_10153, aux_eq_lem_14527 hi h_step_46425 aux_sym_5389 (of_nnreal_lem_320 hy (aux_lem_4598 hY) (by aux_lem_18450) ρ)
      (of_nnreal_lem_320 aux_lem_13833 (aux_sym_3104.1 hY).1 (aux_sym_10186 _ _) l), (aux_sym_9780 (aux_lem_22720 hi (aux_sym_10186 _ _))).1,
      aux_sym_7451]
  have aux_sym_1626 : aux_sym_9505 W (aux_sym_352 E₀ (aux_sym_76 X (aux_sym_1850 E₀))) = aux_sym_9505 W (aux_sym_352 E₀ X) := by
    refine aux_eq_lem_12077 (by aux_lem_18450) fun ω ω' e => ?_
    simp only [aux_sym_352, Prod.mk.injEq, aux_sym_76, aux_sym_1850] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, aux_sym_1626]
  refine (dist_lem_17 _ _ _).trans ?_
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := dist_le_of_zmod_lem_22 hj hP hm (V := fun ω => aux_sym_1850 E ω + aux_sym_1850 E₀ ω) (E := E') h_step_22887 aux_sym_10936 (by aux_lem_18450) (by rw [h_step_42058]; aux_lem_18450)
    (fun ω => by simp [zmod_eq_lem_6, h_step_42058]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (aux_sym_1850 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast le_of_zmod_lem_32 E ω
      have h₂ : (aux_sym_1850 E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast le_of_zmod_lem_32 E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [le_of_zmod_lem_53 E ω, le_of_zmod_lem_53 E₀ ω]
  convert carry using 3
  funext ω
  simp only [aux_sym_76]
  push_cast
  ring

theorem dist_le_of_zmod_lem_17 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hu : AuxNs2909 (aux_sym_352 E E')) :
    dist (ρ • aux_sym_11024 η lam • T.G j E' ⊞₂ auxDef_9476 l ρ yo (aux_decl_292 E E' p)) (ρ • aux_sym_11024 η lam • T.G j E' ⊞₂ auxDef_9476 l ρ yo E) ≤
      2 * (ρ * δ) := by
  obtain ⟨aux_sym_1326, h_step_8013, h_step_38355⟩ := aux_sym_3104.1 hu
  obtain ⟨X, h_step_15480, iX⟩ := aux_lem_9289 (ZMod q) hu.1
  have fL : auxDef_10189 (aux_decl_292 E E' p) (aux_sym_352 E E') := by unfold aux_decl_292; aux_lem_18450
  obtain ⟨h_step_54936, iL⟩ : AuxNs2909 (aux_decl_292 E E' p) ∧ Indep (aux_decl_292 E E' p) E' := shift aux_sym_1326 h_step_38355 (by aux_lem_18450)
  have i₀ : Indep E' (aux_sym_352 X E) := aux_lem_9066 iX h_step_38355
  have i₁ : Indep E' (aux_sym_352 X (aux_decl_292 E E' p)) := aux_lem_9066 (aux_lem_22720 iX (aux_lem_27302 fL (aux_sym_2975 _ _))) iL
  have p₀ := aux_lem_10183 h_step_15480 aux_sym_1326 (aux_lem_22720 iX (aux_sym_10186 _ _))
  have p₁ := aux_lem_10183 h_step_15480 h_step_54936 (aux_lem_22720 iX fL)
  have aux_sym_2841 := T.aux_sym_10068 j hj.le
  have h_step_2443 := ((aux_sym_2841.aux_sym_3123 _ h_step_8013).smul (aux_sym_11024 η lam)).smul ρ
  have aux_sym_6904 : aux_sym_34 E' (ρ • aux_sym_11024 η lam • T.G j E') := of_nnreal_lem_478 (of_nnreal_lem_320 aux_sym_2841.eqv h_step_8013 (aux_lem_22342 _) _) ρ
  have part : auxDef_10189 (aux_sym_352 E' E) (aux_sym_352 E' (aux_decl_292 E E' p)) := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq, aux_decl_292] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [aux_eq_lem_15502 l ρ hy p₁ i₁ h_step_2443 aux_sym_6904, aux_eq_lem_15502 l ρ hy p₀ i₀ h_step_2443 aux_sym_6904,
    aux_eq_lem_9214 (Z := aux_sym_352 E' (aux_decl_292 E E' p)) (Z' := aux_sym_352 E' E) (by unfold aux_decl_292; aux_lem_18450) part]
  refine (dist_le_lem_83 _ _ _).trans ?_
  have merge : ∀ {L : aux_sym_1797 → ZMod (p ^ n)}, AuxNs2909 (aux_sym_352 X L) → Indep E' (aux_sym_352 X L) →
      ρ • aux_sym_11024 η lam • T.G j E' ⊞₂ aux_sym_10153 l ρ yo X L =
        ρ • (yo (aux_sym_76 X fun ω => -aux_sym_1850 L ω) ⊞₂ aux_sym_11024 η lam • T.G j E') ⊞₂ l • aux_sym_9505 W X := fun {L} hL hi => by
    rw [aux_sym_10153, (dist_eq_lem_62 hi h_step_2443 aux_sym_6904 (of_nnreal_lem_320 hy (aux_lem_4598 hL) (by aux_lem_18450) ρ)
      (of_nnreal_lem_320 aux_lem_13833 h_step_15480 (aux_sym_10186 _ _) l)).2, aux_sym_7451, aux_sym_7494 (ρ • aux_sym_11024 η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (dist_lem_17 _ _ _).trans ?_
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨h_step_22887, aux_sym_10936⟩ := of_zmod_lem_109 (V := fun ω => -aux_sym_1850 E ω) h_step_15480 iX (by aux_lem_18450)
  obtain ⟨aux_sym_2424, i₂⟩ := of_zmod_lem_109 (V := fun ω => -(p * aux_sym_1850 E' ω)) h_step_22887 aux_sym_10936 (by aux_lem_18450)
  have two := hP.two _ E' (aux_lem_10183 h_step_22887 h_step_8013 (aux_lem_22720 aux_sym_10936 (aux_sym_2975 _ _)))
  have carry := dist_le_of_zmod_lem_22 hj hP hm (V := fun ω => aux_sym_1850 E ω + p * aux_sym_1850 E' ω) (E := aux_decl_292 E E' p) aux_sym_2424 i₂ (by aux_lem_18450) fL
    (fun ω => by simp [zmod_eq_lem_6, aux_decl_292]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (aux_sym_1850 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast le_of_zmod_lem_32 E ω
      have h₂ : (p : ℝ) * (aux_sym_1850 E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_zmod_lem_32 E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (aux_sym_1850 E' ω : ℝ) := mul_nonneg (by positivity) (le_of_zmod_lem_53 E' ω)
      push_cast
      constructor <;> linarith [le_of_zmod_lem_53 E ω]
  rw [show (aux_sym_76 (aux_sym_76 (aux_sym_76 X fun ω => -aux_sym_1850 E ω) fun ω => -(p * aux_sym_1850 E' ω)) fun ω => aux_sym_1850 E ω + p * aux_sym_1850 E' ω - aux_sym_1850 (aux_decl_292 E E' p) ω) =
    aux_sym_76 X fun ω => -aux_sym_1850 (aux_decl_292 E E' p) ω from funext fun ω => by simp only [aux_sym_76]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((dist_lem_17 _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end aux_sym_4249.aux_sym_1256.AuxNs1721
