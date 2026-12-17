module

public import Proofs.Measure.MeasureZmodEventuallyDefs9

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

private theorem of_zmod_lem_77 {Δ : Type} {X : aux_sym_1797 → ZMod q} {A : aux_sym_1797 → Δ} (hX : AuxNs2909 X) (hi : Indep X A)
    (f : Δ → ℤ) : AuxNs2909 (aux_sym_76 X fun ω => f (A ω)) ∧ Indep (aux_sym_76 X fun ω => f (A ω)) A :=
  hi.aux_sym_4519 hX fun c => Equiv.addRight (f c : ZMod q)

private theorem of_zmod_lem_205 {m : ℕ} (E : aux_sym_1797 → ZMod m) : auxDef_10189 (fun ω => -aux_sym_1850 E ω) E :=
  fun ω ω' e => by simp only [aux_sym_1850]; rw [e]

omit [NeZero q] in
private theorem aux_lem_1050 {Δ : Type} {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Δ} {V : aux_sym_1797 → ℤ} (hV : auxDef_10189 V Z) :
    auxDef_10189 (aux_sym_76 X V) (aux_sym_352 X Z) := fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [aux_sym_76, h₁, hV ω ω' h₂]

private theorem aux_lem_909 {Δ Θ : Type} [AddCommGroup Θ] (Z : aux_sym_1797 → Δ) (G : aux_sym_1797 → Θ) (c : Δ → Θ) :
    auxDef_10189 (aux_sym_352 Z fun ω => G ω + c (Z ω)) (aux_sym_352 Z G) ∧
      auxDef_10189 (aux_sym_352 Z G) (aux_sym_352 Z fun ω => G ω + c (Z ω)) := by
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  · simp only [aux_sym_352, h₁, h₂]
  · simp only [h₁, add_left_inj] at h₂
    simp only [aux_sym_352, h₁, h₂]

private theorem aux_sym_860 {X : aux_sym_1797 → ZMod q} {E E' S : aux_sym_1797 → ZMod P} (hX : AuxNs2909 X)
    (hi : Indep X (aux_sym_352 E E'))
    (hS : AuxNs2909 S ∧ Indep S E') (hf : auxDef_10189 S (aux_sym_352 E E')) : AuxNs2909 (aux_sym_352 X S) ∧ Indep E' (aux_sym_352 X S) :=
  ⟨aux_sym_3104.2 ⟨hX, hS.1, hi.mono (aux_lem_22342 X) hf⟩,
    (Indep.aux_lem_58 (hi.mono (aux_lem_22342 X) (aux_lem_27302 (aux_sym_2975 E E') hf)) hS.2.symm).2⟩

variable {yo} (hy : Eqv yo) {X : aux_sym_1797 → ZMod q} {E : aux_sym_1797 → ZMod P}
theorem aux_lem_4598 (hu : AuxNs2909 (aux_sym_352 X E)) : AuxNs2909 (aux_sym_76 X fun ω => -aux_sym_1850 E ω) :=
  (of_zmod_lem_77 (aux_sym_1069.aux_sym_9113 hu) (aux_sym_3104.1 hu).2.2 fun c => -(c.val : ℤ)).1

include hy
private theorem aux_lem_17847 (hu : AuxNs2909 (aux_sym_352 X E)) :
    aux_sym_34 (aux_sym_352 X E) (ρ • yo (aux_sym_76 X fun ω => -aux_sym_1850 E ω)) ∧ aux_sym_34 (aux_sym_352 X E) (l • aux_sym_9505 W X) :=
  ⟨of_nnreal_lem_320 hy (aux_lem_4598 hu) (aux_lem_1050 (of_zmod_lem_205 E)) ρ,
    of_nnreal_lem_478 ((aux_sym_9660 (aux_sym_1069.aux_sym_9113 hu).1).mono (aux_sym_10186 X E)) l⟩

theorem aux_eq_lem_10857 (hu : AuxNs2909 (aux_sym_352 X E)) (g : auxDef_4947) :
    g • aux_sym_10153 l ρ yo X E = aux_sym_10153 l ρ yo (aux_decl_574 g X) (aux_decl_574 g E) := by
  rw [aux_sym_10153, aux_sym_10153, aux_sym_5795, smul_comm g ρ, hy g _ (aux_lem_4598 hu), smul_comm g l,
    aux_sym_7913 g (aux_sym_1069.aux_sym_9113 hu).1]
  rfl

theorem aux_lem_20144 (hu : AuxNs2909 (aux_sym_352 X E)) : aux_sym_34 (aux_sym_352 X E) (aux_sym_10153 l ρ yo X E) :=
  aux_sym_459 (aux_lem_17847 l ρ hy hu).1 (aux_lem_17847 l ρ hy hu).2

theorem aux_eq_lem_5361 (hu : AuxNs2909 (aux_sym_352 X E)) : auxDef_9476 l ρ yo E = aux_decl_921 E (aux_sym_10153 l ρ yo X E) := by
  have ex : ∃ X' : aux_sym_1797 → ZMod q, AuxNs2909 (aux_sym_352 X' E) := ⟨X, hu⟩
  rw [auxDef_9476, dite_eq_left ex]
  obtain ⟨g, hg⟩ := conj' hu.1 ex.choose_spec.1 fun c => (hu.2 c).trans (ex.choose_spec.2 c).symm
  have hE : aux_decl_574 g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  calc aux_decl_921 E (aux_sym_10153 l ρ yo ex.choose E) = aux_decl_921 E (g • aux_sym_10153 l ρ yo X E) := by
        rw [aux_eq_lem_10857 l ρ hy hu g, hE,
          show aux_decl_574 g X = ex.choose from funext fun ω => congrArg Prod.fst (congrFun hg ω)]
    _ = g • aux_decl_921 E (aux_sym_10153 l ρ yo X E) := by rw [aux_eq_lem_10587, hE]
    _ = aux_decl_921 E (aux_sym_10153 l ρ yo X E) := aux_lem_12094 E _ g hE

theorem zmod_lem_102 : Eqv (auxDef_9476 l ρ yo : (aux_sym_1797 → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := aux_lem_9289 (ZMod q) hE.1
  have hu : AuxNs2909 (aux_sym_352 X E) := aux_sym_3104.2 ⟨hX, hE, hi⟩
  rw [aux_eq_lem_5361 l ρ hy hu, aux_eq_lem_10587, aux_eq_lem_10857 l ρ hy hu g]
  exact (aux_eq_lem_5361 l ρ hy (X := aux_decl_574 g X) (E := aux_decl_574 g E) (hu.aux_decl_574 g)).symm

theorem aux_eq_lem_15502 [W.IsDense] {Γ : Type} {Z : aux_sym_1797 → Γ} (hu : AuxNs2909 (aux_sym_352 X E))
    (hi : Indep Z (aux_sym_352 X E)) {a : W.M.F}
    (hN : AuxNs3846 a) (ha : aux_sym_34 Z a) : a ⊞₂ auxDef_9476 l ρ yo E = aux_decl_921 (aux_sym_352 Z E) (a ⊞₂ aux_sym_10153 l ρ yo X E) := by
  rw [aux_eq_lem_5361 l ρ hy hu, aux_eq_lem_11515 hi (aux_sym_2975 X E) hN ha (aux_lem_20144 l ρ hy hu)]

end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : AuxStruct14 W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (aux_sym_1797 → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : AuxNs2375 T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)

omit [Fact p.Prime] in
private theorem le_of_zmod_lem_7 (E : aux_sym_1797 → ZMod (p ^ n)) (ω : aux_sym_1797) :
    (0 : ℝ) ≤ aux_sym_1850 E ω ∧ (aux_sym_1850 E ω : ℝ) < (p : ℝ) ^ n := by
  have := ZMod.val_lt (E ω)
  simp only [aux_sym_1850, Int.cast_natCast]
  exact ⟨by positivity, by exact_mod_cast this⟩

omit [NeZero p] in
private theorem aux_sym_32 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

omit [Fact p.Prime] [NeZero p] in
private theorem of_zmod_lem_196 (E E' : aux_sym_1797 → ZMod (p ^ n)) (s : ℤ) : auxDef_10189 (aux_decl_292 E E' s) (aux_sym_352 E E') :=
    fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [aux_decl_292, h₁, h₂]

omit [Fact p.Prime] in
private theorem of_zmod_lem_31 (s : ℤ) {E E' : aux_sym_1797 → ZMod (p ^ n)} (hu : AuxNs2909 (aux_sym_352 E E')) {X : aux_sym_1797 → ZMod q}
    (hX : AuxNs2909 X) (hi : Indep X (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 X (aux_decl_292 E E' s)) ∧ Indep E' (aux_sym_352 X (aux_decl_292 E E' s)) :=
  aux_sym_860 (S := aux_decl_292 E E' s) hX hi ((aux_sym_3104.1 hu).2.2.aux_sym_4519 (aux_sym_1069.aux_sym_9113 hu)
    fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c)) (of_zmod_lem_196 E E' s)

include hy in
private theorem dist_le_of_zmod_lem_18 (s : ℤ) {E E' : aux_sym_1797 → ZMod (p ^ n)} {X X' : aux_sym_1797 → ZMod q}
    (h₁ : AuxNs2909 (aux_sym_352 X (aux_decl_292 E E' s)) ∧ Indep E' (aux_sym_352 X (aux_decl_292 E E' s)))
    (h₂ : AuxNs2909 (aux_sym_352 X' E) ∧ Indep E' (aux_sym_352 X' E)) {a : W.M.F} (hN : AuxNs3846 a) (ha : aux_sym_34 E' a) :
    dist (a ⊞₂ auxDef_9476 l ρ yo (aux_decl_292 E E' s)) (a ⊞₂ auxDef_9476 l ρ yo E) ≤
      dist (a ⊞₂ aux_sym_10153 l ρ yo X (aux_decl_292 E E' s)) (a ⊞₂ aux_sym_10153 l ρ yo X' E) := by
  have h := aux_lem_909 E' E fun e => (s : ZMod (p ^ n)) * e
  rw [aux_eq_lem_15502 l ρ hy h₁.1 h₁.2 hN ha, aux_eq_lem_15502 l ρ hy h₂.1 h₂.2 hN ha,
    aux_eq_lem_9214 (Z := aux_sym_352 E' (aux_decl_292 E E' s)) h.1 h.2]
  exact dist_le_lem_83 _ _ _

include hj hP hm

omit [W.IsDense] in
theorem dist_le_of_zmod_lem_22 {Δ : Type} {X : aux_sym_1797 → ZMod q} {A : aux_sym_1797 → Δ} {V : aux_sym_1797 → ℤ} {E : aux_sym_1797 → ZMod (p ^ n)}
    (hX : AuxNs2909 X) (hi : Indep X A) (hV : auxDef_10189 V A) (hE : auxDef_10189 E A)
    (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (aux_sym_76 X fun ω => V ω - aux_sym_1850 E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (hi.mono (aux_lem_22342 X) fun ω ω' e => ?_) fun ω => ⟨?_, ?_⟩
  · show V ω - aux_sym_1850 E ω = V ω' - aux_sym_1850 E ω'
    rw [hV ω ω' e, aux_sym_1850, aux_sym_1850, hE ω ω' e]
  · have h : ((p ^ n : ℕ) : ℤ) ∣ V ω - aux_sym_1850 E ω := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res ω, aux_sym_1850, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    exact (pow_dvd_pow (p : ℤ) hj).trans (by exact_mod_cast h)
  · have := le_of_zmod_lem_7 E ω
    have := size ω
    have := aux_sym_32 (p := p) (n := n)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith

omit [W.IsDense] in
private theorem dist_le_of_zmod_lem_3 {s : ℕ} (hs : s ≤ p) {E E' : aux_sym_1797 → ZMod (p ^ n)} {Y : aux_sym_1797 → ZMod q}
    (hY : AuxNs2909 Y) (hi : Indep Y (aux_sym_352 E E')) :
    dist (yo (aux_sym_76 Y fun ω => (aux_sym_1850 E ω + s * aux_sym_1850 E' ω) - aux_sym_1850 (aux_decl_292 E E' s) ω)) (yo Y) ≤ δ := by
  refine dist_le_of_zmod_lem_22 hj hP hm hY hi (fun ω ω' e => ?_) (of_zmod_lem_196 E E' s) (fun ω => by simp [aux_sym_1850, aux_decl_292])
    fun ω => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    simp only [aux_sym_1850, h₁, h₂]
  · have := le_of_zmod_lem_7 E ω
    have h' := le_of_zmod_lem_7 E' ω
    have : (s : ℝ) * aux_sym_1850 E' ω ≤ (p : ℝ) ^ (n + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hs) h'.2.le h'.1 (Nat.cast_nonneg p)
    have := aux_sym_32 (p := p) (n := n)
    have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    push_cast
    constructor <;> nlinarith

include hy
theorem zmod_lem_13 : distDef_23 (ρ * δ) (auxDef_9476 l ρ yo : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F) fun E => l • aux_sym_9505 W E := by
  intro E E' hu
  obtain ⟨X, hX, h_step_33693⟩ := aux_lem_9289 (ZMod q) hu.1
  obtain ⟨-, h_step_42058, h_step_266⟩ := aux_sym_3104.1 hu
  have h₂ : AuxNs2909 (aux_sym_76 X fun ω => -aux_sym_1850 E' ω) ∧ Indep (aux_sym_76 X fun ω => -aux_sym_1850 E' ω) (aux_sym_352 E E') :=
    of_zmod_lem_77 hX h_step_33693 fun c => -(c.2.val : ℤ)
  have hY : AuxNs2909 (aux_sym_76 (aux_sym_76 X fun ω => -aux_sym_1850 E' ω) fun ω => -aux_sym_1850 E ω) ∧
      Indep (aux_sym_76 (aux_sym_76 X fun ω => -aux_sym_1850 E' ω) fun ω => -aux_sym_1850 E ω) (aux_sym_352 E E') :=
    of_zmod_lem_77 h₂.1 h₂.2 fun c => -(c.1.val : ℤ)
  have p₁ := of_zmod_lem_31 1 hu hX h_step_33693
  have p₂ := aux_sym_860 h₂.1 h₂.2 ⟨aux_sym_1069.aux_sym_9113 hu, h_step_266⟩ (aux_sym_10186 E E')
  have aux_sym_2268 : AuxNs3846 (l • aux_sym_9505 W E') := (aux_lem_13361 h_step_42058.1).smul l
  have fa : aux_sym_34 E' (l • aux_sym_9505 W E') := of_nnreal_lem_478 (aux_sym_9660 h_step_42058.1) l
  have h := aux_lem_909 E' X fun e : ZMod (p ^ n) => ((-(e.val : ℤ) : ℤ) : ZMod q)
  rw [show (fun ω => E ω + E' ω) = aux_decl_292 E E' 1 from funext fun ω => by simp [aux_decl_292],
    aux_sym_7494 _ (l • aux_sym_9505 W E'), aux_sym_7494 _ (l • aux_sym_9505 W E')]
  refine (dist_le_of_zmod_lem_18 hy l ρ 1 p₁ p₂ aux_sym_2268 fa).trans ?_
  have f₁ := aux_lem_17847 l ρ hy p₁.1
  have f₂ := aux_lem_17847 l ρ hy p₂.1
  rw [aux_sym_10153, aux_sym_10153, aux_eq_lem_14527 p₁.2 aux_sym_2268 fa f₁.1 f₁.2, aux_eq_lem_14527 p₂.2 aux_sym_2268 fa f₂.1 f₂.2, ← aux_sym_7451, ← aux_sym_7451,
    ← (aux_sym_9780 (p₁.2.mono (aux_lem_22342 E') (aux_sym_10186 _ _))).1,
    ← (aux_sym_9780 (p₂.2.mono (aux_lem_22342 E') (aux_sym_10186 _ _))).1, aux_eq_lem_12077 h.2 h.1]
  refine (dist_lem_17 _ _ _).trans ?_
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  refine mul_le_mul_of_nonneg_left ?_ ρ.2
  convert dist_le_of_zmod_lem_3 hj hP hm (Fact.out : p.Prime).one_lt.le hY.1 hY.2 using 3
  funext ω
  simp only [aux_sym_76]
  push_cast
  ring

theorem dist_le_of_zmod_lem_17 {E E' : aux_sym_1797 → ZMod (p ^ n)} (hu : AuxNs2909 (aux_sym_352 E E')) :
    dist (ρ • aux_sym_11024 η lam • T.G j E' ⊞₂ auxDef_9476 l ρ yo (aux_decl_292 E E' p))
      (ρ • aux_sym_11024 η lam • T.G j E' ⊞₂ auxDef_9476 l ρ yo E) ≤ 2 * (ρ * δ) := by
  obtain ⟨X, hX, h_step_33693⟩ := aux_lem_9289 (ZMod q) hu.1
  obtain ⟨-, h_step_42058, h_step_266⟩ := aux_sym_3104.1 hu
  have h₁ := of_zmod_lem_77 hX h_step_33693 fun c => -(c.1.val : ℤ)
  have hY : AuxNs2909 (aux_sym_76 (aux_sym_76 X fun ω => -aux_sym_1850 E ω) fun ω => -(p * aux_sym_1850 E' ω)) ∧
      Indep (aux_sym_76 (aux_sym_76 X fun ω => -aux_sym_1850 E ω) fun ω => -(p * aux_sym_1850 E' ω)) (aux_sym_352 E E') :=
    of_zmod_lem_77 h₁.1 h₁.2 fun c => -(p * (c.2.val : ℤ))
  have p₁ := of_zmod_lem_31 p hu hX h_step_33693
  have p₂ := aux_sym_860 hX h_step_33693 ⟨aux_sym_1069.aux_sym_9113 hu, h_step_266⟩ (aux_sym_10186 E E')
  have aux_sym_2841 := T.aux_sym_10068 j hj.le
  have aux_sym_2268 : AuxNs3846 (ρ • aux_sym_11024 η lam • T.G j E') := ((aux_sym_2841.aux_sym_3123 E' h_step_42058).smul _).smul ρ
  have fa : aux_sym_34 E' (ρ • aux_sym_11024 η lam • T.G j E') := of_nnreal_lem_478 (of_nnreal_lem_478 (aux_sym_2841.eqv.aux_sym_35 h_step_42058) _) ρ
  refine (dist_le_of_zmod_lem_18 hy l ρ p p₁ p₂ aux_sym_2268 fa).trans ?_
  have f₁ := aux_lem_17847 l ρ hy p₁.1
  have f₂ := aux_lem_17847 l ρ hy p₂.1
  rw [aux_sym_10153, aux_sym_10153, (dist_eq_lem_62 p₁.2 aux_sym_2268 fa f₁.1 f₁.2).2, (dist_eq_lem_62 p₂.2 aux_sym_2268 fa f₂.1 f₂.2).2,
    ← aux_sym_7451, ← aux_sym_7451,
    aux_sym_7494 (aux_sym_11024 η lam • T.G j E'), aux_sym_7494 (aux_sym_11024 η lam • T.G j E')]
  refine (dist_lem_17 _ _ _).trans ?_
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, show 2 * ((ρ : ℝ) * δ) = ρ * (δ + δ) by ring]
  refine mul_le_mul_of_nonneg_left ((dist_triangle _ (yo (aux_sym_76 (aux_sym_76 X fun ω => -aux_sym_1850 E ω)
    fun ω => -(p * aux_sym_1850 E' ω)) ⊞₂ aux_sym_11024 η lam • T.G j E') _).trans
    (add_le_add ((dist_lem_17 _ _ _).trans ?_)
      (hP.two _ E' (aux_sym_3104.2 ⟨h₁.1, h_step_42058, h₁.2.mono (aux_lem_22342 _) (aux_sym_2975 E E')⟩)))) ρ.2
  convert dist_le_of_zmod_lem_3 hj hP hm le_rfl hY.1 hY.2 using 3
  funext ω
  simp only [aux_sym_76]
  push_cast
  ring

end aux_sym_4249.aux_sym_1256.AuxNs1721
