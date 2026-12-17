module
public import Proofs.Metric.ZmodPrimeDistLe25
public import Proofs.Measure.MeasureZmodPrime170
public import Proofs.Measure.MeasureDistNnreal22
public import Proofs.Measure.MeasureZmodPrimeLe84
public import Proofs.Measure.MeasurePrimeNnreal9
public import Proofs.Measure.MeasureZmodPrime173
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasureZmodPrimeEq73
public import Proofs.Measure.MeasureZmodPrime192

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 AuxNs1439

variable {p : ℕ} [Fact p.Prime]

def zmodDef_29 (p n : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod p := ((x.val / p ^ n : ℕ) : ZMod p)

structure AuxNs5255 (W : zmodPrimeDef_17 p) (n : ℕ) (v : ℤ) (h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)) (I₀ : Finset aux_sym_247)
    (L L' : aux_sym_1797 → ℤ) (η : ℝ) where
  ρ : Type
  [fin : Fintype ρ]
  [dec : DecidableEq ρ]
  E₁ : aux_sym_1797 → ZMod (p ^ (n + 1))
  E₂ : aux_sym_1797 → ZMod (p ^ (n + 1))
  R : aux_sym_1797 → ρ
  R' : aux_sym_1797 → ρ
  aux_sym_4795 : AuxNs2909 fun o => (E₁ o, E₂ o, R o, R' o)
  aux_sym_3282 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o
  aux_sym_1497 : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = h_step_26997 o
  fld_2390 : auxDef_10189 L (aux_sym_9859 I₀)
  fld_1588 : auxDef_10189 L' (aux_sym_9859 I₀)
  aux_sym_3679 : dist (aux_sym_9505 W L) (aux_sym_9505 W (aux_sym_352 E₁ R)) ≤ η
  aux_sym_827 : dist (aux_sym_9505 W L') (aux_sym_9505 W (aux_sym_352 (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) R')) ≤ η
  dist_fld_2 : dist (aux_sym_9505 W (aux_sym_9859 I₀)) (aux_sym_9505 W fun o => (E₁ o, h_step_26997 o, R o, R' o)) ≤ η

attribute [instance] AuxNs5255.fin AuxNs5255.dec

namespace AuxNs5255

variable {W : zmodPrimeDef_17 p} {n : ℕ} {v : ℤ} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} {I₀ : Finset aux_sym_247} {L L' : aux_sym_1797 → ℤ} {η : ℝ}
  (M : AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L L' η)

def aux_sym_8101 : aux_sym_1797 → ZMod p × M.ρ := fun o => (zmodDef_29 p n (M.E₁ o), M.R o)

def zmodDef_20 : aux_sym_1797 → ZMod p × M.ρ :=
  fun o => (zmodDef_29 p n (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o), M.R' o)

theorem aux_lem_22693 : AuxNs2909 (fun o => ((h_step_36706 o, h_step_26997 o), M.aux_sym_8101 o)) ∧ AuxNs2909 (fun o => ((h_step_36706 o, h_step_26997 o), M.zmodDef_20 o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  refine ⟨zmod_lem_39 (v : ZMod (p ^ n)) M.aux_sym_4795 M.aux_sym_3282 M.aux_sym_1497, ?_⟩
  let sh : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ ≃ ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ :=
    { toFun := fun x => (x.1 + (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      invFun := fun x => (x.1 - (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hu := M.aux_sym_4795.comp (aux_lem_18682 sh)
  refine zmod_lem_39 ((v : ZMod (p ^ n)) + (p : ZMod (p ^ n))) (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o)
    (B := M.E₂) (R := M.R') (R' := M.R) hu (fun o => ?_) M.aux_sym_1497
  rw [zmod_lem_133, M.aux_sym_3282, M.aux_sym_1497]
  ring

variable [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)

open AuxNs6633 AuxNs1532 in
theorem zmod_of_nnreal_lem_16 (hW : auxDef_5356) {ω : ℕ → ℝ → ℝ≥0} (hω : AuxNs5949 n ω) (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) :
    (zmodPrimeNnrealDef_6 S n ω (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 S n ω h_step_26997) ⊞₂ aux_sym_9505 W (aux_sym_352 M.E₁ M.R) =
        (zmodPrimeNnrealDef_6 S n (auxDef_8061 ω n) (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 S n ω h_step_26997) ⊞₂
          aux_sym_9505 W M.aux_sym_8101 ∧
      (zmodPrimeNnrealDef_6 S n ω (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 S n ω h_step_26997) ⊞₂
          aux_sym_9505 W (aux_sym_352 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (zmodPrimeNnrealDef_6 S n (auxDef_8061 ω n) (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 S n ω h_step_26997) ⊞₂
          aux_sym_9505 W M.zmodDef_20 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h1, h2⟩ := M.aux_lem_22693
  have aux_sym_7635 : Indep (aux_sym_352 h_step_36706 h_step_26997) M.aux_sym_8101 := AuxNs2909.aux_lem_150 h1
  have aux_sym_4725 : Indep (aux_sym_352 h_step_36706 h_step_26997) M.zmodDef_20 := AuxNs2909.aux_lem_150 h2
  refine ⟨?_, ?_⟩
  · refine zmod_of_nnreal_lem_8 S hW hω (fun o => M.aux_sym_3282 o) (aux_lem_15142 h_step_53101 _) ?_
    refine aux_sym_7635.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) = (h_step_36706 o' + (v : ZMod (p ^ n)) * h_step_26997 o', h_step_26997 o')
    rw [a, b]
  · have h_step_23599 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o := by
      intro o
      rw [zmod_eq_lem_173, map_add, map_mul, map_natCast, ← zmod_eq_lem_173, ← zmod_eq_lem_173, M.aux_sym_3282, M.aux_sym_1497]
      push_cast
      ring
    refine zmod_of_nnreal_lem_8 S hW hω h_step_23599 (aux_lem_15142 h_step_53101 _) ?_
    refine aux_sym_4725.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o, h_step_26997 o) = (h_step_36706 o' + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o', h_step_26997 o')
    rw [a, b]

def auxDef_15 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (zmodPrimeNnrealDef_6 S (n + 1) (AuxNs6633.aux_sym_6180 t lam e om n) M.E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) (AuxNs6633.auxDef_222 t lam e om n) M.E₂) ⊞₂
    aux_sym_9505 W M.R

def zmodNnrealDef_9 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (zmodPrimeNnrealDef_6 S (n + 1) (AuxNs6633.aux_sym_6180 t lam e om n) (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) ⊞₂
      zmodPrimeNnrealDef_6 S (n + 1) (AuxNs6633.auxDef_222 t lam e om n) M.E₂) ⊞₂ aux_sym_9505 W M.R'

open AuxNs6633 in
theorem zmod_nnreal_lem_4 (hW : auxDef_5356) {t lam e aux_sym_5898 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : NnrealStruct4 t lam e aux_sym_5898 k i₀ n om) (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) :
    mid (M.auxDef_15 S t lam e om) (M.zmodNnrealDef_9 S t lam e om) =
      Cone.zmodNnrealDef_14 S n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • aux_sym_9505 W (fun o => (M.E₁ o, h_step_26997 o, M.R o, M.R' o)) := by
  exact aux_sym_9833.AuxNs1439.zmod_nnreal_of_prime_lem S hW h h_step_53101 M.aux_sym_4795 M.aux_sym_3282 M.aux_sym_1497

open AuxNs6633 in
theorem zmod_of_nnreal_lem_4 {h_step_565 ϱ : ℝ} (hH : zmodNnrealFinsetDef_9 S n I₀ ![h_step_36706, h_step_26997] h_step_565 ϱ) (hW : auxDef_5356) {t lam e aux_sym_5898 : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : NnrealStruct4 t lam e aux_sym_5898 k i₀ n om) (h_step_2350 : aux_sym_5898 + n ≤ ϱ) (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) :
    AuxNs3398 I₀ (h_step_565 + 2 * η)
        ((zmodPrimeNnrealDef_6 S n om (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 S n om h_step_26997) ⊞₂
          aux_sym_9505 W (aux_sym_352 M.E₁ M.R)) ∧
      AuxNs3398 I₀ (h_step_565 + 2 * η)
        ((zmodPrimeNnrealDef_6 S n om (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 S n om h_step_26997) ⊞₂
          aux_sym_9505 W (aux_sym_352 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R')) ∧
      AuxNs3398 I₀ (h_step_565 + 2 * η) (M.auxDef_15 S t lam e om) ∧ AuxNs3398 I₀ (h_step_565 + 2 * η) (M.zmodNnrealDef_9 S t lam e om) := by
  have hη : 0 ≤ η := le_trans dist_nonneg M.aux_sym_3679
  have hi₀ : i₀ ≤ n := by
    have := h.fld_2754
    have h2 : 0 < 1 / (2 * e) := by have := h.aux_sym_1729; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hst : AuxNs5949 n om := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.aux_sym_3831
    exact ⟨h₁, h₂, h₃, fun m hm => h₄ m (hi₀.trans hm)⟩
  have hb : ∀ i μ, (om i μ : ℝ) ≤ ϱ := fun i μ => (h.aux_sym_9560 i μ).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hA : AuxNs3398 I₀ h_step_565 (zmodPrimeNnrealDef_6 S n om (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 S n om h_step_26997) :=
    hH om om hst hst hb hb v
  have hA' : AuxNs3398 I₀ h_step_565
      (zmodPrimeNnrealDef_6 S n om (fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) ⊞₂ zmodPrimeNnrealDef_6 S n om h_step_26997) :=
    hH om om hst hst hb hb (v + p)
  have h_step_32912 : AuxNs2909 (aux_sym_352 (aux_sym_352 M.E₁ M.E₂) (aux_sym_352 M.R M.R')) :=
    M.aux_sym_4795.comp (aux_lem_18682 (Equiv.prodAssoc _ _ _).symm)
  have hI0 : Indep (aux_sym_352 M.E₁ M.E₂) (aux_sym_352 M.R M.R') := AuxNs2909.aux_lem_150 h_step_32912
  have hU : AuxNs2909 (aux_sym_352 M.E₁ M.E₂) := h_step_32912.aux_decl_90
  have hIR : Indep M.R (aux_sym_352 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)).symm
  have h_step_45378 : Indep M.R' (aux_sym_352 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)).symm
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hU' : AuxNs2909 (aux_sym_352 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := aux_lem_15142 hU _
  have h_step_38927 : Indep M.R' (aux_sym_352 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := by
    refine h_step_45378.mono (fun _ _ h => h) (fun o o' h => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o, M.E₂ o) = (M.E₁ o' + (p : ZMod (p ^ (n + 1))) * M.E₂ o', M.E₂ o')
    rw [h1, h2]
  have h_step_30032 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
      h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o := by
    intro o
    rw [zmod_lem_133, M.aux_sym_3282, M.aux_sym_1497]
    push_cast
    ring
  obtain ⟨-, -, h_step_13127, haS⟩ := aux_lem_14819 h
  have h_step_41078 : 0 ≤ ϱ := by
    have := h.aux_sym_9560 0 0
    have := (om 0 0).coe_nonneg
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let a₀ : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then aux_sym_6180 t lam e om n i μ - 1 else 0
  have ha₀ : AuxNs5949 n a₀ := by
    refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
    · by_cases hm : m < n
      · simp only [a₀, hm, ↓reduceIte]
        exact (haS.1 m).sub measurable_const
      · simp only [a₀, hm, ↓reduceIte]
        exact measurable_const
    · obtain ⟨B, hB⟩ := haS.2.1
      refine ⟨B, fun m μ => ?_⟩
      simp only [a₀]
      split_ifs
      · exact tsub_le_self.trans (hB m μ)
      · exact bot_le
    · simp only [a₀]
      split_ifs with h1 h2
      · exact tsub_le_tsub_right (haS.2.2.1 m μ) 1
      · exact absurd (by omega : m < n) h2
      · exact bot_le
      · exact le_rfl
    · funext μ
      simp [a₀, show ¬ m < n by omega]
  have h_step_54194 : ∀ i, ∀ μ ∈ aux_decl_165 p, aux_sym_6180 t lam e om n i μ = (a₀ + Cone.auxDef_5939 (n + 1) (1 : ℝ → ℝ≥0)) i μ := by
    intro i μ hμ
    rw [hW.1 p] at hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hy := aux_lem_7883 h hμ0
    have hca := aux_le_lem_7806 h hμ0 i
    simp only [Pi.add_apply, Cone.auxDef_5939, a₀]
    obtain hi | hi | hi := lt_trichotomy i n
    · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
      have aux_sym_1561 : (1 : ℝ≥0) ≤ aux_sym_6180 t lam e om n i μ := by
        rw [← NNReal.coe_le_coe, NNReal.coe_one, hca.2.2.2 hi.le]
        have h0 : (0 : ℝ) ≤ aux_decl_232 om μ i := (om i μ).coe_nonneg
        have hq := (AuxNs4213.aux_le_lem_4025 hy i).1
        unfold AuxNs4213.a'
        linarith
      rw [tsub_add_cancel_of_le aux_sym_1561]
    · subst hi
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add, Pi.one_apply]
      apply NNReal.eq
      rw [hca.2.2.2 le_rfl, NNReal.coe_one]
      have hz : aux_decl_232 om μ i = 0 := by simp [aux_decl_232, h.aux_sym_3831.2.2.2 i hi₀]
      have hq : AuxNs4213.q e (aux_decl_274 t μ) (aux_sym_4184 lam μ) (aux_decl_232 om μ) i i = 0 := by
        unfold AuxNs4213.q AuxNs4213.aux_sym_10288
        rw [Finset.Ioo_self, Finset.sum_empty, (AuxNs4213.aux_eq_zero_lem_1415 hy).2 i (by omega)]
        split_ifs <;> simp [hy.fld_2558.le]
      unfold AuxNs4213.a'
      rw [hq, hz]
      norm_num
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, haS.2.2.2 i (by omega)]
  have hb₀ : ∀ i μ, (a₀ i μ : ℝ) ≤ ϱ := by
    intro i μ
    simp only [a₀]
    split_ifs with hi
    · by_cases hμ : 0 < μ
      · have hy := aux_lem_7883 h hμ
        have hca := aux_le_lem_7806 h hμ i
        have hq := AuxNs4213.aux_le_lem_4025 hy i
        rw [NNReal.coe_sub_def, hca.2.2.2 hi.le, NNReal.coe_one]
        refine max_le ?_ h_step_41078
        unfold AuxNs4213.a'
        have := h.aux_sym_9560 i μ
        have : aux_decl_232 om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [AuxNs6633.aux_sym_6180, AuxNs6633.aux_sym_212, hμ, h_step_41078]
    · simpa using h_step_41078
  have hbc : ∀ i μ, (auxDef_222 t lam e om n i μ : ℝ) ≤ ϱ := by
    intro i μ
    by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · have hy := aux_lem_7883 h hμ
        have hca := aux_le_lem_7806 h hμ i
        have hq := AuxNs4213.aux_le_lem_4025 hy i
        rw [(hca.2.2.1 hi).2.2.2.2]
        unfold AuxNs4213.c'
        have := h.aux_sym_9560 i μ
        have : aux_decl_232 om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [AuxNs6633.auxDef_222, AuxNs6633.aux_sym_212, hμ, h_step_41078]
    · rw [h_step_13127.2.2.2 i (not_lt.1 hi)]
      simpa using h_step_41078
  refine ⟨((hA.box (of_dist_finset_lem M.fld_2390 M.aux_sym_3679)).mono (by linarith)),
    ((hA'.box (of_dist_finset_lem M.fld_1588 M.aux_sym_827)).mono (by linarith)), ?_, ?_⟩
  · have heq := of_zmod_nnreal_lem_73 S hW (A := M.E₁) (B := M.E₂) (aux_sym_6930 := M.R)
      (aux_sym_658 := fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) (F₂ := h_step_26997) ha₀ h_step_13127 h_step_54194 M.aux_sym_3282 M.aux_sym_1497 hU hIR
    unfold auxDef_15
    rw [heq]
    exact ((hH a₀ (auxDef_222 t lam e om n) ha₀ h_step_13127 hb₀ hbc v).box (of_dist_finset_lem M.fld_2390 M.aux_sym_3679)).mono (by linarith)
  · have heq := of_zmod_nnreal_lem_73 S hW (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) (B := M.E₂)
      (aux_sym_6930 := M.R') (aux_sym_658 := fun o => h_step_36706 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_step_26997 o) (F₂ := h_step_26997) ha₀ h_step_13127 h_step_54194
      h_step_30032 M.aux_sym_1497 hU' h_step_38927
    unfold zmodNnrealDef_9
    rw [heq]
    exact ((hH a₀ (auxDef_222 t lam e om n) ha₀ h_step_13127 hb₀ hbc (v + p)).box (of_dist_finset_lem M.fld_1588 M.aux_sym_827)).mono
      (by linarith)

end AuxNs5255

private theorem aux_lem_19641 (H N' : ℕ) (v : ℤ) : auxDef_10189 (auxDef_13368 H N' v) (aux_sym_9859 (finsetDef_12 H N')) := by
  intro ω ω' h
  have h₀ : ω (aux_sym_225 H 0) = ω' (aux_sym_225 H 0) := by
    simpa [aux_sym_9859] using congrFun h ⟨aux_sym_225 H 0, by simp [finsetDef_12]⟩
  have h₁ : ω (aux_sym_225 N' 1) = ω' (aux_sym_225 N' 1) := by
    simpa [aux_sym_9859] using congrFun h ⟨aux_sym_225 N' 1, by simp [finsetDef_12]⟩
  have h₂ : ω (aux_sym_225 N' 2) = ω' (aux_sym_225 N' 2) := by
    simpa [aux_sym_9859] using congrFun h ⟨aux_sym_225 N' 2, by simp [finsetDef_12]⟩
  simp only [auxDef_13368, auxDef_3995, auxDef_10829, aux_sym_1850, aux_sym_271, h₀, h₁, h₂]

theorem AuxNs5480.log_nonempty_of_zmod_lem {n H N' H' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (aux_sym_6589 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (h_step_47210 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) {τ : ℝ} (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : AuxNs5480 p n H N' v h_step_36706 h_step_26997 τ) (W : zmodPrimeDef_17 p) :
    Nonempty (AuxNs5255 W n v h_step_36706 h_step_26997 (finsetDef_12 H N') (auxDef_13368 H N' v) (auxDef_13368 H N' (v + p))
      (2 * aux_sym_406 τ (2 * Real.log (H * N') + 2))) := by
  obtain ⟨h₁, h₂, h₃⟩ := L.dist_le_lem_249 hH hN hHp aux_sym_6589 hv' h_step_47210 hQ h_step_53101 h_step_13602 hτ₁ W
  exact ⟨{
    ρ := Fin (auxDef_13054 p n H N')
    E₁ := L.E₁
    E₂ := L.E₂
    R := L.R
    R' := L.R'
    aux_sym_4795 := L.aux_sym_4795
    aux_sym_3282 := L.aux_sym_3282
    aux_sym_1497 := L.aux_sym_1497
    fld_2390 := aux_lem_19641 H N' v
    fld_1588 := aux_lem_19641 H N' (v + p)
    aux_sym_3679 := h₁
    aux_sym_827 := h₂
    dist_fld_2 := h₃ }⟩

end aux_sym_9833
