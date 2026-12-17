module
public import Proofs.Measure.MeasurableMeasureNnreal8
public import Proofs.General.AuxLeLemmas182
public import Proofs.Measure.MeasureZmodPrime173
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Metric.ZmodPrimeDistLe25
public import Proofs.Measure.MeasureZmodPrime170
public import Proofs.Measure.MeasureDistNnreal22
public import Proofs.Measure.MeasureZmodPrimeLe84
public import Proofs.Measure.MeasurePrimeNnreal9
public import Proofs.Measure.MeasureZmodFilterLe30

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1439
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} {n : ℕ}

theorem aux_lem_22841 (hW : auxDef_5356) {t lam e aux_sym_5898 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : AuxNs6633.NnrealStruct4 t lam e aux_sym_5898 k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ aux_decl_165 p) :
    Cone.nnrealDef_125 (AuxNs6633.aux_sym_6180 t lam e om n) (AuxNs6633.auxDef_222 t lam e om n) i μ =
      (AuxNs6633.nnrealDef_9 t lam e om n + (1 / 2 : ℝ≥0) • Cone.auxDef_5939 (n + 1) 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := AuxNs6633.aux_lem_7883 h hμ0
  have hn : 1 ≤ n := by
    have h1 := h.fld_2754
    have h2 : 0 < 1 / (2 * e) := by have := h.aux_sym_1729; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  apply NNReal.eq
  rcases i with _ | m
  · obtain ⟨-, -, h3, h4⟩ := AuxNs6633.aux_le_lem_7806 h hμ0 0
    simp only [Cone.nnrealDef_125, Pi.add_apply, Pi.smul_apply, Cone.auxDef_5939, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, h4 (Nat.zero_le _), (h3 hn).2.2.1, (Nat.succ_pos n), ↓reduceIte]
    simp [AuxNs4213.auxDef_6431]
  · obtain ⟨-, -, h3, h4⟩ := AuxNs6633.aux_le_lem_7806 h hμ0 (m + 1)
    obtain ⟨-, -, h_step_54981, -⟩ := AuxNs6633.aux_le_lem_7806 h hμ0 m
    rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
    · have hm : m < n := by omega
      simp only [Cone.nnrealDef_125, Pi.add_apply, Pi.smul_apply, Cone.auxDef_5939, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 hlt.le, (h_step_54981 hm).2.2.2.2, (h3 hlt).2.2.1,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      simp [AuxNs4213.auxDef_6431, AuxNs4213.aux_sym_181]
    · have hm : m < n := by omega
      have hx := AuxNs4213.aux_eq_lem_8896 hy
      have hu : AuxNs6633.nnrealDef_9 t lam e om n (m + 1) μ = 0 := by
        simp [AuxNs6633.nnrealDef_9, AuxNs6633.aux_sym_212, hμ0, heq]
      simp only [Cone.nnrealDef_125, Pi.add_apply, Pi.smul_apply, Cone.auxDef_5939, smul_eq_mul, NNReal.coe_add,
        NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, h4 heq.le, (h_step_54981 hm).2.2.2.2, hu,
        (show m + 1 < n + 1 by omega), ↓reduceIte]
      have hx' : AuxNs4213.auxDef_6431 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) n (m + 1) = 1 / 2 := by
        rw [heq]; exact hx
      simp only [AuxNs4213.auxDef_6431, AuxNs4213.aux_sym_181] at hx'
      convert hx' using 1 <;> norm_num
    · have ha : AuxNs6633.aux_sym_6180 t lam e om n (m + 1) μ = 0 := by
        simp [AuxNs6633.aux_sym_6180, AuxNs6633.aux_sym_212, hμ0, show ¬ m + 1 ≤ n by omega]
      have hu : AuxNs6633.nnrealDef_9 t lam e om n (m + 1) μ = 0 := by
        simp [AuxNs6633.nnrealDef_9, AuxNs6633.aux_sym_212, hμ0, show ¬ m + 1 < n by omega]
      simp [Cone.nnrealDef_125, Cone.auxDef_5939, ha, hu, show ¬ m + 1 < n + 1 by omega]

theorem aux_lem_16140 (hW : auxDef_5356) {t lam e aux_sym_5898 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : AuxNs6633.NnrealStruct4 t lam e aux_sym_5898 k i₀ n om) (i : ℕ) (μ : ℝ) (hμ : μ ∈ aux_decl_165 p) :
    Cone.nnrealDef_162 (AuxNs6633.aux_sym_6180 t lam e om n) (AuxNs6633.auxDef_222 t lam e om n) i μ =
      (AuxNs6633.nnrealDef_130 t lam e om n + (1 / 2 : ℝ≥0) • Cone.auxDef_5939 n 1) i μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  apply NNReal.eq
  rcases lt_or_ge i n with hlt | aux_sym_1561
  · obtain ⟨-, -, h3, -⟩ := AuxNs6633.aux_le_lem_7806 h hμ0 i
    obtain ⟨-, -, -, h4⟩ := AuxNs6633.aux_le_lem_7806 h hμ0 (i + 1)
    simp only [Cone.nnrealDef_162, Pi.add_apply, Pi.smul_apply, Cone.auxDef_5939, smul_eq_mul, NNReal.coe_add,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_div, h4 (by omega), (h3 hlt).2.2.2.2, (h3 hlt).2.2.2.1,
      hlt, ↓reduceIte]
    simp [AuxNs4213.auxDef_6884, AuxNs4213.aux_sym_181]
  · have ha : AuxNs6633.aux_sym_6180 t lam e om n (i + 1) μ = 0 := by
      simp [AuxNs6633.aux_sym_6180, AuxNs6633.aux_sym_212, hμ0, show ¬ i + 1 ≤ n by omega]
    have hc : AuxNs6633.auxDef_222 t lam e om n i μ = 0 := by
      simp [AuxNs6633.auxDef_222, AuxNs6633.aux_sym_212, hμ0, show ¬ i < n by omega]
    have hu : AuxNs6633.nnrealDef_130 t lam e om n i μ = 0 := by
      simp [AuxNs6633.nnrealDef_130, AuxNs6633.aux_sym_212, hμ0, show ¬ i < n by omega]
    simp [Cone.nnrealDef_162, Cone.auxDef_5939, ha, hc, hu, show ¬ i < n by omega]

theorem of_nnreal_lem_189 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) : AuxNs5949 (n + 1) a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (by omega)⟩

theorem of_nnreal_lem_350 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 m a) (t : ℝ≥0) : AuxNs5949 m (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hanti i μ
  · simp [hz i hi]

theorem aux_lem_710 {m j : ℕ} (hj : j ≤ m) : AuxNs5949 m (Cone.auxDef_5939 j 1) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Cone.auxDef_5939]; split_ifs <;> exact measurable_const
  · simp only [Cone.auxDef_5939]; split_ifs <;> simp
  · simp only [Cone.auxDef_5939]; split_ifs with h1 h2 <;> simp; omega
  · simp [Cone.auxDef_5939, show ¬ i < j by omega]

theorem le_of_nnreal_lem_4 (hW : auxDef_5356) {t lam e aux_sym_5898 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : AuxNs6633.NnrealStruct4 t lam e aux_sym_5898 k i₀ n om) (m : ℕ) (μ : ℝ) (hμ : μ ∈ aux_decl_165 p) :
    AuxNs6633.nnrealDef_130 t lam e om n m μ ≤ AuxNs6633.nnrealDef_9 t lam e om n m μ ∧
      AuxNs6633.nnrealDef_9 t lam e om n (m + 1) μ ≤ AuxNs6633.nnrealDef_130 t lam e om n m μ := by
  have hμ0 : 0 < μ := by rw [hW.1 p] at hμ; exact lt_trans one_pos hμ.1
  have hy := AuxNs6633.aux_lem_7883 h hμ0
  rcases lt_or_ge m n with hm | hm
  · obtain ⟨-, -, h3, -⟩ := AuxNs6633.aux_le_lem_7806 h hμ0 m
    have hpi := AuxNs4213.aux_le_lem_7703 hy m hm
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, (h3 hm).2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.1]
    · rcases lt_or_ge (m + 1) n with hm' | hm'
      · obtain ⟨-, -, h_step_54981, -⟩ := AuxNs6633.aux_le_lem_7806 h hμ0 (m + 1)
        rw [← NNReal.coe_le_coe, (h_step_54981 hm').2.2.1, (h3 hm).2.2.2.1]; linarith [hpi.2.2.2]
      · have hu : AuxNs6633.nnrealDef_9 t lam e om n (m + 1) μ = 0 := by
          simp [AuxNs6633.nnrealDef_9, AuxNs6633.aux_sym_212, hμ0, show ¬ m + 1 < n by omega]
        rw [hu]; simp
  · have hu : ∀ j, n ≤ j → AuxNs6633.nnrealDef_9 t lam e om n j μ = 0 := fun j hj => by
      simp [AuxNs6633.nnrealDef_9, AuxNs6633.aux_sym_212, hμ0, show ¬ j < n by omega]
    have aux_sym_6589 : AuxNs6633.nnrealDef_130 t lam e om n m μ = 0 := by
      simp [AuxNs6633.nnrealDef_130, AuxNs6633.aux_sym_212, hμ0, show ¬ m < n by omega]
    rw [hu m hm, hu (m + 1) (by omega), aux_sym_6589]; exact ⟨le_rfl, le_rfl⟩

theorem nnreal_eq_of_prime_lem [Fact p.Prime] {W : zmodPrimeDef_17 p} (x y : W.M.F) : AuxNs355.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  simp only [box, smul_smul]
  norm_num

open AuxNs6633 in
theorem zmod_nnreal_of_prime_lem [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) (hW : auxDef_5356) {t lam e aux_sym_5898 : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : NnrealStruct4 t lam e aux_sym_5898 k i₀ n om) {v : ℤ} {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)}
    (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (n + 1))}
    {R R' : aux_sym_1797 → ρ} (hu : AuxNs2909 fun o => (E₁ o, E₂ o, R o, R' o))
    (aux_sym_3282 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o)
    (aux_sym_1497 : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = h_step_26997 o) :
    AuxNs355.mid ((zmodPrimeNnrealDef_6 S (n + 1) (aux_sym_6180 t lam e om n) E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) (auxDef_222 t lam e om n) E₂) ⊞₂ aux_sym_9505 W R)
        ((zmodPrimeNnrealDef_6 S (n + 1) (aux_sym_6180 t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
          zmodPrimeNnrealDef_6 S (n + 1) (auxDef_222 t lam e om n) E₂) ⊞₂ aux_sym_9505 W R') =
      Cone.zmodNnrealDef_14 S n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • aux_sym_9505 W (fun o => (E₁ o, h_step_26997 o, R o, R' o)) := by
  classical
  obtain ⟨hX, hY, hc, ha⟩ := aux_lem_14819 h
  have hn : n ≠ 0 := by
    have h1 := h.fld_2754
    have h2 : 0 < 1 / (2 * e) := by have := h.aux_sym_1729; positivity
    have h3 : (0 : ℝ) ≤ i₀ := Nat.cast_nonneg _
    have : (1 : ℝ) ≤ n := by linarith
    have : 1 ≤ n := by exact_mod_cast this
    omega
  have h_step_14865 : AuxNs2909 (aux_sym_352 E₁ (aux_sym_352 E₂ (aux_sym_352 R R'))) := hu
  obtain ⟨h_step_20940, h_step_12352, hi1⟩ := aux_sym_3104.1 h_step_14865
  obtain ⟨h_step_26162, h_step_10213, aux_sym_3241⟩ := aux_sym_3104.1 h_step_12352
  obtain ⟨hR, hR', h_step_49003⟩ := aux_sym_3104.1 h_step_10213
  have h_step_9092 : AuxNs2909 (aux_sym_352 (aux_sym_352 E₁ E₂) (aux_sym_352 R R')) := by
    have := h_step_14865.comp (aux_lem_18682 (Equiv.prodAssoc _ _ _).symm)
    convert this using 1
    funext ω; rfl
  obtain ⟨h_step_39701, -, h_step_9384⟩ := aux_sym_3104.1 h_step_9092
  have hi12 : Indep E₁ E₂ := (aux_sym_3104.1 h_step_39701).2.2
  obtain ⟨h_step_26645, h_step_39510⟩ := AuxNs1721.shift (f := fun o => (p : ZMod (p ^ (n + 1))) * E₂ o) h_step_20940 hi12
    (fun ω ω' hω => by simp only [hω])
  have hF : AuxNs2909 fun ω (α : Fin 2) => (![E₁, E₂] α) ω := by
    have := h_step_39701.comp (aux_lem_18682 (finTwoArrowEquiv (ZMod (p ^ (n + 1)))).symm)
    convert this using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, h_step_50765, hmem, hN, -⟩ := S.eq_zero_of_zmod_lem_25 (E := ![E₁, E₂]) hF
  have h_step_50040 : auxDef_10189 (fun ω (α : Fin 2) => (![E₁, E₂] α) ω) (aux_sym_352 E₁ E₂) := by
    intro ω ω' hω
    simp only [aux_sym_352, Prod.mk.injEq] at hω
    funext α
    fin_cases α <;> simp [hω.1, hω.2]
  have h_step_10567 : ∀ x ∈ ℒ, AuxNs3846 x ∧ aux_sym_34 (aux_sym_352 E₁ E₂) x := fun x hx => ⟨(hN x hx).1, (hN x hx).2.mono h_step_50040⟩
  have m1 : ∀ s, AuxNs5949 (n + 1) s → zmodPrimeNnrealDef_6 S (n + 1) s E₁ ∈ ℒ := fun s hs => hmem 0 _ (Cone.aux_sym_6999 S hs)
  have aux_sym_1112 : ∀ s, AuxNs5949 (n + 1) s → zmodPrimeNnrealDef_6 S (n + 1) s E₂ ∈ ℒ := fun s hs => hmem 1 _ (Cone.aux_sym_6999 S hs)
  have hf1 : auxDef_10189 E₁ (aux_sym_352 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have hf2 : auxDef_10189 E₂ (aux_sym_352 E₁ E₂) := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hfp : auxDef_10189 (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) (aux_sym_352 E₁ E₂) :=
    fun ω ω' hω => by
      simp only [aux_sym_352, Prod.mk.injEq] at hω
      simp only [hω.1, hω.2]
  have hfR : auxDef_10189 R (aux_sym_352 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1
  have h_step_38773 : auxDef_10189 R' (aux_sym_352 R R') := fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2
  have hc1 := of_nnreal_lem_189 hc
  have hX1 := of_nnreal_lem_189 hX
  have h_step_40752 := of_nnreal_lem_189 hY
  have hB1 : AuxNs5949 (n + 1) (Cone.auxDef_5939 (n + 1) 1) :=
    aux_lem_710 le_rfl
  have aux_sym_4104 : AuxNs5949 (n + 1) (Cone.auxDef_5939 n 1) :=
    aux_lem_710 n.le_succ
  set a := aux_sym_6180 t lam e om n with h_step_6211
  set c := auxDef_222 t lam e om n with h_step_12036
  set h_step_9718 : aux_sym_1797 → ZMod (p ^ (n + 1)) := fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o with h_step_7102
  set A := zmodPrimeNnrealDef_6 S (n + 1) a E₁ with h_step_49589
  set C := zmodPrimeNnrealDef_6 S (n + 1) c E₂ with h_step_18410
  set A' := zmodPrimeNnrealDef_6 S (n + 1) a h_step_9718 with h_step_26469
  have aux_sym_1756 := (S.aux_lem_5543 h_step_20940).2 _ (Cone.aux_sym_6999 S (E := E₁) ha)
  have aux_sym_2037 := (S.aux_lem_5543 h_step_26162).2 _ (Cone.aux_sym_6999 S (E := E₂) hc1)
  have h_step_15799 := (S.aux_lem_5543 h_step_26645).2 _ (Cone.aux_sym_6999 S (E := h_step_9718) ha)
  have h_step_16357 := Cone.zmod_lem_74 S ha hc h_step_39701 1 1
  have h_step_45126 : (fun ω => ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₁ ω +
      (p : ZMod (p ^ (n + 1))) * ((1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E₂ ω) = h_step_9718 := by
    funext ω; simp [h_step_7102]
  rw [h_step_45126] at h_step_16357
  set X := A ⊞₂ C with h_step_33328
  set X' := A' ⊞₂ C with h_step_48864
  have h_step_13420 : zmodPrimeNnrealDef_6 S (n + 1) (Cone.nnrealDef_125 a c) E₁ =
      zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_9 t lam e om n) E₁ ⊞₂ (1 / 2 : ℝ≥0) • zmodPrimeNnrealDef_6 S (n + 1) (Cone.auxDef_5939 (n + 1) 1) E₁ := by
    rw [Cone.aux_eq_lem_9027 S (fun i μ hμ => aux_lem_22841 hW h i μ hμ), Cone.aux_eq_lem_14879 S hX1 (of_nnreal_lem_350 hB1 _) h_step_20940,
      Cone.aux_lem_17964 S hB1 _ h_step_20940]
  have h_step_29835 : zmodPrimeNnrealDef_6 S (n + 1) (Cone.nnrealDef_162 a c) E₂ =
      zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_130 t lam e om n) E₂ ⊞₂ (1 / 2 : ℝ≥0) • zmodPrimeNnrealDef_6 S (n + 1) (Cone.auxDef_5939 n 1) E₂ := by
    rw [Cone.aux_eq_lem_9027 S (fun i μ hμ => aux_lem_16140 hW h i μ hμ), Cone.aux_eq_lem_14879 S h_step_40752 (of_nnreal_lem_350 aux_sym_4104 _) h_step_26162,
      Cone.aux_lem_17964 S aux_sym_4104 _ h_step_26162]
  set aux_sym_4627 := zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_9 t lam e om n) E₁ with h_step_45771
  set aux_sym_2618 := zmodPrimeNnrealDef_6 S (n + 1) (nnrealDef_130 t lam e om n) E₂ with h_step_40761
  set B₁ := zmodPrimeNnrealDef_6 S (n + 1) (Cone.auxDef_5939 (n + 1) 1) E₁ with h_step_29257
  set B₂ := zmodPrimeNnrealDef_6 S (n + 1) (Cone.auxDef_5939 n 1) E₂ with h_step_46733
  have h_step_10074 := m1 _ hX1
  have h_step_4316 := aux_sym_1112 _ h_step_40752
  have h_step_43631 := h_step_50765.smul (1 / 2) _ (m1 _ hB1)
  have h_step_12832 := h_step_50765.smul (1 / 2) _ (aux_sym_1112 _ aux_sym_4104)
  have h_step_36345 : (aux_sym_4627 ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (aux_sym_2618 ⊞₂ (1 / 2 : ℝ≥0) • B₂) ∈ ℒ :=
    h_step_50765.box _ (h_step_50765.box _ h_step_10074 _ h_step_43631) _ (h_step_50765.box _ h_step_4316 _ h_step_12832)
  have aux_sym_3414 : aux_sym_34 (aux_sym_352 R R') (aux_sym_9505 W R) := (aux_sym_9660 hR.1).mono hfR
  have h_step_4557 : aux_sym_34 (aux_sym_352 R R') (aux_sym_9505 W R') := (aux_sym_9660 hR'.1).mono h_step_38773
  have h_step_713 := fun {Γ : Type} (Z : aux_sym_1797 → Γ) => (aux_lem_5172 (X := W.M.F) Z).1
  have aux_sym_10766 : AuxNs3846 X := (aux_eq_lem_716 hi12 aux_sym_1756.1 aux_sym_1756.2 aux_sym_2037.2).2 aux_sym_2037.1
  have h_step_18419 : AuxNs3846 X' := (aux_eq_lem_716 h_step_39510 h_step_15799.1 h_step_15799.2 aux_sym_2037.2).2 aux_sym_2037.1
  have aux_sym_6232 : aux_sym_34 (aux_sym_352 E₁ E₂) X := (h_step_713 _).box _ (aux_sym_1756.2.mono hf1) _ (aux_sym_2037.2.mono hf2)
  have h_step_51699 : aux_sym_34 (aux_sym_352 E₁ E₂) X' := (h_step_713 _).box _ (h_step_15799.2.mono hfp) _ (aux_sym_2037.2.mono hf2)
  have h_step_44539 : AuxNs3846 (X ⊞₂ X') := by
    have e2 : X ⊞₂ X' = (2 : ℝ≥0) • AuxNs355.mid X X' := rfl
    rw [e2, h_step_16357, h_step_13420, h_step_29835]
    exact (hN _ h_step_36345).1.smul 2
  have aux_sym_4295 := (dist_eq_lem_155 h_step_9384 aux_sym_10766 h_step_18419 h_step_44539 aux_sym_6232 h_step_51699 aux_sym_3414 h_step_4557).2.2
  have hL : AuxNs355.mid ((zmodPrimeNnrealDef_6 S (n + 1) (aux_sym_6180 t lam e om n) E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) (auxDef_222 t lam e om n) E₂) ⊞₂ aux_sym_9505 W R)
      ((zmodPrimeNnrealDef_6 S (n + 1) (aux_sym_6180 t lam e om n) (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) ⊞₂
        zmodPrimeNnrealDef_6 S (n + 1) (auxDef_222 t lam e om n) E₂) ⊞₂ aux_sym_9505 W R') =
      ((aux_sym_4627 ⊞₂ (1 / 2 : ℝ≥0) • B₁) ⊞₂ (aux_sym_2618 ⊞₂ (1 / 2 : ℝ≥0) • B₂)) ⊞₂
        ((1 / 2 : ℝ≥0) • aux_sym_9505 W R ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W R') := by
    show AuxNs355.mid (X ⊞₂ aux_sym_9505 W R) (X' ⊞₂ aux_sym_9505 W R') = _
    rw [nnreal_eq_of_prime_lem, aux_sym_4295, aux_sym_7451, ← nnreal_eq_of_prime_lem, h_step_16357, h_step_13420, h_step_29835, aux_sym_7451]
  have h_step_55136 : aux_sym_27 p n ∘ E₁ = fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o := funext aux_sym_3282
  have h_step_48639 : aux_sym_27 p n ∘ E₂ = h_step_26997 := funext aux_sym_1497
  have h_step_37106 : aux_sym_27 p (n + 1) ∘ E₁ = E₁ := by funext o; simp [aux_sym_27]
  have h_step_7129 : zmodPrimeNnrealDef_6 S n (nnrealDef_9 t lam e om n) (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) = aux_sym_4627 := by
    rw [← h_step_55136, h_step_45771, (Cone.aux_eq_lem_12799 S hX n.le_succ h_step_20940).2]
  have h_step_31748 : zmodPrimeNnrealDef_6 S n (nnrealDef_130 t lam e om n) h_step_26997 = aux_sym_2618 := by
    rw [← h_step_48639, h_step_40761, (Cone.aux_eq_lem_12799 S hY n.le_succ h_step_26162).2]
  have h_step_43422 : aux_sym_9505 W E₁ = B₁ := by rw [h_step_29257, Cone.aux_lem_7330 S hW le_rfl h_step_20940, h_step_37106]
  have h_step_49258 : aux_sym_9505 W h_step_26997 = B₂ := by rw [h_step_46733, Cone.aux_lem_7330 S hW n.le_succ h_step_26162, h_step_48639]
  have hframe : Cone.AuxNs6901 h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => h_step_36706 o + (v : ZMod (p ^ n)) * h_step_26997 o) h_step_26997 := by
    refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp, ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [aux_sym_378, Fin.sum_univ_two]
    · funext ω; simp [aux_sym_378, Fin.sum_univ_two]
    · have hd : p ∣ p ^ n := dvd_pow_self p hn
      simp only [aux_sym_1611, pow_zero, Nat.div_one]
      simp only [aux_sym_4010, Units.val_one, one_mul]
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val, ZMod.cast_add hd, ZMod.cast_add hd, ZMod.cast_mul hd,
        ZMod.cast_mul hd, ZMod.cast_intCast hd, ZMod.cast_natCast hd, ZMod.natCast_zmod_val]
  have h_step_39849 : Cone.zmodNnrealDef_14 S n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997 ((v : ZMod p) : OnePoint (ZMod p)) =
      aux_sym_4627 ⊞₂ aux_sym_2618 := by
    rw [Cone.eq_of_zmod_lem_261 S hX hY (fun m μ hμ => le_of_nnreal_lem_4 hW h m μ hμ) h_step_53101 hframe, h_step_7129, h_step_31748]
  have h_step_4044 : auxDef_10189 (aux_sym_352 h_step_26997 (aux_sym_352 R R')) (aux_sym_352 E₂ (aux_sym_352 R R')) := fun ω ω' hω => by
    simp only [aux_sym_352, Prod.mk.injEq] at hω ⊢
    refine ⟨?_, hω.2⟩
    rw [← aux_sym_1497, ← aux_sym_1497, hω.1]
  have h_step_2835 : Indep E₁ (aux_sym_352 h_step_26997 (aux_sym_352 R R')) := hi1.mono (fun ω ω' h => h) h_step_4044
  have h_step_16162 : Indep h_step_26997 (aux_sym_352 R R') :=
    aux_sym_3241.mono (fun ω ω' hω => by rw [← aux_sym_1497, ← aux_sym_1497, hω]) (fun ω ω' h => h)
  have aux_sym_6735 : aux_sym_9505 W (fun o => (E₁ o, h_step_26997 o, R o, R' o)) = B₁ ⊞₂ (B₂ ⊞₂ (aux_sym_9505 W R ⊞₂ aux_sym_9505 W R')) := by
    rw [show (fun o => (E₁ o, h_step_26997 o, R o, R' o)) = aux_sym_352 E₁ (aux_sym_352 h_step_26997 (aux_sym_352 R R')) from rfl,
      (aux_sym_9780 h_step_2835).1, (aux_sym_9780 h_step_16162).1, (aux_sym_9780 h_step_49003).1, h_step_43422, h_step_49258]
  have h_step_17206 : aux_sym_34 E₁ ((1 / 2 : ℝ≥0) • B₁) :=
    (h_step_713 _).smul _ _ ((S.aux_lem_5543 h_step_20940).2 _ (Cone.aux_sym_6999 S (E := E₁) hB1)).2
  have h_step_14315 : aux_sym_34 (aux_sym_352 E₂ (aux_sym_352 R R')) ((1 / 2 : ℝ≥0) • B₂) :=
    ((h_step_713 _).smul _ _ ((S.aux_lem_5543 h_step_26162).2 _ (Cone.aux_sym_6999 S (E := E₂) aux_sym_4104)).2 : aux_sym_34 E₂ _).mono
      (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).1)
  set G := (1 / 2 : ℝ≥0) • aux_sym_9505 W R ⊞₂ (1 / 2 : ℝ≥0) • aux_sym_9505 W R' with h_step_30488
  have h_step_19982 : aux_sym_34 (aux_sym_352 R R') G := (h_step_713 _).box _ ((h_step_713 _).smul _ _ aux_sym_3414) _ ((h_step_713 _).smul _ _ h_step_4557)
  have h_step_13611 : aux_sym_34 (aux_sym_352 E₂ (aux_sym_352 R R')) G := h_step_19982.mono (fun ω ω' hω => (Prod.mk.injEq _ _ _ _ ▸ hω).2)
  have h_step_49090 := (dist_eq_lem_62 hi1 (hN _ h_step_43631).1 h_step_17206 h_step_14315 h_step_13611).2
  have h_step_32687 : (1 / 2 : ℝ≥0) • aux_sym_9505 W (fun o => (E₁ o, h_step_26997 o, R o, R' o)) =
      ((1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂) ⊞₂ G := by
    rw [aux_sym_6735, aux_sym_7451, aux_sym_7451, aux_sym_7451, h_step_49090]
  have hcomm := h_step_50765.aux_eq_lem_10110 h_step_10074 h_step_43631 h_step_4316 h_step_12832
  have mU : aux_sym_4627 ⊞₂ aux_sym_2618 ∈ ℒ := h_step_50765.box _ h_step_10074 _ h_step_4316
  have aux_sym_6617 : (1 / 2 : ℝ≥0) • B₁ ⊞₂ (1 / 2 : ℝ≥0) • B₂ ∈ ℒ := h_step_50765.box _ h_step_43631 _ h_step_12832
  have hfin := (dist_eq_lem_155 h_step_9384 (h_step_10567 _ mU).1 (h_step_10567 _ aux_sym_6617).1 (h_step_10567 _ (h_step_50765.box _ mU _ aux_sym_6617)).1 (h_step_10567 _ mU).2
    (h_step_10567 _ aux_sym_6617).2 (h_step_713 _).zero h_step_19982).2.2
  rw [aux_sym_4274, aux_sym_3680] at hfin
  rw [hL, hcomm, h_step_39849, h_step_32687, hfin]


end aux_sym_9833.AuxNs1439
