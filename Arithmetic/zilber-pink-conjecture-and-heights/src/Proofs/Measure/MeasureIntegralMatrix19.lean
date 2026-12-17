module
public import Proofs.Measure.MeasureZmodPrime178
public import Proofs.Measure.MeasureIntegrableIntegral115
public import Proofs.Measure.MeasureIntegrableIntegralDefs14
public import Proofs.Measure.MeasureIntegralLinIndepEq2
public import Proofs.Measure.MeasureZmodPrimeNeZero8
public import Proofs.Measure.MeasureZmodPrime154
public import Proofs.Measure.MeasureIntegralZmodEq9
public import Proofs.Measure.MeasureIntegralMatrixEq8
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.ZMod.ZmodPrimeNnreal46
public import Proofs.Measure.MeasurableMeasureIntegrable151
public import Proofs.Measure.MeasureMatrixZmod31
public import Proofs.Measure.MeasureZmodPrime161
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureMatrixZmodEq21

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs1899
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_9833.Cone


variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem of_nnreal_lem_117 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (i : ℕ) : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem aux_lem_1379 {m : ℕ} {E V : aux_sym_1797 → ZMod (p ^ m)} (hE : AuxNs2909 (aux_sym_352 E V)) {i : ℕ} (hi : i < m) :
    AuxNs2909 (aux_sym_352 (aux_sym_1611 p i ∘ E) (aux_sym_1611 p i ∘ V)) := by
  have h := AuxNs2909.aux_sym_89 (AuxNs2909.of_zmod_lem_277 hE) (i := fun α : Fin 2 => (α, (⟨i, hi⟩ : Fin m)))
    (fun α β h => (Prod.ext_iff.1 h).1)
  refine aux_lem_21941.1 ?_
  convert h using 1
  funext ω α
  fin_cases α <;> rfl

theorem of_zmod_lem_200 {e f : aux_sym_1797 → ZMod p} (hE : AuxNs2909 (aux_sym_352 e f)) {b : ZMod p} (hb : b ≠ 0) (k : ZMod p) :
    AuxNs2909 fun ω => b * e ω + k * f ω := by
  have h := AuxNs1028.AuxNs4032.aux_lem_15142 (E := ![e, f]) (α := 0) (γ := 1) (AuxNs2909.aux_sym_2781 hE) (by decide)
    (Ne.isUnit hb) k
  simpa using AuxNs2909.aux_sym_62 h 0

variable {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {a c : ℕ → ℝ → ℝ≥0} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (n + 1))}

theorem zmod_dist_le_lem_27 (ha : AuxNs5949 (n + 1) a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) ≤
      dist (zmodPrimeNnrealDef_6 S (n + 1) a E₁ ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) c E₂)
        (zmodPrimeNnrealDef_6 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S (n + 1) c E₂) ^ 2 := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.aux_sym_9678
  obtain ⟨A, hA⟩ := ha.2.1
  set ϱ : ℝ≥0 := A + 1 with h_step_23086
  have h_step_2350 : ∀ μ ∈ aux_decl_165 p, a 0 μ ≤ ϱ := fun μ _ => (hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)
  have hc1 : AuxNs5949 (n + 1) c := ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  set T : aux_sym_1797 → ZMod p := aux_sym_1611 p n ∘ E₂ with hT
  set R : aux_sym_1797 → ZMod (p ^ n) := aux_sym_27 p n ∘ E₂ with hR
  set V : aux_sym_1797 → ZMod (p ^ (n + 1)) := fun ω => zmodDef_44 n (T ω) (R ω) with hV
  set L : aux_sym_1797 → ZMod (p ^ (n + 1)) := fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω with hL
  set L' : aux_sym_1797 → ZMod (p ^ (n + 1)) := fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω + κ * V ω with hL'
  set F : W.M.F := ϱ • aux_sym_9505 W T with hF
  set aux_sym_6463 := zmodPrimeNnrealDef_6 S (n + 1) a E₁ with hPa
  set aux_sym_8100 := zmodPrimeNnrealDef_6 S (n + 1) c E₂ with hPc
  set h_step_840 := zmodPrimeNnrealDef_6 S (n + 1) a L with h_step_31418
  set h_step_53613 := zmodPrimeNnrealDef_6 S (n + 1) a L' with h_step_32903
  have aux_sym_4735 : AuxNs2909 E₁ := hE.aux_decl_90
  have aux_sym_2947 : AuxNs2909 E₂ := hE.snd
  have aux_sym_7817 := aux_lem_14856 (n := n) hE
  have h_step_15824 := zmod_lem_120 (n := n) hE β κ
  have h_step_43994 := aux_lem_25797 (n := n) hE
  have h_step_73 : AuxNs2909 T := aux_sym_7817.snd
  have h_step_16104 : AuxNs2909 R := aux_sym_7817.aux_decl_90.snd
  have h_step_22935 : AuxNs2909 V := h_step_43994.snd
  have h_step_8996 : AuxNs2909 L := (AuxNs4970.aux_lem_15142 hE β _).aux_decl_90
  have h_step_15920 : AuxNs2909 L' := h_step_15824.aux_decl_90.aux_decl_90
  have aux_sym_459 : ∀ {Γ : Type} {Z : aux_sym_1797 → Γ} {x y : W.M.F}, aux_sym_34 Z x → aux_sym_34 Z y → aux_sym_34 Z (x ⊞₂ y) :=
    fun hx hy g hg => by rw [aux_sym_5795, hx g hg, hy g hg]
  have h_step_34216 : aux_sym_34 E₁ aux_sym_6463 := (aux_sym_460 S ha).eqv.aux_sym_35 aux_sym_4735
  have h_step_55787 : aux_sym_34 R aux_sym_8100 := (aux_eq_lem_12799 S hc (Nat.le_succ n) aux_sym_2947).1
  have h_step_561 : aux_sym_34 L h_step_840 := (aux_sym_460 S ha).eqv.aux_sym_35 h_step_8996
  have h_step_40738 : aux_sym_34 L' h_step_53613 := (aux_sym_460 S ha).eqv.aux_sym_35 h_step_15920
  have aux_sym_5389 : aux_sym_34 T F := ((aux_lem_8376 (W := W)).eqv.smul ϱ).aux_sym_35 h_step_73
  have h_step_46425 : AuxNs3846 F := ((aux_lem_8376 (W := W)).eqv.smul ϱ |>.aux_sym_35 h_step_73) |> fun _ => (aux_lem_8376.aux_sym_3123 T h_step_73).smul ϱ
  have h_step_4879 : AuxNs3846 aux_sym_6463 := (aux_sym_460 S ha).aux_sym_3123 E₁ aux_sym_4735
  have h_step_38966 : AuxNs3846 aux_sym_8100 := (aux_sym_460 S hc1).aux_sym_3123 E₂ aux_sym_2947
  have h_step_25813 : auxDef_10189 E₁ (aux_sym_352 E₁ R) := fun _ _ h => congrArg Prod.fst h
  have h_step_44628 : auxDef_10189 R (aux_sym_352 E₁ R) := fun _ _ h => congrArg Prod.snd h
  have h_step_19492 : auxDef_10189 L (aux_sym_352 E₁ R) := zmod_lem_123 _ _
  have h_step_55533 : auxDef_10189 T E₂ := fun _ _ h => by simp only [hT, Function.comp_apply, h]
  have h_step_35344 : auxDef_10189 R E₂ := fun _ _ h => by simp only [hR, Function.comp_apply, h]
  have h_step_11644 : auxDef_10189 L' (aux_sym_352 L' T) := fun _ _ h => congrArg Prod.fst h
  have h_step_17413 : auxDef_10189 T (aux_sym_352 L' T) := fun _ _ h => congrArg Prod.snd h
  have h_step_20892 : Indep T (aux_sym_352 E₁ R) := aux_sym_7817.aux_lem_150.symm
  have h_step_18663 : Indep R (aux_sym_352 L' T) := h_step_15824.aux_lem_150.symm
  have h_step_19392 : Indep L T := aux_sym_7817.aux_lem_150.mono h_step_19492 fun _ _ h => h
  have d0 : dist (F ⊞₂ (aux_sym_6463 ⊞₂ aux_sym_8100)) (F ⊞₂ (h_step_840 ⊞₂ aux_sym_8100)) = dist (aux_sym_6463 ⊞₂ aux_sym_8100) (h_step_840 ⊞₂ aux_sym_8100) :=
    (dist_eq_lem_62 h_step_20892 h_step_46425 aux_sym_5389 (aux_sym_459 (h_step_34216.mono h_step_25813) (h_step_55787.mono h_step_44628)) (aux_sym_459 (h_step_561.mono h_step_19492) (h_step_55787.mono h_step_44628))).1
  have aux_sym_5889 : F ⊞₂ (aux_sym_6463 ⊞₂ aux_sym_8100) = aux_sym_6463 ⊞₂ (F ⊞₂ aux_sym_8100) := by
    rw [(dist_eq_lem_62 h_step_20892 h_step_46425 aux_sym_5389 (h_step_34216.mono h_step_25813) (h_step_55787.mono h_step_44628)).2, aux_sym_7494 F aux_sym_6463,
      ← (dist_eq_lem_62 hE.aux_lem_150 h_step_4879 h_step_34216 (aux_sym_5389.mono h_step_55533) (h_step_55787.mono h_step_35344)).2]
  have h_step_14446 : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext ω
    simp only [hL, hL', hV, zmodDef_44]
    rw [show (p : ZMod (p ^ (n + 1))) * κ * E₂ ω = κ * ((p : ZMod (p ^ (n + 1))) * E₂ ω) by ring, zmod_eq_lem_46]
    simp only [hR, Function.comp_apply]
    ring
  have shift : h_step_840 ⊞₂ F = h_step_53613 ⊞₂ F := by
    have h := eq_of_zmod_nnreal_lem_49 S (fun t : ZMod p => (κ : ZMod (p ^ (n + 1))) * (t.val : ZMod (p ^ (n + 1)))) ha h_step_2350 h_step_8996 h_step_19392
    rw [h_step_14446] at h
    exact h.symm
  have aux_sym_423 : F ⊞₂ (h_step_840 ⊞₂ aux_sym_8100) = h_step_53613 ⊞₂ (F ⊞₂ aux_sym_8100) := by
    rw [(dist_eq_lem_62 h_step_20892 h_step_46425 aux_sym_5389 (h_step_561.mono h_step_19492) (h_step_55787.mono h_step_44628)).2, aux_sym_7494 F h_step_840, shift]
    have h1 := (dist_eq_lem_62 h_step_18663 h_step_38966 h_step_55787 (aux_sym_5389.mono h_step_17413) (h_step_40738.mono h_step_11644)).2
    calc (h_step_53613 ⊞₂ F) ⊞₂ aux_sym_8100 = aux_sym_8100 ⊞₂ (F ⊞₂ h_step_53613) := by rw [aux_sym_7494, aux_sym_7494 h_step_53613 F]
      _ = (aux_sym_8100 ⊞₂ F) ⊞₂ h_step_53613 := h1
      _ = h_step_53613 ⊞₂ (F ⊞₂ aux_sym_8100) := by rw [aux_sym_7494, aux_sym_7494        aux_sym_8100 F]
  set h_step_37974 : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then (fun _ => ϱ) else aux_sym_9833.aux_sym_23 p (c (i - 1)) with h_step_52524
  have h_step_33313 : ∀ i, aux_sym_5666 p (h_step_37974 i) := by
    intro i
    rcases i with _ | i
    · simp only [h_step_52524, ite_true]
      exact ⟨measurable_const, ⟨ϱ, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩
    · simp only [h_step_52524, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact of_nnreal_lem_117 hc i
  have h_step_25829 : aux_sym_1611 p 0 ∘ V = T := funext fun ω => eq_of_zmod_lem_205 _ _
  have h_step_5940 : aux_sym_5456 p n ∘ V = R := funext fun ω => eq_of_zmod_lem_201 _ _
  have h_step_19387 : ∀ i, aux_sym_1611 p (i + 1) ∘ V = aux_sym_1611 p i ∘ R := fun i => funext fun ω => by
    simp only [Function.comp_apply, hV]
    rw [← aux_sym_10377, eq_of_zmod_lem_201]
  have h_step_50981 : AuxNs2909 fun ω α => ![E₁, V] α ω := AuxNs2909.aux_sym_2781 h_step_43994
  obtain ⟨𝒦, h_step_11735⟩ := aux_exists_lem_532 D h_step_50981
  have aux_sym_1898 : F ⊞₂ nnreal_aux_3 D n (fun i => aux_sym_9833.aux_sym_23 p (c i)) R = nnreal_aux_3 D (n + 1) h_step_37974 V := by
    have hb : ∀ i < n + 1, D.aux_sym_2265 (h_step_37974 i) (aux_sym_1611 p i ∘ V) ∈ 𝒦 := fun i hi => by
      simpa using h_step_11735.aux_sym_2265 (h_step_33313 i) 1 i hi
    unfold nnreal_aux_3
    rw [aux_sym_4366.finset_eq_lem_29 h_step_11735.flat hb, h_step_25829]
    congr 1
    · simp only [hF, h_step_52524, ite_true]
      rw [show (fun _ : ℝ => ϱ) = ϱ • (fun _ : ℝ => (1 : ℝ≥0)) by funext; simp,
        AuxNs413.smul D (γ := fun _ => 1) ⟨measurable_const, ⟨1, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩ h_step_73]
      rw [show (fun _ : ℝ => (1 : ℝ≥0)) = 1 from rfl, D.one T h_step_73]
    · refine aux_eq_lem_11186 fun i _ => ?_
      rw [h_step_19387 i]
      simp [h_step_52524]
  have h_step_32348 : aux_sym_8100 = zmodPrimeNnrealDef_6 S n c R := (aux_eq_lem_12799 S hc (Nat.le_succ n) aux_sym_2947).2
  have h_step_13627 : Indep T R := (Indep.mono aux_sym_7817.aux_lem_150 h_step_44628 fun _ _ h => h).symm
  have h_step_18583 : aux_sym_34 R (zmodPrimeNnrealDef_6 S n c R) := by rw [← h_step_32348]; exact h_step_55787
  have nb := aux_sym_4366.aux_lem_14911 h_step_13627 h_step_46425 aux_sym_5389 (of_zmod_lem_9 h_step_16104).2 h_step_18583
    ((of_nnreal_lem_153 (D := D) (of_nnreal_lem_117 hc)).eqv.aux_sym_35 h_step_16104) ((n : ℝ≥0) / ϱ) (aux_lem_26495 S hc h_step_16104)
  have e1 : aux_sym_6141 W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ aux_sym_6141 W n R := by
    rw [(nnreal_eq_of_zmod_lem_2 h_step_22935).1, h_step_25829, h_step_5940, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)]
  have n1 : aux_sym_1256.aux_sym_7087 (aux_sym_6141 W (n + 1) V) (F ⊞₂ aux_sym_8100) (nnreal_aux_3 D (n + 1) h_step_37974 V) := by
    rw [e1, h_step_32348, ← aux_sym_1898]
    exact nb
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  set g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![(β : ZMod (p ^ (n + 1))), (κ : ZMod (p ^ (n + 1))); 0, 1]
    with hg
  set g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 0; 0, 1] with hg₁
  have aux_sym_10248 : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg, Matrix.det_fin_two_of])
  have h_step_50421 : IsUnit g₁ := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg₁, Matrix.det_fin_two_of])
  have aux_sym_5533 : aux_sym_378 (g 0) ![E₁, V] = L' := by funext ω; simp [aux_sym_378, Fin.sum_univ_two, hg, hL']
  have aux_sym_10738 : aux_sym_378 (g 1) ![E₁, V] = V := by funext ω; simp [aux_sym_378, Fin.sum_univ_two, hg]
  have h_step_40677 : aux_sym_378 (g₁ 0) ![E₁, V] = E₁ := by funext ω; simp [aux_sym_378, Fin.sum_univ_two, hg₁]
  have aux_sym_9289 : aux_sym_378 (g₁ 1) ![E₁, V] = V := by funext ω; simp [aux_sym_378, Fin.sum_univ_two, hg₁]
  have aux_sym_9287 : aux_sym_1611 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [aux_sym_1611]
  have h_step_4138 : aux_sym_1611 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [aux_sym_1611, ZMod.val_one]
  have h_step_42993 : ∀ i, aux_sym_623 i (g 0) ![E₁, V] = fun ω => aux_sym_1611 p 0 (β : ZMod (p ^ (n + 1))) * aux_sym_1611 p i (E₁ ω) +
      aux_sym_1611 p 0 (κ : ZMod (p ^ (n + 1))) * aux_sym_1611 p i (V ω) := by
    intro i; funext ω; simp [aux_sym_623, aux_sym_378, Fin.sum_univ_two, hg]
  have h_step_47463 : ∀ i, aux_sym_623 i (g 1) ![E₁, V] = aux_sym_1611 p i ∘ V := by
    intro i; funext ω; simp [aux_sym_623, aux_sym_378, Fin.sum_univ_two, hg, aux_sym_9287, h_step_4138]
  have h_step_16125 : ∀ i, aux_sym_623 i (g₁ 0) ![E₁, V] = aux_sym_1611 p i ∘ E₁ := by
    intro i; funext ω; simp [aux_sym_623, aux_sym_378, Fin.sum_univ_two, hg₁, aux_sym_9287, h_step_4138]
  have h_step_48526 : ∀ i, aux_sym_623 i (g₁ 1) ![E₁, V] = aux_sym_1611 p i ∘ V := by
    intro i; funext ω; simp [aux_sym_623, aux_sym_378, Fin.sum_univ_two, hg₁, aux_sym_9287, h_step_4138]
  have h_step_21004 : auxDef_10189 T V := fun ω ω' h => by
    have := congrArg (aux_sym_1611 p 0) h
    simpa [hV, eq_of_zmod_lem_205] using this
  have h_step_49789 : auxDef_10189 R V := fun ω ω' h => by
    have := congrArg (aux_sym_5456 p n) h
    simpa [hV, eq_of_zmod_lem_201] using this
  have aux_sym_3082 : aux_sym_34 V (F ⊞₂ aux_sym_8100) := aux_sym_459 (aux_sym_5389.mono h_step_21004) (h_step_55787.mono h_step_49789)
  set γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => aux_sym_9833.aux_sym_23 p (a i), h_step_37974] with h_step_12806
  have hγ : ∀ α i, aux_sym_5666 p (γ α i) := by
    intro α i
    fin_cases α
    · exact of_nnreal_lem_117 ha i
    · exact h_step_33313 i
  have h_step_7673 := aux_sym_7565 h_step_50981 g aux_sym_10248 γ hγ ![h_step_53613, F ⊞₂ aux_sym_8100]
    (by intro α; fin_cases α
        · simpa [aux_sym_5533] using h_step_40738
        · simpa [aux_sym_10738] using aux_sym_3082)
    (by intro α; fin_cases α
        · simpa [aux_sym_5533, h_step_12806] using aux_lem_26495 S ha h_step_15920
        · simpa [aux_sym_10738, h_step_12806] using n1) hp
  have aux_sym_822 := aux_sym_7565 h_step_50981 g₁ h_step_50421 γ hγ ![aux_sym_6463, F ⊞₂ aux_sym_8100]
    (by intro α; fin_cases α
        · simpa [h_step_40677] using h_step_34216
        · simpa [aux_sym_9289] using aux_sym_3082)
    (by intro α; fin_cases α
        · simpa [h_step_40677, h_step_12806] using aux_lem_26495 S ha aux_sym_4735
        · simpa [aux_sym_9289, h_step_12806] using n1) hp
  rw [AuxNs2796.finset_eq_lem_94, AuxNs2796.finset_eq_lem_94] at aux_sym_822 h_step_7673
  simp only [h_step_42993, h_step_47463, h_step_16125, h_step_48526, h_step_12806, Matrix.cons_val_zero, Matrix.cons_val_one] at aux_sym_822 h_step_7673
  set Y := aux_sym_4518 (Finset.range (n + 1)) (fun i => D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (a i)) (aux_sym_1611 p i ∘ E₁)) ⊞₂
    aux_sym_4518 (Finset.range (n + 1)) (fun i => D.aux_sym_2265 (h_step_37974 i) (aux_sym_1611 p i ∘ V)) with hY
  set Y' := aux_sym_4518 (Finset.range (n + 1)) (fun i => D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (a i)) fun ω =>
      aux_sym_1611 p 0 (β : ZMod (p ^ (n + 1))) * aux_sym_1611 p i (E₁ ω) + aux_sym_1611 p 0 (κ : ZMod (p ^ (n + 1))) * aux_sym_1611 p i (V ω)) ⊞₂
    aux_sym_4518 (Finset.range (n + 1)) (fun i => D.aux_sym_2265 (h_step_37974 i) (aux_sym_1611 p i ∘ V)) with hY'
  obtain ⟨B, hB⟩ := AuxNs2909.aux_exists_lem_448 h_step_50981
  obtain ⟨h_step_14826, aux_sym_2786, -, -, -, aux_sym_5284⟩ := lt_of_zmod_lem_11 (W := W) h_step_50981 hB
  have aux_sym_878 : ∀ (s : Finset ℕ) (u : ℕ → W.M.F), (∀ i ∈ s, aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (n + 1) ![E₁, V]) h_step_14826 (u i)) →
      aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (n + 1) ![E₁, V]) h_step_14826 (aux_sym_4518 s u) := by
    intro s u hu
    unfold aux_sym_4518
    have key : ∀ l : List ℕ, (∀ i ∈ l, aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (n + 1) ![E₁, V]) h_step_14826 (u i)) →
        aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (n + 1) ![E₁, V]) h_step_14826 ((l.map u).foldr (· ⊞₂ ·) 0) := by
      intro l
      induction l with
      | nil => intro _; simpa using aux_sym_2786.aux_sym_5039 aux_sym_2786.aux_sym_5519 0
      | cons x l ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact aux_sym_2786.aux_lem_29127 (h x (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)
  have h_step_52681 : ∀ i < n + 1, ∀ (δ : ℝ → ℝ≥0), aux_sym_5666 p δ → ∀ f : aux_sym_1797 → ZMod p, AuxNs2909 f →
      auxDef_10189 f (fun ω α => aux_sym_1611 p i (![E₁, V] α ω)) →
      aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (n + 1) ![E₁, V]) h_step_14826 (D.aux_sym_2265 δ f) :=
    fun i hi δ hδ f hf hfo => aux_sym_5284 i hi _ (((D.aux_sym_2841 hδ).eqv.aux_sym_35 hf).mono hfo)
  have h_step_2804 : ∀ i < n + 1, AuxNs2909 (aux_sym_352 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ V)) := fun i hi => aux_lem_1379 h_step_43994 hi
  have h_step_38296 : ∀ i, auxDef_10189 (aux_sym_1611 p i ∘ E₁) (fun ω α => aux_sym_1611 p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 0
  have h_step_49770 : ∀ i, auxDef_10189 (aux_sym_1611 p i ∘ V) (fun ω α => aux_sym_1611 p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 1
  have h_step_14872 : ∀ i (b k : ZMod p), auxDef_10189 (fun ω => b * aux_sym_1611 p i (E₁ ω) + k * aux_sym_1611 p i (V ω))
      (fun ω α => aux_sym_1611 p i (![E₁, V] α ω)) := fun i b k ω ω' h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [h0, h1]
  have aux_sym_8232 : aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (n + 1) ![E₁, V]) h_step_14826
      (aux_sym_4518 (Finset.range (n + 1)) fun i => D.aux_sym_2265 (h_step_37974 i) (aux_sym_1611 p i ∘ V)) :=
    aux_sym_878 _ _ fun i hi => h_step_52681 i (Finset.mem_range.1 hi) _ (h_step_33313 i) _ (h_step_2804 i (Finset.mem_range.1 hi)).snd (h_step_49770 i)
  have kY : aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (n + 1) ![E₁, V]) h_step_14826 Y :=
    aux_sym_2786.aux_lem_29127 (aux_sym_878 _ _ fun i hi => h_step_52681 i (Finset.mem_range.1 hi) _ (of_nnreal_lem_117 ha i) _
      (h_step_2804 i (Finset.mem_range.1 hi)).aux_decl_90 (h_step_38296 i)) aux_sym_8232
  have h_step_42143 : aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (n + 1) ![E₁, V]) h_step_14826 Y' :=
    aux_sym_2786.aux_lem_29127 (aux_sym_878 _ _ fun i hi => h_step_52681 i (Finset.mem_range.1 hi) _ (of_nnreal_lem_117 ha i) _
      (of_zmod_lem_200 (h_step_2804 i (Finset.mem_range.1 hi)) (zmod_ne_zero_lem_12 β) _) (h_step_14872 i _ _)) aux_sym_8232
  have aux_sym_5730 : distNnrealIInfDef (zmodFinsetDef_2 W (n + 1) ![E₁, V]) (aux_sym_6463 ⊞₂ (F ⊞₂ aux_sym_8100)) (h_step_53613 ⊞₂ (F ⊞₂ aux_sym_8100)) = dist Y Y' := by
    rw [aux_sym_822.aux_eq_lem_4816, aux_eq_lem_4090, h_step_7673.aux_eq_lem_4816, aux_eq_lem_4090, dist_eq_lem_57 aux_sym_2786 kY h_step_42143]
  have key : dist Y Y' ^ 2 =
      ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((aux_sym_9833.aux_sym_23 p (a i) μ - h_step_37974 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m :=
    integral_dist_mem_of_zmod_lem D h_step_43994 (zmod_ne_zero_lem_12 β) (zmod_ne_zero_lem_12 κ) (of_nnreal_lem_117 ha) h_step_33313
  have arith : ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((aux_sym_9833.aux_sym_23 p (a i) μ - h_step_37974 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m =
      2 * ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) := by
    rw [AuxNs413.aux_sym_3515 D hp, Finset.sum_range_succ', Finset.mul_sum]
    have h0 : ∫ μ, ((aux_sym_9833.aux_sym_23 p (a 0) μ - h_step_37974 0 μ : ℝ≥0) : ℝ) ^ 2 ∂measureEnnrealDef p = 0 := by
      have : ∀ μ, aux_sym_9833.aux_sym_23 p (a 0) μ - h_step_37974 0 μ = 0 := fun μ => by
        simp only [h_step_52524, ite_true]
        exact tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans
          ((hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)))
      simp [this]
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    unfold integralPrimeNnrealDef
    congr 1
    funext μ
    simp only [h_step_52524, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : μ ∈ aux_decl_165 p
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem h, sq]
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem h]
  have hd : dist Y Y' ≤ dist (aux_sym_6463 ⊞₂ (F ⊞₂ aux_sym_8100)) (h_step_53613 ⊞₂ (F ⊞₂ aux_sym_8100)) := aux_sym_5730 ▸ dist_le_lem_277 _ _ _
  calc 2 * ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m)) (aux_sym_9833.aux_sym_23 p (a (m + 1) - c m))
      = dist Y Y' ^ 2 := by rw [key, arith]
    _ ≤ dist (aux_sym_6463 ⊞₂ (F ⊞₂ aux_sym_8100)) (h_step_53613 ⊞₂ (F ⊞₂ aux_sym_8100)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = dist (aux_sym_6463 ⊞₂ aux_sym_8100) (h_step_840 ⊞₂ aux_sym_8100) ^ 2 := by rw [← aux_sym_5889, ← aux_sym_423, d0]

end aux_sym_9833.AuxNs1899
