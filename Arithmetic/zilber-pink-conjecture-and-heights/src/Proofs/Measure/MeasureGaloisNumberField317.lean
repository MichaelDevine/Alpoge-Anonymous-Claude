module
public import Proofs.Measure.MeasureGaloisNumberFieldNonempty6
import Proofs.Measure.MeasureGaloisNumberFieldNe14
import Proofs.Measure.MeasureFinsetCardLe2
import Proofs.Measure.MeasureGaloisNumberFieldEq166
import Proofs.Measure.MeasurableMeasureGaloisNe2
import Proofs.Measure.MeasureGaloisNumberFieldEq146
import Proofs.General.AuxIffLemmas3
import Proofs.ZMod.ZmodFinsetCardLe5
import Proofs.Measure.MeasureZmodPrime136
import Proofs.ZMod.ZmodFinsetCard14
import Proofs.Measure.MeasureLogFinsetEq2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureZmodLog28
import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field



open MeasureGaloisNs225

namespace AuxNs1686.AuxNs6106
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}
  (T : w.AuxNs6106 ω Y ζ)

theorem of_alg_hom_lem_130 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    AuxNs2909 (T.algHomDef_98 β N') := by
  have hM := aux_le_lem_5887 w hY hN
  haveI : NeZero (w.aux_sym_1597 Y N') := ⟨by omega⟩
  have h : AuxNs2909 (aux_sym_352 (aux_sym_271 Y 0) (aux_sym_271 (w.aux_sym_1597 Y N') 1)) :=
    aux_sym_3104.2 ⟨AuxNs325.aux_lem_11655 hY 0, AuxNs325.aux_lem_11655 hM 1, AuxNs325.aux_lem_18645 (aux_ne_lem_21 (by norm_num))⟩
  exact aux_lem_17925 h (T.aux_sym_18 β N')

theorem of_alg_hom_lem_217 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    AuxNs2909 (T.algHomDef_73 β N') := by
  have hM := aux_le_lem_5887 w hY hN
  haveI : NeZero (w.aux_sym_1597 Y N') := ⟨by omega⟩
  have h : AuxNs2909 (aux_sym_352 (aux_sym_271 Y 0) (aux_sym_271 (w.aux_sym_1597 Y N') 2)) :=
    aux_sym_3104.2 ⟨AuxNs325.aux_lem_11655 hY 0, AuxNs325.aux_lem_11655 hM 2, AuxNs325.aux_lem_18645 (aux_ne_lem_21 (by norm_num))⟩
  exact aux_lem_17925 h (T.aux_sym_18 β N')

theorem aux_lem_31701 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    auxDef_10189 (aux_sym_9859 (w.finsetDef_213 Y N')) (aux_sym_352 (T.algHomDef_98 β N') (T.algHomDef_73 β N')) := by
  have hM := aux_le_lem_5887 w hY hN
  haveI : NeZero (w.aux_sym_1597 Y N') := ⟨by omega⟩
  intro o o' h
  have h1 : T.algHomDef_98 β N' o = T.algHomDef_98 β N' o' := congrArg Prod.fst h
  have h2 : T.algHomDef_73 β N' o = T.algHomDef_73 β N' o' := congrArg Prod.snd h
  have e1 : (aux_sym_271 Y 0 o, aux_sym_271 (w.aux_sym_1597 Y N') 1 o) = (aux_sym_271 Y 0 o', aux_sym_271 (w.aux_sym_1597 Y N') 1 o') :=
    (T.aux_sym_18 β N').injective h1
  have e2 : (aux_sym_271 Y 0 o, aux_sym_271 (w.aux_sym_1597 Y N') 2 o) = (aux_sym_271 Y 0 o', aux_sym_271 (w.aux_sym_1597 Y N') 2 o') :=
    (T.aux_sym_18 β N').injective h2
  simp only [Prod.mk.injEq] at e1 e2
  funext ⟨m, hm⟩
  simp only [AuxNs1686.finsetDef_213, aux_sym_9833.finsetDef_12, Finset.mem_insert, Finset.mem_singleton] at hm
  show o m = o' m
  rcases hm with rfl | rfl | rfl
  · have e := e1.1
    rw [AuxNs325.aux_lem_7182 hY, AuxNs325.aux_lem_7182 hY] at e
    exact (AuxNs325.aux_sym_2394 _ _).injective e
  · have e := e1.2
    rw [AuxNs325.aux_lem_7182 hM, AuxNs325.aux_lem_7182 hM] at e
    exact (AuxNs325.aux_sym_2394 _ _).injective e
  · have e := e2.2
    rw [AuxNs325.aux_lem_7182 hM, AuxNs325.aux_lem_7182 hM] at e
    exact (AuxNs325.aux_sym_2394 _ _).injective e

theorem of_alg_hom_lem_119 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (i : Fin 2) : Loc (T.V β N' i) := by
  have hU := of_alg_hom_lem_93 T β N'
  have hU' := of_alg_hom_lem_149 T β N'
  fin_cases i
  · exact (aux_lem_20449 Y (w.aux_sym_1597 Y N')).aux_decl_1006 hU
  · refine (aux_lem_20449 Y (w.aux_sym_1597 Y N')).aux_decl_1006 fun o o' h => ?_
    simp only [AuxNs1686.AuxNs6106.V, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hU o o' h, hU' o o' h]

theorem of_alg_hom_lem_220 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) : auxDef_10189 (T.AuxNs34 β N' l) (aux_sym_9859 (w.finsetDef_213 Y N')) := by
  have hf := of_alg_hom_lem_95 T β N' l
  intro o o' h
  refine hf o o' ?_
  have g : ∀ (q k : ℕ), aux_sym_225 q k ∈ w.finsetDef_213 Y N' → aux_sym_271 q k o = aux_sym_271 q k o' := by
    intro q k hk
    have := congrFun h ⟨aux_sym_225 q k, hk⟩
    simp only [aux_sym_271]
    exact congrArg (fun x : Fin _ => ((x : ℕ) : ZMod q)) this
  have m0 : aux_sym_225 Y 0 ∈ w.finsetDef_213 Y N' := by simp [AuxNs1686.finsetDef_213, aux_sym_9833.finsetDef_12]
  have m1 : aux_sym_225 (w.aux_sym_1597 Y N') 1 ∈ w.finsetDef_213 Y N' := by simp [AuxNs1686.finsetDef_213, aux_sym_9833.finsetDef_12]
  have aux_sym_1112 : aux_sym_225 (w.aux_sym_1597 Y N') 2 ∈ w.finsetDef_213 Y N' := by simp [AuxNs1686.finsetDef_213, aux_sym_9833.finsetDef_12]
  simp only [aux_sym_9805, aux_sym_352, g _ _ m0, g _ _ m1, g _ _ aux_sym_1112]

open AuxNs1028.AuxNs1232 in
theorem log_sqrt_le_of_alg_hom_lem_2 {K : Type} [Field K] (W : AuxStruct53 K) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (l : Bool × 𝓞 L) :
    aux_sym_2804 (aux_sym_9505 W (T.AuxNs34 β N' l)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.aux_sym_1597 Y N')) := by
  have hM := aux_le_lem_5887 w hY hN
  haveI : NeZero (w.aux_sym_1597 Y N') := ⟨by omega⟩
  set M := w.aux_sym_1597 Y N' with h_step_20107
  have hloc := aux_lem_20449 Y M
  have hf := of_alg_hom_lem_95 T β N' l
  have h_step_40752 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hH : aux_sym_4249.aux_sym_1256.H (aux_sym_9805 Y M) ≤ 2 * Real.log ((Y : ℝ) * M) := by
    have h := log_card_le_lem_12 hloc
    have hc : (Fintype.card (ZMod Y × ZMod M × ZMod M) : ℝ) = (Y : ℝ) * M * M := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * M * M) = Real.log Y + Real.log M + Real.log M := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * M) = Real.log Y + Real.log M :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg h_step_40752, Real.log_nonneg hM1]
  have e := aux_eq_lem_12804 (W := W) (hloc.aux_decl_1006 hf)
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (aux_le_lem_9674 hloc hf).trans hH))

theorem aux_eq_lem_272 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    ∃ g : auxDef_4947, aux_decl_574 g (T.V β N' 0) = (fun o => T.V β N' 0 o + T.V β N' 1 o) ∧
      aux_decl_574 g (T.V β N' 1) = fun o => -T.V β N' 1 o := by
  classical
  set M := w.aux_sym_1597 Y N' with h_step_20107
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = M - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, auxDef_1269 τ (auxDef_1269 τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = M - 2
    · (simp only [auxDef_1269, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [auxDef_1269, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({aux_sym_225 M 1, aux_sym_225 M 2} : Finset aux_sym_247), auxDef_1269 τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = M - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [auxDef_1269, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [auxDef_1269, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : auxDef_4947 := ⟨auxDef_4104 τ, ⟨_, aux_sym_1069.of_finset_lem_79 inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : aux_sym_1797), aux_decl_574 g (aux_sym_271 q l) o = ((o (auxDef_1269 τ (aux_sym_225 q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [aux_decl_574, Function.comp, aux_sym_271, g]
    rw [aux_sym_1069.aux_eq_lem_13566]
  have e1 : auxDef_1269 τ (aux_sym_225 M 1) = aux_sym_225 M 2 := by
    (simp only [auxDef_1269, aux_sym_225, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : auxDef_1269 τ (aux_sym_225 M 2) = aux_sym_225 M 1 := by
    (simp only [auxDef_1269, aux_sym_225, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : auxDef_1269 τ (aux_sym_225 Y 0) = aux_sym_225 Y 0 := by
    by_cases h : Y - 2 = M - 2
    · (simp only [auxDef_1269, aux_sym_225, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [auxDef_1269, aux_sym_225, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, aux_sym_271 M 1 (g.1.symm o) = aux_sym_271 M 2 o := by
    intro o
    have := hc M 1 o
    rw [e1] at this
    rw [show aux_sym_271 M 1 (g.1.symm o) = aux_decl_574 g (aux_sym_271 M 1) o from rfl, this]
    rfl
  have h2 : ∀ o, aux_sym_271 M 2 (g.1.symm o) = aux_sym_271 M 1 o := by
    intro o
    have := hc M 2 o
    rw [e2] at this
    rw [show aux_sym_271 M 2 (g.1.symm o) = aux_decl_574 g (aux_sym_271 M 2) o from rfl, this]
    rfl
  have h0 : ∀ o, aux_sym_271 Y 0 (g.1.symm o) = aux_sym_271 Y 0 o := by
    intro o
    have := hc Y 0 o
    rw [e0] at this
    rw [show aux_sym_271 Y 0 (g.1.symm o) = aux_decl_574 g (aux_sym_271 Y 0) o from rfl, this]
    rfl
  have hU : ∀ o, T.U β N' (g.1.symm o) = T.U' β N' o := by
    intro o
    show aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 (g.1.symm o), aux_sym_271 M 1 (g.1.symm o))) =
      aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 o, aux_sym_271 M 2 o))
    rw [h0 o, h1 o]
  have hU' : ∀ o, T.U' β N' (g.1.symm o) = T.U β N' o := by
    intro o
    show aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 (g.1.symm o), aux_sym_271 M 2 (g.1.symm o))) =
      aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 o, aux_sym_271 M 1 o))
    rw [h0 o, h2 o]
  refine ⟨g, ?_, ?_⟩
  · funext o
    show T.V β N' 0 (g.1.symm o) = T.V β N' 0 o + T.V β N' 1 o
    simp only [AuxNs1686.AuxNs6106.V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU]
    ring
  · funext o
    show T.V β N' 1 (g.1.symm o) = -T.V β N' 1 o
    simp only [AuxNs1686.AuxNs6106.V, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU, hU']
    ring

theorem aux_lem_4050 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes}
    (hP : P ∈ w.aux_sym_5458) (h_step_28053 : Y < (P : ℕ)) {n : ℕ} (hmN : (P : ℕ) ^ n ≤ N') :
    ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 (aux_sym_352 (E 0) (E 1)) ∧
      Indep (E 1) (aux_sym_352 (T.V β N' 0) (E 0)) ∧
      ∀ i, aux_sym_297 (fun o => E i o ≠ w.aux_sym_3555 P n (T.V β N' i o)) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have hM := aux_le_lem_5887 w hY hN
  haveI : NeZero (w.aux_sym_1597 Y N') := ⟨by omega⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set M := w.aux_sym_1597 Y N' with h_step_20107
  obtain ⟨h_step_5659, h_step_24605⟩ := (AuxNs1686.aux_lem_4050 w hP (n := n) (β := β) (T.of_alg_hom_lem_130 β hY hN)).choose_spec
  set E₀ := (AuxNs1686.aux_lem_4050 w hP (n := n) (β := β) (T.of_alg_hom_lem_130 β hY hN)).choose
  set R₀ : aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun o => w.aux_sym_3555 P n (T.U β N' o) with hR₀
  have h_step_41829 : auxDef_10189 R₀ (aux_sym_9805 Y M) := fun o o' h => by
    simp only [hR₀]
    rw [of_alg_hom_lem_93 T β N' o o' h]
  have h_step_5884 : Loc R₀ := (aux_lem_20449 Y M).aux_decl_1006 h_step_41829
  obtain ⟨aux_sym_5432, U₁, hdis, h_step_100, -, h_step_13814, h_step_16347⟩ :=
    AuxNs325.finset_le_lem_22 (Z := fun _ : aux_sym_1797 => ()) h_step_5884 h_step_5659 (AuxNs325.aux_lem_29309 h_step_5659.1) (w.finsetDef_213 Y N')
  set W := aux_sym_352 (aux_sym_352 (aux_sym_271 Y 0) (aux_sym_271 M 1)) (aux_sym_9859 U₁) with h_step_33335
  have h_step_23933 : DependsOn W ((({aux_sym_225 Y 0} ∪ {aux_sym_225 M 1}) ∪ U₁ : Finset aux_sym_247) : Set aux_sym_247) :=
    aux_sym_1069.aux_lem_1273
      (aux_sym_1069.aux_lem_1273 (AuxNs325.finset_lem_55 Y 0) (AuxNs325.finset_lem_55 M 1))
      (aux_sym_1069.of_finset_lem_354 U₁)
  have h_step_44610 : Loc W := ⟨_, h_step_23933⟩
  have h_step_17376 : aux_sym_225 M 2 ∈ w.finsetDef_213 Y N' := by simp [AuxNs1686.finsetDef_213, aux_sym_9833.finsetDef_12, h_step_20107]
  have h2U : aux_sym_225 M 2 ∉ U₁ := Finset.disjoint_left.1 hdis h_step_17376
  have h_step_16836 : Indep (aux_sym_271 M 2) W := by
    refine of_finset_lem_76 (AuxNs325.finset_lem_55 M 2) h_step_23933 ?_
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨aux_ne_lem_21 (by norm_num), aux_ne_lem_21 (by norm_num)⟩, h2U⟩
  have h_step_28231 : auxDef_10189 R₀ W := fun o o' h => by
    have h0 : aux_sym_271 Y 0 o = aux_sym_271 Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : aux_sym_271 M 1 o = aux_sym_271 M 1 o' := congrArg (fun x => x.1.2) h
    show w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 o, aux_sym_271 M 1 o))) =
      w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 o', aux_sym_271 M 1 o')))
    rw [h0, h1]
  have hZW : auxDef_10189 (aux_sym_352 (T.V β N' 0) aux_sym_5432) W := fun o o' h => by
    have h0 : aux_sym_271 Y 0 o = aux_sym_271 Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : aux_sym_271 M 1 o = aux_sym_271 M 1 o' := congrArg (fun x => x.1.2) h
    have ht : aux_sym_9859 U₁ o = aux_sym_9859 U₁ o' := congrArg Prod.snd h
    have hV : T.V β N' 0 o = T.V β N' 0 o' := by
      show aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 o, aux_sym_271 M 1 o)) =
        aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 o', aux_sym_271 M 1 o'))
      rw [h0, h1]
    have hE : aux_sym_5432 o = aux_sym_5432 o' := h_step_16347 o o' (by
      show (((), R₀ o), aux_sym_9859 U₁ o) = (((), R₀ o'), aux_sym_9859 U₁ o')
      rw [h_step_28231 o o' h, ht])
    show (T.V β N' 0 o, aux_sym_5432 o) = (T.V β N' 0 o', aux_sym_5432 o')
    rw [hV, hE]
  let G : (ZMod Y × ZMod M) × ((m : U₁) → Fin (AuxClass.size (m : aux_sym_247))) → ZMod M → ZMod ((P : ℕ) ^ n) :=
    fun v t => w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (v.1.1, t))) - w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (v.1.1, v.1.2)))
  have hG : ∀ (v : (ZMod Y × ZMod M) × ((m : U₁) → Fin (AuxClass.size (m : aux_sym_247)))) (S : Finset (ZMod ((P : ℕ) ^ n))),
      ((Finset.univ.filter fun x => G v x ∈ S).card : ℝ) / Fintype.card (ZMod M) ≤
        (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
    intro v S
    have := AuxNs6485.zmod_finset_le_of_alg_hom_lem_2 T β hY hN hP h_step_28053 v.1.1 (w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (v.1.1, v.1.2)))) S
    convert this using 4
  obtain ⟨aux_sym_10280, h_step_20877, h_step_36308, h_step_16818⟩ :=
    AuxNs6485.le_of_finset_card_lem_4 h_step_44610 (AuxNs325.aux_lem_11655 hM 2) h_step_16836 hZW G hG
  have h_step_8321 : ∀ o, G (W o) (aux_sym_271 M 2 o) = w.aux_sym_3555 P n (T.V β N' 1 o) := by
    intro o
    show w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 o, aux_sym_271 M 2 o))) -
        w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (T.aux_sym_18 β N' (aux_sym_271 Y 0 o, aux_sym_271 M 1 o))) = w.aux_sym_3555 P n (T.U' β N' o - T.U β N' o)
    rw [map_sub]
    rfl
  have aux_sym_6804 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have h_step_40752 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hm0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
  have aux_sym_989 : (((P : ℕ) ^ n : ℕ) : ℝ) / ((Y * N' : ℕ) : ℝ) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) aux_sym_6804]
    nlinarith [mul_nonneg hm0 aux_sym_6804.le]
  have hb1 : ((P : ℕ) ^ n : ℝ) / N' ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    rw [div_le_div_iff_of_pos_right aux_sym_6804]
    linarith
  refine ⟨![aux_sym_5432, aux_sym_10280], ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact aux_sym_3104.2 ⟨h_step_100, h_step_20877, (AuxNs325.aux_lem_22720 h_step_36308 (aux_sym_2975 _ _)).symm⟩
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using h_step_36308
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (h_step_13814.trans h_step_24605).trans aux_sym_989
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine le_trans (le_of_eq ?_) (h_step_16818.trans hb1)
      refine aux_sym_1069.aux_eq_lem_4678 fun o => ?_
      rw [h_step_8321 o]

theorem of_alg_hom_lem_72 (β : L ≃ₐ[ℚ] L) {S ζ' : ℝ} {n N' : ℕ} [NeZero Y] [NeZero N'] [NeZero (Y * N')] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hS : 1 ≤ S) (h_step_13787 : S ^ 5 ≤ (Y : ℝ)) (hIn : w.AuxStruct101 ω) (h_step_12496 : ω.AuxNs397 Y ζ') (hζ : ζ' ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w.zmodDef_130 ω S n (T.V β N') β (Y * N') := by
  have h_step_33655 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_step_33477 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨T.of_alg_hom_lem_119 β, ⟨T.algHomDef_98 β N', T.of_alg_hom_lem_130 β hY hN, rfl⟩, T.aux_eq_lem_272 β hY hN, ?_⟩
  intro P hP
  obtain ⟨h_step_28053, h_step_43370⟩ := h_step_12496 P hP
  have h_step_32314 : P ∈ w.aux_sym_5458 := hIn hP
  have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
  have h_step_5230 : 0 < (P : ℕ) := P.2.pos
  have h_step_43576 : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hP2 n
  have h_step_10908 : (1 : ℝ) ≤ 2 * Y := by linarith
  have h_step_23624 : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
  have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := h_step_23624 ▸ hq
  have h_step_7190 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have h_step_2030 : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
  have hmN : (P : ℕ) ^ n ≤ N' := by
    have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (Y : ℝ) ≤ 2 * Y := by linarith
        _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ h_step_10908 (by norm_num)
    have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
      have := h1.trans h_step_2030
      nlinarith
    exact_mod_cast h_step_43576.trans h2
  have h_step_1806 : 2 * ((P : ℕ) ^ n : ℝ) / N' ≤ aux_sym_358 S := by
    have h_step_21643 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
      calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
        _ = (S ^ 5) ^ 5 := by ring
        _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h_step_13787 5
    have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
      have h_step_504 : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
      rw [h_step_504] at h_step_2030
      nlinarith [pow_pos h_step_33655 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
    rw [aux_sym_358, div_le_iff₀ h_step_7190]
    rw [inv_pow]
    calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
      _ ≤ (S ^ 20)⁻¹ * N' := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_left h_step_21643 (by positivity)
          _ ≤ N' := hA
  obtain ⟨E, hU, hI, he⟩ := T.aux_lem_4050 β hY hN h_step_32314 h_step_28053 hmN
  have hE : E = ![E 0, E 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨E, ⟨?_, fun α => (he α).trans h_step_1806⟩, hI⟩
  rw [hE]
  exact aux_iff_lem_313.2 hU

end AuxNs1686.AuxNs6106

end aux_sym_9833.Field.AuxNs305
