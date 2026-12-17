module
public import Proofs.ZMod.ZmodNnreal16
public import Proofs.Measure.MeasureGaloisNumberField315
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberFieldLe399
public import Proofs.Measure.MeasureGaloisNumberFieldLe390
public import Proofs.Galois.GaloisNumberFieldDist19
public import Proofs.Galois.GaloisNumberFieldDist24
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureIntegrableIntegralEq77
import Proofs.Measure.MeasurableMeasureIntegrable151
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureLinIndepZmodEq3
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Metric.DistNnrealEq8
import Proofs.Topology.EventuallyFilterDistDefs4
import Proofs.Measure.MeasureIntegralEventually2
import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.AuxNs5678

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs346.exit {w : AuxNs1686 L} {ω : AuxNs26} {β : L ≃ₐ[ℚ] L} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : w.AuxNs2627 ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) β (fun _ : Unit => q) B e) :
    Nonempty (w.AuxStruct96 ω β q n a (S ^ 3 + 1) (B + S ^ 30) (3 * (Real.sqrt (e + 1 / S) + 1 / S)) (aux_sym_358 S)
      (3 * (Real.sqrt (e + 1 / S) + 1 / S))) := by
  classical
  have hS : 100 ≤ S := hreg.1.1
  have h_step_50900 : S ^ 50 ≤ G := hreg.1.2.1
  have hω : w.AuxStruct101 ω := hreg.2.1
  by_cases h_step_36059 : ∃ X₀ : aux_sym_1797 → aux_sym_8728 w.D q, AuxNs2909 X₀
  swap
  · have h_step_24569 : ∀ X₀ : aux_sym_1797 → aux_sym_8728 w.D q, ¬ AuxNs2909 X₀ := fun X₀ hX => h_step_36059 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (h_step_24569 E), fun X hX => absurd hX (h_step_24569 X),
      fun X hX => absurd hX (h_step_24569 X), fun X hX => absurd hX (h_step_24569 X), fun X hX => absurd hX (h_step_24569 X)⟩⟩
  obtain ⟨X₀, h_step_36059⟩ := h_step_36059
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : 0 < 1 / S := one_div_pos.2 hS0
  have h_step_41509 : 0 ≤ G := le_trans (by positivity) h_step_50900
  have hU₀ : AuxNs2909 fun o (_ : Unit) => X₀ o := aux_lem_33143 h_step_36059
  have hat := h (fun _ => X₀) hU₀
  have ht := aux_lem_33213 w (β := β) (by linarith) hω ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, aux_sym_706, aux_sym_6822, hfd⟩ := hat.zmod_dist_le_of_nnreal_lem_11 hreg ht (by linarith) (by linarith)
  set Z₀ : aux_sym_1797 → Unit → 𝓞 L := fun o _ => w.algHomDef_175 β X₀ o with h_step_50784
  set z := aux_decl_921 Z₀ y with hz
  have h_step_40383 : aux_sym_34 Z₀ z := AuxNs57.aux_lem_12094 Z₀ y
  have h_step_55675 : auxDef_10189 Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [h_step_50784, AuxNs1686.algHomDef_175, ho]
  have hfix : aux_sym_34 X₀ z := h_step_40383.mono h_step_55675
  have h_step_24935 : dist y z ≤ 1 / S := hyz
  have hrc := w.dist_eq_lem_33 z
  have h_step_43676 : aux_sym_34 X₀ (w.aux_sym_267 z) := (w.of_finset_lem_27 z ∅ X₀).2 hfix
  have hP₀ : ∃ P ∈ ω.S, f P ≤ e + 1 / S := by
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    have hpos : ∃ P ∈ ω.S, 0 < ω.w P := by
      by_contra h0
      push_neg at h0
      have h1 : ∑ P ∈ ω.S, ω.w P ≤ 0 := Finset.sum_nonpos h0
      rw [ω.aux_sym_7409] at h1
      norm_num at h1
    have hlt : ∑ P ∈ ω.S, ω.w P * (e + 1 / S) < ∑ P ∈ ω.S, ω.w P * f P := by
      apply Finset.sum_lt_sum
      · exact fun P hP => mul_le_mul_of_nonneg_left (aux_sym_8036 P hP).le (ω.nonneg P)
      · obtain ⟨P, hP, hw⟩ := hpos
        exact ⟨P, hP, mul_lt_mul_of_pos_left (aux_sym_8036 P hP) hw⟩
    rw [← Finset.sum_mul, ω.aux_sym_7409, one_mul] at hlt
    linarith
  obtain ⟨P₀, h_step_40813, h_step_45777⟩ := hP₀
  have h_step_34048 : P₀ ∈ w.aux_sym_5458 := hω (Finset.mem_coe.2 h_step_40813)
  obtain ⟨E₀, h_step_35869⟩ := (ht.2.2 P₀ h_step_40813).2.2.2
  have hd₀ := hfd P₀ h_step_40813 E₀ h_step_35869
  rw [eq_of_zmod_nnreal_lem_81] at hd₀
  have h_step_13446 := AuxNs5678.of_zmod_nnreal_lem_39 w.aux_sym_345 P₀ ((ha.1 P₀ h_step_40813).1 ()) (AuxNs2909.aux_sym_62 h_step_35869.1 ())
  have hpr : aux_sym_2804 (aux_sym_10645 z) ≤ e + 1 / S + 1 / S := by
    have h1 := w.small (w.auxDef_7721 P₀ h_step_34048) z _ h_step_13446
    have h2 : dist (w.auxDef_6224 (w.auxDef_7721 P₀ h_step_34048) z) (w.auxDef_6224 (w.auxDef_7721 P₀ h_step_34048) y) ≤ dist z y :=
      AuxStruct6.aux_lem_20003 _ _ z y
    have h3 : dist (w.auxDef_6224 (w.auxDef_7721 P₀ h_step_34048) y) (w.aux_sym_345.aux_decl_194 P₀ n a (E₀ ())) ≤ f P₀ := by
      rw [← aux_eq_lem_11605 w h_step_34048]
      exact hd₀
    have h4 := dist_triangle (w.auxDef_6224 (w.auxDef_7721 P₀ h_step_34048) z) (w.auxDef_6224 (w.auxDef_7721 P₀ h_step_34048) y)
      (w.aux_sym_345.aux_decl_194 P₀ n a (E₀ ()))
    have h5 : dist z y ≤ 1 / S := by rw [dist_comm]; exact h_step_24935
    linarith
  have h_step_21101 : dist y (w.aux_sym_267 z) ≤ e + 1 / S + 1 / S + 1 / S := by
    have h1 : dist (w.aux_sym_267 z) z = aux_sym_2804 (aux_sym_10645 z) := hrc.2.2
    have h2 := dist_triangle y z (w.aux_sym_267 z)
    rw [dist_comm z (w.aux_sym_267 z)] at h2
    linarith
  set s := Real.sqrt (e + 1 / S) with hs
  have aux_sym_2136 : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 aux_sym_2136
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt aux_sym_2136.le
  have h_step_22215 : e ≤ s := by nlinarith [mul_nonneg he₀ (sub_nonneg.2 he)]
  have aux_sym_1068 : ω.AuxNs6603 s fun P => f P ≤ s := by
    unfold AuxNs26.AuxNs6603
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (aux_sym_706 P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have h_step_33781 : w.AuxNs5963 ω n a β X₀ (w.aux_sym_267 z) (3 * (s + 1 / S)) (aux_sym_358 S) (3 * (s + 1 / S)) := by
    refine AuxNs26.AuxNs6603.mono ω aux_sym_1068 (by linarith) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (of_zmod_lem_81 hE)
    rw [eq_of_zmod_nnreal_lem_81] at hd
    calc dist (w.aux_sym_27 P (w.aux_sym_267 z)) (w.aux_sym_345.aux_decl_194 P n a E)
        ≤ dist (w.aux_sym_27 P (w.aux_sym_267 z)) (w.aux_sym_27 P y) + dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_194 P n a E) := dist_triangle _ _ _
      _ ≤ dist (w.aux_sym_267 z) y + f P := add_le_add (w.dist_le_lem_156 P (w.aux_sym_267 z) y) hd
      _ ≤ 3 * (s + 1 / S) := by rw [dist_comm]; linarith
  have aux_sym_398 := aux_eq_lem_10563 h_step_36059 h_step_43676
  refine ⟨⟨auxDef_13770 X₀ (w.aux_sym_267 z), aux_sym_398.1, fun X hX => ?_, fun X hX => aux_sym_398.1.aux_sym_35 hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := AuxNs2909.conj h_step_36059 hX
    rw [aux_eq_lem_8032 h_step_43676 g]
    have hN := (w.dist_eq_lem_33 (g • z)).1
    rwa [w.aux_eq_lem_7952 g z] at hN
  · obtain ⟨g, rfl⟩ := AuxNs2909.conj h_step_36059 hX
    rw [aux_eq_lem_8032 h_step_43676 g]
    refine ⟨g • y, hy.aux_sym_192 g, ?_⟩
    rw [_root_.dist_smul]
    linarith
  · obtain ⟨g, rfl⟩ := AuxNs2909.conj h_step_36059 hX
    rw [aux_eq_lem_8032 h_step_43676 g]
    exact of_alg_hom_nnreal_lem_30 w hω (fun P hP => (ha.1 P hP).1 ()) h_step_36059 h_step_33781 g

theorem AuxStruct96.nonempty_of_zmod_log_lem {w : AuxNs1686 L} {ω : AuxNs26} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {ϱ : ℝ≥0} (h_step_2350 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (h_step_24901 : ∀ X : aux_sym_1797 → aux_sym_8728 w.D q, AuxNs2909 X → ∀ P ∈ ω.S, ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.AuxNs4512 P n τ E (w.algHomDef_175 β X))
    (h : Nonempty (w.AuxStruct96 ω β q n a R B e τ ε)) :
    Nonempty (w.AuxStruct96 ω β q n a R B (e + 4 * ϱ * aux_sym_406 (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have h_step_18868 : 0 ≤ 4 * (ϱ : ℝ) * aux_sym_406 (2 * τ') S := by
    unfold aux_sym_406
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.aux_sym_3123, ζ.fix,
    fun X hX => AuxNs1686.aux_sym_49.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold AuxNs1686.AuxNs5963 at hN ⊢
  refine AuxNs26.AuxNs6603.mono ω hN le_rfl ?_
  intro P hP hQ E' h_step_42058
  obtain ⟨E, hE⟩ := h_step_24901 X hX P hP
  have d1 := hQ E hE
  have hpr := AuxNs4512.aux_lem_22193 hE h_step_42058
  have hp0 : 0 ≤ τ := (aux_sym_1069.aux_sym_9130 _).trans hE.2
  have aux_sym_5417 : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := aux_sym_9833.AuxNs1686.dist_log_le_of_zmod_lem w.aux_sym_345 P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast h_step_2350 m μ) (aux_lem_33143 hE.1) (aux_lem_33143 h_step_42058.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [eq_of_zmod_nnreal_lem_79, eq_of_zmod_nnreal_lem_79] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : aux_sym_406 (τ + τ') (n * Real.log P) ≤ aux_sym_406 (2 * τ') S := by
    unfold aux_sym_406
    apply Real.sqrt_le_sqrt
    have h1 : (τ + τ') ^ ((3 : ℝ) / 4) ≤ (2 * τ') ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (τ + τ') * (n * Real.log P) ≤ 2 * τ' * S :=
      mul_le_mul (by linarith) (hn P hP) aux_sym_5417 (by linarith)
    linarith
  have h_step_41078 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.aux_sym_27 P (ζ.Y X)) (w.aux_sym_345.aux_decl_194 P n a E')
      ≤ dist (w.aux_sym_27 P (ζ.Y X)) (w.aux_sym_345.aux_decl_194 P n a E) + dist (w.aux_sym_345.aux_decl_194 P n a E) (w.aux_sym_345.aux_decl_194 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * aux_sym_406 (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * aux_sym_406 (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * aux_sym_406 (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
