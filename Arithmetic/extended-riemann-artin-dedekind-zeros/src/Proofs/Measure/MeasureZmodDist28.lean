module
public import Proofs.Measure.MeasureZmodDistLe68
public import Proofs.Measure.MeasureZmodNnreal18
public import Proofs.Measure.MeasureZmodDistLe30
public import Proofs.Measure.MeasureZmodNnrealEq
public import Proofs.Measure.MeasureIntegrableIntegralEq42
public import Proofs.Metric.ZmodDistNnreal12
import Proofs.Measure.MeasurableMeasureIntegrable86
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureLinIndepZmodEq2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Metric.DistNnrealEq8
import Proofs.Topology.EventuallyFilterDistDefs3
import Proofs.Measure.MeasureIntegralEventually2
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

attribute [-instance] AuxNs1028.instNeZeroNatHPowValPrime_proofs

private theorem aux_lem_29076 {Γ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : AuxNs2909 fun o (_ : Unit) => E o := by
  have h' := aux_sym_1069.aux_lem_17925 h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

private theorem of_zmod_lem_143 {m : ℕ} [NeZero m] {τ : ℝ} {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : AuxNs2068 τ E V) :
    AuxNs1163 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨aux_lem_29076 h.1, fun _ => h.2⟩

private theorem AuxNs1686.eq_of_zmod_nnreal_lem_38 (w : AuxNs1686) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) : w.aux_decl_413 P n (fun _ : Unit => a) E = w.aux_decl_194 P n a (E ()) := by
  unfold AuxNs1686.aux_decl_413 aux_sym_4518
  simp [Finset.univ_unique, aux_sym_4274]

private theorem of_zmod_lem_206 {m : ℕ} [NeZero m] {τ : ℝ} {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (hV : Loc V) (g : auxDef_4947)
    (h : AuxNs2068 τ E (aux_decl_574 g V)) : AuxNs2068 τ (aux_decl_574 g⁻¹ E) V := by
  refine ⟨h.1.aux_decl_574 g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ aux_sym_4713 m (aux_decl_574 g V) o := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, aux_sym_5952⟩ := hV.aux_decl_574 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : aux_decl_574 g V o = aux_decl_574 g V o' :=
      aux_sym_5952 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [aux_sym_4713, h1, h2]
  have e : (fun o => aux_decl_574 g⁻¹ E o ≠ aux_sym_4713 m V o) = aux_decl_574 g⁻¹ (fun o => E o ≠ aux_sym_4713 m (aux_decl_574 g V) o) := by
    conv_lhs => rw [← aux_sym_1069.aux_eq_lem_2021 g⁻¹ V, inv_inv]
    rfl
  rw [e, aux_eq_lem_7317 g⁻¹ hA]
  exact h.2

private theorem AuxNs1686.of_zmod_nnreal_lem_90 (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, AuxNs5949 n a) {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {x : w.A.M.F}
    {e τ ε : ℝ} (h : w.AuxNs5963 ω n a X x e τ ε) (g : auxDef_4947) : w.AuxNs5963 ω n a (aux_decl_574 g X) (g • x) e τ ε := by
  have hV : Loc (aux_sym_1850 X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      unfold aux_sym_1850
      rw [h']⟩
  refine AuxNs26.AuxNs6603.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
  have h_step_42058 : AuxNs2068 τ (aux_decl_574 g⁻¹ E) (aux_sym_1850 X) := of_zmod_lem_206 hV g hE
  have hU : AuxNs2909 fun o (_ : Unit) => aux_decl_574 g⁻¹ E o := aux_lem_29076 h_step_42058.1
  have hm := w.eq_of_zmod_nnreal_lem_92 P h7 (fun _ : Unit => ha P hP) g hU
  rw [w.eq_of_zmod_nnreal_lem_38, w.eq_of_zmod_nnreal_lem_38] at hm
  simp only [aux_sym_1069.aux_eq_lem_2021] at hm
  rw [aux_eq_lem_8263, ← hm, _root_.dist_smul]
  exact hQ _ h_step_42058

private theorem eq_of_zmod_nnreal_lem_60 (w : AuxNs1686) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)) : w.aux_decl_413 P n (fun _ : Unit => a) (fun _ => E) = w.aux_decl_194 P n a E := by
  simp [AuxNs1686.aux_decl_413, aux_sym_4518, aux_sym_4274]

private theorem aux_le_lem_505 {τ₁ τ₂ h₁ h₂ : ℝ} (h_step_13602 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hh₀ : 0 ≤ h₁) (hh : h₁ ≤ h₂) :
    aux_sym_406 τ₁ h₁ ≤ aux_sym_406 τ₂ h₂ := by
  unfold aux_sym_406
  apply Real.sqrt_le_sqrt
  have h1 : τ₁ ^ ((3 : ℝ) / 4) ≤ τ₂ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_step_13602 hτ (by norm_num)
  have h2 : τ₁ * h₁ ≤ τ₂ * h₂ := mul_le_mul hτ hh hh₀ (h_step_13602.trans hτ)
  linarith

private theorem aux_le_lem_7262 (w : AuxNs1686) {y : w.A.M.F} {R B : ℝ} (hy : IsRat w.d y R B) : aux_sym_2804 y ≤ R :=
  AuxNs6519.aux_le_lem_1753 w.A.mass (AuxNs57.IsRat.aux_le_lem_620 hy) hy.range

theorem AuxNs1686.AuxNs346.exit {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : AuxNs2627 ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) (fun _ : Unit => q) B e) :
    Nonempty (w.AuxStruct96 ω q n a (S ^ 3 + 1) (B + S ^ 30) (Real.sqrt (e + 1 / S) + 1 / S) (aux_sym_358 S)
      (Real.sqrt (e + 1 / S) + 1 / S)) := by
  classical
  have hS : 100 ≤ S := hreg.1
  have h_step_50900 : S ^ 50 ≤ G := hreg.2.1
  by_cases h_step_36059 : ∃ X₀ : aux_sym_1797 → ZMod q, AuxNs2909 X₀
  swap
  · have h_step_24569 : ∀ X₀ : aux_sym_1797 → ZMod q, ¬ AuxNs2909 X₀ := fun X₀ hX => h_step_36059 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (h_step_24569 E), fun X hX => absurd hX (h_step_24569 X),
      fun X hX => absurd hX (h_step_24569 X), fun X hX => absurd hX (h_step_24569 X), fun X hX => absurd hX (h_step_24569 X)⟩⟩
  obtain ⟨X₀, h_step_36059⟩ := h_step_36059
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_41509 : 0 ≤ G := le_trans (by positivity) h_step_50900
  have hU₀ : AuxNs2909 fun o (_ : Unit) => X₀ o := aux_lem_29076 h_step_36059
  have hat := h (fun _ => X₀) hU₀
  have ht : AuxNs5212 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) fun _ => aux_sym_1850 X₀ :=
    aux_lem_33213 (by linarith) ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, aux_sym_706, aux_sym_6822, hfd⟩ := hat.zmod_dist_le_of_nnreal_lem_11 hreg ht (by linarith) (by linarith)
  set Z₀ : aux_sym_1797 → Unit → ℤ := fun o _ => aux_sym_1850 X₀ o with h_step_50784
  set z := aux_decl_921 Z₀ y with hz
  have h_step_40383 : aux_sym_34 Z₀ z := by
    exact AuxNs57.aux_lem_12094 Z₀ y
  have h_step_55675 : auxDef_10189 Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [h_step_50784, aux_sym_1850, ho]
  have hfix : aux_sym_34 X₀ z := h_step_40383.mono h_step_55675
  have h_step_24935 : dist y z ≤ 1 / S := hyz
  set s := Real.sqrt (e + 1 / S) with hs
  have aux_sym_2136 : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 aux_sym_2136
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt aux_sym_2136.le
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
  have h_step_33781 : w.AuxNs5963 ω n a X₀ z (s + 1 / S) (aux_sym_358 S) (s + 1 / S) := by
    refine AuxNs26.AuxNs6603.mono ω aux_sym_1068 (by linarith [one_div_pos.2 hS0]) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (of_zmod_lem_143 hE)
    rw [w.eq_of_zmod_nnreal_lem_38] at hd
    calc dist (w.A.auxDef_6224 P z) (w.aux_decl_194 P n a E)
        ≤ dist (w.A.auxDef_6224 P z) (w.A.auxDef_6224 P y) + dist (w.A.auxDef_6224 P y) (w.aux_decl_194 P n a E) := dist_triangle _ _ _
      _ ≤ dist z y + f P := add_le_add (aux_lem_20003 P z y) hd
      _ ≤ 1 / S + s := by rw [dist_comm]; linarith
      _ = s + 1 / S := add_comm _ _
  have aux_sym_398 := aux_eq_lem_10563 h_step_36059 hfix
  refine ⟨⟨auxDef_13770 X₀ z, aux_sym_398.1, fun X hX => ?_, fun X hX => aux_sym_398.1.aux_sym_35 hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := AuxNs2909.conj h_step_36059 hX
    rw [aux_eq_lem_8032 hfix g, (aux_eq_lem_2011 g z).2]
    exact AuxNs57.aux_eq_zero_lem_1052 Z₀ hy.mean
  · obtain ⟨g, rfl⟩ := AuxNs2909.conj h_step_36059 hX
    rw [aux_eq_lem_8032 hfix g]
    refine ⟨g • y, IsRat.g w.aux_sym_8186 hy g, ?_⟩
    rw [_root_.dist_smul]
    linarith [hs0.le]
  · obtain ⟨g, rfl⟩ := AuxNs2909.conj h_step_36059 hX
    rw [aux_eq_lem_8032 hfix g]
    exact w.of_zmod_nnreal_lem_90 (fun P hP => (ha.1 P hP).1 ()) h_step_36059 h_step_33781 g

theorem AuxNs1686.AuxStruct96.nonempty_of_zmod_log_lem {w : AuxNs1686} {ω : AuxNs26} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : AuxNs5949 n a) {ϱ : ℝ≥0} (h_step_2350 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (h_step_24901 : ∀ X : aux_sym_1797 → ZMod q, AuxNs2909 X → ∀ P ∈ ω.S, ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2068 τ E (aux_sym_1850 X))
    (h : Nonempty (w.AuxStruct96 ω q n a R B e τ ε)) :
    Nonempty (w.AuxStruct96 ω q n a R B (e + 4 * ϱ * aux_sym_406 (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have h_step_18868 : 0 ≤ 4 * (ϱ : ℝ) * aux_sym_406 (2 * τ') S := by
    unfold aux_sym_406
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.mean, ζ.fix,
    fun X hX => AuxNs1686.aux_sym_49.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold AuxNs1686.AuxNs5963 at hN ⊢
  refine AuxNs26.AuxNs6603.mono ω hN le_rfl ?_
  intro P hP hQ E' h_step_42058
  obtain ⟨E, hE⟩ := h_step_24901 X hX P hP
  have d1 := hQ E hE
  have hpr := AuxNs2068.aux_lem_22193 hE h_step_42058
  have hp0 : 0 ≤ τ := (aux_sym_1069.aux_sym_9130 _).trans hE.2
  have aux_sym_5417 : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := AuxNs1686.dist_log_le_of_zmod_lem w P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast h_step_2350 m μ) (aux_lem_29076 hE.1) (aux_lem_29076 h_step_42058.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [eq_of_zmod_nnreal_lem_60, eq_of_zmod_nnreal_lem_60] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : aux_sym_406 (τ + τ') (n * Real.log P) ≤ aux_sym_406 (2 * τ') S :=
    aux_le_lem_505 (by linarith) (by linarith) aux_sym_5417 (hn P hP)
  have h_step_41078 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.A.auxDef_6224 P (ζ.Y X)) (w.aux_decl_194 P n a E')
      ≤ dist (w.A.auxDef_6224 P (ζ.Y X)) (w.aux_decl_194 P n a E) + dist (w.aux_decl_194 P n a E) (w.aux_decl_194 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * aux_sym_406 (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * aux_sym_406 (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * aux_sym_406 (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end aux_sym_9833
