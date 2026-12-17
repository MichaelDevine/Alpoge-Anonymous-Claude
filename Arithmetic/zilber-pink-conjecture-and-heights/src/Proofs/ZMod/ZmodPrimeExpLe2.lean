module
public import Proofs.ZMod.ZmodPrimeNnreal41
public import Proofs.ZMod.ZmodPrimeExp4
public import Proofs.Metric.ZmodPrimeDistLe23
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Matrix.MatrixZmodPrimeEq31

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

set_option maxHeartbeats 800000 in
open Classical in
theorem zmod_card_le_of_exp_lem (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (aux_sym_3898 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ aux_sym_1872 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_step_13612 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω) (s : Option ℤ) (hs : zmodOptionDef_3 p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : aux_sym_1797 → Θ) (aux_sym_5944 : AuxNs2909 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (h_step_2835 : i ∉ A) (h_step_14430 : j ∉ A) (aux_sym_6518 : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : aux_sym_297 (fun ω => zmodOptionDef_4 E i j s ω ≠ aux_sym_6518 (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, aux_sym_297 (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ aux_sym_1872) :
    ∃ (E'' : I → aux_sym_1797 → ZMod (p ^ n)) (L L' : aux_sym_1797 → ZMod (p ^ n)) (Δ : Type) (Z' : aux_sym_1797 → Δ),
      (AuxNs2909 fun ω α => E'' α ω) ∧ AuxNs6901 (E'' i) (E'' j) (zmodOptionDef_3 p s) L L' ∧ Indep L Z' ∧
      (∀ α ∈ A, ∃ (Δ' : Type) (h_step_26764 : aux_sym_1797 → Δ'), Indep (E'' α) h_step_26764 ∧ auxDef_10189 (aux_sym_352 L Z') (aux_sym_352 (E'' α) h_step_26764) ∧
        auxDef_10189 (aux_sym_352 (E'' α) h_step_26764) (aux_sym_352 L Z')) ∧
      aux_sym_2804 (Cone.aux_sym_8794 N (auxDef_1360 (zmodNnrealDef_33 S n b E i j))) ^ 2 ≤
        aux_sym_2804 (Cone.aux_sym_8794 N (auxDef_1360 (zmodNnrealDef_33 S n b E'' i j))) ^ 2 +
          10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * aux_sym_2300 (8 * Fintype.card I * τ) (3 * T ^ 2)) ∧
      aux_sym_2804 (Cone.aux_sym_8794 (insert (zmodOptionDef_3 p s) N) (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E'' i j))
              (zmodOptionDef_3 p s) (t • aux_sym_9505 W (aux_sym_352 L Z')))) ^ 2 -
              10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * aux_sym_2300 (8 * Fintype.card I * τ) (3 * T ^ 2)) ≤
        aux_sym_2804 (Cone.aux_sym_8794 (insert (zmodOptionDef_3 p s) N) (Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E i j))
          (zmodOptionDef_3 p s) (t • aux_sym_9505 W Z))) ^ 2 := by
  classical
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_19939 : 0 ≤ aux_sym_1872 := le_trans t.2 ht
  obtain ⟨c, hc⟩ : ∃ c : ZMod (p ^ n), c = s.elim 0 fun s => (s : ZMod (p ^ n)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : I, ℓ = s.elim j fun _ => i := ⟨_, rfl⟩
  obtain ⟨aux_sym_3989, h_step_30142⟩ : ∃ aux_sym_3989 : I, aux_sym_3989 = s.elim i fun _ => j := ⟨_, rfl⟩
  have h_step_4535 := MatrixZmodNs3.zmod_eq_of_option_lem hij E s
  have hfr := fun G : I → aux_sym_1797 → ZMod (p ^ n) => MatrixZmodNs3.zmod_of_option_lem (p := p) hij G s
  have hcs := MatrixZmodNs3.eq_of_option_lem_55 (i := i) (j := j) s
  have aux_sym_8036 := MatrixZmodNs3.ne_of_option_lem_3 hij s
  rw [← hc, ← hℓ] at h_step_4535
  rw [← hc] at hfr
  rw [← hℓ, ← h_step_30142] at hcs aux_sym_8036
  simp only [← hℓ, ← h_step_30142] at hfr
  set F : I → aux_sym_1797 → ZMod (p ^ n) := zmodDef_11 E i j c with hF
  have h_step_33499 : AuxNs2909 fun ω α => F α ω := of_zmod_lem_68 hij hE c
  have h_step_27121 : ℓ ∉ A := by rcases hcs.1 with h | h <;> rw [h] <;> assumption
  have h_step_1796 : aux_sym_3989 ∉ A := by rcases hcs.2 with h | h <;> rw [h] <;> assumption
  have h_step_44322 : ∀ α ∈ A, F α = E α := fun α hα => by
    rw [hF]; funext ω; simp [zmodDef_11, Function.update_of_ne (fun h : α = i => h_step_2835 (h ▸ hα))]
  set B : Finset I := insert ℓ A with hB
  have h_step_33309 : ℓ ∈ B := Finset.mem_insert_self _ _
  have h_step_27587 : aux_sym_3989 ∉ B := by
    rw [hB, Finset.mem_insert, not_or]; exact ⟨aux_sym_8036, h_step_1796⟩
  have hBc : B.card = A.card + 1 := Finset.card_insert_of_notMem h_step_27121
  have h_step_30459 : A.card < Fintype.card I := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => h_step_2835 (h ▸ Finset.mem_univ i)⟩)
  have h_step_8277 : ((A.card : ℝ) + 1) ≤ Fintype.card I := by exact_mod_cast h_step_30459
  set x : ℝ := ((A.card : ℝ) + 1) * τ with hx
  have hx0 : 0 ≤ x := by positivity
  set E' : aux_sym_1797 → ({β // β ∈ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with h_step_42058
  set aux_sym_5292 : aux_sym_1797 → ({β // β ∉ B} → ZMod (p ^ n)) := fun ω β => F β.1 ω with hRs
  have hP : AuxNs2909 (aux_sym_352 E' aux_sym_5292) :=
    aux_sym_1069.aux_lem_17925 h_step_33499 (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n))
  obtain ⟨h_step_44198, h_step_47614, h_step_32290⟩ := aux_sym_3104.1 hP
  set κ' : Θ → ({β // β ∈ B} → ZMod (p ^ n)) := fun z β => if β.1 = ℓ then aux_sym_6518 z else κ β.1 z with hκ'
  have hτ' : aux_sym_297 (fun ω => E' ω ≠ κ' (Z ω)) ≤ x := by
    have himp : ∀ ω, ¬(F ℓ ω ≠ aux_sym_6518 (Z ω)) → ¬(∃ α ∈ A, E α ω ≠ κ α (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2
      funext β
      by_cases hβ : β.1 = ℓ
      · simp only [h_step_42058, hκ', if_pos hβ, hβ, h1]
      · have h_step_22145 : β.1 ∈ A := (Finset.mem_insert.1 β.2).resolve_left hβ
        simp only [h_step_42058, hκ', if_neg hβ, h_step_44322 _ h_step_22145, h2 _ h_step_22145]
    refine (AuxNs325.aux_le_lem_2945 himp).trans ?_
    · have h2 := MatrixZmodNs3.sum_le_lem_240 A fun α ω => E α ω ≠ κ α (Z ω)
      have h3 : ∑ α ∈ A, aux_sym_297 (fun ω => E α ω ≠ κ α (Z ω)) ≤ A.card * τ := by
        simpa using Finset.sum_le_sum hA
      rw [h_step_4535]
      rw [hx]; linarith
  have h_step_33163 : Loc (aux_sym_352 (fun ω α => E α ω) Z) := Loc.aux_sym_352 hE.1 aux_sym_5944.1
  obtain ⟨R, h_step_16104, h_step_21673⟩ := aux_lem_9289 ({β // β ∈ B} → ZMod (p ^ n)) h_step_33163
  have h_step_24193 : Indep Z R := Indep.mono h_step_21673.symm (aux_sym_1069.aux_sym_2975 _ _) (aux_sym_1069.aux_lem_22342 R)
  obtain ⟨U, Z'', h_step_7259, hf1, hf2, hpU⟩ := aux_le_lem_5739 aux_sym_5944 h_step_16104 h_step_24193 κ' h_step_44198 hτ'
  obtain ⟨h_step_4437, h_step_25447, h_step_13989⟩ := aux_sym_3104.1 h_step_7259
  have h_step_37940 : aux_sym_297 (fun ω => U ω ≠ E' ω) ≤ 2 * x := by
    have himp : ∀ ω, ¬(U ω ≠ κ' (Z ω)) → ¬(E' ω ≠ κ' (Z ω)) → ¬(U ω ≠ E' ω) := by
      intro ω h1 h2 h3
      apply h3
      push_neg at h1 h2; rw [h1, h2]
    exact (AuxNs325.aux_le_lem_2945 himp).trans (by linarith)
  obtain ⟨h_step_30273, h_step_24451, h_step_40810, h_step_47899⟩ :=
    AuxNs325.aux_le_lem_8576 (L := U) (L' := E') (V := aux_sym_5292) (E := aux_sym_5292) h_step_4437.1 h_step_47614.1 h_step_47614 h_step_32290.symm
  rw [aux_sym_1069.aux_eq_zero_lem_86 (A := fun ω => aux_sym_5292 ω ≠ aux_sym_5292 ω) fun ω h => h rfl, zero_add] at h_step_47899
  set G : I → aux_sym_1797 → ZMod (p ^ n) := fun α ω => if h : α ∈ B then U ω ⟨α, h⟩ else h_step_30273 ω ⟨α, h⟩ with hG
  have h_step_38913 : AuxNs2909 fun ω α => G α ω :=
    aux_sym_1069.aux_lem_17925 (aux_sym_3104.2 ⟨h_step_4437, h_step_24451, h_step_40810.symm⟩)
      (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ => ZMod (p ^ n)).symm
  have h_step_52251 : aux_sym_297 (fun ω => ∃ α, G α ω ≠ F α ω) ≤ 6 * x := by
    have himp : ∀ ω, ¬(U ω ≠ E' ω) → ¬(h_step_30273 ω ≠ aux_sym_5292 ω) → ¬(∃ α, G α ω ≠ F α ω) := by
      intro ω h1 h2 h3
      push_neg at h1 h2
      obtain ⟨α, hα⟩ := h3
      apply hα
      by_cases h : α ∈ B
      · simp only [hG, dif_pos h, h1, h_step_42058]
      · simp only [hG, dif_neg h, h2, hRs]
    exact (AuxNs325.aux_le_lem_2945 himp).trans (by linarith)
  set E'' : I → aux_sym_1797 → ZMod (p ^ n) := zmodDef_11 G i j (-c) with h_step_311
  have h_step_15820 : AuxNs2909 fun ω α => E'' α ω := of_zmod_lem_68 hij h_step_38913 (-c)
  have aux_sym_2202 : ∀ ω, (∀ α, G α ω = F α ω) → ∀ α, E'' α ω = E α ω := by
    intro ω h α
    rw [h_step_311, MatrixZmodNs3.eq_of_zmod_lem_345 h i j (-c) α, hF, MatrixZmodNs3.eq_of_zmod_lem_90 E hij c α ω]
  have aux_sym_446 : ∀ (s' : ZMod (p ^ n)) α, aux_sym_297 (fun ω => zmodDef_11 E i j s' α ω ≠ zmodDef_11 E'' i j s' α ω) ≤
      8 * Fintype.card I * τ := by
    intro s' α
    refine (AuxNs325.aux_le_lem_3747 fun ω h => ?_).trans (h_step_52251.trans ?_)
    · by_contra hc'
      push_neg at hc'
      exact h (MatrixZmodNs3.eq_of_zmod_lem_345 (fun β => (aux_sym_2202 ω hc' β).symm) i j s' α)
    · rw [hx]; nlinarith
  have h_step_42591 : ∀ (s' : ZMod (p ^ n)) α, aux_sym_297 (fun ω => zmodDef_11 E'' i j s' α ω ≠ zmodDef_11 E i j s' α ω) ≤
      8 * Fintype.card I * τ := fun s' α => by simpa [ne_comm] using aux_sym_446 s' α
  have h_step_16681 : ∀ β (h : β ∈ B), G β = fun ω => U ω ⟨β, h⟩ := fun β h => by
    funext ω; simp only [hG, dif_pos h]
  have h_step_26339 : ∀ α (hα : α ∈ A), E'' α = fun ω => U ω ⟨α, Finset.mem_insert_of_mem hα⟩ := fun α hα => by
    rw [← h_step_16681 α, h_step_311]; funext ω
    simp [zmodDef_11, Function.update_of_ne (fun h : α = i => h_step_2835 (h ▸ hα))]
  set Z' := AuxNs5447.auxDef_4461 U Z'' ⟨ℓ, h_step_33309⟩ with hZ'
  have h_step_35697 := AuxNs5447.aux_lem_17955 U Z'' (⟨ℓ, h_step_33309⟩ : {β // β ∈ B})
  refine ⟨E'', G ℓ, G aux_sym_3989, _, Z', h_step_15820, hfr G, ?_, fun α hα => ?_, ?_, ?_⟩
  · rw [h_step_16681 ℓ h_step_33309]; exact AuxNs5447.aux_lem_5076 h_step_7259 _
  · have h_step_8534 := AuxNs5447.aux_lem_17955 U Z'' (⟨α, Finset.mem_insert_of_mem hα⟩ : {β // β ∈ B})
    refine ⟨_, AuxNs5447.auxDef_4461 U Z'' ⟨α, Finset.mem_insert_of_mem hα⟩, ?_, ?_, ?_⟩
    · rw [h_step_26339 α hα]; exact AuxNs5447.aux_lem_5076 h_step_7259 _
    · rw [h_step_16681 ℓ h_step_33309, h_step_26339 α hα]; exact AuxNs5447.aux_lem_5839 h_step_35697.1 h_step_8534.2
    · rw [h_step_16681 ℓ h_step_33309, h_step_26339 α hα]; exact AuxNs5447.aux_lem_5839 h_step_8534.1 h_step_35697.2
  ·
    have h1 := MatrixZmodNs3.card_le_of_zmod_log_lem_3 S b hij hT hn hcard hb aux_sym_6184 h_step_19939 hτ h_step_13612 E E'' hE h_step_15820 aux_sym_446 N OnePoint.infty 0
      (by rw [show aux_sym_2804 (0 : W.M.F) = 0 from dist_self _]; positivity)
    have e1 : ∀ E₀ : I → aux_sym_1797 → ZMod (p ^ n),
        Function.update (auxDef_1360 (zmodNnrealDef_33 S n b E₀ i j)) OnePoint.infty 0 = auxDef_1360 (zmodNnrealDef_33 S n b E₀ i j) :=
      fun _ => Function.update_eq_self_iff.2 rfl
    rw [e1, e1] at h1
    set φ := aux_sym_2300 (8 * Fintype.card I * τ) (3 * T ^ 2) with h_step_6776
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have hB : 0 ≤ aux_sym_1872 ^ 2 := sq_nonneg _
    have aux_sym_10464 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have s1 : aux_sym_1872 ^ 2 * T ^ 2 * φ ≤ aux_sym_1872 ^ 2 * T ^ 4 * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_10464 hB) hφ
    have aux_sym_7098 : (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ) :=
      mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
    have hX : 0 ≤ (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg aux_sym_4786 4)) hφ)
    have hY : 0 ≤ aux_sym_1872 ^ 2 * T ^ 4 := by positivity
    have e2 : 16 * (N.card : ℝ) ^ 2 * aux_sym_1872 ^ 2 * T ^ 2 * φ = 16 * ((N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ)) := by
      ring
    have aux_sym_7858 : 10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
        10 ^ 3 * (aux_sym_1872 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ)) := by ring
    rw [e2] at h1
    rw [aux_sym_7858]
    linarith
  ·
    have h_step_17621 : (Fintype.card {β // β ∈ B} : ℝ) ≤ T := by
      rw [Fintype.card_coe, hBc]; push_cast; linarith
    have aux_sym_1930 : 0 ≤ (n : ℝ) * Real.log p := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
    have h_step_46111 : Real.log (Fintype.card ({β // β ∈ B} → ZMod (p ^ n))) ≤ T ^ 2 := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      have : (Fintype.card {β // β ∈ B} : ℝ) * (n * Real.log p) ≤ T * T :=
        mul_le_mul h_step_17621 hn aux_sym_1930 aux_sym_4786
      nlinarith
    have h_step_51876 : H R ≤ T ^ 2 := (log_card_le_lem_38 h_step_16104.1).trans h_step_46111
    have h_step_39973 : H (aux_sym_352 Z R) ≤ 3 * T ^ 2 := by
      have h1 := log_card_le_lem_38 (Loc.aux_sym_352 aux_sym_5944.1 h_step_16104.1)
      have : Nonempty Θ := ⟨Z (Classical.arbitrary aux_sym_1797)⟩
      have hpos : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
      have h_step_47541 : (0 : ℝ) < Fintype.card ({β // β ∈ B} → ZMod (p ^ n)) := by exact_mod_cast Fintype.card_pos
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul hpos.ne' h_step_47541.ne'] at h1
      have h2 : Real.log (Fintype.card Θ) ≤ 2 * T := by
        calc Real.log (Fintype.card Θ) ≤ Real.log (Real.exp (2 * T)) := Real.log_le_log hpos hΘ
          _ = 2 * T := Real.log_exp _
      nlinarith
    have hu : aux_sym_2804 (t • aux_sym_9505 W (aux_sym_352 Z R)) ≤ 2 * aux_sym_1872 * T := by
      rw [aux_eq_lem_14871]
      have hF : aux_sym_2804 (aux_sym_9505 W (aux_sym_352 Z R)) ≤ 2 * T := by
        have h1 := aux_eq_lem_12804 (W := W) (Loc.aux_sym_352 aux_sym_5944.1 h_step_16104.1)
        have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_352 Z R)) := dist_nonneg
        nlinarith
      have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 W (aux_sym_352 Z R)) := dist_nonneg
      have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
      nlinarith
    have hfix : ∀ v ∈ N, aux_sym_34 (aux_sym_352 (fun ω α => E α ω) Z) (auxDef_1360 (zmodNnrealDef_33 S n b E i j) v) := by
      intro v aux_sym_6589
      induction v using OnePoint.rec with
      | infty => exact absurd aux_sym_6589 h_step_45899
      | coe v0 =>
        show aux_sym_34 _ (zmodNnrealDef_33 S n b E i j (v0.val : ℤ))
        have hu := of_zmod_lem_68 hij hE (((v0.val : ℤ) : ZMod (p ^ n)))
        refine AuxNs5447.aux_lem_10592 ?_ (Cone.aux_lem_11205 S hb hu)
        intro ω ω' h
        have h1 := congrArg Prod.fst h
        funext α
        exact MatrixZmodNs3.eq_of_zmod_lem_345 (fun β => congrFun h1 β) i j _ α
    have h3 := AuxNs5447.of_zmod_nnreal_lem_77 hs (auxDef_1360 (zmodNnrealDef_33 S n b E i j)) aux_sym_5944.1 h_step_16104 h_step_21673.symm h_step_24193 hfix
      (aux_sym_1069.aux_sym_2975 _ _) t
    have h_step_39879 : aux_sym_9505 W (aux_sym_352 (G ℓ) Z') = aux_sym_9505 W (aux_sym_352 Z R) := by
      rw [h_step_16681 ℓ h_step_33309]
      exact aux_eq_lem_12077 (AuxNs5447.aux_lem_5839 h_step_35697.1 hf1) (AuxNs5447.aux_lem_5839 hf2 h_step_35697.2)
    rw [h_step_39879]
    have h2 := MatrixZmodNs3.card_le_of_zmod_log_lem_3 S b hij hT hn hcard hb aux_sym_6184 h_step_19939 hτ h_step_13612 E'' E h_step_15820 hE h_step_42591 (insert (zmodOptionDef_3 p s) N)
      (zmodOptionDef_3 p s) _ hu
    rw [Finset.card_insert_of_notMem hs] at h2
    set φ := aux_sym_2300 (8 * Fintype.card I * τ) (3 * T ^ 2) with h_step_6776
    have hφ : 0 ≤ φ := Real.sqrt_nonneg _
    have h4 : (t : ℝ) ^ 2 * H R ≤ aux_sym_1872 ^ 2 * T ^ 2 := by
      have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
      have : (t : ℝ) ^ 2 ≤ aux_sym_1872 ^ 2 := pow_le_pow_left₀ aux_sym_9449 ht 2
      calc (t : ℝ) ^ 2 * H R ≤ t ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h_step_51876 (sq_nonneg _)
        _ ≤ aux_sym_1872 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have aux_sym_6142 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    have aux_sym_10464 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have h5 : 16 * ((N.card : ℝ) + 1) ^ 2 * aux_sym_1872 ^ 2 * T ^ 2 * φ + aux_sym_1872 ^ 2 * T ^ 2 ≤
        10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) := by
      have hB : 0 ≤ aux_sym_1872 ^ 2 := sq_nonneg _
      have h_step_3248 : ((N.card : ℝ) + 1) ^ 2 ≤ 2 * N.card ^ 2 := by
        have h0 := mul_nonneg (sub_nonneg.2 aux_sym_6142) (by linarith : (0 : ℝ) ≤ N.card + 1)
        have aux_sym_6595 : 2 * (N.card : ℝ) ^ 2 - ((N.card : ℝ) + 1) ^ 2 = ((N.card : ℝ) - 3) * ((N.card : ℝ) + 1) + 2 := by
          ring
        linarith
      have hA' : 0 ≤ aux_sym_1872 ^ 2 * T ^ 2 * φ := mul_nonneg (mul_nonneg hB (sq_nonneg _)) hφ
      have s0 : aux_sym_1872 ^ 2 * T ^ 2 ≤ aux_sym_1872 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left aux_sym_10464 hB
      have s1 : aux_sym_1872 ^ 2 * T ^ 2 * φ ≤ aux_sym_1872 ^ 2 * T ^ 4 * φ := mul_le_mul_of_nonneg_right s0 hφ
      have s2 : ((N.card : ℝ) + 1) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) ≤ 2 * N.card ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) :=
        mul_le_mul_of_nonneg_right h_step_3248 hA'
      have aux_sym_7098 : (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) ≤ (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ) :=
        mul_le_mul_of_nonneg_left s1 (sq_nonneg _)
      have hX : 0 ≤ (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hB (pow_nonneg aux_sym_4786 4)) hφ)
      have e2 : 16 * ((N.card : ℝ) + 1) ^ 2 * aux_sym_1872 ^ 2 * T ^ 2 * φ + aux_sym_1872 ^ 2 * T ^ 2 =
          16 * (((N.card : ℝ) + 1) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ)) + aux_sym_1872 ^ 2 * T ^ 2 := by ring
      have aux_sym_7858 : 10 ^ 3 * aux_sym_1872 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * φ) =
          10 ^ 3 * (aux_sym_1872 ^ 2 * T ^ 4) + 10 ^ 3 * ((N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 4 * φ)) := by ring
      have aux_sym_755 : 2 * (N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ) = 2 * ((N.card : ℝ) ^ 2 * (aux_sym_1872 ^ 2 * T ^ 2 * φ)) := by
        ring
      have hY : 0 ≤ aux_sym_1872 ^ 2 * T ^ 4 := mul_nonneg hB (pow_nonneg aux_sym_4786 4)
      rw [e2, aux_sym_7858]
      rw [aux_sym_755] at s2
      linarith
    push_cast at h2
    linarith

end aux_sym_9833.Field
