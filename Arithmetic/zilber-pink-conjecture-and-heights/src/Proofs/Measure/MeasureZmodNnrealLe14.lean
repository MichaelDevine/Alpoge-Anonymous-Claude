module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Measure.MeasurableMeasureIntegral124

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686)

theorem le_of_zmod_lem_40 {m : ℕ} (E : aux_sym_1797 → ZMod m) (V V' : aux_sym_1797 → ℤ) :
    aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m V' ω) ≤ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m V ω) + aux_sym_297 (fun ω => V ω ≠ V' ω) := by
  unfold aux_sym_297
  calc aux_sym_7730.real {ω | E ω ≠ aux_sym_4713 m V' ω} ≤ aux_sym_7730.real ({ω | E ω ≠ aux_sym_4713 m V ω} ∪ {ω | V ω ≠ V' ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc hω
        apply hω
        rw [hc.1]
        simp [aux_sym_4713, hc.2]
    _ ≤ aux_sym_7730.real {ω | E ω ≠ aux_sym_4713 m V ω} + aux_sym_7730.real {ω | V ω ≠ V' ω} := measureReal_union_le _ _

theorem aux_lem_23252 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → aux_sym_1797 → ZMod m}
    (hE : AuxNs2909 fun ω α => E α ω) (α : σ) : AuxNs2909 (E α) := by
  have hb : AuxNs234 fun t : σ → ZMod m => t α := by
    intro c
    have key : ∀ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Nat.card {t : σ → ZMod m // t α = c} := by
      intro c'
      apply Nat.card_congr
      exact { toFun := fun t => ⟨t.1 + Pi.single α (c - c'), by simp [t.2]⟩
              invFun := fun t => ⟨t.1 - Pi.single α (c - c'), by simp [t.2]⟩
              left_inv := fun t => by ext; simp
              right_inv := fun t => by ext; simp }
    have hsum : ∑ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Fintype.card (σ → ZMod m) := by
      simp only [Nat.card_eq_fintype_card]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : σ → ZMod m => t α)
    rw [Finset.sum_congr rfl fun c' _ => key c', Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    rw [← hsum, mul_comm]
  simpa [Function.comp_def] using hE.comp hb

theorem AuxNs1686.eq_zero_of_finset_lem_37 (w : AuxNs1686) {ι : Type} (s : Finset ι) (u : ι → w.A.M.F)
    (h : ∀ i ∈ s, (u i).aux_sym_181 = 0) : (aux_sym_4518 s u).aux_sym_181 = 0 := by
  unfold aux_sym_4518
  have h' : ∀ i ∈ s.toList, (u i).aux_sym_181 = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact aux_sym_6440.aux_sym_8397
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [aux_sym_6440.aux_eq_lem_2289, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem eq_zero_of_finset_lem_21 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (s : Finset ι) :
    aux_sym_4518 s (fun _ => (0 : X)) = 0 := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, aux_sym_4274]

theorem Core.eq_of_finset_lem_235 {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.aux_decl_62 (aux_sym_4518 s u) = aux_sym_4518 s fun i => c.aux_decl_62 (u i) := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => exact c.aux_eq_zero_lem_633
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, c.aux_eq_lem_1073, ih]

theorem aux_lem_722 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → aux_sym_1797 → ZMod m}
    (hE : AuxNs2909 fun ω α => E α ω) : AuxNs2970 E := by
  refine ⟨fun α => (aux_lem_23252 hE α).1, fun c => ?_⟩
  have h1 : aux_sym_297 (fun ω => ∀ α, E α ω = c α) = 1 / Fintype.card (σ → ZMod m) := by
    rw [← hE.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  rw [h1, Finset.prod_congr rfl fun α _ => (aux_lem_23252 hE α).2 (c α), Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, one_div_pow]
  push_cast
  rfl

theorem finset_eq_lem_154 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ ι : Type} [DecidableEq σ]
    [DecidableEq ι] {K : Set X} (hK : AuxNs938 K) (u : σ → X) (hu : ∀ α, u α ∈ K) (e : ι → σ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → aux_sym_4518 s (fun i => u (e i)) = aux_sym_4518 (s.image e) u := by
  have hF : ∀ t : Finset σ, aux_sym_7945.AuxNs3828 t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hF' : ∀ t : Finset ι, aux_sym_7945.AuxNs3828 t (fun i => u (e i)) := fun t => ⟨K, hK, fun i _ => hu _⟩
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [aux_sym_7945.aux_sym_8059]
  | insert a s ha ih =>
    intro he
    have aux_sym_7719 : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
    have h_step_15935 : e a ∉ s.image e := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j hj h_step_6138
      exact ha ((he j (by simp [hj]) a (by simp) h_step_6138) ▸ hj)
    rw [(hF' _).aux_lem_218 ha, Finset.image_insert, (hF _).aux_lem_218 h_step_15935, ih aux_sym_7719]

theorem finset_card_eq_zero_lem_2 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} [DecidableEq σ]
    {K : Set X} (hK : AuxNs938 K) (u : σ → X) (hu : ∀ α, u α ∈ K) :
    ∀ (n : ℕ) (t t' : Finset σ), (t \ t').card = n → t' ⊆ t → (∀ i ∈ t, i ∉ t' → u i = 0) →
      aux_sym_4518 t u = aux_sym_4518 t' u := by
  have hF : ∀ t : Finset σ, aux_sym_7945.AuxNs3828 t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  intro n
  induction n with
  | zero =>
    intro t t' hc hs _
    have h0 : t \ t' = ∅ := Finset.card_eq_zero.mp hc
    have : t = t' := by
      apply le_antisymm _ hs
      intro i hi
      by_contra h
      have : i ∈ t \ t' := Finset.mem_sdiff.mpr ⟨hi, h⟩
      simp [h0] at this
    rw [this]
  | succ n ih =>
    intro t t' hc hs h0
    obtain ⟨a, ha⟩ : (t \ t').Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at ha
    rw [(hF t).erase ha.1, h0 a ha.1 ha.2, aux_sym_3680]
    apply ih
    · rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)]
      omega
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => ha.2 (h ▸ hi), hs hi⟩
    · intro i hi hi'
      exact h0 i (Finset.mem_of_mem_erase hi) hi'

theorem AuxNs1686.finset_of_zmod_nnreal_lem_9 {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, AuxNs5949 n (a α))
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    aux_sym_4518 s (fun i => w.aux_decl_194 P n (a (e i)) (E (e i))) = aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (a α) (E α) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [AuxNs1686.aux_decl_194, dif_pos h7]
    rw [← Core.eq_of_finset_lem_235, ← Core.eq_of_finset_lem_235]
    congr 1
    have h_step_23314 := aux_lem_23252 hE
    obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (aux_lem_722 hE) (x := fun α => zmodPrimeNnrealDef_6 (w.sys P h7) n (a α) (E α))
      fun α => ⟨(aux_sym_9833.Cone.aux_sym_460 (w.sys P h7) (ha α)).aux_sym_3123 _ (h_step_23314 α),
        (aux_sym_9833.Cone.aux_sym_460 (w.sys P h7) (ha α)).eqv.aux_sym_35 (h_step_23314 α)⟩
    rw [finset_eq_lem_154 hK _ hmem e s he]
    symm
    apply finset_card_eq_zero_lem_2 hK _ hmem _ _ _ rfl (Finset.subset_univ _)
    intro α _ hα
    have hα' : ∀ i ∈ s, e i ≠ α := fun i hi h => hα (Finset.mem_image.mpr ⟨i, hi, h⟩)
    show zmodPrimeNnrealDef_6 (w.sys P h7) n (a α) (E α) = 0
    rw [ha0 α hα']
    exact aux_sym_9833.Cone.aux_eq_zero_lem_1251 (w.sys P h7) (h_step_23314 α)
  · simp only [AuxNs1686.aux_decl_194, dif_neg h7]
    rw [eq_zero_of_finset_lem_21, eq_zero_of_finset_lem_21]

theorem aux_lt_lem_391 (sc : AuxStruct286) :
    (sc.G + sc.G + 2000 * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.fld_1990
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  have hG : 100 ≤ G := hT.trans h_step_41943
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have h_step_44214 : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have h_step_24673 : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have h_step_42603 : (10 : ℝ) ^ 34 ≤ G ^ 17 := by
    calc (10 : ℝ) ^ 34 = 100 ^ 17 := by norm_num
      _ ≤ G ^ 17 := pow_le_pow_left₀ (by norm_num) hG 17
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have hnum : (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) ≤ 128004 * G ^ 3 / e := by
    have h_step_21241 : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
    rw [h_step_21241]
    have h_step_23409 : 2 * G ≤ 2 * G ^ 2 / e := by
      rw [le_div_iff₀ he]; nlinarith
    have : 2000 * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 64000 * G ^ 2 / e := by
      rw [show 2000 * (G + e / 2) * (8 * (G + e / 2) / e) = 16000 * (G + e / 2) ^ 2 / e by ring]
      apply div_le_div_of_nonneg_right _ he.le
      nlinarith
    calc (G + G + 2000 * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ (2 * G ^ 2 / e + 64000 * G ^ 2 / e) * (2 * G) := by
          apply mul_le_mul _ hS2 hS.le (by positivity); linarith
      _ = 128004 * G ^ 3 / e := by ring
  have hrhs : 128004 * G ^ 3 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have : 128004 * G ^ 3 < 72 / 5 * G ^ 20 := by
      have h3 : 0 < G ^ 3 := by positivity
      have : G ^ 20 = G ^ 3 * G ^ 17 := by ring
      rw [this]; nlinarith
    nlinarith
  have h_step_49122 := hS
  calc (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4)))
      = (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ h_step_49122]; linarith

end aux_sym_9833
