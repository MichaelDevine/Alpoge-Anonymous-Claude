module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Measure.MeasureGaloisNumberField263
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasureZmodNnrealLe14
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

private theorem eq_of_nnreal_finset_lem_12 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (c : ℝ≥0)
    (s : Finset ι) (u : ι → X) : c • aux_sym_4518 s u = aux_sym_4518 s fun i => c • u i := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_7451, ih]

private theorem eq_of_zmod_nnreal_lem_86 (aux_sym_6643 : aux_sym_9833.AuxNs1686) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : AuxNs5949 n a) (c : ℝ≥0) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    aux_sym_6643.aux_decl_194 P n (fun m μ => c * a m μ) E = c • aux_sym_6643.aux_decl_194 P n a E := by
  unfold aux_sym_9833.AuxNs1686.aux_decl_194
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, aux_sym_9833.Cone.aux_lem_17964 (aux_sym_6643.sys P h7) ha c hE, Core.eq_of_nnreal_lem_250]
  · exact (aux_sym_10020.eq_zero_of_nnreal_lem c).symm

private theorem of_nnreal_lem_440 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (c : ℝ≥0) :
    AuxNs5949 n fun m μ => c * a m μ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun m => (hm m).const_mul c, ⟨c * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) c.2⟩,
    fun m μ => mul_le_mul_of_nonneg_left (hmono m μ) c.2, fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

private theorem nnreal_lem_25 (n : ℕ) : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem sum_eq_of_finset_lem_124 {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) :
    (aux_sym_4518 s u).aux_sym_181 = ∑ i ∈ s, (u i).aux_sym_181 := by
  have key : ∀ l : List w.W.M.F, (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = (l.map aux_sym_6440.aux_sym_181).sum := by
    intro l
    induction l with
    | nil => simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_sym_6440.aux_eq_lem_2289, ih]
  unfold aux_sym_4518
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem aux_sym_1065.smul {ν : Type} [Fintype ν] [DecidableEq ν] {ω : AuxNs26} {n : ℕ} {ε e τ : ℝ}
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, AuxNs5949 n (a i)) {V : ν → aux_sym_1797 → 𝓞 L} {x : w.W.M.F}
    (h : w.aux_sym_1065 ω n ε e τ a V x) (c : ℝ≥0) :
    w.aux_sym_1065 ω n ε (c * e) τ (fun i m μ => c * a i m μ) V (c • x) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  unfold AuxNs1686.aux_sym_1065 at h ⊢
  refine AuxNs26.AuxNs6603.mono _ h le_rfl fun P _ hP E hE => ?_
  have hP' := hP E hE
  have h_step_23314 : ∀ i, AuxNs2909 (E i) := (aux_iff_lem_1763.1 hE.1).1
  unfold aux_sym_9833.AuxNs1686.aux_decl_413 at hP' ⊢
  have aux_sym_903 : (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (fun m μ => c * a i m μ) (E i)) =
      c • aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (a i) (E i) := by
    rw [eq_of_nnreal_finset_lem_12]
    congr 1
    funext i
    exact eq_of_zmod_nnreal_lem_86 w.aux_sym_345 P (ha i) c (h_step_23314 i)
  rw [w.aux_sym_925, aux_sym_903]
  erw [aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem dist_log_eq_zero_of_nnreal_lem {ν : Type} [Fintype ν] [DecidableEq ν] {ω : AuxNs26} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.AuxStruct96 ω i.2 (q i.1) n (a i) R B e τ ε) (ha : ∀ i, AuxNs5949 n (a i))
    (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hU : ∀ α, AuxNs2909 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.AuxStruct101 ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.aux_sym_9065 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1)).aux_sym_181 = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.aux_sym_9065 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1)) ≤ 20 * N * e ∧
      w.aux_sym_1065 ω n (N * ε + δ) (41 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.algHomDef_175 1 (U α)) y) ∧
    w.aux_sym_1065 ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.algHomDef_175 1 (U α))
      (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  have hs : (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ hs hN1 (fun i => (J i).Y (U i.1)) c ω hω
    (fun i _ => AuxNs1686.AuxStruct96.aux_sym_181 w (J i) (hU i.1)) (fun i _ => (J i).approx (U i.1) (hU i.1)) (fun i _ => hc i)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_47938 : (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1)).aux_sym_181 = 0 := by
    rw [w.sum_eq_of_finset_lem_124]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [aux_sym_6440.aux_sym_1080, AuxNs1686.AuxStruct96.aux_sym_181 w (J i) (hU i.1), mul_zero]
  have aux_sym_1930 : ∀ i ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), ω.AuxNs6603 ε fun P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.AuxNs4512 P n τ E (fun o => aux_sym_1850 (w.aux_decl_33 i.2) (U i.1 o)) →
        dist (w.aux_sym_27 P ((J i).Y (U i.1))) (w.aux_sym_345.aux_decl_194 P n (a i) E) ≤ e :=
    fun i _ => (J i).names (U i.1) (hU i.1)
  have h_step_33781 := ω.mem_of_finset_lem_74 Finset.univ (fun _ => ε) _ aux_sym_1930
  have h_step_29987 : ∑ _i : ν × (L ≃ₐ[ℚ] L), ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hcard hε) δ
  have h_step_17829 : w.aux_sym_1065 ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.algHomDef_175 1 (U α))
      (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1)) := by
    unfold AuxNs1686.aux_sym_1065
    refine AuxNs26.AuxNs6603.mono _ (AuxNs26.AuxNs6603.aux_decl_400 _ h_step_33781 hcomm) h_step_29987 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have h_step_23314 : ∀ i, AuxNs2909 (E i) := by
      letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      exact (aux_iff_lem_1763.1 hE.1).1
    unfold aux_sym_9833.AuxNs1686.aux_decl_413
    have h_step_12338 : ∀ i, dist (c i • w.aux_sym_27 P ((J i).Y (U i.1)))
        (w.aux_sym_345.aux_decl_194 P n (fun m μ => c i * a i m μ) (E i)) ≤ e := by
      intro i
      rw [eq_of_zmod_nnreal_lem_86 w.aux_sym_345 P (ha i) (c i) (h_step_23314 i)]
      erw [aux_sym_10020.dist_eq_of_nnreal_lem]
      have hpr : aux_sym_297 (fun o => E i o ≠ w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 i.2) (U i.1 o))) ≤ τ := by
        have h := hE.2 i.1 i.2
        simp only [← w.eq_of_alg_hom_lem_149] at h
        exact h
      have h1 := hn i (Finset.mem_univ i) (E i) ⟨h_step_23314 i, hpr⟩
      have h2 : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ i, dist (c i • w.aux_sym_27 P ((J i).Y (U i.1)))
        (w.aux_sym_345.aux_decl_194 P n (fun m μ => c i * a i m μ) (E i)) ≤ N * e := by
      calc _ ≤ ∑ _i : ν × (L ≃ₐ[ℚ] L), e := Finset.sum_le_sum fun i _ => h_step_12338 i
        _ = Fintype.card (ν × (L ≃ₐ[ℚ] L)) * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1)))
          (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (fun m μ => c i * a i m μ) (E i))
        ≤ dist (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1)))
            (aux_sym_4518 Finset.univ fun i => c i • w.aux_sym_27 P ((J i).Y (U i.1))) +
          dist (aux_sym_4518 Finset.univ fun i => c i • w.aux_sym_27 P ((J i).Y (U i.1)))
            (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (fun m μ => c i * a i m μ) (E i)) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_sum_le_of_finset_lem_2 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_step_47938, ?_, h_step_17829⟩
  obtain ⟨y, hy, h_step_33282⟩ := happ
  refine ⟨y, hy, h_step_33282, ?_⟩
  unfold AuxNs1686.aux_sym_1065 at h_step_17829 ⊢
  refine AuxNs26.AuxNs6603.mono _ h_step_17829 le_rfl fun P _ hP E hE => ?_
  calc dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (fun i m μ => c i * a i m μ) E)
      ≤ dist (w.aux_sym_27 P y) (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1))) +
        dist (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1)))
          (w.aux_sym_345.aux_decl_413 P n (fun i m μ => c i * a i m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.dist_le_lem_245 P _ _).trans h_step_33282) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem finset_of_log_nnreal_lem {ν : Type} [Fintype ν] [DecidableEq ν] (sc : AuxStruct286) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω i.2 (q i.1) sc.n (a i) R B e τ ε) (ha : ∀ i, AuxNs5949 sc.n (a i))
    (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hU : ∀ α, AuxNs2909 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.AuxStruct101 sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.aux_sym_9065 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_step_29987 : N * ε + δ ≤ 1 / 10) (h_step_1806 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_step_16681 : N * B + w.aux_sym_9065 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.AuxNs6522 sc (fun i m μ => c i * a i m μ) (fun α => w.algHomDef_175 1 (U α))
      (aux_sym_4518 Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  obtain ⟨h_step_47938, ⟨y, hy, h_step_33282, _⟩, h_step_17829⟩ :=
    w.dist_log_eq_zero_of_nnreal_lem J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg aux_sym_6804 he.le
  unfold AuxNs1686.AuxNs6522
  refine ⟨h_step_47938, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans h_step_16681⟩, by linarith⟩, ?_⟩
  unfold AuxNs1686.aux_sym_1065 at h_step_17829
  refine AuxNs26.AuxNs6603.mono _ h_step_17829 h_step_29987 fun P _ hP E hE => ?_
  unfold aux_sym_9833.AuxNs1686.aux_decl_413 at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

open Classical in
theorem finset_eq_of_alg_hom_zmod_lem {ν : Type} [Fintype ν] (β : (L ≃ₐ[ℚ] L)) (P : Nat.Primes) (n : ℕ)
    {b : ν → ℕ → ℝ → ℝ≥0} (hb : ∀ α, AuxNs5949 n (b α)) (E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 fun o i => E i o) :
    w.aux_sym_345.aux_decl_413 P n (algHomNnrealDef_5 β b) E = aux_sym_4518 Finset.univ fun α => w.aux_sym_345.aux_decl_194 P n (b α) (E (α, β)) := by
  unfold aux_sym_9833.AuxNs1686.aux_decl_413
  have hst : ∀ i, AuxNs5949 n (algHomNnrealDef_5 β b i) := by
    intro i
    unfold algHomNnrealDef_5
    split_ifs
    · exact hb _
    · exact nnreal_lem_25 n
  rw [← w.aux_sym_345.finset_of_zmod_nnreal_lem_9 P n (algHomNnrealDef_5 β b) hst E hE Finset.univ (fun α => (α, β))
    (fun i _ j _ h => (Prod.ext_iff.1 h).1)
    (fun i hi => by
      unfold algHomNnrealDef_5
      rw [if_neg]
      intro h'
      exact hi i.1 (Finset.mem_univ _) (Prod.ext rfl h'.symm))]
  simp [algHomNnrealDef_5]

theorem dist_log_eq_zero_of_alg_hom_lem {ν : Type} [Fintype ν] [DecidableEq ν] {ω : AuxNs26} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.AuxStruct96 ω β (q α) n (a α) R B e τ ε) (ha : ∀ α, AuxNs5949 n (a α))
    (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hU : ∀ α, AuxNs2909 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.AuxStruct101 ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.aux_sym_9065 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)).aux_sym_181 = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.aux_sym_9065 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.aux_sym_1065 ω n (N * ε + δ) (41 * N * e + δ) τ (algHomNnrealDef_5 β fun α m μ => c α * a α m μ) (fun α => w.algHomDef_175 1 (U α)) y) ∧
    w.aux_sym_1065 ω n (N * ε + δ) (21 * N * e + δ) τ (algHomNnrealDef_5 β fun α m μ => c α * a α m μ) (fun α => w.algHomDef_175 1 (U α))
      (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  have hs : (Finset.univ : Finset ν).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω hω
    (fun α _ => AuxNs1686.AuxStruct96.aux_sym_181 w (J α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card ν : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_47938 : (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)).aux_sym_181 = 0 := by
    rw [w.sum_eq_of_finset_lem_124]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [aux_sym_6440.aux_sym_1080, AuxNs1686.AuxStruct96.aux_sym_181 w (J α) (hU α), mul_zero]
  have h_step_33781 := ω.mem_of_finset_lem_74 Finset.univ (fun _ => ε)
    (fun α P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs4512 P n τ E (fun o => aux_sym_1850 (w.aux_decl_33 β) (U α o)) →
      dist (w.aux_sym_27 P ((J α).Y (U α))) (w.aux_sym_345.aux_decl_194 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have h_step_29987 : ∑ _α : ν, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have h_step_17829 : w.aux_sym_1065 ω n (N * ε + δ) (21 * N * e + δ) τ (algHomNnrealDef_5 β fun α m μ => c α * a α m μ)
      (fun α => w.algHomDef_175 1 (U α)) (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold AuxNs1686.aux_sym_1065
    refine AuxNs26.AuxNs6603.mono _ (AuxNs26.AuxNs6603.aux_decl_400 _ h_step_33781 hcomm) h_step_29987 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have h_step_23314 : ∀ i, AuxNs2909 (E i) := (aux_iff_lem_1763.1 hE.1).1
    rw [w.finset_eq_of_alg_hom_zmod_lem β P n (fun α => of_nnreal_lem_440 (ha α) (c α)) E hE.1]
    have h_step_12338 : ∀ α, dist (c α • w.aux_sym_27 P ((J α).Y (U α)))
        (w.aux_sym_345.aux_decl_194 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ e := by
      intro α
      rw [eq_of_zmod_nnreal_lem_86 w.aux_sym_345 P (ha α) (c α) (h_step_23314 (α, β))]
      erw [aux_sym_10020.dist_eq_of_nnreal_lem]
      have hpr : aux_sym_297 (fun o => E (α, β) o ≠ w.aux_sym_3555 P n (aux_sym_1850 (w.aux_decl_33 β) (U α o))) ≤ τ := by
        have h := hE.2 α β
        simp only [← w.eq_of_alg_hom_lem_149] at h
        exact h
      have h1 := hn α (Finset.mem_univ α) (E (α, β)) ⟨h_step_23314 (α, β), hpr⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.aux_sym_27 P ((J α).Y (U α)))
        (w.aux_sym_345.aux_decl_194 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ N * e := by
      calc _ ≤ ∑ _α : ν, e := Finset.sum_le_sum fun α _ => h_step_12338 α
        _ = Fintype.card ν * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)))
          (aux_sym_4518 Finset.univ fun α => w.aux_sym_345.aux_decl_194 P n (fun m μ => c α * a α m μ) (E (α, β)))
        ≤ dist (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)))
            (aux_sym_4518 Finset.univ fun α => c α • w.aux_sym_27 P ((J α).Y (U α))) +
          dist (aux_sym_4518 Finset.univ fun α => c α • w.aux_sym_27 P ((J α).Y (U α)))
            (aux_sym_4518 Finset.univ fun α => w.aux_sym_345.aux_decl_194 P n (fun m μ => c α * a α m μ) (E (α, β))) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_sum_le_of_finset_lem_2 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_step_47938, ?_, h_step_17829⟩
  obtain ⟨y, hy, h_step_33282⟩ := happ
  refine ⟨y, hy, h_step_33282, ?_⟩
  unfold AuxNs1686.aux_sym_1065 at h_step_17829 ⊢
  refine AuxNs26.AuxNs6603.mono _ h_step_17829 le_rfl fun P _ hP E hE => ?_
  calc dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (algHomNnrealDef_5 β fun α m μ => c α * a α m μ) E)
      ≤ dist (w.aux_sym_27 P y) (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.aux_sym_27 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)))
          (w.aux_sym_345.aux_decl_413 P n (algHomNnrealDef_5 β fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.dist_le_lem_245 P _ _).trans h_step_33282) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem finset_of_alg_hom_log_lem {ν : Type} [Fintype ν] [DecidableEq ν] (sc : AuxStruct286) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.AuxStruct96 sc.ω β (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, AuxNs5949 sc.n (a α))
    (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hU : ∀ α, AuxNs2909 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.AuxStruct101 sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.aux_sym_9065 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_step_29987 : N * ε + δ ≤ 1 / 10) (h_step_1806 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_step_16681 : N * B + w.aux_sym_9065 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.AuxNs6522 sc (algHomNnrealDef_5 β fun α m μ => c α * a α m μ) (fun α => w.algHomDef_175 1 (U α))
      (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨h_step_47938, ⟨y, hy, h_step_33282, _⟩, h_step_17829⟩ :=
    w.dist_log_eq_zero_of_alg_hom_lem J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ (τ := τ)
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg aux_sym_6804 he.le
  unfold AuxNs1686.AuxNs6522
  refine ⟨h_step_47938, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans h_step_16681⟩, by linarith⟩, ?_⟩
  unfold AuxNs1686.aux_sym_1065 at h_step_17829
  refine AuxNs26.AuxNs6603.mono _ h_step_17829 h_step_29987 fun P _ hP E hE => ?_
  unfold aux_sym_9833.AuxNs1686.aux_decl_413 at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

end AuxNs1686

end aux_sym_9833.Field.AuxNs305

