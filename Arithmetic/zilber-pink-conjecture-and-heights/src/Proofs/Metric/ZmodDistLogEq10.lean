module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Measure.MeasureZmodDistLe71
public import Proofs.Measure.MeasureZmodNnrealEq11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

theorem eq_of_nnreal_finset_lem_15 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (c : ℝ≥0) (s : Finset ι)
    (u : ι → X) : c • aux_sym_4518 s u = aux_sym_4518 s fun i => c • u i := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_7451, ih]

namespace AuxNs1686
variable (w : AuxNs1686)

theorem sum_eq_of_finset_lem_124 {ι : Type} (s : Finset ι) (u : ι → w.A.M.F) :
    (aux_sym_4518 s u).aux_sym_181 = ∑ i ∈ s, (u i).aux_sym_181 := by
  have key : ∀ l : List w.A.M.F, (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = (l.map aux_sym_6440.aux_sym_181).sum := by
    intro l
    induction l with
    | nil => simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_sym_6440.aux_eq_lem_2289, ih]
  unfold aux_sym_4518
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem eq_of_zmod_nnreal_lem_55 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (c : ℝ≥0)
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    w.aux_decl_194 P n (fun m μ => c * a m μ) E = c • w.aux_decl_194 P n a E := by
  unfold AuxNs1686.aux_decl_194
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, Cone.aux_lem_17964 (w.sys P h7) ha c hE, Core.eq_of_nnreal_lem_250]
  · exact (aux_sym_10020.eq_zero_of_nnreal_lem c).symm

theorem aux_sym_1065.smul {σ : Type} [Fintype σ] [DecidableEq σ] {ω : AuxNs26} {n : ℕ} {ε e τ : ℝ}
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, AuxNs5949 n (a α)) {V : σ → aux_sym_1797 → ℤ} {x : w.A.M.F}
    (h : w.aux_sym_1065 ω n ε e τ a V x) (c : ℝ≥0) :
    w.aux_sym_1065 ω n ε (c * e) τ (fun α m μ => c * a α m μ) V (c • x) := by
  unfold AuxNs1686.aux_sym_1065 at h ⊢
  refine AuxNs26.AuxNs6603.mono _ h le_rfl fun P _ hP E hE hτ => ?_
  have hP' := hP E hE hτ
  have h_step_23314 : ∀ α, AuxNs2909 (E α) := (aux_iff_lem_1763.1 hE).1
  unfold AuxNs1686.aux_decl_413 at hP' ⊢
  have aux_sym_903 : (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (fun m μ => c * a α m μ) (E α)) =
      c • aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (a α) (E α) := by
    rw [eq_of_nnreal_finset_lem_15]
    congr 1
    funext α
    exact w.eq_of_zmod_nnreal_lem_55 P (ha α) c (h_step_23314 α)
  rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_903, aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem dist_log_eq_zero_of_nnreal_lem {σ : Type} [Fintype σ] [DecidableEq σ] {ω : AuxNs26} {n : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.AuxStruct96 ω (q α) n (a α) R B e τ ε) (ha : ∀ α, AuxNs5949 n (a α))
    (U : ∀ α, aux_sym_1797 → ZMod (q α)) (hU : ∀ α, AuxNs2909 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ ω.Λ) :
    (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)).aux_sym_181 = 0 ∧
    (∃ y, IsRat w.d y (2 * (N * (R + 2))) (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.aux_sym_1065 ω n (N * ε + δ) (41 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => aux_sym_1850 (U α)) y) ∧
    w.aux_sym_1065 ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => aux_sym_1850 (U α)) (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)) := by
  have hs : (Finset.univ : Finset σ).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω
    (fun α _ => (J α).mean (U α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card σ : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_47938 : (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)).aux_sym_181 = 0 := by
    rw [w.sum_eq_of_finset_lem_124]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [aux_sym_6440.aux_sym_1080, (J α).mean (U α) (hU α), mul_zero]
  have h_step_33781 := ω.mem_of_finset_lem_74 Finset.univ (fun _ => ε)
    (fun α P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2068 τ E (aux_sym_1850 (U α)) →
      dist (w.A.auxDef_6224 P ((J α).Y (U α))) (w.aux_decl_194 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have h_step_29987 : ∑ _α : σ, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have h_step_17829 : w.aux_sym_1065 ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => aux_sym_1850 (U α))
      (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold AuxNs1686.aux_sym_1065
    refine AuxNs26.AuxNs6603.mono _ (AuxNs26.AuxNs6603.aux_decl_400 _ h_step_33781 hcomm) h_step_29987 fun P _ hP E hE hτ => ?_
    obtain ⟨hn, hc'⟩ := hP
    have h_step_23314 : ∀ α, AuxNs2909 (E α) := (aux_iff_lem_1763.1 hE).1
    unfold AuxNs1686.aux_decl_413
    have h_step_12338 : ∀ α, dist (c α • w.A.auxDef_6224 P ((J α).Y (U α)))
        (w.aux_decl_194 P n (fun m μ => c α * a α m μ) (E α)) ≤ e := by
      intro α
      rw [w.eq_of_zmod_nnreal_lem_55 P (ha α) (c α) (h_step_23314 α), aux_sym_10020.dist_eq_of_nnreal_lem]
      have h1 := hn α (Finset.mem_univ α) (E α) ⟨h_step_23314 α, hτ α⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.A.auxDef_6224 P ((J α).Y (U α)))
        (w.aux_decl_194 P n (fun m μ => c α * a α m μ) (E α)) ≤ N * e := by
      calc _ ≤ ∑ _α : σ, e := Finset.sum_le_sum fun α _ => h_step_12338 α
        _ = Fintype.card σ * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)))
          (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (fun m μ => c α * a α m μ) (E α))
        ≤ dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)))
            (aux_sym_4518 Finset.univ fun α => c α • w.A.auxDef_6224 P ((J α).Y (U α))) +
          dist (aux_sym_4518 Finset.univ fun α => c α • w.A.auxDef_6224 P ((J α).Y (U α)))
            (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (fun m μ => c α * a α m μ) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_sum_le_of_finset_lem_2 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨h_step_47938, ?_, h_step_17829⟩
  obtain ⟨y, hy, h_step_33282⟩ := happ
  refine ⟨y, hy, h_step_33282, ?_⟩
  unfold AuxNs1686.aux_sym_1065 at h_step_17829 ⊢
  refine AuxNs26.AuxNs6603.mono _ h_step_17829 le_rfl fun P _ hP E hE hτ => ?_
  calc dist (w.A.auxDef_6224 P y) (w.aux_decl_413 P n (fun α m μ => c α * a α m μ) E)
      ≤ dist (w.A.auxDef_6224 P y) (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)))
          (w.aux_decl_413 P n (fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) :=
        add_le_add ((aux_sym_4249.aux_sym_1256.aux_lem_20003 P _ _).trans h_step_33282) (hP E hE hτ)
    _ = 41 * N * e + δ := by ring

theorem finset_of_log_nnreal_lem {σ : Type} [Fintype σ] [DecidableEq σ] (sc : AuxStruct286) {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.AuxStruct96 sc.ω (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, AuxNs5949 sc.n (a α))
    (U : ∀ α, aux_sym_1797 → ZMod (q α)) (hU : ∀ α, AuxNs2909 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (h_step_29987 : N * ε + δ ≤ 1 / 10) (h_step_1806 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (h_step_16681 : N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.AuxNs6522 sc (fun α m μ => c α * a α m μ) (fun α => aux_sym_1850 (U α)) (aux_sym_4518 Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨h_step_47938, ⟨y, hy, h_step_33282, _⟩, h_step_17829⟩ :=
    w.dist_log_eq_zero_of_nnreal_lem J ha U hU c hc hN hN1 hR hB he he1 hε hδ hΛ
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg aux_sym_6804 he.le
  unfold AuxNs1686.AuxNs6522
  refine ⟨h_step_47938, ⟨y, hy.mono hG h_step_16681, by linarith⟩, ?_⟩
  unfold AuxNs1686.aux_sym_1065 at h_step_17829
  refine AuxNs26.AuxNs6603.mono _ h_step_17829 h_step_29987 fun P _ hP E hE h_step_20004 => ?_
  unfold AuxNs1686.aux_decl_413 at hP
  exact (hP E hE fun α => (h_step_20004 α).trans hτ).trans (by linarith)

end AuxNs1686

end aux_sym_9833
