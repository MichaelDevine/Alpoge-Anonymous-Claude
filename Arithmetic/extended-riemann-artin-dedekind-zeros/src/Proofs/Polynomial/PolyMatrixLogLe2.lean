module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Measure.MeasureIntegralPoly7
public import Proofs.Prime.PrimeLogFinsetLe16
public import Proofs.Matrix.MatrixDetFinsetEq7
public import Proofs.Polynomial.PolyDetFilter
public import Proofs.Matrix.MatrixEnnrealMultiset

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 aux_sym_10207.aux_sym_4778.AuxNs4286

theorem log_ennreal_le_lem {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hoff : E.aux_sym_10349 (aux_sym_154 p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.aux_sym_5734) :
    ∃ c : Fin k → ℝ,
      (∀ v, (E.R v : ℝ) * (E.aux_sym_7152 e).aux_sym_332 - (E.aux_sym_7152 e).matrixDef_241 (E.g v) (E.z v) (E.R v) ≤ c v) ∧
      (∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_8762 p e) (E.aux_decl_973 e)) ∧
      ∑ v, Real.log |(E.u v p : ℝ)| * c v ≤ A.aux_sym_358 (aux_sym_8762 p e) (E.aux_decl_973 e) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', e = d' + 1 := ⟨e - 1, by omega⟩
  set D := E.toAuxStruct29 with hD
  set F : Multiset (Fin k) → A.M.Sub (Fin (d' + 1)) := fun m => aux_sym_9833.cardMultisetDef D (d' + 1) m (d' + 1) with hF
  set rep : Fin k → Multiset (Fin k) := fun w => Multiset.replicate (2 * D.R w) w with hrep
  set pre : ℕ → Multiset (Fin k) := fun n =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n), rep w with hpre
  set c : Fin k → ℝ := fun v => aux_sym_3844.aux_sym_6360 (F (pre v + rep v)) - aux_sym_3844.aux_sym_6360 (F (pre v)) with hc
  have h_step_27863 : ∀ v : Fin k, Finset.univ.filter (fun w : Fin k => (w : ℕ) < (v : ℕ) + 1) =
      insert v (Finset.univ.filter (fun w : Fin k => (w : ℕ) < v)) := by
    intro v
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · omega
      · omega
  have hnot : ∀ v : Fin k, v ∉ Finset.univ.filter (fun w : Fin k => (w : ℕ) < v) := by
    intro v
    simp
  have h_step_53429 : ∀ v : Fin k, pre ((v : ℕ) + 1) = pre v + rep v := by
    intro v
    simp only [hpre]
    rw [h_step_27863 v, Finset.sum_insert (hnot v), add_comm]
  have aux_sym_3246 : pre k = aux_sym_9833.finsetMultisetDef D := by
    simp only [hpre]
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt)]
    rw [Finset.sum_eq_multiset_sum]
    rfl
  have hsub : ∀ v : Fin k, pre v + rep v ≤ aux_sym_9833.finsetMultisetDef D := by
    intro v
    rw [← h_step_53429 v, ← aux_sym_3246]
    simp only [hpre]
    exact Finset.sum_le_sum_of_subset (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega)
  have aux_sym_8976 : ∀ v, (E.R v : ℝ) * (E.aux_sym_7152 (d' + 1)).aux_sym_332 - (E.aux_sym_7152 (d' + 1)).matrixDef_241 (E.g v) (E.z v) (E.R v) ≤ c v :=
    fun v => multiset_le_lem E he₁ he v (pre v) (hsub v)
  have hchain : ∀ ℓ : Nat.Primes, ∀ n : ℕ, E.aux_decl_973 (d' + 1) ≤ F (pre n) ∧
      ENNReal.ofReal (∑ v ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n),
          (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.aux_sym_2528 ℓ (F (pre n))).map (aux_sym_8762 p (d' + 1)))
          ((A.aux_sym_2528 ℓ (E.aux_decl_973 (d' + 1))).map (aux_sym_8762 p (d' + 1))) := by
    intro ℓ n
    induction n with
    | zero =>
      have h0 : pre 0 = 0 := by simp [hpre]
      have hF0 : F (pre 0) = E.aux_decl_973 (d' + 1) := by
        rw [h0]
        exact aux_sym_9833.aux_eq_lem_14909 D (d' + 1)
      refine ⟨hF0.ge, ?_⟩
      have hemp : Finset.univ.filter (fun w : Fin k => (w : ℕ) < 0) = ∅ := by
        ext w
        simp
      rw [hemp, Finset.sum_empty, ENNReal.ofReal_zero]
      exact zero_le
    | succ n ih =>
      obtain ⟨hle, hrel⟩ := ih
      by_cases hn : n < k
      · set v : Fin k := ⟨n, hn⟩ with aux_sym_6589
        have h_step_48820 : (v : ℕ) = n := rfl
        have hps := h_step_53429 v
        rw [h_step_48820] at hps
        have aux_sym_6822 := h_step_27863 v
        rw [h_step_48820] at aux_sym_6822
        obtain ⟨h_step_26231, h_step_13300⟩ := ennreal_multiset_le_lem E hp hoff ℓ d' v (pre n) (2 * D.R v)
        refine ⟨?_, ?_⟩
        · rw [hps]; exact hle.trans h_step_26231
        · rw [aux_sym_6822, Finset.sum_insert (by rw [← h_step_48820]; exact hnot v), hps]
          rw [of_matrix_lem_44 ℓ (aux_sym_8762 p (d' + 1)) hle h_step_26231]
          have h_step_8070 : c v = aux_sym_3844.aux_sym_6360 (F (pre n + rep v)) - aux_sym_3844.aux_sym_6360 (F (pre n)) := by
            simp only [hc, h_step_48820]
          rw [h_step_8070]
          refine ENNReal.ofReal_add_le.trans (add_le_add h_step_13300 hrel)
      · have aux_sym_6822 : Finset.univ.filter (fun w : Fin k => (w : ℕ) < n + 1) =
            Finset.univ.filter (fun w : Fin k => (w : ℕ) < n) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro _ <;> omega
        have hps : pre (n + 1) = pre n := by simp only [hpre]; rw [aux_sym_6822]
        rw [aux_sym_6822, hps]
        exact ⟨hle, hrel⟩
  have hc0 : ∀ v, 0 ≤ c v := by
    intro v
    obtain ⟨h_step_26231, -⟩ := ennreal_multiset_le_lem E hp hoff ⟨2, Nat.prime_two⟩ d' v (pre v) (2 * D.R v)
    have := aux_sym_3844.aux_le_lem_1915 h_step_26231
    simp only [hc]
    linarith
  have hτ : ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
      A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_8762 p (d' + 1)) (E.aux_decl_973 (d' + 1)) := by
    intro ℓ
    obtain ⟨-, hrel⟩ := hchain ℓ k
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt), aux_sym_3246] at hrel
    have hF' : F (aux_sym_9833.finsetMultisetDef D) = E.aux_sym_10797 (d' + 1) (d' + 1) :=
      aux_sym_9833.aux_eq_lem_2396 D (by omega)
    rw [hF'] at hrel
    refine hrel.trans ?_
    unfold aux_sym_279.matrixEnnrealNnrealDef_2
    apply AuxStruct318.aux_le_lem_5168 (A.pl ℓ).T.toAuxStruct318
    calc (A.aux_sym_2528 ℓ (E.aux_sym_10797 (d' + 1) (d' + 1))).map (aux_sym_8762 p (d' + 1))
        ≤ A.aux_sym_2528 ℓ ((E.aux_sym_10797 (d' + 1) (d' + 1)).map (aux_sym_9362 ℚ (aux_sym_8762 p (d' + 1)))) := A.aux_sym_6195 ℓ _ _
      _ = A.aux_sym_2528 ℓ ((E.aux_decl_973 (d' + 1)).map (aux_sym_9362 ℚ (aux_sym_8762 p (d' + 1)))) := by
        rw [AuxNs4796.aux_eq_lem_2212, ← E.aux_eq_lem_8791 (d' + 1) hoff.1, E.aux_eq_lem_3714 (d' + 1) hoff]
  refine ⟨c, aux_sym_8976, hτ, ?_⟩
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (AuxNs4796.aux_lem_31494 (AuxNs4796.aux_ne_zero_lem_900 E hoff v)).toFinset with hs
  have hw : A.AuxNs457 (E.aux_decl_973 (d' + 1)) := aux_sym_279.aux_lem_26930 E.toAuxStruct29 E.fin (d' + 1)
  have hfin : ∀ ℓ : Nat.Primes, A.matrixEnnrealNnrealDef_2 ℓ (aux_sym_8762 p (d' + 1)) (E.aux_decl_973 (d' + 1)) ≠ ⊤ :=
    fun ℓ => aux_sym_279.aux_ne_lem_227 ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v ≤
      A.aux_sym_9836 ℓ (aux_sym_8762 p (d' + 1)) (E.aux_decl_973 (d' + 1)) := fun ℓ => by
    rw [aux_sym_279.eq_of_matrix_lem_838]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have aux_sym_5417 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log |(E.u v p : ℝ)| =
      ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
    intro v
    rw [AuxNs4796.log_sum_eq_of_finset_lem_7 (s := s) (u := E.u v p) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
  have hsum := log_of_matrix_lem (A := A) (t := aux_sym_8762 p (d' + 1)) (S := E.aux_decl_973 (d' + 1)) (d.summable _ _ hw)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * A.aux_sym_9836 ℓ (aux_sym_8762 p (d' + 1)) (E.aux_decl_973 (d' + 1)) := fun ℓ =>
    mul_nonneg (aux_sym_5417 ℓ) (by rw [aux_sym_279.eq_of_matrix_lem_838]; exact ENNReal.toReal_nonneg)
  calc ∑ v, Real.log |(E.u v p : ℝ)| * c v
      = ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [h2 v, mul_comm]
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.aux_sym_9836 ℓ (aux_sym_8762 p (d' + 1)) (E.aux_decl_973 (d' + 1)) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (aux_sym_5417 ℓ)
    _ ≤ A.aux_sym_358 (aux_sym_8762 p (d' + 1)) (E.aux_decl_973 (d' + 1)) := by
        unfold aux_sym_279.aux_sym_358
        exact hsum.sum_le_tsum s (fun ℓ _ => hnn ℓ)

end aux_sym_10207.aux_sym_4778
