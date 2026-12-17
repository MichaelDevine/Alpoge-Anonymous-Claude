module

public import Proofs.Matrix.MatrixTendstoEventuallyLe3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4245
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {s : aux_sym_10109 auxDef_9505 ρ κ}

theorem AuxNs103.sum_le_lem_106 [Nonempty ρ] {φ : AuxNs2581 (finsetDef_450 E)} {j n : ℕ} {L K : ℝ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}
    (h : AuxNs103 φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ logFinsetCardDef_15 φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ logFinsetCardDef_11 φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := aux_exists_lem_52 h.ne
  have h1 := (hπ.aux_lem_30149 h.pos h.ne).sum_le_lem_300 s.β
  simp only [hπ.sum_eq_lem_820] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (logFinsetCardDef_11 φ s I j L n τ + ∑ i, auxDef_4518 τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem log_card_ne_zero_lem (hs : s.AuxNs91 (aux_sym_141 I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → aux_sym_1848 s I E j n τ ≠ 0 → AuxNs2069 s.v τ π →
    logFinsetCardDef_11 (auxDef_11793 F.toAuxStruct18 (finsetDef_206 E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - sumDef_23 (aux_sym_2922 π n)) := by
  classical
  obtain ⟨K, hK⟩ := sum_ne_zero_lem_5 hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [logFinsetCardDef_11, hπ.sum_eq_lem_758, sub_le_iff_le_add, div_le_iff₀' hn', aux_eq_lem_4486]
  linarith [hK F j n L τ hj hL hn h0]

theorem sum_lem_126 [Nonempty ρ] (F : Flat) (hs : s.AuxNs91 (aux_sym_141 I E)) (Φ : ℕ × ℕ → AuxNs2581 (finsetDef_450 E))
    (hΦ : ∀ p {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (aux_sym_2072 T (finsetDef_206 E p.2 p.1)))
    (J : auxDef_6965 auxDef_9505)
    (aux_sym_5952 : ∀ β, Tendsto (fun p => logFinsetCardDef_15 (Φ p) (s.aux_sym_2890 β) I p.2 p.1) auxDef_5681 (𝓝 (J (s.aux_sym_2890 β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → finsetDef_450 E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in auxDef_5681, AuxNs103 (Φ p) s I p.2 p.1 (n p) (τ p) ∧ AuxNs2069 s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, MatrixSumStruct2 s.v (fun i => ∑ r, w r i) w ∧ sumDef_25 J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (matrixLogSumDef s.v (aux_sym_2922 (π p) (n p)) - sumDef_23 (aux_sym_2922 (π p) (n p)))) auxDef_5681
        (𝓝 (matrixLogSumDef s.v w)) := by
  obtain ⟨K, hK⟩ := log_card_ne_zero_lem hs
  have hJs : Tendsto (fun p => logFinsetCardDef_15 (Φ p) s I p.2 p.1) auxDef_5681 (𝓝 (J s)) := aux_sym_5952 s.β
  obtain ⟨w, hw, hcol, h_step_7159⟩ := matrix_tendsto_exists_of_eventually_lem (v := s.v) auxDef_5681 (π := fun p => aux_sym_2922 (π p) (n p))
    (tendsto_filter_lem_12.mono_left filter_le_lem_4) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, filter_le_lem_4 (eventually_le_lem_6 (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ aux_sym_8976
      refine ⟨hπ.aux_lem_30149 ht.pos ht.ne, ?_⟩
      have h1 := ht.sum_le_lem_106 (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : logFinsetCardDef_11 (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          logFinsetCardDef_11 (auxDef_11793 F.toAuxStruct18 (finsetDef_206 E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (aux_sym_7123 _ (aux_lem_6884 s p.2) (n p) (τ p)) ht.ne
        simp only [logFinsetCardDef_11, aux_eq_lem_4486]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, h_step_7159⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((tendsto_nhds_lem_129 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (aux_sym_5952 β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := card_sum_le_lem_46 (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.sum_eq_lem_820, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem prime_log_le_lem_9 [Nonempty ρ] (C : MinimalFlatLiouvilleBundle) (hs : s.AuxNs91 (aux_sym_141 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ logFinsetCardDef_15 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) s I j L →
      ∃ n τ π, AuxNs103 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) s I j L n τ ∧ AuxNs2069 s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → AuxNs2581 (finsetDef_450 E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j) → ℚ,
            (ψ ℓ).val T = auxDef_11726 C.F.toAuxStruct18 ℓ (Flat.aux_sym_9435 (finsetDef_206 E j L)) T (finsetDef_206 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (logFinsetCardDef_15 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) s I j L - logFinsetCardDef_15 (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (matrixLogSumDef s.v (aux_sym_2922 π n) - sumDef_23 (aux_sym_2922 π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := prime_log_ne_zero_lem C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL aux_sym_8976 => ?_⟩
  have h_step_14704 : 0 < L := by linarith
  obtain ⟨n, τ, ht, aux_sym_5417⟩ := aux_lem_25391 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) hs hj h_step_14704 K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have aux_sym_11019 := ht.sum_le_lem_106 (by linarith) aux_sym_8976
  rw [logFinsetCardDef_11, le_sub_iff_add_le, le_div_iff₀' hn, aux_eq_lem_4486] at aux_sym_11019
  obtain ⟨π, h1, h2, h3, h_step_45035⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : AuxNs2069 s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := aux_sym_1848 s I E j n τ
  have aux_sym_3753 (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      logFinsetCardDef_15 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) s I j L - logFinsetCardDef_15 (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (aux_sym_2072 x (finsetDef_206 E j L)) -
          auxDef_11726 C.F.toAuxStruct18 ℓ (Flat.aux_sym_9435 (finsetDef_206 E j L)) x (finsetDef_206 E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ logFinsetCardDef_15 (ψ ℓ) s I j L := card_sum_le_lem_46 (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [logFinsetCardDef_11, aux_eq_lem_4486, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((h_step_45035 P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right aux_sym_5417 _) _)
    (c := n * (matrixLogSumDef s.v (aux_sym_2922 π n) - sumDef_23 (aux_sym_2922 π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.sum_eq_lem_758]
      simp only [matrixLogSumDef, aux_sym_2922]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (aux_sym_3753 ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end aux_sym_4249.AuxNs65.AuxNs4245
