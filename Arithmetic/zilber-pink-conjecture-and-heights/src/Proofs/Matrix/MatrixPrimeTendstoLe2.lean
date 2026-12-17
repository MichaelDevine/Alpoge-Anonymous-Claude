module

public import Proofs.Matrix.MatrixTendstoEventuallyLe11

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4245
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ}
  {s : aux_sym_10109 auxDef_9505 ρ κ}

theorem AuxNs103.sum_le_lem_106 [Nonempty ρ] {φ : AuxNs2581 (finsetDef_450 E)} {j n : ℕ} {L K : ℝ}
    {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}
    (h : AuxNs103 φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ logFinsetCardDef_15 φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ logFinsetCardDef_11 φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := aux_exists_lem_52 h.ne
  have hβ := (hπ.aux_lem_30149 h.pos h.ne).sum_le_lem_300 s.β
  simp only [hπ.sum_eq_lem_820] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ logFinsetCardDef_11 φ s I j L n τ + ∑ i, auxDef_4518 τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

theorem log_card_ne_zero_lem (hs : s.AuxNs91 (aux_sym_141 I E)) :
    ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → aux_sym_1848 s I E j n τ ≠ 0 → AuxNs2069 s.v τ π →
    logFinsetCardDef_11 (auxDef_11793 F.toAuxStruct18 (finsetDef_206 E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - sumDef_23 (aux_sym_2922 π n)) := by
  classical
  obtain ⟨K, hK⟩ := sum_ne_zero_lem_5 hs
  refine ⟨K, fun F j n L τ π hj hL hn h hπ => ?_⟩
  rw [logFinsetCardDef_11, aux_eq_lem_4486, hπ.sum_eq_lem_758, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.2 hn)]
  linarith [hK F j n L τ hj hL hn h]

theorem sum_lem_126 [Nonempty ρ] (F : Flat) (hs : s.AuxNs91 (aux_sym_141 I E))
    (Φ : ℕ × ℕ → AuxNs2581 (finsetDef_450 E))
    (hΦ : ∀ p {X : finsetDef_450 E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (aux_sym_2072 T (finsetDef_206 E p.2 p.1)))
    (J : auxDef_6965 auxDef_9505)
    (aux_sym_5952 : ∀ β, Tendsto (fun p => logFinsetCardDef_15 (Φ p) (s.aux_sym_2890 β) I p.2 p.1) auxDef_5681 (𝓝 (J (s.aux_sym_2890 β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → finsetDef_450 E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in auxDef_5681, AuxNs103 (Φ p) s I p.2 p.1 (n p) (τ p) ∧ AuxNs2069 s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, MatrixSumStruct2 s.v (fun i => ∑ r, w r i) w ∧ sumDef_25 J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (matrixLogSumDef s.v (aux_sym_2922 (π p) (n p)) -
        sumDef_23 (aux_sym_2922 (π p) (n p)))) auxDef_5681
        (𝓝 (matrixLogSumDef s.v w)) := by
  classical
  obtain ⟨K, hK⟩ := log_card_ne_zero_lem hs
  have hs0 : Tendsto (fun p => logFinsetCardDef_15 (Φ p) s I p.2 p.1) auxDef_5681 (𝓝 (J s)) := aux_sym_5952 s.β
  have aux_sym_398 : ∀ᶠ p in auxDef_5681, AuxNs1735 s.v (aux_sym_2922 (π p) (n p)) ∧ (p.1 : ℝ) *
      (Real.log (Fintype.card ρ) - sumDef_23 (aux_sym_2922 (π p) (n p))) ≤
        K + |1 - J s| + ∑ i, |s.β i| + 1 := by
    filter_upwards [h, filter_le_lem_4 (eventually_le_lem_6 (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ h_step_15218
    have h1 := ht.sum_le_lem_106 (K := |1 - J s|) (by linarith) (by linarith [le_abs_self (1 - J s)])
    rw [abs_abs] at h1
    exact ⟨hπ.aux_lem_30149 ht.pos ht.ne, by linarith [h1.trans (le_trans (by
      unfold logFinsetCardDef_11; gcongr; exact hΦ p _ (aux_sym_7123 _ (aux_lem_6884 s p.2) _ _) ht.ne)
      (hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ))]⟩
  obtain ⟨w, hw, hcol, h_step_7159⟩ := matrix_tendsto_exists_of_eventually_lem auxDef_5681 (tendsto_filter_lem_12.mono_left filter_le_lem_4) aux_sym_398
  refine ⟨w, hw, fun β => ?_, h_step_7159⟩
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    (tendsto_nhds_lem_129 (Fintype.card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (aux_sym_5952 β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp only [hπ.sum_eq_lem_820, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith [card_sum_le_lem_46 (Φ p) s p.1 ht.pos ht.ne β, ht.top, mul_one_div (Fintype.card ρ : ℝ) p.1]

theorem prime_log_le_lem_9 [Nonempty ρ] (C : MinimalFlatLiouvilleBundle) (hs : s.AuxNs91 (aux_sym_141 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L →
      -K₀ ≤ logFinsetCardDef_15 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) s I j L →
      ∃ n τ π, AuxNs103 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) s I j L n τ ∧ AuxNs2069 s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → AuxNs2581 (finsetDef_450 E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j) → ℚ,
            (ψ ℓ).val T = auxDef_11726 C.F.toAuxStruct18 ℓ (Flat.aux_sym_9435 (finsetDef_206 E j L)) T (finsetDef_206 E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (logFinsetCardDef_15 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) s I j L -
            logFinsetCardDef_15 (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (matrixLogSumDef s.v (aux_sym_2922 π n) - sumDef_23 (aux_sym_2922 π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := prime_log_ne_zero_lem C hs
  refine ⟨1 + K * (|K₀| + ∑ i, |s.β i| + 2), fun j L hj hL h0 => ?_⟩
  obtain ⟨n, τ, ht, aux_sym_5417⟩ := aux_lem_25391 (L := L) (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) hs hj
    (by linarith) K
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 ht.pos
  have hD := ht.sum_le_lem_106 (by linarith) h0
  rw [logFinsetCardDef_11, aux_eq_lem_4486, le_sub_iff_add_le, le_div_iff₀ hn] at hD
  obtain ⟨π, hsupp, aux_sym_10077, hcol, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  have hπ : AuxNs2069 s.v τ π := ⟨hsupp, aux_sym_10077, hcol⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  specialize hd P hP
  rw [← hπ.sum_eq_lem_758] at hd
  change _ ≤ n * (matrixLogSumDef s.v (aux_sym_2922 π n) - sumDef_23 (aux_sym_2922 π n)) + _ + _ at hd
  have hper : ∀ ℓ ∈ P, Real.log ℓ * (logFinsetCardDef_15 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) s I j L -
      logFinsetCardDef_15 (ψ ℓ) s I j L) ≤
      Fintype.card ρ / n * (Real.log ℓ * (C.F.val (aux_sym_2072 (aux_sym_1848 s I E j n τ) (finsetDef_206 E j L)) -
        auxDef_11726 C.F.toAuxStruct18 ℓ (Flat.aux_sym_9435 (finsetDef_206 E j L)) (aux_sym_1848 s I E j n τ) (finsetDef_206 E j L))) +
        Fintype.card ρ / L * Real.log ℓ := by
    intro ℓ hℓ
    have h1 : _ ≤ logFinsetCardDef_15 (ψ ℓ) s I j L := card_sum_le_lem_46 (ψ ℓ) s L ht.pos ht.ne s.β
    calc _ ≤ Real.log ℓ * (Fintype.card ρ *
          (logFinsetCardDef_11 (auxDef_11793 C.F.toAuxStruct18 (finsetDef_206 E j L)) s I j L n τ -
          logFinsetCardDef_11 (ψ ℓ) s I j L n τ + 1 / L)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.top]) (Real.log_natCast_nonneg ℓ)
      _ = _ := by simp only [logFinsetCardDef_11, aux_eq_lem_4486, hψ ℓ hℓ]; ring
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  calc _ ≤ _ := hsum
    _ ≤ Fintype.card ρ / n * (n * (matrixLogSumDef s.v (aux_sym_2922 π n) - sumDef_23 (aux_sym_2922 π n)) + n / L +
          K * (n * (|K₀| + ∑ i, |s.β i| + 1) + n) / L) +
          Fintype.card ρ / L * ∑ ℓ ∈ P, Real.log ℓ := by
      gcongr; linarith
    _ = _ := by field_simp; ring

end aux_sym_4249.AuxNs65.AuxNs4245
