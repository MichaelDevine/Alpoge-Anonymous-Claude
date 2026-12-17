module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.NumberFieldValuationNs5
open Finset Real NumberField IsDedekindDomain Module aux_sym_5167.V.aux_sym_7037 AuxNs3019.AuxNs6261
open scoped Classical

noncomputable def numberFieldFinrankFinsetDef_2 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) : ℝ :=
  ∑ q ∈ S with (x = 1 ∨ (Δ q : ℤ) ≤ 3 * aux_sym_61 q (x - 1)), (Δ q : ℝ) / 3 * aux_sym_4393 q / finrank ℚ K

theorem aux_lem_624 {σ τ F : Type} [CommRing F] {ι : σ → τ} (hι : Function.Injective ι)
    {v : τ → F} {e E : ℕ} (he : e ≤ E) (h : aux_sym_6190 e (v ∘ ι)) : aux_sym_6190 E v := by
  obtain ⟨H, h_step_8519, ⟨aux_sym_8921, h_step_36023⟩, aux_sym_398⟩ := h
  refine ⟨MvPolynomial.rename ι H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply h_step_8519
    apply MvPolynomial.rename_injective ι hι
    simpa using h0
  · exact (MvPolynomial.totalDegree_rename_le ι H).trans (aux_sym_8921.trans he)
  · rw [MvPolynomial.support_rename_of_injective hι,
      Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective hι hab)]
    simp only [MvPolynomial.coeff_rename_mapDomain ι hι]
    exact h_step_36023.trans (Nat.pow_le_pow_right (by norm_num) he)
  · rw [MvPolynomial.aeval_rename]
    exact aux_sym_398

private theorem aux_le_lem_7951 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) :
    0 ≤ aux_sym_4393 q :=
  Real.log_natCast_nonneg _

private theorem finrank_sum_le_of_number_field_lem_2 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) :
    numberFieldFinrankFinsetDef_2 S Δ x ≤ (∑ q ∈ S, (Δ q : ℝ) * aux_sym_4393 q) / finrank ℚ K / 3 := by
  calc numberFieldFinrankFinsetDef_2 S Δ x ≤ ∑ q ∈ S, (Δ q : ℝ) / 3 * aux_sym_4393 q / finrank ℚ K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          div_nonneg (mul_nonneg (by positivity) (aux_le_lem_7951 q)) (by positivity)
    _ = _ := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring

private theorem aux_le_lem_7207 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ aux_decl_372 x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem aux_eq_lem_10546 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_61 q (x / y) = aux_sym_61 q x - aux_sym_61 q y := by
  unfold aux_sym_61
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem finset_sum_le_of_number_field_lem {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (T B : ℝ)
    (h_step_25878 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, aux_sym_61 q s = 0 ∧ ∀ j, aux_sym_61 q (u j) = 0) → aux_decl_372 s ≤ T → (∀ j, aux_decl_372 (u j) ≤ T) →
      ¬ aux_sym_6190 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (aux_sym_61 q (u j - 1)) : ℝ) * aux_sym_4393 q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (aux_sym_10642 : ∀ i, v i ≠ 0) (h_step_36671 : ∀ i, ∀ q ∉ S, aux_sym_61 q (v i) = 0)
    (h_step_36500 : ¬ aux_sym_6190 E v) (aux_sym_3753 : ∀ j : Fin k, v j.succ ≠ 1) (hs : aux_decl_372 (v 0) ≤ T) :
    ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => aux_decl_372 (v j.succ) ≤ T), numberFieldFinrankFinsetDef_2 S Δ (v j.succ) ≤ B := by
  set J := (univ : Finset (Fin k)).filter (fun j => aux_decl_372 (v j.succ) ≤ T) with aux_sym_5952
  set emb := J.orderEmbOfFin rfl
  set u : Fin #J → K := fun i => v (emb i).succ with hu
  have hsum : ∀ f : K → ℝ, ∑ j ∈ J, f (v j.succ) = ∑ i, f (u i) := by
    intro f
    calc ∑ j ∈ J, f (v j.succ) = ∑ j ∈ (univ : Finset (Fin #J)).map emb.toEmbedding, f (v j.succ) := by
          rw [Finset.map_orderEmbOfFin_univ J rfl]
      _ = ∑ i, f (u i) := Finset.sum_map _ _ _
  have h_step_28526 : #J ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hinj : Function.Injective
      (fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (hab.symm : (emb b).succ = 0) (Fin.succ_ne_zero _)
    · exact absurd (hab : (emb a).succ = 0) (Fin.succ_ne_zero _)
    · exact congrArg some (emb.injective (Fin.succ_injective _ hab))
  have hcomp : (v ∘ fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) =
      fun o : Option (Fin #J) => o.elim (v 0) u := by
    funext o
    cases o <;> rfl
  have key := h_step_25878 #J h_step_28526 (v 0) u (aux_sym_10642 0) (fun i => ⟨aux_sym_10642 _, aux_sym_3753 _⟩)
    (fun q hq => ⟨h_step_36671 0 q hq, fun i => h_step_36671 _ q hq⟩) hs
    (fun i => (Finset.mem_filter.1 (J.orderEmbOfFin_mem rfl i)).2)
    (fun h => h_step_36500 (aux_lem_624 hinj le_rfl (by rw [hcomp]; exact h)))
  rw [hsum]
  refine le_trans ?_ key
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun q _ _ =>
      div_nonneg (mul_nonneg (le_max_left _ _) (aux_le_lem_7951 q)) (by positivity))
  have h3 : (Δ q : ℤ) ≤ 3 * aux_sym_61 q (u i - 1) := ((Finset.mem_filter.1 hq).2).resolve_left (aux_sym_3753 _)
  have h_step_54981 : (Δ q : ℝ) ≤ 3 * (aux_sym_61 q (u i - 1) : ℝ) := by exact_mod_cast h3
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (aux_le_lem_7951 q)
  exact le_max_of_le_right (by linarith)

private theorem sum_le_of_number_field_finrank_lem_3 {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (ρ T B : ℝ)
    (h_step_22640 : 0 ≤ ρ) (hρ : ∀ x, numberFieldFinrankFinsetDef_2 S Δ x ≤ ρ / 3) (hT : 0 < T) (hB : 0 ≤ B)
    (h_step_25878 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, aux_sym_61 q s = 0 ∧ ∀ j, aux_sym_61 q (u j) = 0) → aux_decl_372 s ≤ T → (∀ j, aux_decl_372 (u j) ≤ T) →
      ¬ aux_sym_6190 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (aux_sym_61 q (u j - 1)) : ℝ) * aux_sym_4393 q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (aux_sym_10642 : ∀ i, v i ≠ 0) (h_step_36671 : ∀ i, ∀ q ∉ S, aux_sym_61 q (v i) = 0) :
    ∑ j : Fin k, numberFieldFinrankFinsetDef_2 S Δ (v j.succ) ≤ B + k * ρ / 3 * ((if aux_sym_6190 E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + aux_decl_372 (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, aux_decl_372 (v j.succ) / T := by
  have hnn : 0 ≤ ∑ j : Fin k, aux_decl_372 (v j.succ) / T :=
    Finset.sum_nonneg fun j _ => div_nonneg (aux_le_lem_7207 _) hT.le
  have aux_sym_8999 : 0 ≤ (if aux_sym_6190 E v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hi1 : 0 ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have aux_sym_8602 : 0 ≤ aux_decl_372 (v 0) / T := div_nonneg (aux_le_lem_7207 _) hT.le
  have h_step_34656 : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) h_step_22640) (by norm_num)
  have h_step_33815 : 0 ≤ ρ / 3 := by linarith
  by_cases h_step_21078 : aux_sym_6190 E v ∨ (∃ j : Fin k, v j.succ = 1) ∨ T < aux_decl_372 (v 0)
  · have aux_sym_3246 : ∑ j : Fin k, numberFieldFinrankFinsetDef_2 S Δ (v j.succ) ≤ k * ρ / 3 := by
      have := Finset.sum_le_card_nsmul (univ : Finset (Fin k)) (fun j => numberFieldFinrankFinsetDef_2 S Δ (v j.succ)) (ρ / 3)
        fun j _ => hρ _
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have h1 : 1 ≤ (if aux_sym_6190 E v then (1 : ℝ) else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + aux_decl_372 (v 0) / T := by
      rcases h_step_21078 with h | ⟨j, hj⟩ | h
      · simp only [h, ↓reduceIte]
        linarith
      · have : (1 : ℝ) ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if v j.succ = 1 then 1 else 0 := by simp [hj]
            _ ≤ _ := Finset.single_le_sum (f := fun j : Fin k => if v j.succ = 1 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        linarith
      · have : 1 < aux_decl_372 (v 0) / T := (one_lt_div hT).2 h
        linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h_step_34656, mul_nonneg h_step_33815 hnn]
  · push Not at h_step_21078
    obtain ⟨h_step_36500, aux_sym_3753, hs⟩ := h_step_21078
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun j => aux_decl_372 (v j.succ) ≤ T)]
    have h1 := finset_sum_le_of_number_field_lem S Δ k E T B h_step_25878 v aux_sym_10642 h_step_36671 h_step_36500 aux_sym_3753 hs
    have h2 : ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => ¬ aux_decl_372 (v j.succ) ≤ T),
        numberFieldFinrankFinsetDef_2 S Δ (v j.succ) ≤ ρ / 3 * ∑ j : Fin k, aux_decl_372 (v j.succ) / T := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => mul_nonneg h_step_33815 (div_nonneg (aux_le_lem_7207 _) hT.le))
      have : 1 < aux_decl_372 (v j.succ) / T := (one_lt_div hT).2 (not_le.1 (Finset.mem_filter.1 hj).2)
      calc numberFieldFinrankFinsetDef_2 S Δ (v j.succ) ≤ ρ / 3 := hρ _
        _ ≤ ρ / 3 * (aux_decl_372 (v j.succ) / T) := le_mul_of_one_le_right h_step_33815 this.le
    have hk : 0 ≤ (k : ℝ) * ρ / 3 * ((if aux_sym_6190 E v then 1 else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + aux_decl_372 (v 0) / T) :=
      mul_nonneg h_step_34656 (by linarith)
    linarith

theorem sum_le_of_number_field_finrank_lem_2 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (Γ : Finset K) (c₀ : K) (k E D R₀ : ℕ) (ρ T B : ℝ)
    (h0 : (0 : K) ∉ Γ) (hc₀ : c₀ ∈ Γ) (h_step_54737 : ∀ c ∈ Γ, ∀ q ∉ S, aux_sym_61 q c = aux_sym_61 q c₀)
    (hR : R₀ ≤ #Γ) (hR₀ : 1 ≤ R₀)
    (hρ : ρ = (∑ q ∈ S, (Δ q : ℝ) * aux_sym_4393 q) / finrank ℚ K) (hT : 0 < T) (hB : 0 ≤ B)
    (h_step_27836 : ∀ (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => aux_sym_6190 E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (h_step_25878 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, aux_sym_61 q s = 0 ∧ ∀ j, aux_sym_61 q (u j) = 0) → aux_decl_372 s ≤ T → (∀ j, aux_decl_372 (u j) ≤ T) →
      ¬ aux_sym_6190 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (aux_sym_61 q (u j - 1)) : ℝ) * aux_sym_4393 q) / finrank ℚ K ≤ B) :
    (k : ℝ) * ((∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀)) / #Γ) ≤
      B + k * ρ / 3 * ((D + k) / R₀) + 2 * k * ρ / (3 * T) * ((∑ c ∈ Γ, aux_decl_372 (c / c₀)) / #Γ) := by
  have hc0 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
  have h_step_10306 : ∀ c ∈ Γ, c ≠ 0 := fun c hc h => h0 (h ▸ hc)
  set Q := Γ.image (· / c₀) with hQ
  have hinj : Set.InjOn (· / c₀) (Γ : Set K) := fun a _ b _ h => (div_left_inj' hc0).1 h
  have h_step_52983 : #Q = #Γ := Finset.card_image_of_injOn hinj
  have h_step_39897 : ∀ f : K → ℝ, ∑ x ∈ Q, f x = ∑ c ∈ Γ, f (c / c₀) := fun f =>
    Finset.sum_image fun a ha b hb h => hinj ha hb h
  have h_step_17208 : ∀ x ∈ Q, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact div_ne_zero (h_step_10306 c hc) hc0
  have h_step_22712 : ∀ x ∈ Q, ∀ q ∉ S, aux_sym_61 q x = 0 := by
    intro x hx q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [aux_eq_lem_10546 q (h_step_10306 c hc) hc0, h_step_54737 c hc q hq, sub_self]
  set P := Fintype.piFinset fun _ : Fin (k + 1) => Q with hP
  set N : ℕ := #Γ with h_step_50861
  have hN : 1 ≤ N := hR₀.trans hR
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_step_54185 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have h_step_28116 : (#P : ℝ) = (N : ℝ) ^ (k + 1) := by
    rw [hP, Fintype.card_piFinset]
    simp [h_step_52983]
  have h_step_22640 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_7951 q))
      (Nat.cast_nonneg _)
  have h_step_33815 : ∀ x, numberFieldFinrankFinsetDef_2 S Δ x ≤ ρ / 3 := fun x => hρ ▸ finrank_sum_le_of_number_field_lem_2 S Δ x
  have h_step_4059 : ∀ (f : K → ℝ) (i : Fin (k + 1)), ∑ v ∈ P, f (v i) = (N : ℝ) ^ k * ∑ c ∈ Γ, f (c / c₀) := by
    intro f i
    rw [hP, Fintype.sum_piFinset_apply, h_step_52983, h_step_39897, nsmul_eq_mul]
    simp
  have h_step_36500 : (#(P.filter fun u => aux_sym_6190 E u) : ℝ) ≤ D * (N : ℝ) ^ k := by
    have := h_step_27836 (fun _ => Q) N hN (fun _ => h_step_52983.ge)
    rw [← hP, h_step_28116, pow_succ, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this h_step_7190
  have aux_sym_3753 : ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter, div_eq_one_iff_eq hc0] at ha hb
      rw [ha.2, hb.2]
  have aux_sym_2202 := Finset.sum_le_sum fun v (aux_sym_6589 : v ∈ P) =>
    sum_le_of_number_field_finrank_lem_3 S Δ k E ρ T B h_step_22640 h_step_33815 hT hB h_step_25878 v
      (fun i => h_step_17208 _ (Fintype.mem_piFinset.1 aux_sym_6589 i)) (fun i => h_step_22712 _ (Fintype.mem_piFinset.1 aux_sym_6589 i))
  set G := ∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀) with hG
  set aux_sym_4240 := ∑ c ∈ Γ, aux_decl_372 (c / c₀) with hHs
  have hL : ∑ v ∈ P, ∑ j : Fin k, numberFieldFinrankFinsetDef_2 S Δ (v j.succ) = k * ((N : ℝ) ^ k * G) := by
    rw [Finset.sum_comm]
    simp only [h_step_4059, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hG]
  have e1 : ∑ v ∈ P, (if aux_sym_6190 E v then (1 : ℝ) else 0) = #(P.filter fun u => aux_sym_6190 E u) := by
    rw [Finset.sum_boole]
  have e2 : ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) =
      k * ((N : ℝ) ^ k * ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h_step_4059 (fun x => if x = 1 then (1 : ℝ) else 0) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have aux_sym_7858 : ∑ v ∈ P, aux_decl_372 (v 0) = (N : ℝ) ^ k * aux_sym_4240 := h_step_4059 aux_decl_372 0
  have aux_sym_755 : ∑ v ∈ P, ∑ j : Fin k, aux_decl_372 (v j.succ) / T = k * ((N : ℝ) ^ k * aux_sym_4240) / T := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h_step_4059 (fun x => aux_decl_372 x / T) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div, ← hHs]
    ring
  have hRs : ∑ v ∈ P, (B + k * ρ / 3 * ((if aux_sym_6190 E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + aux_decl_372 (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, aux_decl_372 (v j.succ) / T) =
      B * #P + k * ρ / 3 * (∑ v ∈ P, (if aux_sym_6190 E v then (1 : ℝ) else 0) +
        ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + (∑ v ∈ P, aux_decl_372 (v 0)) / T) +
      ρ / 3 * ∑ v ∈ P, ∑ j : Fin k, aux_decl_372 (v j.succ) / T := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [hL, hRs, e1, e2, aux_sym_7858, aux_sym_755, h_step_28116] at aux_sym_2202
  have ha : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) h_step_22640) (by norm_num)
  have h_step_35146 : 0 < (N : ℝ) ^ k := pow_pos h_step_7190 k
  have h_step_26138 : 0 ≤ aux_sym_4240 := Finset.sum_nonneg fun c _ => aux_le_lem_7207 _
  have hm1 := mul_le_mul_of_nonneg_left h_step_36500 ha
  have aux_sym_3668 := mul_le_mul_of_nonneg_left aux_sym_3753 (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg k) h_step_35146.le))
  have aux_sym_6716 : (k : ℝ) * G * (N : ℝ) ^ k ≤
      (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * aux_sym_4240) * (N : ℝ) ^ k := by
    have hT' : k * ρ / 3 * ((N : ℝ) ^ k * aux_sym_4240 / T) + ρ / 3 * (k * ((N : ℝ) ^ k * aux_sym_4240) / T) =
        2 * k * ρ / (3 * T) * aux_sym_4240 * (N : ℝ) ^ k := by
      field_simp
      ring
    have hB' : B * (N : ℝ) ^ (k + 1) = B * N * (N : ℝ) ^ k := by ring
    nlinarith [hm1, aux_sym_3668, hT', hB']
  have aux_sym_7381 := le_of_mul_le_mul_right aux_sym_6716 h_step_35146
  have h_step_41247 : (k : ℝ) * ρ / 3 * ((D + k) / N) ≤ k * ρ / 3 * ((D + k) / R₀) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) h_step_54185 (by exact_mod_cast hR)) ha
  have aux_sym_2075 : (k : ℝ) * (G / N) ≤ B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (aux_sym_4240 / N) := by
    rw [← sub_nonneg]
    have : B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (aux_sym_4240 / N) - k * (G / N) =
        (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * aux_sym_4240 - k * G) / N := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) h_step_7190.le
  linarith

theorem finrank_sum_le_of_number_field_lem_8 {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (κ : ℝ) (R₀ : ℕ)
    (aux_sym_8036 : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ)
    (hκ : ∀ q ∈ S, κ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * aux_sym_61 q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) :
    κ * ((∑ q ∈ S, (Δ q : ℝ) * aux_sym_4393 q) / finrank ℚ K) / 3 ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hw : ∀ q, 0 ≤ (Δ q : ℝ) / 3 * aux_sym_4393 q / finrank ℚ K := fun q =>
    div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_step_40890 : ∀ Γ ∈ cls, ∑ c₀ ∈ Γ, ∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀) =
      ∑ q ∈ S, (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * aux_sym_61 q (p.2 / p.1 - 1)) : ℝ) *
        ((Δ q : ℝ) / 3 * aux_sym_4393 q / finrank ℚ K) := by
    intro Γ hΓ
    have h0 := (aux_sym_8036 Γ hΓ).2
    rw [← sum_product' (f := fun c₀ c => numberFieldFinrankFinsetDef_2 S Δ (c / c₀))]
    simp only [numberFieldFinrankFinsetDef_2, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    refine filter_congr fun p hp => ?_
    have hp1 : p.1 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hp).1)
    rw [div_eq_one_iff_eq hp1, eq_comm]
  calc κ * ((∑ q ∈ S, (Δ q : ℝ) * aux_sym_4393 q) / finrank ℚ K) / 3
      = ∑ q ∈ S, κ * ((Δ q : ℝ) / 3 * aux_sym_4393 q / finrank ℚ K) := by
        rw [sum_div, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ S, (∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
          #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * aux_sym_61 q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) *
          ((Δ q : ℝ) / 3 * aux_sym_4393 q / finrank ℚ K) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hκ q hq) (hw q)
    _ = ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, numberFieldFinrankFinsetDef_2 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun Γ hΓ => ?_
        rw [h_step_40890 Γ (mem_filter.1 hΓ).1, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring

end AuxNs3019.AuxNs6261.NumberFieldValuationNs5
