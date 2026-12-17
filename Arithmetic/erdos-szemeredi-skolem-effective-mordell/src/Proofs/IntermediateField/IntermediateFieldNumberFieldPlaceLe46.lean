import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace87
import Proofs.NumberField.NumberFieldPlaceFinrankEq12
import Proofs.NumberField.NumberFieldPlacePolyLe17
import Proofs.NumberField.NumberFieldPlaceFinsetLe

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial NumberField

theorem norm_exp_le_of_number_field_lem_4 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : auxDef_4331 A) (hC : auxDef_13448 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {k B n t aux_sym_9214 AuxStruct245 : ℕ} (α : Fin n → K) (P : Fin n → K[X]) (h2 : 2 ≤ n)
    (hnk : n ≤ k) (h_step_2288 : Module.finrank ℚ K ≤ k.factorial) (hα : auxDef_11405 α)
    (aux_sym_8921 : ∀ i, (P i).natDegree ≤ k) (h_step_54163 : ∀ i, ringHomComplexNormDef_2 ((B : ℝ) + 1) (α i))
    (h_step_55255 : ∀ i j, ringHomComplexNormDef_2 ((B : ℝ) + 1) ((P i).coeff j))
    (h_step_46096 : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d t ≤ aux_sym_9214)
    (h_step_41877 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ AuxStruct245) (m : ℕ)
    (hm : (aux_sym_9214 : ℝ) * (1 + (k + 1) * ((B : ℝ) + 1) + AuxStruct245 * ((B : ℝ) + 2)) ≤ m) (i : Fin n)
    (hPi : (P i).eval (m : K) ≠ 0) :
    ‖σ (α i)‖ ^ m * Real.exp (-(1 / ((t : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) ≤
      ‖∑ j, σ ((P j).eval (m : K)) * σ (α j) ^ m‖ := by
  classical
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have h_step_46413 : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg hB1
  have aux_sym_5417 : Real.log ((B : ℝ) + 1) ≤ (B : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    linarith
  let g : Fin (n + n * (k + 1)) → K := Fin.append α fun p =>
    (P (finProdFinEquiv.symm p).1).coeff (finProdFinEquiv.symm p).2
  set F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g) with hF
  have aux_sym_3576 : ∀ p, g p ∈ F := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have h_step_51429 : ∀ i, α i ∈ F := fun i => by
    have := aux_sym_3576 (Fin.castAdd _ i)
    simp only [g, Fin.append_left] at this
    exact this
  have hcF : ∀ i l, (P i).coeff l ∈ F := by
    intro i l
    by_cases hl : l ≤ k
    · have := aux_sym_3576 (Fin.natAdd n (finProdFinEquiv (i, ⟨l, Nat.lt_succ_of_le hl⟩)))
      simp only [g, Fin.append_right, Equiv.symm_apply_apply] at this
      exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((aux_sym_8921 i).trans_lt (not_le.mp hl))]
      exact F.zero_mem
  have hgB : ∀ p, ringHomComplexNormDef_2 ((B : ℝ) + 1) (g p) := by
    intro p
    induction p using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left]
      exact h_step_54163 i
    | right q =>
      simp only [g, Fin.append_right]
      exact h_step_55255 _ _
  let h_step_25034 : Fin n → F := fun i => ⟨α i, h_step_51429 i⟩
  let aux_sym_7729 : Fin n → F[X] := fun i => ∑ l ∈ Finset.range (k + 1),
    Polynomial.C (⟨(P i).coeff l, hcF i l⟩ : F) * Polynomial.X ^ l
  have h_step_16520 : ∀ i, (aux_sym_7729 i).map (algebraMap F K) = P i := by
    intro i
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (P i) (Nat.lt_succ_of_le (aux_sym_8921 i))]
    simp [aux_sym_7729, Polynomial.map_sum]
  have h_step_51916 : ∀ i, (aux_sym_7729 i).natDegree ≤ k := fun i => by
    rw [← Polynomial.natDegree_map (algebraMap F K), h_step_16520]
    exact aux_sym_8921 i
  have heval : ∀ j, algebraMap F K ((aux_sym_7729 j).eval (m : F)) = (P j).eval (m : K) := fun j => by
    rw [← h_step_16520 j, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
  have h_step_26447 : (aux_sym_7729 i).eval (m : F) ≠ 0 := fun h => hPi (by rw [← heval i, h, map_zero])
  have h_step_3211 : auxDef_11405 h_step_25034 := by
    refine ⟨fun j h0 => hα.1 j (by simpa [h_step_25034] using congrArg Subtype.val h0),
      fun j j' hjj' p hp h1 => hα.2 j j' hjj' p hp ?_⟩
    have := congrArg (algebraMap F K) h1
    simpa [h_step_25034] using this
  have h_step_23571 : Module.finrank ℚ F ≤ k.factorial :=
    (LinearMap.finrank_le_finrank_of_injective (f := (F.val : F →ₐ[ℚ] K).toLinearMap)
      fun a b h => Subtype.ext h).trans h_step_2288
  have h_step_53494 : ∀ {N : ℕ} (v : Fin N → F), aux_decl_372 (fun j => algebraMap F K (v j)) = aux_decl_372 v :=
    fun v => aux_lem_31056 F K (algebraMap F K) _ v
  have h_step_52717 : ∀ {N : ℕ} (v : Fin N → F), aux_sym_9179 (fun j => algebraMap F K (v j)) = aux_sym_9179 v := by
    intro N v
    unfold aux_sym_9179
    rw [← h_step_53494]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have h_step_46128 : aux_sym_9179 h_step_25034 ≤ Real.log ((B : ℝ) + 1) := by
    rw [← h_step_52717]
    exact aux_lem_9652 K n _ α hB1 h_step_54163
  have h_step_19535 : ∀ j, aux_sym_9179 (fun l : Fin (k + 1) => (aux_sym_7729 j).coeff l) ≤ Real.log ((B : ℝ) + 1) := by
    intro j
    rw [← h_step_52717]
    have hc : (fun l : Fin (k + 1) => algebraMap F K ((aux_sym_7729 j).coeff l)) =
        fun l : Fin (k + 1) => (P j).coeff l := by
      funext l
      rw [← Polynomial.coeff_map, h_step_16520]
    rw [hc]
    exact aux_lem_9652 K (k + 1) _ _ hB1 fun l => h_step_55255 j l
  have h_step_49508 : aux_sym_6448 k h_step_25034 aux_sym_7729 ≤ (k + 1) * ((B : ℝ) + 1) := by
    unfold aux_sym_6448
    have hsum : ∑ j, aux_sym_9179 (fun l : Fin (k + 1) => (aux_sym_7729 j).coeff l) ≤
        n * Real.log ((B : ℝ) + 1) := by
      calc _ ≤ ∑ _j : Fin n, Real.log ((B : ℝ) + 1) := Finset.sum_le_sum fun j _ => h_step_19535 j
        _ = n * Real.log ((B : ℝ) + 1) := by simp
    have h_step_10645 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith
  let aux_sym_10862 : Fin (n + n * (k + 1)) → F := fun p => ⟨g p, aux_sym_3576 p⟩
  have htop : IntermediateField.adjoin ℚ (Set.range aux_sym_10862) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map]
    have h_step_5657 : (F.val : F → K) '' Set.range aux_sym_10862 = Set.range g := by
      rw [← Set.range_comp]
      rfl
    rw [h_step_5657]
    apply SetLike.coe_injective
    rw [IntermediateField.coe_map, IntermediateField.coe_top, Set.image_univ]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hdisc := hC (n + n * (k + 1)) (Module.finrank ℚ F) F rfl aux_sym_10862 htop
  have h_step_36060 : aux_sym_9179 aux_sym_10862 ≤ Real.log ((B : ℝ) + 1) := by
    rw [← h_step_52717]
    exact aux_lem_9652 K _ _ g hB1 hgB
  have h_step_32698 : (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) ≤ AuxStruct245 := by
    have : n + n * (k + 1) ≤ k * (k + 2) := by nlinarith
    exact_mod_cast h_step_41877 _ this _ h_step_23571
  have h_step_18584 : Real.log |(discr F : ℝ)| ≤ AuxStruct245 * ((B : ℝ) + 2) := by
    refine hdisc.trans ?_
    calc (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * (1 + aux_sym_9179 aux_sym_10862)
        ≤ (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * ((B : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ AuxStruct245 * ((B : ℝ) + 2) := mul_le_mul_of_nonneg_right h_step_32698 (by linarith)
  have h_step_16030 : (A n k (Module.finrank ℚ F) t : ℝ) *
      (1 + aux_sym_6448 k h_step_25034 aux_sym_7729 + Real.log |(discr F : ℝ)|) ≤ m := by
    have h_step_590 : (A n k (Module.finrank ℚ F) t : ℝ) ≤ aux_sym_9214 := by exact_mod_cast h_step_46096 n hnk _ h_step_23571
    have hY : 0 ≤ 1 + (k + 1) * ((B : ℝ) + 1) + AuxStruct245 * ((B : ℝ) + 2) := by positivity
    calc (A n k (Module.finrank ℚ F) t : ℝ) * (1 + aux_sym_6448 k h_step_25034 aux_sym_7729 + Real.log |(discr F : ℝ)|)
        ≤ (A n k (Module.finrank ℚ F) t : ℝ) *
            (1 + (k + 1) * ((B : ℝ) + 1) + AuxStruct245 * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ aux_sym_9214 * (1 + (k + 1) * ((B : ℝ) + 1) + AuxStruct245 * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right h_step_590 hY
      _ ≤ m := hm
  have h_step_44704 := hA n k (Module.finrank ℚ F) t h2 F rfl h_step_25034 aux_sym_7729 h_step_3211 h_step_51916 m h_step_16030
    (InfinitePlace.mk (σ.comp (algebraMap F K))) i h_step_26447
  have hw : ∀ x : F, InfinitePlace.mk (σ.comp (algebraMap F K)) x = ‖σ (algebraMap F K x)‖ :=
    fun x => InfinitePlace.apply _ x
  rw [hw, hw, map_sum] at h_step_44704
  have hsum : ∑ j, algebraMap F K ((aux_sym_7729 j).eval (m : F) * h_step_25034 j ^ m) =
      ∑ j, (P j).eval (m : K) * α j ^ m :=
    Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, heval]; rfl
  rw [hsum, map_sum] at h_step_44704
  simp only [map_mul, map_pow] at h_step_44704
  have h_step_49061 : aux_decl_372 h_step_25034 ≤ Real.log ((B : ℝ) + 1) :=
    ((aux_lem_7022 F n h_step_25034).2).trans h_step_46128
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) h_step_44704
  have hc : 0 ≤ 1 / ((t : ℝ) + 1) * m := by positivity
  nlinarith

end aux_sym_5167.AuxNs191.AuxNs80
