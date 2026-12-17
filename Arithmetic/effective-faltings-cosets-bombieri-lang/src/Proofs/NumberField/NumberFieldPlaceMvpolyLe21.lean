import Proofs.NumberField.NumberFieldPlaceMvpolyLe24

noncomputable section
namespace aux_sym_5167.D.AuxNs3742
open NumberField Polynomial aux_sym_5167.D.AuxNs312 aux_sym_5167.D.AuxNs6858

section Shift
variable {F : Type} [Field F] [NumberField F]
open Module

theorem place_finrank_le_lem_13 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

theorem card_le_of_place_finset_lem (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : ‖((j₁ : ℝ) - j₂ : ℝ)‖ < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      rw [map_add, map_add, map_natCast, map_natCast]
      push_cast
      ring
    rw [← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rw [Real.norm_eq_abs] at h
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have a1 : (j₁ : ℝ) < j₂ + 1 := by linarith
  have a2 : (j₂ : ℝ) < j₁ + 1 := by linarith
  have aux_sym_8407 : j₁ < j₂ + 1 := by exact_mod_cast a1
  have aux_sym_6691 : j₂ < j₁ + 1 := by exact_mod_cast a2
  omega

theorem aux_lem_3381 (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1) with hS
  set B₁ := (Finset.univ : Finset (InfinitePlace F)).biUnion fun w => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => card_le_of_place_finset_lem w u S).trans ?_
    rw [mul_one, Finset.card_univ]
    exact place_finrank_le_lem_13
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · simp only [B₂, Finset.mem_coe, Finset.mem_filter] at hj
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
      exact hj.2
    · simpa using h
  obtain ⟨j, h_step_47315, h_step_27973⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) (by
    rw [hS, Finset.card_range]
    calc (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ < finrank ℚ F + q.natDegree + 1 := by omega)
  rw [Finset.mem_union, not_or] at h_step_27973
  refine ⟨j, by rw [hS, Finset.mem_range] at h_step_47315; omega, fun h0 => h_step_27973.2 (Finset.mem_filter.2 ⟨h_step_47315, h0⟩),
    fun w => ?_⟩
  by_contra hlt
  exact h_step_27973.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_step_47315, lt_of_not_ge hlt⟩⟩)

end Shift

section Root
variable {F : Type} [Field F] [NumberField F]
open Module

theorem AuxNs6769.of_mvpoly_lem_80 {a N : ℕ} {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : AuxNs6769 a N aux_sym_5294) :
    AuxNs781 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]
    exact (hG.hom i hi).map _⟩

theorem log_le_of_place_mvpoly_lem {cr : ℕ → ℕ → ℕ → ℕ} (hs : numberFieldMvpolyPolyDef_12 cr) {a N d : ℕ} (hd : finrank ℚ F = d)
    {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : AuxNs6769 a N aux_sym_5294) {L : ℝ} (hL : 0 ≤ L)
    (h_step_52494 : ∀ i e, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative aux_sym_5294).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (aux_sym_3145 : MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) = 0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : aux_sym_4157.ht t ≤ cr a N d * (1 + L) + Real.log 2 := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have aux_sym_5060 : MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)) =
      aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)) := by
    rw [derivative_map]
    exact norm_of_poly_ring_hom_lem_2 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative aux_sym_5294)
  have h_step_1316 := aux_lem_19187 (AuxNs6769.of_mvpoly_lem_80 hG)
  have hh : (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)).IsHomogeneous (N * (a * (N - 1))) :=
    of_mvpoly_ring_hom_lem_14 hinj (by rw [aux_sym_5060]; exact h_step_1316)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)) with h_step_45036
  have h_step_26073 : Polynomial.aeval t P = 0 := by rw [h_step_45036, mvpoly_poly_lem_27, aux_sym_5060]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply aux_sym_3145
    rw [coeff_finsupp_eq_of_mvpoly_lem_39 h_step_1316, ← aux_sym_5060, MvPolynomial.coeff_map, ← mvpoly_poly_eq_lem_76 hh, ← h_step_45036,
      h0, map_zero]
  have hP0 : P ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t h_step_26073)
  rw [Algebra.smul_def] at hy
  have h1 := log_le_of_place_lem_13 hc0 hy hw
  have hlc : aux_sym_5167.aux_sym_349.aux_sym_2211 P.leadingCoeff ≤ cr a N d * (1 + L) := by
    rcases aux_sym_3766 hh P.natDegree with h | ⟨e, he⟩
    · exact absurd h hc0
    · have aux_sym_2965 := hs a N d F hd aux_sym_5294 (derivative aux_sym_5294) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
        (fun i => (coeff_of_mvpoly_lem_20 hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) h_step_52494 hDL e
      have aux_sym_7719 : P.coeff P.natDegree = (mvpolyNormDef_2 aux_sym_5294 (derivative aux_sym_5294)).coeff e := he
      unfold aux_sym_5167.aux_sym_349.aux_sym_2211
      rw [leadingCoeff, aux_sym_7719]
      exact aux_sym_2965
  linarith

end Root

end aux_sym_5167.D.AuxNs3742

namespace aux_sym_5167.D
open NumberField Polynomial aux_sym_5167.D.AuxNs312 aux_sym_5167.D.AuxNs6858 aux_sym_5167.D.AuxNs3742

section AuxNs3481
variable {F : Type} [Field F] [NumberField F]
open Module

def auxDef_13512 (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def auxDef_9252 (a N d : ℕ) : ℕ := (a * N + 2) * (auxDef_13512 a N d + d + 2)

def auxDef_14258 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + auxDef_9252 a N d) + 1 + auxDef_13512 a N d + auxDef_9252 a N d

theorem aux_le_lem_609 {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ auxDef_13512 a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ auxDef_9252 a N d * X := by
  have key : n + (1 + n + c) * d + n * auxDef_13512 a N d ≤ auxDef_9252 a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (auxDef_13512 a N d) hn
    unfold auxDef_9252
    nlinarith
  have aux_sym_4918 : ((n + (1 + n + c) * d + n * auxDef_13512 a N d : ℕ) : ℝ) ≤ auxDef_9252 a N d := by
    exact_mod_cast key
  push_cast at aux_sym_4918
  have hj' : (j : ℝ) ≤ auxDef_13512 a N d := by exact_mod_cast hj
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right aux_sym_1930 hX
  have e2 : (n : ℝ) * j ≤ n * auxDef_13512 a N d * X :=
    (mul_le_mul_of_nonneg_left hj' aux_sym_1930).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * auxDef_13512 a N d) * X := by nlinarith
    _ ≤ auxDef_9252 a N d * X := mul_le_mul_of_nonneg_right aux_sym_4918 (by linarith)

theorem aux_eq_zero_lem_1564 : aux_sym_4157.ht (0 : F) = 0 := by
  simp [aux_sym_4157.ht]

theorem log_eq_zero_lem_3 {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem aux_eq_lem_12985 (n : ℕ) : house (n : F) = n := by
  have := house_intCast (K := F) n
  push_cast at this
  rw [this, abs_of_nonneg (Nat.cast_nonneg _)]


theorem aux_lem_6818 {cr : ℕ → ℕ → ℕ → ℕ} (hs : numberFieldMvpolyPolyDef_12 cr) : numberFieldPlaceMvpolyDef_15 (auxDef_14258 cr) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  classical
  set h_step_52653 := numberFieldLogDef_18 G α β lam with h_step_47152
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  have h_step_3293 : ∀ p : AuxStruct153 F, 0 ≤ mvpolyCoeffSumDef p := fun p => Finset.sum_nonneg fun _ _ => aux_le_lem_1098 _
  have h_step_17381 : 0 ≤ coeffSumDef G := Finset.sum_nonneg fun _ _ => h_step_3293 _
  have h_step_46850 : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hα0 := aux_le_lem_1098 α
  have h_step_45916 := aux_le_lem_1098 β
  have h_step_41741 := h_step_3293 lam
  have hX1 : 1 ≤ h_step_52653 := by simp only [h_step_47152, numberFieldLogDef_18]; linarith
  have h_step_54353 : 0 ≤ h_step_52653 := by linarith
  have hsum : coeffSumDef G + mvpolyCoeffSumDef lam + aux_sym_4157.ht α + aux_sym_4157.ht β ≤ h_step_52653 := by simp only [h_step_47152, numberFieldLogDef_18]; linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set J := auxDef_13512 a N d with h_step_5234
  set K0 := auxDef_9252 a N d with h_step_53510
  have aux_sym_7610 : ((auxDef_14258 cr a N d : ℕ) : ℝ) = cr a N d * (1 + N + K0) + 1 + J + K0 := by
    simp only [auxDef_14258, h_step_5234, h_step_53510]
    push_cast
    ring
  have h_step_20444 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
  have h_step_32553 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h_step_35628 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_step_15826 : (0 : ℝ) ≤ (auxDef_14258 cr a N d : ℝ) * h_step_52653 := by positivity
  have h_step_34783 : (0 : ℝ) ≤ cr a N d * (1 + N + K0) := mul_nonneg h_step_20444 (by positivity)
  have h_step_9586 : (K0 : ℝ) * h_step_52653 ≤ (auxDef_14258 cr a N d : ℝ) * h_step_52653 := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_54353
    rw [aux_sym_7610]
    linarith only [h_step_34783, h_step_35628]
  have h_step_12637 : (J : ℝ) * h_step_52653 ≤ (auxDef_14258 cr a N d : ℝ) * h_step_52653 := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_54353
    rw [aux_sym_7610]
    linarith only [h_step_34783, h_step_32553]
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_step_33162 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcz : ∀ e, (0 : AuxStruct153 F).coeff e = 0 := fun e => by simp
  have h_step_27362 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  by_cases aux_sym_9449 : t = 0
  · left
    rw [aux_sym_9449, aux_eq_zero_lem_1564]
    exact h_step_15826
  have h_step_33472 := aux_lem_19187 hD.form
  have h_step_36501 := aux_ne_zero_lem_304 hD
  obtain ⟨j, h_step_3397, h_step_12684, h_step_10780⟩ := aux_lem_3381 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (aux_sym_81 G (derivative G))) (mvpoly_poly_ne_zero_lem_15 h_step_33472 h_step_36501)
  have h_step_7750 : j ≤ J := h_step_3397.trans (by
    rw [hd, h_step_5234, auxDef_13512]
    exact Nat.add_le_add_left (mvpoly_poly_le_lem_37 h_step_33472) _)
  have h_step_46658 : MvPolynomial.eval ![-(j : F), 1] (aux_sym_81 G (derivative G)) ≠ 0 := by
    rwa [mvpoly_poly_eq_lem_46] at h_step_12684
  have h_step_35353 : (j : ℝ) ≤ J := by exact_mod_cast h_step_7750
  have h_step_14126 : (j : ℝ) * Real.log 2 ≤ J * h_step_52653 :=
    calc (j : ℝ) * Real.log 2 ≤ J * 1 := mul_le_mul h_step_35353 h_step_11388 h_step_33162 h_step_35628
      _ ≤ J * h_step_52653 := mul_le_mul_of_nonneg_left hX1 h_step_35628
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := h_step_10780 (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have h_step_15035 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ aux_sym_9449]; ring
    rw [e]
    exact mul_ne_zero aux_sym_9449 hu0
  have h_step_15506 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff aux_sym_9449, add_mul, inv_mul_cancel₀ aux_sym_9449],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := h_step_10780 w
    rw [h_step_15506, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have h_step_5866 := (aux_sym_5167.F.aux_sym_9712 F (t⁻¹ + (j : F))).2.2.1
  have h_step_27595 := (aux_sym_5167.F.aux_sym_9712 F t).2.2.1
  have h_step_24804 : aux_sym_4157.ht (t / (1 + (j : F) * t)) ≤ aux_sym_4157.ht t + j * Real.log 2 := by
    rw [h_step_15506, h_step_5866]
    have := log_le_lem_37 t⁻¹ j
    rwa [h_step_27595] at this
  have h_step_38684 : aux_sym_4157.ht t ≤ aux_sym_4157.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [h_step_15506, h_step_5866]
    have := log_le_lem_425 (t⁻¹ + (j : F)) j
    rw [add_sub_cancel_right, h_step_27595] at this
    exact this
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := finrank_log_le_of_finset_lem (G.support.sigma fun i => (G.coeff i).support)
    (fun p => (G.coeff p.1).coeff p.2)
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := finrank_log_le_of_finset_lem lam.support (fun e => lam.coeff e)
  obtain ⟨m₃, h_step_49666, h_step_41241, h_step_894⟩ := finrank_log_le_of_finset_lem (Finset.univ : Finset (Fin 2)) ![α, β]
  have hm1 : 1 ≤ m₁ * m₂ * m₃ := Nat.mul_pos (Nat.mul_pos hm₁ hm₂) h_step_49666
  have aux_sym_1617 : ((m₁ * m₂ * m₃ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set R := (algebraMap (𝓞 F) F).range with h_step_40938
  have h_step_17192 : ∀ n : ℕ, (n : F) ∈ R := fun n => natCast_mem R n
  have h_step_53818 : ∀ (n : ℕ) (x : F), (∃ y : 𝓞 F, (y : F) = n * x) → (n : F) * x ∈ R :=
    fun n x ⟨y, hy⟩ => RingHom.mem_range.2 ⟨y, hy⟩
  have h_step_18528 : ∀ i e, ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e ∈ R := by
    intro i e
    by_cases hmem : (⟨i, e⟩ : (_ : ℕ) × (Fin 2 →₀ ℕ)) ∈ G.support.sigma fun i => (G.coeff i).support
    · have h := h_step_53818 m₁ _ (hy₁ _ hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e =
        ((m₂ * m₃ : ℕ) : F) * ((m₁ : F) * (G.coeff i).coeff e) by push_cast; ring]
      exact R.mul_mem (h_step_17192 _) h
    · have h0 : (G.coeff i).coeff e = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
          not_not] at hmem
        rcases hmem with h | h
        · rw [h, hcz]
        · exact h
      rw [h0, mul_zero]
      exact R.zero_mem
  have h_step_7472 : ∀ e, ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e ∈ R := by
    intro e
    by_cases hmem : e ∈ lam.support
    · have h := h_step_53818 m₂ _ (hy₂ e hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e = ((m₁ * m₃ : ℕ) : F) * ((m₂ : F) * lam.coeff e) by
        push_cast; ring]
      exact R.mul_mem (h_step_17192 _) h
    · rw [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hmem, mul_zero]
      exact R.zero_mem
  have h_step_21016 : ((m₁ * m₂ * m₃ : ℕ) : F) * α ∈ R := by
    have h := h_step_53818 m₃ _ (h_step_41241 0 (Finset.mem_univ _))
    simp only [Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * α = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * α) by push_cast; ring]
    exact R.mul_mem (h_step_17192 _) h
  have h_step_45853 : ((m₁ * m₂ * m₃ : ℕ) : F) * β ∈ R := by
    have h := h_step_53818 m₃ _ (h_step_41241 1 (Finset.mem_univ _))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * β = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * β) by push_cast; ring]
    exact R.mul_mem (h_step_17192 _) h
  have h_step_27957 : Real.log (m₁ * m₂ * m₃ : ℕ) ≤ d * h_step_52653 := by
    have e1 : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * aux_sym_4157.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * coeffSumDef G := by
      rw [Finset.sum_sigma, coeffSumDef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mvpolyCoeffSumDef, Finset.mul_sum]
    have e2 : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * aux_sym_4157.ht (lam.coeff e) = finrank ℚ F * mvpolyCoeffSumDef lam := by
      rw [mvpolyCoeffSumDef, Finset.mul_sum]
    have aux_sym_7858 : ∑ i : Fin 2, (finrank ℚ F : ℝ) * aux_sym_4157.ht (![α, β] i) =
        finrank ℚ F * (aux_sym_4157.ht α + aux_sym_4157.ht β) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, hdR] at hl₁
    rw [e2, hdR] at hl₂
    rw [aux_sym_7858, hdR] at h_step_894
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hsum aux_sym_6653
    rw [mul_add, mul_add, mul_add] at this
    rw [mul_add] at h_step_894
    linarith only [this, hl₁, hl₂, h_step_894]
  have h_step_41736 : ∀ x : F, aux_sym_4157.ht x ≤ h_step_52653 → Real.log (max 1 (house x)) ≤ d * h_step_52653 := by
    intro x hx
    obtain ⟨-, -, -, -, h⟩ := finrank_log_le_lem_15 x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx aux_sym_6653)
  have h_step_32086 : ∀ i e, Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * h_step_52653 := by
    intro i e
    refine h_step_41736 _ ?_
    by_cases hi : i ∈ G.support
    · by_cases he : e ∈ (G.coeff i).support
      · calc aux_sym_4157.ht ((G.coeff i).coeff e) ≤ mvpolyCoeffSumDef (G.coeff i) :=
            Finset.single_le_sum (f := fun e => aux_sym_4157.ht ((G.coeff i).coeff e)) (fun _ _ => aux_le_lem_1098 _) he
          _ ≤ coeffSumDef G := Finset.single_le_sum (f := fun i => mvpolyCoeffSumDef (G.coeff i)) (fun _ _ => h_step_3293 _) hi
          _ ≤ h_step_52653 := by linarith
      · rw [MvPolynomial.mem_support_iff, not_not] at he
        rw [he, aux_eq_zero_lem_1564]
        linarith
    · rw [Polynomial.mem_support_iff, not_not] at hi
      rw [hi, hcz, aux_eq_zero_lem_1564]
      linarith
  have h_step_45268 : ∀ e, Real.log (max 1 (house (lam.coeff e))) ≤ d * h_step_52653 := by
    intro e
    refine h_step_41736 _ ?_
    by_cases he : e ∈ lam.support
    · calc aux_sym_4157.ht (lam.coeff e) ≤ mvpolyCoeffSumDef lam :=
          Finset.single_le_sum (f := fun e => aux_sym_4157.ht (lam.coeff e)) (fun _ _ => aux_le_lem_1098 _) he
        _ ≤ h_step_52653 := by linarith
    · rw [MvPolynomial.mem_support_iff, not_not] at he
      rw [he, aux_eq_zero_lem_1564]
      linarith
  have h_step_49721 : Real.log (max 1 (house α)) ≤ d * h_step_52653 := h_step_41736 α (by linarith)
  have h_step_54648 : Real.log (max 1 (house β)) ≤ d * h_step_52653 := h_step_41736 β (by linarith)
  generalize m₁ * m₂ * m₃ = m at h_step_18528 h_step_7472 h_step_21016 h_step_45853 h_step_27957 hm1 aux_sym_1617
  have h_step_31080 : (m : ℝ) ≤ Real.exp (d * h_step_52653) := (Real.log_le_iff_le_exp (by positivity)).1 h_step_27957
  have h_step_39906 : ∀ i, (G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := mvpoly_alg_hom_mem_of_coeff_lem (G.coeff i) m j 0 (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [finsupp_eq_lem_137] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (h_step_17192 m) (e 0 + e 1 - 1)) (h_step_18528 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring)
      rwa [pow_zero, map_one, one_mul] at h
    · have h1 : G.coeff N = 1 := by
        have := hD.form.monic.coeff_natDegree
        rwa [hD.form.deg] at this
      rw [hi, h1, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨aux_sym_5294, h_step_28050⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (h_step_39906 i))
  have h_step_21813 : numberFieldMvpolyAlgHomDef_10 aux_sym_5294 = G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F) := h_step_28050
  obtain ⟨h_step_20242, h_step_3862⟩ := RingHom.mem_range.1 (mvpoly_alg_hom_mem_of_coeff_lem lam m j 2 (fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (h_step_17192 m) (e 0 + e 1 + 1)) (h_step_7472 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
      show e 0 + e 1 + 2 = (e 0 + e 1 + 1) + 1 by omega, pow_succ]
    ring))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem h_step_21016 (R.mul_mem (h_step_17192 j) h_step_45853))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 h_step_45853
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have h_step_44677 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have h_step_10988 : AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) := by
    rw [h_step_21813, h_step_3862, hα₁', h_step_44677]
    exact mvpoly_ring_hom_lem_15 hD aux_sym_1617 (j : F)
  have h_step_41516 : AuxNs6769 a N aux_sym_5294 := of_mvpoly_ring_hom_lem RingOfIntegers.coe_injective (AuxNs781.aux_lem_26817 h_step_10988.form)
  have h_step_49070 : aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)) =
      mvpolyAlgHomAevalDef_29 (m : F) (j : F) (aux_sym_81 G (derivative G)) := by
    rw [h_step_21813]
    exact ring_hom_of_poly_lem hD.form.monic _ _
  have aux_sym_3145 : MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 := by
    rw [h_step_49070, mvpoly_eval_lem_10, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_of_mvpoly_lem_5 h_step_33472]
    exact mul_ne_zero (pow_ne_zero _ aux_sym_1617) h_step_46658
  have aux_sym_6589 : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have h_step_6279 : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (aux_sym_81 G (derivative G)) := by
    rw [h_step_49070, mvpoly_eval_lem_10, aux_sym_6589, eval_of_mvpoly_lem_5 h_step_33472]
  have aux_sym_2202 : (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_step_21813, mvpoly_ring_hom_lem_4 hD.form (m : F) (j : F) s t h_step_15035, hst, mul_zero]
  have h_step_20946 : ∀ i e, (((aux_sym_5294.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (mvpolyAlgHomAevalDef_29 (m : F) (j : F) : AuxStruct153 F →+* AuxStruct153 F)).coeff i).coeff e := by
    intro i e
    rw [← h_step_21813, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have h_step_4260 : ∀ i e, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * h_step_52653 := by
    intro i e
    rw [h_step_20946, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := mvpoly_log_le_lem_2 (hD.form.hom i hi.le) m j 0 hm1 (by positivity) (h_step_32086 i)
        h_step_27957 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (aux_le_lem_609 hn (by omega) h_step_7750 hX1)
    · have hle : house (((mvpolyAlgHomAevalDef_29 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            aux_eq_zero_lem_58]
          exact zero_le_one
        · have h1 : G.coeff N = 1 := by
            have := hD.form.monic.coeff_natDegree
            rwa [hD.form.deg] at this
          rw [← hi, h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [aux_eq_lem_3208]
          · rw [aux_eq_zero_lem_58]
            exact zero_le_one
      rw [log_eq_zero_lem_3 hle]
      positivity
  have h_step_29010 : ∀ e, Real.log (max 1 (house ((h_step_20242.coeff e : 𝓞 F) : F))) ≤ K0 * h_step_52653 := by
    intro e
    have hce : ((h_step_20242.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * mvpolyAlgHomAevalDef_29 (m : F) (j : F) lam).coeff e := by
      rw [← h_step_3862, MvPolynomial.coeff_map]
    rw [hce]
    have h := mvpoly_log_le_lem_2 hD.aux_sym_6910 m j 2 hm1 (by positivity) h_step_45268 h_step_27957 e
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact h.trans (aux_le_lem_609 (by omega) (by omega) h_step_7750 hX1)
  have h_step_8534 : ∀ x : F, Real.log (max 1 (house x)) ≤ d * h_step_52653 → house ((m : F) * x) ≤ Real.exp (2 * (d * h_step_52653)) := by
    intro x hx
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * h_step_52653) * Real.exp (d * h_step_52653) := by
          rw [aux_eq_lem_12985]
          exact mul_le_mul h_step_31080 (exp_le_lem_292 hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * h_step_52653)) := by rw [← Real.exp_add]; ring_nf
  have h_step_25411 := aux_le_lem_609 (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) h_step_7750 hX1
  push_cast at h_step_25411
  have h_step_12611 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * h_step_52653 := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * h_step_52653)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp (2 * (d * h_step_52653)) + j * Real.exp (2 * (d * h_step_52653)) := by
            rw [aux_eq_lem_12985]
            exact add_le_add (h_step_8534 α h_step_49721) (mul_le_mul_of_nonneg_left (h_step_8534 β h_step_54648) (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp (2 * (d * h_step_52653)) := by ring
        _ ≤ Real.exp j * Real.exp (2 * (d * h_step_52653)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (j : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp (j + 2 * (d * h_step_52653)) := (Real.exp_add _ _).symm
    refine (log_le_of_exp_lem_30 (by positivity) h).trans ?_
    linarith only [h_step_25411]
  have h_step_27026 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * h_step_52653 := by
    rw [h_step_44677]
    refine (log_le_of_exp_lem_30 (by positivity) (h_step_8534 β h_step_54648)).trans ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith only [h_step_25411, this]
  have h_step_27928 : (K0 : ℝ) * h_step_52653 ≤ (N + K0) * h_step_52653 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left aux_sym_6804) h_step_54353
  have h_step_46571 : ∀ i e, Real.log (max 1 (house ((((derivative aux_sym_5294).coeff i).coeff e : 𝓞 F) : F))) ≤
      (N + K0) * h_step_52653 := by
    intro i e
    rw [mvpoly_coeff_eq_lem_69, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (aux_sym_5294.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤
          Real.exp (N + K0 * h_step_52653) := by
        have e1 : ((((i : 𝓞 F) + 1) * (aux_sym_5294.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((aux_sym_5294.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [aux_eq_lem_12985, Real.exp_add]
        refine mul_le_mul ?_ (exp_le_lem_292 (h_step_4260 (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      refine (log_le_of_exp_lem_30 (by positivity) h1).trans ?_
      have : (N : ℝ) ≤ N * h_step_52653 := le_mul_of_one_le_right aux_sym_6804 hX1
      rw [add_mul]
      linarith only [this]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [h_step_41516.deg]; omega), h_step_27362, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, aux_eq_zero_lem_58]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  by_cases hz : MvPolynomial.eval ![1, t] (aux_sym_81 G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) = 0 := by
      rw [h_step_6279, hz, mul_zero]
    have aux_sym_5102 := log_le_of_place_mvpoly_lem hs hd h_step_41516 (L := (N + K0) * h_step_52653) (by positivity)
      (fun i e => (h_step_4260 i e).trans h_step_27928) h_step_46571 aux_sym_3145 hz' hw'
    rw [aux_sym_7610]
    have h3 := mul_le_mul_of_nonneg_left hX1 h_step_20444
    rw [mul_one] at h3
    have e1 : (cr a N d : ℝ) * (1 + (N + K0) * h_step_52653) = cr a N d + cr a N d * N * h_step_52653 + cr a N d * K0 * h_step_52653 := by ring
    have e2 : ((cr a N d : ℝ) * (1 + N + K0) + 1 + J + K0) * h_step_52653 =
        cr a N d * h_step_52653 + cr a N d * N * h_step_52653 + cr a N d * K0 * h_step_52653 + h_step_52653 + J * h_step_52653 + K0 * h_step_52653 := by ring
    have h_step_50052 : (0 : ℝ) ≤ K0 * h_step_52653 := mul_nonneg h_step_32553 h_step_54353
    rw [e2]
    linarith only [h_step_38684, aux_sym_5102, h_step_14126, h3, h_step_11388, hX1, e1, h_step_50052]
  · right
    refine ⟨aux_sym_5294, α₁, β₁, h_step_20242, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t), h_step_41516, h_step_10988,
      fun i e => (h_step_4260 i e).trans h_step_9586, h_step_12611.trans h_step_9586, h_step_27026.trans h_step_9586, fun e => (h_step_29010 e).trans h_step_9586, aux_sym_3145,
      ?_, aux_sym_2202, by linarith only [h_step_38684, h_step_14126, h_step_12637], by linarith only [h_step_24804, h_step_14126, h_step_12637], hw'⟩
    rw [h_step_6279]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero aux_sym_1617 h_step_15035)) hz

end AuxNs3481

end aux_sym_5167.D
