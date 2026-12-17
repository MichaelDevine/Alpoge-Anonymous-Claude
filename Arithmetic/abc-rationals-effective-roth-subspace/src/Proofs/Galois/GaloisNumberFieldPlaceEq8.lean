import Proofs.Galois.GaloisNumberFieldPlace7
import Proofs.NumberField.NumberFieldPlaceMatrixLe51
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix

namespace AuxNs3994

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem eq_of_place_lem_89 (w : InfinitePlace K) (k : ℤ) : w (k : K) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem le_of_place_lem_30 (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _

theorem le_of_place_lem_102 (v : FinitePlace K) (k : ℤ) : v (k : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

omit [NumberField K] in
theorem eq_of_place_lem_93 {n : ℕ} (w : InfinitePlace K) (x : Fin n → ℤ) :
    placeISupDef_2 w (fun i => (x i : K)) = aux_sym_7327 x := by
  unfold placeISupDef_2 aux_sym_7327
  simp only [eq_of_place_lem_89]

theorem prod_le_lem_30 {α : Type} {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) : ∏ᶠ a, g a ≤ 1 := by
  by_cases hs : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

theorem finrank_le_lem_54 {n : ℕ} (x : Fin n → ℤ) :
    auxDef_2074 (fun i => (x i : K)) ≤ aux_sym_7327 x ^ Module.finrank ℚ K := by
  have hS : 0 ≤ aux_sym_7327 x := Real.iSup_nonneg fun i => abs_nonneg _
  have hfin : ∏ᶠ v : FinitePlace K, placeISupDef v (fun i => (x i : K)) ≤ 1 :=
    prod_le_lem_30 (fun v => Real.iSup_nonneg fun i => le_of_place_lem_30 v _)
      fun v => Real.iSup_le (fun i => le_of_place_lem_102 v (x i)) zero_le_one
  have hinf : ∏ w : InfinitePlace K, placeISupDef_2 w (fun i => (x i : K)) ^ w.mult =
      aux_sym_7327 x ^ Module.finrank ℚ K := by
    simp only [eq_of_place_lem_93]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  unfold auxDef_2074
  rw [hinf]
  exact mul_le_of_le_one_right (pow_nonneg hS _) hfin

theorem aux_eq_lem_16117 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    auxDef_2074 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem aux_eq_lem_5062 {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight (Sum.elim x (-x)) = Height.mulHeight x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hx' : Sum.elim x (-x) ≠ 0 := Function.ne_iff.mpr ⟨.inl i, by simpa using hi⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hx']
  have H (v : AbsoluteValue K ℝ) : ⨆ j, v (Sum.elim x (-x) j) = ⨆ i, v (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (ciSup_le fun i => Finite.le_ciSup_of_le (Sum.inl i) le_rfl)
    cases j with
    | inl i => exact Finite.le_ciSup_of_le i le_rfl
    | inr i => simpa using Finite.le_ciSup_of_le (f := fun i => v (x i)) i le_rfl
  congr <;> ext1 v
  · exact H v
  · exact H v.val

theorem alg_hom_eq_of_galois_number_field_lem_5 (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (φ τ : M →+* ℂ) : ∃ g : M ≃ₐ[ℚ] M, ∀ a, φ (g a) = τ a := by
  let Φ : (M ≃ₐ[ℚ] M) → (M →+* ℂ) := fun g => φ.comp (g : M →+* M)
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    ext a
    exact φ.injective (by simpa [Φ] using RingHom.congr_fun h a)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) = Nat.card (M →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 τ
  exact ⟨g, fun a => by simpa [Φ] using RingHom.congr_fun hg a⟩

theorem aux_ne_zero_lem_1072 {n : ℕ} (hn : 2 ≤ n) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ aux_decl_372 y ≤ aux_decl_372 x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, aux_sym_1391⟩ := exists_ne i₀
  let X : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (-x)) 0
  let φ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun k =>
    if k = i₀ then .inl (.inl j₀) else if k = j₀ then .inl (.inr i₀) else .inr ()
  let u : Fin n → K := Pi.single i₀ (x j₀) - Pi.single j₀ (x i₀)
  have hu : u = X ∘ φ := by
    funext k
    simp only [u]
    by_cases h1 : k = i₀
    · rw [h1]
      have hφ : φ i₀ = .inl (.inl j₀) := by simp [φ]
      rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne aux_sym_1391.symm, sub_zero]
      rfl
    · by_cases h2 : k = j₀
      · rw [h2]
        have hφ : φ j₀ = .inl (.inr i₀) := by simp [φ, aux_sym_1391]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne aux_sym_1391, zero_sub]
        rfl
      · have hφ : φ k = .inr () := by simp [φ, h1, h2]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, sub_zero]
        rfl
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := congrFun h j₀
    simp [u, aux_sym_1391] at h2
    exact hi₀ h2
  refine ⟨u, hu0, ?_, ?_⟩
  · simp only [u]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    ring
  · have hmul : Height.mulHeight u ≤ Height.mulHeight x := by
      rw [hu]
      calc Height.mulHeight (X ∘ φ) ≤ Height.mulHeight X := Height.mulHeight_comp_le φ X
        _ = Height.mulHeight (Sum.elim x (-x)) := Height.mulHeight_sumElim_zero_eq _
        _ = Height.mulHeight x := aux_eq_lem_5062 hx
    unfold aux_decl_372
    rw [aux_eq_lem_16117 hu0, aux_eq_lem_16117 hx]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Height.mulHeight_pos _) hmul)
      (Nat.cast_nonneg _)

theorem le_of_log_lem_28 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t e : ℕ)
    (he : e ≤ d.factorial)
    {aux_sym_7392 hy hL' hL aux_sym_3334 aux_sym_4686 : ℝ} (hz : aux_sym_7392 ≤ e * hy + Real.log e)
    (hyh : hy ≤ A n (R * e) e t * (1 + hL' + aux_sym_3334)) (h_step_7796 : hL' ≤ hL) (h_step_48712 : 0 ≤ hL')
    (h_step_45633 : 0 ≤ aux_sym_3334) (h_step_39252 : aux_sym_3334 ≤ C d * (1 + aux_sym_4686)) (hDF : 0 ≤ aux_sym_4686) :
    aux_sym_7392 ≤ aux_sym_3147 A C n R d t * (1 + hL + aux_sym_4686) := by
  have h_step_14704 : 0 ≤ hL := h_step_48712.trans h_step_7796
  have aux_sym_9176 : (0 : ℝ) ≤ C d := Nat.cast_nonneg _
  have hB1 : 1 ≤ 1 + hL + aux_sym_4686 := by linarith
  have h_step_10660 : 0 ≤ 1 + hL' + aux_sym_3334 := by linarith
  have h_step_247 : 1 + hL' + aux_sym_3334 ≤ ((C d : ℝ) + 1) * (1 + hL + aux_sym_4686) := by
    nlinarith [mul_nonneg aux_sym_9176 h_step_14704]
  have he1 : (e : ℝ) ≤ d.factorial := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h_step_590 : (A n (R * e) e t : ℝ) ≤
      ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.single_le_sum (f := fun e' => (A n (R * e') e' t : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have h_step_1239 : (0 : ℝ) ≤ ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have h_step_41598 : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have aux_sym_5024 : (e : ℝ) * hy ≤ (d.factorial : ℝ) *
      ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
        (((C d : ℝ) + 1) * (1 + hL + aux_sym_4686))) := by
    calc (e : ℝ) * hy ≤ (e : ℝ) * ((A n (R * e) e t : ℝ) * (1 + hL' + aux_sym_3334)) :=
          mul_le_mul_of_nonneg_left hyh he0
      _ ≤ _ := mul_le_mul he1 (mul_le_mul h_step_590 h_step_247 h_step_10660 h_step_1239)
          (mul_nonneg (by positivity) h_step_10660) h_step_41598
  have aux_sym_5417 : Real.log e ≤ (d.factorial : ℝ) * (1 + hL + aux_sym_4686) := by
    calc Real.log e ≤ e := Real.log_le_self he0
      _ ≤ d.factorial := he1
      _ ≤ (d.factorial : ℝ) * (1 + hL + aux_sym_4686) := le_mul_of_one_le_right h_step_41598 hB1
  have hq : ((aux_sym_3147 A C n R d t : ℕ) : ℝ) = (d.factorial : ℝ) * ((C d : ℝ) + 1) *
      (∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) + d.factorial + 1 := by
    unfold aux_sym_3147
    push_cast
    ring
  rw [hq]
  calc aux_sym_7392 ≤ (e : ℝ) * hy + Real.log e := hz
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + aux_sym_4686))) + (d.factorial : ℝ) * (1 + hL + aux_sym_4686) :=
        add_le_add aux_sym_5024 aux_sym_5417
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + aux_sym_4686))) + (d.factorial : ℝ) * (1 + hL + aux_sym_4686) +
          (1 + hL + aux_sym_4686) := le_add_of_nonneg_right (zero_le_one.trans hB1)
    _ = _ := by ring

end AuxNs3994

open AuxNs3994 in
theorem aux_lem_2816 : auxDef_12148 := by
  intro A C hNF h_step_50758 h_step_39148 h_step_5223 h_step_19766 n R d t hn F _ _ hF σ L f h_step_14086 x hx hP _
  obtain ⟨M, _, _, _, ι, τ, hτ, aux_sym_8921, hdisc⟩ := h_step_50758 d F hF σ
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℚ M = e := ⟨_, rfl⟩
  rw [he] at aux_sym_8921
  have hτ' : ∀ a, τ (ι a) = σ a := fun a => by rw [← hτ]; rfl
  have h_step_15793 : Fintype.card (M ≃ₐ[ℚ] M) = e := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, he]
  let P : Fin R × (M ≃ₐ[ℚ] M) ≃ Fin (R * e) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq h_step_15793)).trans finProdFinEquiv
  let L' : Fin (R * e) → Fin n → M := fun k j => (P.symm k).2 (ι (L (P.symm k).1 j))
  have hL' : ∀ r g, L' (P (r, g)) = fun j => g (ι (L r j)) := by
    intro r g
    funext j
    simp [L']
  choose aux_sym_10449 h_step_41195 using fun w : InfinitePlace M => alg_hom_eq_of_galois_number_field_lem_5 M w.embedding τ
  let h_step_14247 : InfinitePlace M → Fin n → Fin (R * e) := fun w i => P (f i, aux_sym_10449 w)
  let aux_sym_5389 : FinitePlace M → Fin n → Fin (R * e) := fun _ i => P (f i, 1)
  let xM : Fin n → M := fun i => (x i : M)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have h_step_42628 : xM ≠ 0 := fun h => hi₀ (by simpa [xM] using congrFun h i₀)
  have h_step_21768 : AuxNs100 L' ∅ h_step_14247 aux_sym_5389 := by
    refine ⟨fun w => ?_, fun v aux_sym_6589 => by simp at aux_sym_6589⟩
    have aux_sym_10077 : (fun i => L' (h_step_14247 w i)) =
        (((aux_sym_10449 w : M →+* M).comp ι).mapMatrix (Matrix.of fun i j => L (f i) j)).row := by
      funext i j
      simp [h_step_14247, hL', Matrix.row]
    rw [aux_sym_10077, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det]
    apply IsUnit.map
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.mp h_step_14086
  have aux_sym_1515 : ∀ (w : InfinitePlace M) (i : Fin n),
      w (L' (h_step_14247 w i) ⬝ᵥ xM) = ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ := by
    intro w i
    rw [← InfinitePlace.norm_embedding_eq, show h_step_14247 w i = P (f i, aux_sym_10449 w) from rfl, hL']
    simp only [dotProduct, xM, map_sum, map_mul, map_intCast, h_step_41195, hτ']
  have hnI : ∀ w : InfinitePlace M, placeISupDef_2 w xM = aux_sym_7327 x := fun w => eq_of_place_lem_93 w x
  have hlhs : lhs L' ∅ h_step_14247 aux_sym_5389 xM =
      (∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / aux_sym_7327 x) ^ e := by
    unfold lhs
    rw [Finset.prod_empty, mul_one]
    simp only [aux_sym_1515, hnI, Finset.prod_pow]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, he]
  have hS1 : 1 ≤ aux_sym_7327 x := by
    have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (by unfold aux_sym_7327; exact Finite.le_ciSup_of_le i₀ le_rfl)
  have h_step_49122 : 0 < aux_sym_7327 x := one_pos.trans_le hS1
  have h_step_17208 : 0 ≤ ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / aux_sym_7327 x :=
    Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) h_step_49122.le
  have h_step_12739 : ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / aux_sym_7327 x ≤
      aux_sym_7327 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show -((n : ℝ) + 1 / ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) + -(n : ℝ) by ring,
      Real.rpow_add h_step_49122, Real.rpow_neg h_step_49122.le (n : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hP (pow_nonneg h_step_49122.le n)
  have hrel : auxDef_2074 xM ≤ aux_sym_7327 x ^ e := by
    have h := finrank_le_lem_54 (K := M) x
    rwa [he] at h
  obtain ⟨-, -, hpos, -, -, -, h_step_32330, -⟩ := aux_lem_5927
  have h_step_10573 : 0 < auxDef_2074 xM := (hpos M n xM h_step_42628).1
  have hz : -((n : ℝ) + 1 / ((t : ℝ) + 1)) ≤ 0 := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hineq : lhs L' ∅ h_step_14247 aux_sym_5389 xM ≤ auxDef_2074 xM ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [hlhs]
    calc _ ≤ (aux_sym_7327 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1)))) ^ e := pow_le_pow_left₀ h_step_17208 h_step_12739 e
      _ = (aux_sym_7327 x ^ e) ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
        rw [← Real.rpow_mul_natCast h_step_49122.le, ← Real.rpow_natCast_mul h_step_49122.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos h_step_10573 hrel hz
  obtain ⟨y, hy0, hyx, hyh⟩ : ∃ y : Fin n → M, y ≠ 0 ∧ y ⬝ᵥ xM = 0 ∧
      aux_decl_372 y ≤ (A n (R * e) e t : ℝ) * aux_sym_260 L' ∅ := by
    by_cases h_step_49023 : (A n (R * e) e t : ℝ) * aux_sym_260 L' ∅ < aux_decl_372 xM
    · exact hNF n (R * e) e t hn M he L' ∅ h_step_14247 aux_sym_5389 h_step_21768 xM h_step_42628 hineq h_step_49023
    · push Not at h_step_49023
      obtain ⟨u, hu0, h_step_54074, h_step_35656⟩ := aux_ne_zero_lem_1072 hn h_step_42628
      exact ⟨u, hu0, h_step_54074, h_step_35656.trans h_step_49023⟩
  obtain ⟨z, h_step_18726, hzx, h_step_29821⟩ := h_step_19766 M n x y hy0 hyx
  refine ⟨z, h_step_18726, hzx, ?_⟩
  rw [he] at h_step_29821
  have h_step_49047 : ∀ k, aux_sym_9179 (L' k) = aux_sym_9179 (L (P.symm k).1) := by
    intro k
    unfold aux_sym_9179
    have hc : (Fin.cons 1 (L' k) : Fin (n + 1) → M) =
        fun i => (P.symm k).2.toRingEquiv (ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F)
            i)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [L']
    rw [hc]
    exact (h_step_5223 M (P.symm k).2.toRingEquiv (n + 1)
      fun i => ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)).trans
      (h_step_39148 F M ι (n + 1) (Fin.cons 1 (L (P.symm k).1)))
  have h_step_7796 : aux_sym_2782 L' ≤ aux_sym_2782 L := by
    have h0 := (h_step_32330 F n R L ∅).2.2.1
    unfold aux_sym_2782 at h0 ⊢
    exact Real.iSup_le (fun k => (h_step_49047 k).le.trans
      (Finite.le_ciSup_of_le (P.symm k).1 le_rfl)) h0
  have h_step_48712 : 0 ≤ aux_sym_2782 L' := (h_step_32330 M n (R * e) L' ∅).2.2.1
  have h_step_28323 : aux_sym_260 L' ∅ = 1 + aux_sym_2782 L' + Real.log |(discr M : ℝ)| := by
    unfold aux_sym_260 placeIdealFinsetDef
    rw [Finset.prod_empty, Real.log_one, add_zero]
  rw [h_step_28323] at hyh
  exact le_of_log_lem_28 A C n R d t e aux_sym_8921 h_step_29821 hyh h_step_7796 h_step_48712 (h_step_32330 M n (R * e) L' ∅).1 hdisc
    (h_step_32330 F n R L ∅).1

end aux_sym_4781.AuxNs4098
