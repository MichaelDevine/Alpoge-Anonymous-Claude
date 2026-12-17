import Proofs.Finset.FinsetCardSum20

noncomputable section

open aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

namespace AuxNs583

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem aux_mem_lem_858 {O : ValuationSubring K} {ι : Type} {x : ι → K} {b : ι} (hb : x b ≠ 0)
    (hmax : ∀ a, O.valuation (x a) ≤ O.valuation (x b)) (a : ι) : x a / x b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hb)]
  exact hmax a

variable [CharZero k] {ξ : Fin n → K} {D : Fin n → Derivation k K K}

theorem alg_hom_lem_200 (hξ : IsTranscendenceBasis k ξ)
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    {M : ℕ} {x : Fin M → K} (hx : ∀ b, x b ≠ 0) (L : Fin M → (Fin (n + 1) → Fin M) → k)
    {O : ValuationSubring K} (hO : ∀ a : k, algebraMap k K a ∈ O) {b : Fin M}
    (hmax : ∀ a, O.valuation (x a) ≤ O.valuation (x b)) :
    AuxNs3068 k n (O : Set K) ((aux_sym_71 (fun a α => algebraMap k K (L a α)) x (derivationDef_80 x D) /
      x b ^ (n + 2)) • wedgeD_2 k n ξ) := by
  have hy := aux_mem_lem_858 (hx b) hmax
  have e : aux_sym_71 (fun a α => algebraMap k K (L a α)) x (derivationDef_80 x D) / x b ^ (n + 2) =
      ∑ a, ∑ α, (algebraMap k K (L a α) * (x a / x b)) *
        aux_sym_14 (derivationDef_80 (fun i => x i / x b) D) α := by
    unfold aux_sym_71
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eq_of_derivation_lem_725 x D b (hx b) α]
    field_simp [hx b]
    ring
  rw [e, Finset.sum_smul]
  refine sum_mem_of_finset_lem_10 _ _ fun a _ => ?_
  rw [Finset.sum_smul]
  refine sum_mem_of_finset_lem_10 _ _ fun α _ => ?_
  rw [mul_smul, sum_eq_lem_732 hξ hD]
  refine AuxNs3068.smul (mul_mem (hO _) (hy a)) (sum_mem_of_finset_lem_10 _ _ fun c _ => ?_)
  exact AuxNs3068.smul (mul_mem (pow_mem (neg_mem (one_mem O)) _) (hy _))
    (aux_lem_18759 fun i => hy _)

end AuxNs583

open AuxNs583

theorem aux_lem_1470 : derivationDef_21 := by
  intro k K _ _ _ _ n Y ξ D l ζ hN m j s hjm hs hS
  obtain ⟨hξ, hD, hζ, h_step_16059, -⟩ := hN
  set T : PluriFormInternal k K n m := PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨⟨ξ, hξ⟩, m, fun i => (s * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hs (by simp [he])) (pow_ne_zero _ hζ))
      (aux_ne_zero_lem_177 hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have aux_sym_3753 : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have aux_sym_8036 : e i₀ ≠ 0 := fun h => by simp [h] at aux_sym_3753
  have hxb := Y.x_ne b
  have hW : AuxNs3068 k n (O : Set K) ((e i₀ * ζ / Y.x b ^ (n + 2)) • wedgeD_2 k n ξ) := by
    have h := alg_hom_lem_200 hξ hD Y.x_ne (l i₀) hO hb
    rw [h_step_16059 i₀] at h
    exact h
  have hd : s * Y.x b ^ ((n + 2) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one aux_sym_3753) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (s * Y.x b ^ ((n + 2) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ aux_sym_3753 hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have hω : (s * e i * ζ ^ m) • T = (s * Y.x b ^ ((n + 2) * m) * e i / e i₀ ^ m) •
      (PiTensorProduct.tprod K fun _ : Fin m => (e i₀ * ζ / Y.x b ^ (n + 2)) • wedgeD_2 k n ξ :
        PluriFormInternal k K n m) := by
    have aux_sym_5406 := (PiTensorProduct.tprod K).map_smul_univ
      (fun _ : Fin m => e i₀ * ζ / Y.x b ^ (n + 2)) fun _ => wedgeD_2 k n ξ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at aux_sym_5406
    rw [aux_sym_5406, hT, smul_smul]
    congr 1
    have hX : Y.x b ^ (n + 2) ≠ 0 := pow_ne_zero _ hxb
    rw [pow_mul, div_pow, mul_pow]
    generalize Y.x b ^ (n + 2) = X at hX ⊢
    field_simp
  change auxDef_11757 k n m (O : Set K) ((s * e i * ζ ^ m) • T)
  rw [hω]
  exact aux_lem_9309 hd hW

end aux_sym_5167.AuxNs5459
