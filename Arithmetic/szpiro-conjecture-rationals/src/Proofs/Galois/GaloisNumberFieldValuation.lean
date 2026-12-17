module
public import Proofs.Galois.GaloisNumberFieldValuation2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs5265
open aux_sym_5167.aux_sym_10678.Core NumberField IsDedekindDomain

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def AuxNs331 (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (w : aux_sym_7730 L) (q : ℕ) (H : Fin s → AuxNs323 d) : Prop :=
  Over w q ∧ aux_sym_343 ζ x g H ≠ 0 ∧ (∀ a, (H a).auxDef_3529) ∧ (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
    (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, algHomSubgroupDef w γ ∧ aux_decl_536 ζ x γ π ∧ ∀ a, (H a).perm = π)

def auxDef_2997 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) :=
  σ.trans ((AlgEquiv.arrowCongr AlgEquiv.refl γ).trans σ.symm)

theorem eq_of_alg_hom_lem_290 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    σ (auxDef_2997 σ γ i) y = γ (σ i y) := by
  simp [auxDef_2997]

theorem aux_le_lem_1734 (ζ : L) (x : Fin d → L) (w : aux_sym_7730 L) (H : Fin s → AuxNs323 d) : auxDef_5966 ζ x w H ≤ 1 := by
  unfold auxDef_5966
  split_ifs <;> norm_num

theorem aux_ne_zero_lem_772 {ζ : L} {x : Fin d → L} {g : Fin d → Fin s → L} {H : Fin s → AuxNs323 d}
    (h : aux_sym_343 ζ x g H ≠ 0) (a : Fin s) : (H a).aux_sym_363 ζ x ≠ 0 := fun h0 =>
  h (Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h0])

theorem log_le_of_prime_lem_7 {q : ℕ} (hq : q.Prime) (d : ℕ) :
    (padicValNat q d.factorial : ℝ) * Real.log q ≤ d := by
  haveI := Fact.mk hq
  have h1 : (q - 1) * padicValNat q d.factorial ≤ d := by
    rw [sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have h2 : ((q : ℝ) - 1) * padicValNat q d.factorial ≤ d := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    rwa [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one] at this
  have h3 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos)
  nlinarith [Nat.cast_nonneg (α := ℝ) (padicValNat q d.factorial)]

theorem aux_lem_5742 [IsGalois ℚ L] (hT : galoisNumberFieldAlgHomDef_5) (hF : AuxNs5246.galoisNumberFieldDef_4) (hI : galoisNumberFieldAlgHomDef_2) (hL : galoisNumberFieldMatrixDef_3)
    (hC : numberFieldMatrixDetDef) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hd : d ≤ Nat.card (L ≃ₐ[ℚ] L)) (hG : AuxNs4317 ζ (fun i => σ i x₀) g) (hΔ : (Matrix.of fun a => g (A a)).det ≠ 0)
    {w : aux_sym_7730 L} {q : ℕ} (hw : Over w q) {P : Fin d → aux_sym_7730 F} (hP : ∀ i, AuxNs144 (σ i) w (P i)) :
    ∃ H, AuxNs331 ζ (fun i => σ i x₀) g w q H ∧
      (∑ a, (auxDef_2750 (aux_sym_7136 w q) (σ (A a) x₀) - aux_sym_4185 (P (A a)) q x₀) - aux_sym_7136 w q (Matrix.of fun a => g (A a)).det) *
          Real.log q - (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) : ℝ) else 0) ≤
        (-aux_sym_7136 w q (aux_sym_343 ζ (fun i => σ i x₀) g H) - auxDef_5966 ζ (fun i => σ i x₀) w H) * Real.log q := by
  have aux_sym_5417 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  split_ifs with hq
  · obtain ⟨aux_sym_1303, c, hc, hab⟩ := log_le_lem_709 hw
    obtain ⟨H, hH, aux_sym_5952, hle⟩ := hC L ζ (fun i => σ i x₀) g A aux_sym_1303 hG.ne hΔ
    refine ⟨H, ⟨hw, aux_sym_5952, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd hq h.not_ge⟩, ?_⟩
    have hc0 : 0 < c := (Real.log_pos one_lt_two).trans_le hc
    have h_step_19795 : ∀ y, auxDef_2750 (fun y => -Real.log (aux_sym_1303 y)) y = c * auxDef_2750 (aux_sym_7136 w q) y := fun y => by
      rw [aux_eq_lem_2062, aux_eq_lem_2062, hab, hab, mul_add, mul_max_of_nonneg _ _ hc0.le, mul_zero]
    have hN := hab (d.factorial : ℕ)
    rw [aux_eq_lem_6394 hw d.factorial_ne_zero] at hN
    have hJ' := hab (aux_sym_343 ζ (fun i => σ i x₀) g H)
    simp only [h_step_19795, ← Finset.mul_sum] at hle
    rw [hab] at hle
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have key : ∑ a, auxDef_2750 (aux_sym_7136 w q) (σ (A a) x₀) - s * (1 + padicValNat q d.factorial) ≤
        aux_sym_7136 w q (Matrix.of fun a => g (A a)).det - aux_sym_7136 w q (aux_sym_343 ζ (fun i => σ i x₀) g H) := by
      refine le_of_mul_le_mul_left ?_ hc0
      have e1 : Real.log (aux_sym_1303 (d.factorial : ℕ)) = -(c * padicValNat q d.factorial) := by linarith
      rw [e1] at hle
      nlinarith [mul_le_mul_of_nonneg_left hc hs]
    have h_step_7159 : 0 ≤ ∑ a, aux_sym_4185 (P (A a)) q x₀ := Finset.sum_nonneg fun a _ => aux_le_lem_3612 ((hP _).over hw) x₀
    have h1 := log_le_of_prime_lem_7 hw.1 d
    have h2 : Real.log q ≤ Nat.card (L ≃ₐ[ℚ] L) :=
      (Real.log_le_self (Nat.cast_nonneg q)).trans (by exact_mod_cast hq)
    have h3 : (d : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
    rw [Finset.sum_sub_distrib]
    nlinarith [mul_le_mul_of_nonneg_right key aux_sym_5417, mul_nonneg h_step_7159 aux_sym_5417,
      mul_le_mul_of_nonneg_right (aux_le_lem_1734 ζ (fun i => σ i x₀) w H) aux_sym_5417,
      mul_le_mul_of_nonneg_left (h1.trans h3) hs, mul_le_mul_of_nonneg_left h2 hs]
  · have hq' := not_le.1 hq
    obtain ⟨γ, hγ⟩ := hT L w q hw hq'
    have h_step_49406 : d < q := hd.trans_lt hq'
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hw.1).2 fun h => h_step_49406.not_ge ((Nat.Prime.dvd_factorial hw.1).1 h)
    have hA : aux_decl_536 ζ (fun i => σ i x₀) γ (auxDef_2997 σ γ) :=
      ⟨eq_of_alg_hom_coprime_lem_2 hw hcop d.factorial_ne_zero hG.prim.pow_eq_one hγ.1, fun i => (eq_of_alg_hom_lem_290 σ γ i x₀).symm⟩
    have hpos : ∀ i, 0 < aux_sym_61 (P i) (q : F) := fun i => aux_lem_27630 ((hP i).over hw)
    obtain ⟨H, hH, aux_sym_5952, hle⟩ := hL hF L ζ (fun i => σ i x₀) g A w q γ (auxDef_2997 σ γ)
      (fun i => (aux_sym_61 (P i) (q : F)).toNat) hG hw h_step_49406 hγ hA
      (fun i => ⟨by have := hpos i; omega, hI L F (σ i) w (P i) q γ hw hγ (hP i).aux_sym_59 x₀⟩) hΔ
    refine ⟨H, ⟨hw, aux_sym_5952, fun a => (hH a).2, fun h => absurd h hq, fun _ => ⟨γ, _, hγ, hA, fun a => (hH a).1⟩⟩, ?_⟩
    rw [sub_zero]
    refine mul_le_mul_of_nonneg_right ?_ aux_sym_5417
    have h_step_7159 : ∀ i, aux_sym_4185 (P i) q x₀ =
        if w.valuation L (σ i x₀) = 1 ∧ w.valuation L (1 - σ i x₀) = 1 then
          1 - 1 / (((aux_sym_61 (P i) (q : F)).toNat : ℕ) : ℝ) else 1 := fun i => by
      have e1 : (((aux_sym_61 (P i) (q : F)).toNat : ℕ) : ℝ) = aux_sym_61 (P i) (q : F) := by
        exact_mod_cast Int.toNat_of_nonneg (hpos i).le
      rw [aux_sym_4185, e1]
      refine if_congr ?_ rfl rfl
      rw [(hP i).aux_iff_lem_52, (hP i).aux_iff_lem_52, map_sub, map_one, Valuation.map_sub_swap]
    simp only [h_step_7159]
    linarith

theorem card_sum_le_lem_23 {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) :
    ∃ a, ∑ b, f b ≤ Nat.card G * f a := by
  obtain ⟨a, ha⟩ := Finite.exists_max f
  refine ⟨a, (Finset.sum_le_card_nsmul _ _ _ fun b _ => ha b).trans_eq ?_⟩
  simp

theorem alg_hom_norm_mem_of_ring_hom_lem (w : Nat.Primes → aux_sym_7730 L) (τ : L →+* ℂ) {φ : ℝ → ℝ} (hφ : φ 0 = 0) {y : L}
    {S : Finset Nat.Primes} (hS : ∀ q ∉ S, ∀ γ : L ≃ₐ[ℚ] L, (w q).valuation L (γ y) = 1) :
    Nat.card (L ≃ₐ[ℚ] L) * numberFieldRingHomAlgHomDef_2 w τ φ y =
      ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, φ (aux_sym_7136 (w q) q (γ y)) * Real.log q + ∑ γ : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (γ y)‖) := by
  have hn : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [numberFieldRingHomAlgHomDef_2, mul_div_cancel₀ _ hn]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := S)]
  intro q hq
  by_contra h
  exact hq (Finset.sum_eq_zero fun γ _ => by rw [aux_eq_zero_lem_1895 (hS q h γ), hφ, zero_mul])

theorem log_le_lem_863 (x : F) : aux_sym_4157.ht x ≤ aux_sym_4157.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le (-(1 - x)) (1 : F)
  rw [Height.logHeight₁_one, Height.logHeight₁_neg, totalWeight_eq_finrank, neg_sub, sub_add_cancel] at h
  rw [aux_sym_4157.ht, aux_sym_4157.ht, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem sum_le_of_finset_lem_51 (S : Finset Nat.Primes) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ q ∈ S, (if (q : ℕ) ≤ n then c else 0) ≤ (n + 1) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ n) (t := Finset.range (n + 1))
    (fun q : Nat.Primes => (q : ℕ)) (fun q hq => by simpa [Nat.lt_succ_iff] using (Finset.mem_filter.1 hq).2)
    (fun a _ b _ h => Subtype.ext h)
  rw [Finset.card_range] at this
  exact_mod_cast this

theorem finset_ne_zero_lem_7 {ι : Type} [Finite ι] (y : ι → L) :
    ∃ S : Finset Nat.Primes, ∀ q ∉ S, ∀ w : aux_sym_7730 L, Over w q → ∀ i, y i ≠ 0 → w.valuation L (y i) = 1 := by
  have h := Set.finite_iUnion fun i : {i // y i ≠ 0} => aux_ne_lem_208 i.2
  refine ⟨h.toFinset, fun q hq w hw i hi => ?_⟩
  by_contra h1
  exact hq (h.mem_toFinset.2 (Set.mem_iUnion.2 ⟨⟨i, hi⟩, w, hw, h1⟩))

end aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs5265

open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs5265 NumberField in
theorem aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_25505 : aux_sym_5167.aux_sym_10678.AuxNs6472.auxDef_9935 := by
  intro hT hF hI hL hC h_step_33728 h_step_22293 h_step_42719 h_step_36433 L F _ _ _ _ _ d s σ x₀ ζ g A hd hG hΔ
  classical
  have h_step_21006 : 0 < d := hd ▸ Module.finrank_pos
  have hdn : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ finrank_alg_hom_le_of_galois_lem (σ ⟨0, h_step_21006⟩)
  have hx0 : x₀ ≠ 0 := fun h => (hG.ne ⟨0, h_step_21006⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hG.ne ⟨0, h_step_21006⟩).2 (by simp [h])
  have h_step_7377 : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  set Δ := (Matrix.of fun a => g (A a)).det with h_step_54219
  choose w₀ hw₀ using fun q : Nat.Primes => aux_lem_5192 (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose w hw using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) => aux_lem_2667 (γ : L →ₐ[ℚ] L) (w₀ q)
  choose P hP using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) (i : Fin d) => aux_lem_2667 (σ i) (w q γ)
  choose H hH hfin using fun (q : Nat.Primes) (γ : L ≃ₐ[ℚ] L) =>
    aux_lem_5742 hT hF hI hL hC σ x₀ ζ g A hdn hG hΔ ((hw q γ).over (hw₀ q)) (hP q γ)
  choose aux_sym_6592 h_step_51623 hJi hinf using fun γ : L ≃ₐ[ℚ] L =>
    hC L ζ (fun i => σ i x₀) g A (place (τ₀.comp (γ : L →+* L))) hG.ne hΔ
  choose γ hγ using fun q : Nat.Primes => card_sum_le_lem_23 fun γ : L ≃ₐ[ℚ] L =>
    (-aux_sym_7136 (w q γ) q (aux_sym_343 ζ (fun i => σ i x₀) g (H q γ)) - auxDef_5966 ζ (fun i => σ i x₀) (w q γ) (H q γ)) *
      Real.log (q : ℕ)
  obtain ⟨γi, h_step_10321⟩ := card_sum_le_lem_23 fun γ : L ≃ₐ[ℚ] L =>
    Real.log ‖τ₀ (γ (aux_sym_343 ζ (fun i => σ i x₀) g (aux_sym_6592 γ)))‖
  refine ⟨fun q => w q (γ q), fun q => H q (γ q), τ₀.comp (γi : L →+* L), aux_sym_6592 γi, fun q => hH q (γ q), hJi γi,
    h_step_51623 γi, ?_⟩
  obtain ⟨S, hS⟩ := finset_ne_zero_lem_7 (ι := (Unit ⊕ Fin d ⊕ Fin d) ⊕ (Fin s → AuxNs323 d) ⊕ AuxNs323 d)
    (Sum.elim (Sum.elim (fun _ => Δ) (Sum.elim (fun i => σ i x₀) fun i => σ i (1 - x₀)))
      (Sum.elim (aux_sym_343 ζ (fun i => σ i x₀) g) fun b => b.aux_sym_363 ζ fun i => σ i x₀))
  have hS' := fun q hq γ i hi => ((hw q γ).aux_iff_lem_52 _).1 (hS q hq _ ((hw q γ).over (hw₀ q)) i hi)
  set n : ℝ := (Nat.card (L ≃ₐ[ℚ] L) : ℝ) with hn
  have aux_sym_1930 : 0 < n := Nat.cast_pos.2 Nat.card_pos
  have hcard : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = n := by rw [hn, Nat.card_eq_fintype_card]
  have h_step_30130 := alg_hom_norm_mem_of_ring_hom_lem w₀ τ₀ (φ := id) rfl fun q hq γ => hS' q hq γ (.inl (.inl ())) hΔ
  have ex := fun i => alg_hom_norm_mem_of_ring_hom_lem w₀ τ₀ (φ := id) rfl fun q hq γ =>
    hS' q hq γ (.inl (.inr (.inl i))) (hG.ne i).1
  have aux_sym_8600 := fun i => alg_hom_norm_mem_of_ring_hom_lem w₀ τ₀ (φ := fun v => max v 0) (max_self 0) fun q hq γ =>
    hS' q hq γ (.inl (.inr (.inr i))) ((map_ne_zero (σ i)).2 h_step_7377)
  simp only [Sum.elim_inl, Sum.elim_inr, id, ← hn] at h_step_30130 ex aux_sym_8600
  rw [h_step_33728 L w₀ τ₀ _ hw₀ hΔ] at h_step_30130
  have coord : ∀ i, n * (aux_sym_4157.ht x₀ - Real.log 2 - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d) ≤
      ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, (auxDef_2750 (aux_sym_7136 (w q γ) q) (σ i x₀) - aux_sym_4185 (P q γ i) q x₀) * Real.log (q : ℕ) +
        ∑ γ : L ≃ₐ[ℚ] L, auxDef_2750 (fun y => -Real.log ‖τ₀ (γ y)‖) (σ i x₀) := fun i => by
    have h1 := ex i
    rw [h_step_33728 L w₀ τ₀ _ hw₀ (hG.ne i).1] at h1
    have h2 := mul_le_mul_of_nonneg_left (h_step_42719 h_step_22293 L F (σ i) w₀ τ₀ _ hw₀ h_step_7377) aux_sym_1930.le
    rw [aux_sym_8600 i] at h2
    have h3 := h_step_36433 h_step_22293 L F (σ i) w₀ x₀ (fun q γ => P q γ i) S hw₀ hx0 hx1 fun q γ y =>
      ((hP q γ i).aux_sym_59 y).trans ((hw q γ).aux_sym_59 _)
    rw [div_le_iff₀ aux_sym_1930, hd] at h3
    have h4 : ∑ q ∈ S, ∑ γ : L ≃ₐ[ℚ] L, aux_sym_4185 (P q γ i) q x₀ * Real.log (q : ℕ) ≤
        (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d) * n := by
      simp only [finsum_eq_sum_of_fintype] at h3
      convert h3 using 4
      rw [aux_sym_4185]
    have h5 := mul_le_mul_of_nonneg_left (log_le_lem_863 x₀) aux_sym_1930.le
    have e1 : 1 - σ i x₀ = σ i (1 - x₀) := by rw [map_sub, map_one]
    simp only [aux_eq_lem_2062, e1, (hw _ _).aux_eq_lem_3882, AlgEquiv.coe_algHom, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    linarith
  have hsupp : ∑ᶠ q : Nat.Primes, (-aux_sym_7136 (w q (γ q)) q (aux_sym_343 ζ (fun i => σ i x₀) g (H q (γ q))) -
      auxDef_5966 ζ (fun i => σ i x₀) (w q (γ q)) (H q (γ q))) * Real.log (q : ℕ) = ∑ q ∈ S, _ :=
    finsum_eq_sum_of_support_subset _ fun q hq => by
      by_contra h
      have hu := hS q h _ (hH q (γ q)).1
      refine hq ?_
      have e1 := aux_eq_zero_lem_1895 (q := q) (hu (.inr (.inl (H q (γ q)))) (hH q (γ q)).2.1)
      have e2 : auxDef_5966 ζ (fun i => σ i x₀) (w q (γ q)) (H q (γ q)) = 0 :=
        if_pos fun a => hu (.inr (.inr (H q (γ q) a))) (aux_ne_zero_lem_772 (hH q (γ q)).2.1 a)
      simp only [Sum.elim_inl, Sum.elim_inr] at e1
      simp only [e1, e2, neg_zero, sub_zero, zero_mul]
  rw [hsupp]
  refine le_of_mul_le_mul_left ?_ aux_sym_1930
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h_step_11388 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have a1 := Finset.sum_le_sum fun q (_ : q ∈ S) => (Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => hfin q γ).trans (hγ q)
  have a2 : ∑ γ : L ≃ₐ[ℚ] L, (∑ a, auxDef_2750 (fun y => -Real.log ‖τ₀ (γ y)‖) (σ (A a) x₀) - s -
      -Real.log ‖τ₀ (γ Δ)‖) ≤ n * Real.log ‖τ₀ (γi (aux_sym_343 ζ (fun i => σ i x₀) g (aux_sym_6592 γi)))‖ := by
    refine (Finset.sum_le_sum fun γ _ => ?_).trans h_step_10321
    have h := hinf γ
    simp only [place_apply, RingHom.comp_apply, RingHom.coe_coe, map_natCast, Complex.norm_natCast] at h
    nlinarith [mul_nonneg hs (Real.log_natCast_nonneg d.factorial), mul_le_mul_of_nonneg_left h_step_11388 hs]
  have a3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => coord (A a)
  have aux_sym_6438 := sum_le_of_finset_lem_51 S (Nat.card (L ≃ₐ[ℚ] L)) (c := 2 * (s + 1) * n) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at a3
  have e1 : ∀ q : Nat.Primes, ∑ γ : L ≃ₐ[ℚ] L,
      ((∑ a, (auxDef_2750 (aux_sym_7136 (w q γ) q) (σ (A a) x₀) - aux_sym_4185 (P q γ (A a)) q x₀) - aux_sym_7136 (w q γ) q Δ) * Real.log (q : ℕ) -
        if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * n else 0) =
      ∑ a, ∑ γ : L ≃ₐ[ℚ] L, (auxDef_2750 (aux_sym_7136 (w q γ) q) (σ (A a) x₀) - aux_sym_4185 (P q γ (A a)) q x₀) * Real.log (q : ℕ) -
        ∑ γ : L ≃ₐ[ℚ] L, aux_sym_7136 (w₀ q) q (γ Δ) * Real.log (q : ℕ) -
        n * if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then 2 * (s + 1) * n else 0 := fun q => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.sum_comm,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sub_mul, Finset.sum_mul, (hw q γ).aux_eq_lem_3882 q Δ]
    rfl
  rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at a1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at a2
  have aux_sym_6135 := mul_le_mul_of_nonneg_left aux_sym_6438 aux_sym_1930.le
  have aux_sym_1912 : n * (s * Real.log 2) ≤ n * s := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs h_step_11388) aux_sym_1930.le
  have a7 : n * (2 * s + (n + 1) * (2 * (s + 1) * n)) ≤ n * (4 * (s + 1) * (n + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hs aux_sym_1930.le, mul_nonneg hs (sq_nonneg n), sq_nonneg n]) aux_sym_1930.le
  change _ ≤ n * (_ + Real.log ‖τ₀ (γi (aux_sym_343 ζ (fun i => σ i x₀) g (aux_sym_6592 γi)))‖)
  rw [← hn] at aux_sym_6135
  linarith
