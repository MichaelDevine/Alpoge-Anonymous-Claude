module
public import Proofs.General.AuxLemmas67
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core

section
variable {L : Type} [Field L] [NumberField L] (w : aux_sym_7730 L)

def auxDef_12321 (g : L ≃ₐ[ℚ] L) : 𝓞 L →+ 𝓞 L where
  toFun x := g • x - x
  map_zero' := by simp
  map_add' a b := by rw [smul_add]; abel

def algHomDef_108 (g : L ≃ₐ[ℚ] L) : 𝓞 L →+ L := (algebraMap (𝓞 L) L).toAddMonoidHom.comp (auxDef_12321 g)

def algHomComapDef_6 (g : L ≃ₐ[ℚ] L) : AddSubgroup (𝓞 L) := w.asIdeal.toAddSubgroup.comap (auxDef_12321 g)

def algHomSubgroupDef_5 (H : Subgroup (L ≃ₐ[ℚ] L)) : AddSubgroup (𝓞 L) where
  carrier := {x | ∀ h ∈ H, h • x = x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    intro h hh
    rw [smul_add, ha h hh, hb h hh]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro h _
    exact smul_zero h
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    intro h hh
    rw [smul_neg, ha h hh]

theorem alg_hom_eq_lem_370 (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    algebraMap (𝓞 L) L (g • x) = g (algebraMap (𝓞 L) L x) := rfl

theorem iff_of_alg_hom_lem {g : L ≃ₐ[ℚ] L} {x : 𝓞 L} : x ∈ algHomComapDef_6 w g ↔ g • x - x ∈ w.asIdeal := Iff.rfl

theorem iff_of_alg_hom_subgroup_lem_2 {H : Subgroup (L ≃ₐ[ℚ] L)} {x : 𝓞 L} : x ∈ algHomSubgroupDef_5 H ↔ ∀ h ∈ H, h • x = x :=
  Iff.rfl

theorem alg_hom_eq_lem_260 (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    algHomDef_108 g x = g (algebraMap (𝓞 L) L x) - algebraMap (𝓞 L) L x := by
  show algebraMap (𝓞 L) L (g • x - x) = _
  rw [map_sub, alg_hom_eq_lem_370]

theorem alg_hom_le_lem_40 (x : 𝓞 L) : w.valuation L (algebraMap (𝓞 L) L x) ≤ 1 :=
  HeightOneSpectrum.valuation_le_one w x

theorem alg_hom_le_lem_36 (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) : w.valuation L (g (algebraMap (𝓞 L) L x)) ≤ 1 := by
  rw [← alg_hom_eq_lem_370]
  exact alg_hom_le_lem_40 w _

theorem aux_le_lem_8739 (q : ℕ) : w.valuation L (q : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact alg_hom_le_lem_40 w _

theorem alg_hom_lem_215 (q : ℕ) (x : 𝓞 L) : aux_sym_10637 w q 0 (algebraMap (𝓞 L) L x) := by
  show w.valuation L _ ≤ w.valuation L ((q : L) ^ (0 : ℤ))
  rw [zpow_zero, map_one]
  exact alg_hom_le_lem_40 w x

theorem of_alg_hom_lem_147 (q : ℕ) (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) : aux_sym_10637 w q 0 (algHomDef_108 g x) :=
  alg_hom_lem_215 w q (auxDef_12321 g x)

theorem aux_le_lem_2585 (q C : ℕ) (N : ℤ) (h0 : 0 ≤ N) (hN : N ≤ C) (y : L)
    (h : ¬ aux_sym_10637 w q N y) : w.valuation L ((q : L) ^ C) ≤ w.valuation L y := by
  lift N to ℕ using h0
  unfold aux_sym_10637 at h
  rw [not_le, zpow_natCast] at h
  refine le_trans ?_ h.le
  rw [map_pow, map_pow]
  exact pow_le_pow_right_of_le_one' (aux_le_lem_8739 w q) (by exact_mod_cast hN)

theorem of_alg_hom_lem_49 (g : L ≃ₐ[ℚ] L) (hg : ∀ x : 𝓞 L, g • x - x ∈ w.asIdeal) : auxDef_11916 w g := by
  intro y hy
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) (v := w) y hy
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun h => hd (by
    simpa using sub_mem h (hg (d : 𝓞 L)))
  have h1 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
  have key : (g y - y) * algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L)) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
    have e1 : algebraMap (𝓞 L) L (g • (d : 𝓞 L)) = g (algebraMap (𝓞 L) L d) := rfl
    have e2 : algebraMap (𝓞 L) L (g • n) = g (algebraMap (𝓞 L) L n) := rfl
    simp only [map_mul, map_sub, e1, e2]
    linear_combination (algebraMap (𝓞 L) L d) * h1 - g (algebraMap (𝓞 L) L d) * hnd
  have aux_sym_6589 : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, aux_sym_6589, mul_one] at hlt
  exact hlt

theorem exists_of_alg_hom_lem_7 (g : L ≃ₐ[ℚ] L) (hg : ¬ auxDef_11916 w g) :
    ∃ x : 𝓞 L, g • x - x ∉ w.asIdeal := by
  by_contra h
  push Not at h
  exact hg (of_alg_hom_lem_49 w g h)

theorem mem_of_alg_hom_lem_21 (q : ℕ) (hq : Over w q) (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    q • x ∈ algHomComapDef_6 w g := by
  show auxDef_12321 g (q • x) ∈ w.asIdeal
  rw [map_nsmul, nsmul_eq_mul]
  exact Ideal.mul_mem_right _ _ hq.2

open Classical in
theorem alg_hom_coeff_mem_of_subgroup_lem (H : Subgroup (L ≃ₐ[ℚ] L)) [Fintype H] (θ : 𝓞 L) (k : ℕ) :
    ∃ z ∈ algHomSubgroupDef_5 H, algebraMap (𝓞 L) L z =
      (∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) (algebraMap (𝓞 L) L θ)))).coeff k := by
  set P := ∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) (algebraMap (𝓞 L) L θ))) with hP
  set Q : (𝓞 L)[X] := ∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) • θ)) with hQ
  have hPQ : P = Q.map (algebraMap (𝓞 L) L) := by
    simp only [hP, hQ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, alg_hom_eq_lem_370]
  have h_step_37811 : ∀ h ∈ H, P.map (h : L →+* L) = P := by
    intro h hh
    rw [hP, Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (⟨h, hh⟩ : H)) _ _ (fun x => ?_)
    simp [AlgEquiv.mul_apply]
  refine ⟨Q.coeff k, (iff_of_alg_hom_subgroup_lem_2).2 fun h hh => ?_, by rw [hPQ, Polynomial.coeff_map]⟩
  apply RingOfIntegers.coe_injective
  have e := congrArg (fun p => Polynomial.coeff p k) (h_step_37811 h hh)
  simp only [Polynomial.coeff_map] at e
  have hz : algebraMap (𝓞 L) L (Q.coeff k) = P.coeff k := by rw [hPQ, Polynomial.coeff_map]
  change algebraMap (𝓞 L) L (h • Q.coeff k) = algebraMap (𝓞 L) L (Q.coeff k)
  rw [alg_hom_eq_lem_370, hz]
  exact e

open Classical in
theorem poly_card_le_of_galois_lem (hI : AuxNs2421) [IsGalois ℚ L] {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι) (q C : ℕ)
    (y : 𝓞 L) (hfix : y ∈ algHomSubgroupDef_5 (MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)))
    (hsep : ∀ γ ∉ MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀),
      w.valuation L ((q : L) ^ C) ≤ w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y)) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, aux_sym_10637 w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  have hmem : ∀ g : L ≃ₐ[ℚ] L, g ∈ H ↔ g (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := fun g => MulAction.mem_stabilizer_iff
  have h_step_3502 : ∀ h ∈ H, h (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y := fun h hh => by
    rw [← alg_hom_eq_lem_370, (iff_of_alg_hom_subgroup_lem_2).1 hfix h hh]
  set Y : L := algebraMap (𝓞 L) L y
  have h_step_32698 : w.valuation L ((q : L) ^ C) ≤ 1 := by
    rw [map_pow]
    simpa using pow_le_pow_right_of_le_one' (aux_le_lem_8739 w q) (Nat.zero_le C)
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℚ, w.valuation L ((c : L) - Y) = 1 ∧ w.valuation L (c : L) ≤ 1 := by
    by_cases h1 : w.valuation L Y = 1
    · exact ⟨0, by simp [h1], by simp⟩
    · refine ⟨1, ?_, by simp⟩
      rw [Rat.cast_one]
      exact Valuation.map_one_sub_of_lt _ (lt_of_le_of_ne (alg_hom_le_lem_40 w y) h1)
  have key : ∀ γ δ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = δ (Φ.ρ Φ.i₀) → γ Y = δ Y := by
    intro γ δ h
    have hm : δ⁻¹ * γ ∈ H := by
      rw [hmem, AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    calc γ Y = (δ * (δ⁻¹ * γ)) Y := by rw [mul_inv_cancel_left]
      _ = δ ((δ⁻¹ * γ) Y) := AlgEquiv.mul_apply _ _ _
      _ = δ Y := by rw [h_step_3502 _ hm]
  let y' : ι → L := fun i =>
    if hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i then (Classical.choose hi) Y else (c : L)
  have hequiv : ∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y' i) = y' j := by
    intro γ i j hij
    by_cases hi : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ i
    · have hj : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ j :=
        ⟨γ * Classical.choose hi, by rw [AlgEquiv.mul_apply, Classical.choose_spec hi, hij]⟩
      simp only [y', dite_eq_left hi, dite_eq_left hj]
      rw [← AlgEquiv.mul_apply]
      exact key _ _ (by rw [AlgEquiv.mul_apply, Classical.choose_spec hi, hij, Classical.choose_spec hj])
    · have hj : ¬ ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        rintro ⟨δ, hδ⟩
        exact hi ⟨γ⁻¹ * δ, by
          rw [AlgEquiv.mul_apply, hδ, ← hij, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]⟩
      simp only [y', dite_eq_right hi, dite_eq_right hj, map_ratCast]
  obtain ⟨a, aux_sym_8921, aux_sym_1515⟩ := hI L ι Φ y' hequiv
  have h0 : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := ⟨1, rfl⟩
  have hy0 : y' Φ.i₀ = Y := by
    simp only [y', dite_eq_left h0]
    exact (key _ 1 (by rw [Classical.choose_spec h0, AlgEquiv.one_apply])).trans (AlgEquiv.one_apply Y)
  refine ⟨a, aux_sym_8921, fun i => ?_, fun i hi => ?_⟩
  · rw [aux_sym_1515 i]
    show w.valuation L (y' i) ≤ w.valuation L ((q : L) ^ (0 : ℤ))
    rw [zpow_zero, map_one]
    simp only [y']
    split_ifs with h
    · exact alg_hom_le_lem_36 w _ y
    · exact hc1
  · rw [aux_sym_1515 i, aux_sym_1515 Φ.i₀, hy0]
    simp only [y']
    split_ifs with h
    · apply hsep
      intro h_step_39551
      rw [hmem] at h_step_39551
      apply hi
      apply Φ.inj
      rw [← Classical.choose_spec h, h_step_39551]
    · rw [hc]
      exact h_step_32698

open Classical in
theorem poly_alg_hom_le_of_galois_lem (hI : AuxNs2421) (hM : galoisNumberFieldAlgHomDef_9) (hL : auxDef_5240) (hD : AuxNs2800) [IsGalois ℚ L]
    {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι) (q : ℕ) (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, aux_sym_10637 w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ ((Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4)) ≤
        w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  have := Fact.mk hq.1
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have h_step_22317 : n = Fintype.card (L ≃ₐ[ℚ] L) := hn.trans Nat.card_eq_fintype_card
  obtain ⟨C1, aux_sym_9197⟩ : ∃ C1, C1 = padicValNat q n + 1 := ⟨_, rfl⟩
  have h_step_18134 : C1 ≤ n + 1 := by
    have := (padicValNat_le_nat_log (p := q) n).trans (Nat.log_le_self q n)
    omega
  have hr1 : Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} ≤ n := h_step_22317 ▸ Fintype.card_subtype_le _
  have aux_sym_4352 : Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} ≤ n := h_step_22317 ▸ Fintype.card_subtype_le _
  have hH : Nat.card H ≤ n := hn ▸ Subgroup.card_le_card_group H
  let e1 := (Fintype.equivFin {g : L ≃ₐ[ℚ] L // g ≠ 1}).symm
  obtain ⟨θ, hθ⟩ := hL L (𝓞 L) w q C1 _ (fun j => algHomDef_108 (e1 j).1) 0 0 hq
    (fun j x => of_alg_hom_lem_147 w q _ x) (fun j => by
      obtain ⟨y, hy, aux_sym_8036⟩ := hM L w q (e1 j).1 hq (e1 j).2
      have hy' : y ∈ integralClosure ℤ L := hy
      obtain ⟨x, rfl⟩ : ∃ x : 𝓞 L, algebraMap (𝓞 L) L x = y := ⟨⟨y, hy'⟩, rfl⟩
      refine ⟨x, ?_⟩
      show ¬ aux_sym_10637 w q C1 (algHomDef_108 (e1 j).1 x)
      rw [alg_hom_eq_lem_260, aux_sym_9197, hn, Nat.cast_add, Nat.cast_one]
      exact aux_sym_8036)
  have h_step_23956 : ∀ g : L ≃ₐ[ℚ] L, g ∉ (⊥ : Subgroup (L ≃ₐ[ℚ] L)) →
      ¬ aux_sym_10637 w q ((Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1 : ℕ) : ℤ)
        (g (algebraMap (𝓞 L) L θ) - algebraMap (𝓞 L) L θ) := by
    intro g hg
    have hg1 : g ≠ 1 := fun h => hg (h ▸ Subgroup.one_mem _)
    have h := hθ (e1.symm ⟨g, hg1⟩)
    simpa [alg_hom_eq_lem_260] using h
  have h_step_689 := hD L w q (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1) ⊥ H (algebraMap (𝓞 L) L θ) hq
    bot_le (fun g => alg_hom_le_lem_36 w g θ) h_step_23956
  obtain ⟨aux_sym_2246, aux_sym_2752⟩ : ∃ aux_sym_2246, aux_sym_2246 = Nat.card H * (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1) := ⟨_, rfl⟩
  let e2 := (Fintype.equivFin {g : L ≃ₐ[ℚ] L // g ∉ H}).symm
  obtain ⟨y, hy⟩ := hL L (algHomSubgroupDef_5 H) w q aux_sym_2246 _ (fun j => (algHomDef_108 (e2 j).1).comp (algHomSubgroupDef_5 H).subtype)
    0 0 hq (fun j x => of_alg_hom_lem_147 w q _ x.1) (fun j => by
      obtain ⟨k, hk⟩ := h_step_689 (e2 j).1 (e2 j).2
      obtain ⟨z, h_step_31160, hz⟩ := alg_hom_coeff_mem_of_subgroup_lem H θ k
      refine ⟨⟨z, h_step_31160⟩, ?_⟩
      show ¬ aux_sym_10637 w q aux_sym_2246 (algHomDef_108 (e2 j).1 z)
      rw [alg_hom_eq_lem_260, hz, aux_sym_2752]
      push_cast at hk ⊢
      convert hk)
  have hb : Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * aux_sym_2246 ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 := by
    rw [aux_sym_2752, ← hn]
    calc Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * (Nat.card H * (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1))
        ≤ (n + 1) * ((n + 1) * ((n + 1) * (n + 1))) := by gcongr <;> omega
      _ = (n + 1) ^ 4 := by ring
  refine poly_card_le_of_galois_lem w hI Φ q _ y.1 y.2 (fun γ hγ => ?_)
  have h := hy (e2.symm ⟨γ, hγ⟩)
  have h' : ¬ aux_sym_10637 w q ((Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * aux_sym_2246 : ℕ) : ℤ)
      (γ (algebraMap (𝓞 L) L y.1) - algebraMap (𝓞 L) L y.1) := by
    simpa [alg_hom_eq_lem_260] using h
  exact aux_le_lem_2585 w q _ _ (by positivity) (by exact_mod_cast hb) _ h'

open Classical in
theorem poly_card_le_of_galois_lem_2 (hI : AuxNs2421) (hA : auxDef_8943) (h_step_36136 : numberFieldPolyAlgHomDef_6) [IsGalois ℚ L]
    {ι : Type} [Fintype ι] (Φ : AuxNs473 L ι) (q : ℕ) (hq : Over w q) (hn : Nat.card (L ≃ₐ[ℚ] L) < q)
    (aux_sym_7472 : ∀ h, auxDef_11916 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, aux_sym_10637 w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ 0) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  have hmem : ∀ g : L ≃ₐ[ℚ] L, g ∈ H ↔ g (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := fun g => MulAction.mem_stabilizer_iff
  have hcard : ((Finset.univ.filter (· ∉ H)).image (algHomComapDef_6 w)).card < q := by
    calc _ ≤ (Finset.univ.filter (· ∉ H)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card := Finset.card_filter_le _ _
      _ = Nat.card (L ≃ₐ[ℚ] L) := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ < q := hn
  have aux_sym_8036 : ∀ g ∉ H, algHomComapDef_6 w g ≠ ⊤ := by
    intro g hg htop
    obtain ⟨x, hx⟩ := exists_of_alg_hom_lem_7 w g (fun hi => hg ((hmem g).2 (aux_sym_7472 g hi)))
    have hxm : x ∈ algHomComapDef_6 w g := by rw [htop]; exact AddSubgroup.mem_top x
    exact hx ((iff_of_alg_hom_lem w).1 hxm)
  obtain ⟨θ, hθ⟩ := hA (𝓞 L) q _ hq.1 hcard (by
    intro K hK
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨aux_sym_8036 g (Finset.mem_filter.1 hg).2, fun x => mem_of_alg_hom_lem_21 w q hq g x⟩)
  have h_step_23956 : ∀ g ∉ H, g • θ - θ ∉ w.asIdeal := fun g hg hm =>
    hθ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)) ((iff_of_alg_hom_lem w).2 hm)
  have hU := h_step_36136 L w H H (algebraMap (𝓞 L) L θ) le_rfl (fun g => alg_hom_le_lem_36 w g θ) (fun g hg => by
    rw [← alg_hom_eq_lem_370, ← map_sub]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (h_step_23956 g hg))
  have hne2 : ∀ γ ∉ H, (algHomComapDef_6 w γ).comap (algHomSubgroupDef_5 H).subtype ≠ ⊤ := by
    intro γ hγ htop
    obtain ⟨k, hk⟩ := hU γ hγ
    obtain ⟨z, h_step_31160, hz⟩ := alg_hom_coeff_mem_of_subgroup_lem H θ k
    have h_step_9658 : (⟨z, h_step_31160⟩ : algHomSubgroupDef_5 H) ∈ (algHomComapDef_6 w γ).comap (algHomSubgroupDef_5 H).subtype := by
      rw [htop]; exact AddSubgroup.mem_top _
    have h2 : w.valuation L (algebraMap (𝓞 L) L (γ • z - z)) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w (γ • z - z)).2 ((iff_of_alg_hom_lem w).1 h_step_9658)
    have h3 : w.valuation L (γ (algebraMap (𝓞 L) L z) - algebraMap (𝓞 L) L z) = 1 := by
      rw [hz]; convert hk
    rw [map_sub, alg_hom_eq_lem_370, h3] at h2
    exact lt_irrefl _ h2
  have h_step_7409 : ((Finset.univ.filter (· ∉ H)).image
      (fun γ => (algHomComapDef_6 w γ).comap (algHomSubgroupDef_5 H).subtype)).card < q := by
    calc _ ≤ (Finset.univ.filter (· ∉ H)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card := Finset.card_filter_le _ _
      _ = Nat.card (L ≃ₐ[ℚ] L) := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ < q := hn
  obtain ⟨y, hy⟩ := hA (algHomSubgroupDef_5 H) q _ hq.1 h_step_7409 (by
    intro K hK
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hK
    refine ⟨hne2 γ (Finset.mem_filter.1 hγ).2, fun x => ?_⟩
    show (algHomSubgroupDef_5 H).subtype (q • x) ∈ algHomComapDef_6 w γ
    rw [map_nsmul]
    exact mem_of_alg_hom_lem_21 w q hq γ _)
  refine poly_card_le_of_galois_lem w hI Φ q 0 y.1 y.2 (fun γ hγ => ?_)
  have hy' : γ • y.1 - y.1 ∉ w.asIdeal := fun hm =>
    hy _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩)) ((iff_of_alg_hom_lem w).2 hm)
  have aux_sym_6589 : w.valuation L (algebraMap (𝓞 L) L (γ • y.1 - y.1)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr hy'
  rw [pow_zero, map_one, ← alg_hom_eq_lem_370, ← map_sub, aux_sym_6589]

end

theorem aux_lem_9368 : auxDef_2852 := by
  unfold auxDef_2852 galoisNumberFieldPolyDef
  intro hI hA hM hL hD h_step_36136 L _ _ _ ι _ Φ w q C hq hC
  rcases hC with rfl | ⟨rfl, hn, aux_sym_7472⟩
  · exact poly_alg_hom_le_of_galois_lem w hI hM hL hD Φ q hq
  · exact poly_card_le_of_galois_lem_2 w hI hA h_step_36136 Φ q hq hn aux_sym_7472

end aux_sym_5167.aux_sym_10678.Loc
