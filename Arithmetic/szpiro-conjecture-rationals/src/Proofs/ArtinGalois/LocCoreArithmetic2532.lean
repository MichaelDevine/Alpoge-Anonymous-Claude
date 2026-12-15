module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core

section
variable {L : Type} [Field L] [NumberField L] (w : CoreArithmeticInjNs2 L)

def coreArithmeticDef_2532 (g : L ≃ₐ[ℚ] L) : 𝓞 L →+ 𝓞 L where
  toFun x := g • x - x
  map_zero' := by simp
  map_add' a b := by rw [smul_add]; abel

def artinGaloisDef_680 (g : L ≃ₐ[ℚ] L) : 𝓞 L →+ L := (algebraMap (𝓞 L) L).toAddMonoidHom.comp (coreArithmeticDef_2532 g)

def idealDef_110 (g : L ≃ₐ[ℚ] L) : AddSubgroup (𝓞 L) := w.asIdeal.toAddSubgroup.comap (coreArithmeticDef_2532 g)

def artinGaloisDef_1130 (H : Subgroup (L ≃ₐ[ℚ] L)) : AddSubgroup (𝓞 L) where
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

theorem artin_galois_eq_lem_9338 (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    algebraMap (𝓞 L) L (g • x) = g (algebraMap (𝓞 L) L x) := rfl

theorem ideal_iff_lem_2 {g : L ≃ₐ[ℚ] L} {x : 𝓞 L} : x ∈ idealDef_110 w g ↔ g • x - x ∈ w.asIdeal := Iff.rfl

theorem artin_galois_iff_lem_458 {H : Subgroup (L ≃ₐ[ℚ] L)} {x : 𝓞 L} : x ∈ artinGaloisDef_1130 H ↔ ∀ h ∈ H, h • x = x :=
  Iff.rfl

theorem artin_galois_eq_lem_6702 (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    artinGaloisDef_680 g x = g (algebraMap (𝓞 L) L x) - algebraMap (𝓞 L) L x := by
  show algebraMap (𝓞 L) L (g • x - x) = _
  rw [map_sub, artin_galois_eq_lem_9338]

theorem prime_spectrum_val_le_lem (x : 𝓞 L) : w.valuation L (algebraMap (𝓞 L) L x) ≤ 1 :=
  HeightOneSpectrum.valuation_le_one w x

theorem val_le_lem_206 (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) : w.valuation L (g (algebraMap (𝓞 L) L x)) ≤ 1 := by
  rw [← artin_galois_eq_lem_9338]
  exact prime_spectrum_val_le_lem w _

theorem abs_le_lem_2038 (q : ℕ) : w.valuation L (q : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact prime_spectrum_val_le_lem w _

theorem val_le_lem_302 (q : ℕ) (x : 𝓞 L) : ArtinGaloisNs3068 w q 0 (algebraMap (𝓞 L) L x) := by
  show w.valuation L _ ≤ w.valuation L ((q : L) ^ (0 : ℤ))
  rw [zpow_zero, map_one]
  exact prime_spectrum_val_le_lem w x

theorem val_le_lem_184 (q : ℕ) (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) : ArtinGaloisNs3068 w q 0 (artinGaloisDef_680 g x) :=
  val_le_lem_302 w q (coreArithmeticDef_2532 g x)

theorem val_le_lem_54 (q C : ℕ) (N : ℤ) (h0 : 0 ≤ N) (hN : N ≤ C) (y : L)
    (h : ¬ ArtinGaloisNs3068 w q N y) : w.valuation L ((q : L) ^ C) ≤ w.valuation L y := by
  lift N to ℕ using h0
  unfold ArtinGaloisNs3068 at h
  rw [not_le, zpow_natCast] at h
  refine le_trans ?_ h.le
  rw [map_pow, map_pow]
  exact pow_le_pow_right_of_le_one' (abs_le_lem_2038 w q) (by exact_mod_cast hN)

theorem artin_galois_eq_of_ideal_lem_18 (g : L ≃ₐ[ℚ] L) (hg : ∀ x : 𝓞 L, g • x - x ∈ w.asIdeal) : IsCoreArithmeticLePred428 w g := by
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
  have core_arithmetic_eq_lem_15176 : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, core_arithmetic_eq_lem_15176, mul_one] at hlt
  exact hlt

theorem ideal_prop_lem_52 (g : L ≃ₐ[ℚ] L) (hg : ¬ IsCoreArithmeticLePred428 w g) :
    ∃ x : 𝓞 L, g • x - x ∉ w.asIdeal := by
  by_contra h
  push Not at h
  exact hg (artin_galois_eq_of_ideal_lem_18 w g h)

theorem artin_galois_mem_lem_484 (q : ℕ) (hq : Over w q) (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    q • x ∈ idealDef_110 w g := by
  show coreArithmeticDef_2532 g (q • x) ∈ w.asIdeal
  rw [map_nsmul, nsmul_eq_mul]
  exact Ideal.mul_mem_right _ _ hq.2

open Classical in
theorem coeff_prod_exists_lem_2 (H : Subgroup (L ≃ₐ[ℚ] L)) [Fintype H] (θ : 𝓞 L) (k : ℕ) :
    ∃ z ∈ artinGaloisDef_1130 H, algebraMap (𝓞 L) L z =
      (∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) (algebraMap (𝓞 L) L θ)))).coeff k := by
  set P := ∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) (algebraMap (𝓞 L) L θ))) with hP
  set Q : (𝓞 L)[X] := ∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) • θ)) with hQ
  have hPQ : P = Q.map (algebraMap (𝓞 L) L) := by
    simp only [hP, hQ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, artin_galois_eq_lem_9338]
  have h_mem_hyp_2922 : ∀ h ∈ H, P.map (h : L →+* L) = P := by
    intro h hh
    rw [hP, Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (⟨h, hh⟩ : H)) _ _ (fun x => ?_)
    simp [AlgEquiv.mul_apply]
  refine ⟨Q.coeff k, (artin_galois_iff_lem_458).2 fun h hh => ?_, by rw [hPQ, Polynomial.coeff_map]⟩
  apply RingOfIntegers.coe_injective
  have e := congrArg (fun p => Polynomial.coeff p k) (h_mem_hyp_2922 h hh)
  simp only [Polynomial.coeff_map] at e
  have hz : algebraMap (𝓞 L) L (Q.coeff k) = P.coeff k := by rw [hPQ, Polynomial.coeff_map]
  change algebraMap (𝓞 L) L (h • Q.coeff k) = algebraMap (𝓞 L) L (Q.coeff k)
  rw [artin_galois_eq_lem_9338, hz]
  exact e

open Classical in
theorem card_deg_ne_of_galois_lem (hI : ArtinGaloisNs1062) [IsGalois ℚ L] {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι) (q C : ℕ)
    (y : 𝓞 L) (hfix : y ∈ artinGaloisDef_1130 (MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)))
    (hsep : ∀ γ ∉ MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀),
      w.valuation L ((q : L) ^ C) ≤ w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y)) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, ArtinGaloisNs3068 w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  have hmem : ∀ g : L ≃ₐ[ℚ] L, g ∈ H ↔ g (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := fun g => MulAction.mem_stabilizer_iff
  have h_step_hyp_3988 : ∀ h ∈ H, h (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y := fun h hh => by
    rw [← artin_galois_eq_lem_9338, (artin_galois_iff_lem_458).1 hfix h hh]
  set Y : L := algebraMap (𝓞 L) L y
  have h_le_hyp_9172 : w.valuation L ((q : L) ^ C) ≤ 1 := by
    rw [map_pow]
    simpa using pow_le_pow_right_of_le_one' (abs_le_lem_2038 w q) (Nat.zero_le C)
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℚ, w.valuation L ((c : L) - Y) = 1 ∧ w.valuation L (c : L) ≤ 1 := by
    by_cases h1 : w.valuation L Y = 1
    · exact ⟨0, by simp [h1], by simp⟩
    · refine ⟨1, ?_, by simp⟩
      rw [Rat.cast_one]
      exact Valuation.map_one_sub_of_lt _ (lt_of_le_of_ne (prime_spectrum_val_le_lem w y) h1)
  have key : ∀ γ δ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = δ (Φ.ρ Φ.i₀) → γ Y = δ Y := by
    intro γ δ h
    have hm : δ⁻¹ * γ ∈ H := by
      rw [hmem, AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    calc γ Y = (δ * (δ⁻¹ * γ)) Y := by rw [mul_inv_cancel_left]
      _ = δ ((δ⁻¹ * γ) Y) := AlgEquiv.mul_apply _ _ _
      _ = δ Y := by rw [h_step_hyp_3988 _ hm]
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
  obtain ⟨a, IsPolyCoeffNatDegLePred6, zmodDef_48⟩ := hI L ι Φ y' hequiv
  have h0 : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := ⟨1, rfl⟩
  have hy0 : y' Φ.i₀ = Y := by
    simp only [y', dite_eq_left h0]
    exact (key _ 1 (by rw [Classical.choose_spec h0, AlgEquiv.one_apply])).trans (AlgEquiv.one_apply Y)
  refine ⟨a, IsPolyCoeffNatDegLePred6, fun i => ?_, fun i hi => ?_⟩
  · rw [zmodDef_48 i]
    show w.valuation L (y' i) ≤ w.valuation L ((q : L) ^ (0 : ℤ))
    rw [zpow_zero, map_one]
    simp only [y']
    split_ifs with h
    · exact val_le_lem_206 w _ y
    · exact hc1
  · rw [zmodDef_48 i, zmodDef_48 Φ.i₀, hy0]
    simp only [y']
    split_ifs with h
    · apply hsep
      intro h_log_height_le_hyp_20
      rw [hmem] at h_log_height_le_hyp_20
      apply hi
      apply Φ.inj
      rw [← Classical.choose_spec h, h_log_height_le_hyp_20]
    · rw [hc]
      exact h_le_hyp_9172

open Classical in
theorem card_deg_ne_of_galois_lem_2 (hI : ArtinGaloisNs1062) (hM : PadicValGaloisCardStruct) (hL : IsPrimePrimeEqPred) (hD : PolynomialRingsNs920) [IsGalois ℚ L]
    {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι) (q : ℕ) (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, ArtinGaloisNs3068 w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ ((Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4)) ≤
        w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  have := Fact.mk hq.1
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have h_ne_zero_hyp_784 : n = Fintype.card (L ≃ₐ[ℚ] L) := hn.trans Nat.card_eq_fintype_card
  obtain ⟨C1, val_fld_5610⟩ : ∃ C1, C1 = padicValNat q n + 1 := ⟨_, rfl⟩
  have h_le_hyp_5040 : C1 ≤ n + 1 := by
    have := (padicValNat_le_nat_log (p := q) n).trans (Nat.log_le_self q n)
    omega
  have hr1 : Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} ≤ n := h_ne_zero_hyp_784 ▸ Fintype.card_subtype_le _
  have norm_le_lem_480 : Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} ≤ n := h_ne_zero_hyp_784 ▸ Fintype.card_subtype_le _
  have hH : Nat.card H ≤ n := hn ▸ Subgroup.card_le_card_group H
  let e1 := (Fintype.equivFin {g : L ≃ₐ[ℚ] L // g ≠ 1}).symm
  obtain ⟨θ, hθ⟩ := hL L (𝓞 L) w q C1 _ (fun j => artinGaloisDef_680 (e1 j).1) 0 0 hq
    (fun j x => val_le_lem_184 w q _ x) (fun j => by
      obtain ⟨y, hy, coeff_ne_zero_of_val_lem⟩ := hM L w q (e1 j).1 hq (e1 j).2
      have hy' : y ∈ integralClosure ℤ L := hy
      obtain ⟨x, rfl⟩ : ∃ x : 𝓞 L, algebraMap (𝓞 L) L x = y := ⟨⟨y, hy'⟩, rfl⟩
      refine ⟨x, ?_⟩
      show ¬ ArtinGaloisNs3068 w q C1 (artinGaloisDef_680 (e1 j).1 x)
      rw [artin_galois_eq_lem_6702, val_fld_5610, hn, Nat.cast_add, Nat.cast_one]
      exact coeff_ne_zero_of_val_lem)
  have h_step_hyp_27092 : ∀ g : L ≃ₐ[ℚ] L, g ∉ (⊥ : Subgroup (L ≃ₐ[ℚ] L)) →
      ¬ ArtinGaloisNs3068 w q ((Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1 : ℕ) : ℤ)
        (g (algebraMap (𝓞 L) L θ) - algebraMap (𝓞 L) L θ) := by
    intro g hg
    have hg1 : g ≠ 1 := fun h => hg (h ▸ Subgroup.one_mem _)
    have h := hθ (e1.symm ⟨g, hg1⟩)
    simpa [artin_galois_eq_lem_6702] using h
  have h_card_ne_hyp := hD L w q (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1) ⊥ H (algebraMap (𝓞 L) L θ) hq
    bot_le (fun g => val_le_lem_206 w g θ) h_step_hyp_27092
  obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ : ∃ ArtinGaloisNs674, ArtinGaloisNs674 = Nat.card H * (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1) := ⟨_, rfl⟩
  let e2 := (Fintype.equivFin {g : L ≃ₐ[ℚ] L // g ∉ H}).symm
  obtain ⟨y, hy⟩ := hL L (artinGaloisDef_1130 H) w q ArtinGaloisNs674 _ (fun j => (artinGaloisDef_680 (e2 j).1).comp (artinGaloisDef_1130 H).subtype)
    0 0 hq (fun j x => val_le_lem_184 w q _ x.1) (fun j => by
      obtain ⟨k, hk⟩ := h_card_ne_hyp (e2 j).1 (e2 j).2
      obtain ⟨z, h_step_hyp_35344, hz⟩ := coeff_prod_exists_lem_2 H θ k
      refine ⟨⟨z, h_step_hyp_35344⟩, ?_⟩
      show ¬ ArtinGaloisNs3068 w q ArtinGaloisNs674 (artinGaloisDef_680 (e2 j).1 z)
      rw [artin_galois_eq_lem_6702, hz, val_fld_1540]
      push_cast at hk ⊢
      convert hk)
  have hb : Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * ArtinGaloisNs674 ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 := by
    rw [val_fld_1540, ← hn]
    calc Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * (Nat.card H * (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1))
        ≤ (n + 1) * ((n + 1) * ((n + 1) * (n + 1))) := by gcongr <;> omega
      _ = (n + 1) ^ 4 := by ring
  refine card_deg_ne_of_galois_lem w hI Φ q _ y.1 y.2 (fun γ hγ => ?_)
  have h := hy (e2.symm ⟨γ, hγ⟩)
  have h' : ¬ ArtinGaloisNs3068 w q ((Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * ArtinGaloisNs674 : ℕ) : ℤ)
      (γ (algebraMap (𝓞 L) L y.1) - algebraMap (𝓞 L) L y.1) := by
    simpa [artin_galois_eq_lem_6702] using h
  exact val_le_lem_54 w q _ _ (by positivity) (by exact_mod_cast hb) _ h'

open Classical in
theorem card_deg_ne_of_galois_lem_4 (hI : ArtinGaloisNs1062) (hA : MvpolyPolyCoeffStruct46) (h_step_hyp_40914 : PolyCoeffValStruct) [IsGalois ℚ L]
    {ι : Type} [Fintype ι] (Φ : TensorLiouvilleUltraNs L ι) (q : ℕ) (hq : Over w q) (hn : Nat.card (L ≃ₐ[ℚ] L) < q)
    (core_arithmetic_prop_lem_2620 : ∀ h, IsCoreArithmeticLePred428 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, ArtinGaloisNs3068 w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ 0) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  have hmem : ∀ g : L ≃ₐ[ℚ] L, g ∈ H ↔ g (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := fun g => MulAction.mem_stabilizer_iff
  have hcard : ((Finset.univ.filter (· ∉ H)).image (idealDef_110 w)).card < q := by
    calc _ ≤ (Finset.univ.filter (· ∉ H)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card := Finset.card_filter_le _ _
      _ = Nat.card (L ≃ₐ[ℚ] L) := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ < q := hn
  have coeff_ne_zero_of_val_lem : ∀ g ∉ H, idealDef_110 w g ≠ ⊤ := by
    intro g hg htop
    obtain ⟨x, hx⟩ := ideal_prop_lem_52 w g (fun hi => hg ((hmem g).2 (core_arithmetic_prop_lem_2620 g hi)))
    have hxm : x ∈ idealDef_110 w g := by rw [htop]; exact AddSubgroup.mem_top x
    exact hx ((ideal_iff_lem_2 w).1 hxm)
  obtain ⟨θ, hθ⟩ := hA (𝓞 L) q _ hq.1 hcard (by
    intro K hK
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨coeff_ne_zero_of_val_lem g (Finset.mem_filter.1 hg).2, fun x => artin_galois_mem_lem_484 w q hq g x⟩)
  have h_step_hyp_27092 : ∀ g ∉ H, g • θ - θ ∉ w.asIdeal := fun g hg hm =>
    hθ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)) ((ideal_iff_lem_2 w).2 hm)
  have hU := h_step_hyp_40914 L w H H (algebraMap (𝓞 L) L θ) le_rfl (fun g => val_le_lem_206 w g θ) (fun g hg => by
    rw [← artin_galois_eq_lem_9338, ← map_sub]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (h_step_hyp_27092 g hg))
  have hne2 : ∀ γ ∉ H, (idealDef_110 w γ).comap (artinGaloisDef_1130 H).subtype ≠ ⊤ := by
    intro γ hγ htop
    obtain ⟨k, hk⟩ := hU γ hγ
    obtain ⟨z, h_step_hyp_35344, hz⟩ := coeff_prod_exists_lem_2 H θ k
    have h_norm_sum_le_hyp_2 : (⟨z, h_step_hyp_35344⟩ : artinGaloisDef_1130 H) ∈ (idealDef_110 w γ).comap (artinGaloisDef_1130 H).subtype := by
      rw [htop]; exact AddSubgroup.mem_top _
    have h2 : w.valuation L (algebraMap (𝓞 L) L (γ • z - z)) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w (γ • z - z)).2 ((ideal_iff_lem_2 w).1 h_norm_sum_le_hyp_2)
    have h3 : w.valuation L (γ (algebraMap (𝓞 L) L z) - algebraMap (𝓞 L) L z) = 1 := by
      rw [hz]; convert hk
    rw [map_sub, artin_galois_eq_lem_9338, h3] at h2
    exact lt_irrefl _ h2
  have h_step_hyp_8424 : ((Finset.univ.filter (· ∉ H)).image
      (fun γ => (idealDef_110 w γ).comap (artinGaloisDef_1130 H).subtype)).card < q := by
    calc _ ≤ (Finset.univ.filter (· ∉ H)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card := Finset.card_filter_le _ _
      _ = Nat.card (L ≃ₐ[ℚ] L) := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ < q := hn
  obtain ⟨y, hy⟩ := hA (artinGaloisDef_1130 H) q _ hq.1 h_step_hyp_8424 (by
    intro K hK
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hK
    refine ⟨hne2 γ (Finset.mem_filter.1 hγ).2, fun x => ?_⟩
    show (artinGaloisDef_1130 H).subtype (q • x) ∈ idealDef_110 w γ
    rw [map_nsmul]
    exact artin_galois_mem_lem_484 w q hq γ _)
  refine card_deg_ne_of_galois_lem w hI Φ q 0 y.1 y.2 (fun γ hγ => ?_)
  have hy' : γ • y.1 - y.1 ∉ w.asIdeal := fun hm =>
    hy _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩)) ((ideal_iff_lem_2 w).2 hm)
  have core_arithmetic_eq_lem_15176 : w.valuation L (algebraMap (𝓞 L) L (γ • y.1 - y.1)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr hy'
  rw [pow_zero, map_one, ← artin_galois_eq_lem_9338, ← map_sub, core_arithmetic_eq_lem_15176]

end

theorem abs_eq_lem_456 : IsCoreArithmeticEqPred588 := by
  unfold IsCoreArithmeticEqPred588 GaloisCardDegStruct
  intro hI hA hM hL hD h_step_hyp_40914 L _ _ _ ι _ Φ w q C hq hC
  rcases hC with rfl | ⟨rfl, hn, core_arithmetic_prop_lem_2620⟩
  · exact card_deg_ne_of_galois_lem_2 w hI hM hL hD Φ q hq
  · exact card_deg_ne_of_galois_lem_4 w hI hA h_step_hyp_40914 Φ q hq hn core_arithmetic_prop_lem_2620

end Arithmetic2.WittSubspaceWeightNs10.Loc
