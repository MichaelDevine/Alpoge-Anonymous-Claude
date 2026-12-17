import Proofs.General.AuxLemmas707
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom2
import Proofs.Derivation.DerivationMvpolyLaurent

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs16
open aux_sym_5167.aux_sym_7962.AuxNs3968

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeff_eq_zero_lem_45 {C : AuxStruct209 R g} (hC : C.AuxNs91) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [LaurentSubmoduleNs5.coeff_eq_lem_34 hC (LaurentSubmoduleNs5.aux_lem_3467 hC (by omega))]
  split_ifs with h
  · omega
  · rfl

private theorem of_laurent_coeff_lem_2 {k : ℕ} {x y : R⸨X⸩} (hx : AuxNs2916 k x) (hy : ∀ n ≤ -(k : ℤ), y.coeff n = 0) :
    AuxNs2916 k (x + y) :=
  ⟨by rw [HahnSeries.coeff_add, hx.1, hy _ le_rfl, add_zero],
   fun n hn => by rw [HahnSeries.coeff_add, hx.2 n hn, hy n hn.le, add_zero]⟩

private theorem of_laurent_ring_hom_lem_7 {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {x : R⸨X⸩} (hx : AuxNs2916 k x) :
    AuxNs2916 k (x.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hx.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hx.2 n hn, map_zero]⟩

private theorem coprime_lem_4 (g : ℕ) : (2 * g).Coprime (2 * g + 1) := by
  have := (Nat.coprime_mul_right_add_right (2 * g) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul] at this

private theorem coprime_lem_9 (g : ℕ) : (4 * g + 2).Coprime (4 * g + 3) := by
  have := (Nat.coprime_mul_right_add_right (4 * g + 2) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul, show 4 * g + 2 + 1 = 4 * g + 3 by omega] at this

private theorem coprime_lem_15 (k : ℕ) : k.Coprime (13 * k + 1) :=
  (Nat.coprime_mul_right_add_right k 1 13).2 (Nat.coprime_one_right _)

private theorem aux_eq_lem_2769 (hg : 0 < g) : (2 * g - 1) * (2 * g + 1) = 4 * g ^ 2 - 1 := by
  have h1 : 1 ≤ 2 * g := by omega
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  zify [h1, h2]
  ring

private theorem aux_lt_lem_334 (hg : 0 < g) : 0 < 4 * g ^ 2 - 1 := by
  have : 4 ≤ 4 * g ^ 2 := by nlinarith
  omega

private theorem aux_lt_lem_875 (hg : 0 < g) : (4 * g + 2 - 1) * (4 * g + 3) < 13 * (4 * g ^ 2 - 1) + 1 := by
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  have h3 : 4 * g + 2 - 1 = 4 * g + 1 := by omega
  rw [h3]
  zify [h2]
  nlinarith

private theorem aux_lem_28106 (hu : IsUnit (small g : R)) : IsUnit (((4 * g + 2 : ℕ)) : R) := by
  have hd : 4 * g + 2 ∣ small g := Nat.dvd_factorial (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hu

theorem aux_lem_18870 {C : AuxStruct209 R g} (hC : C.AuxNs91) {a : ℕ} (ha : 2 * g ≤ a) (b : Fin a → R) : AuxNs2916 a (C.aux_sym_262 b) := by
  unfold AuxStruct209.aux_sym_262
  refine of_laurent_coeff_lem_2 (LaurentSubmoduleNs5.aux_lem_29748 hC ha) fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun h _ => by rw [HahnSeries.coeff_smul, coeff_eq_zero_lem_45 hC ha h.2 n hn, smul_zero]

theorem mvpoly_aeval_lem_15 (aux_sym_5120 : auxDef_6098) {C : AuxStruct209 R g} (hC : C.AuxNs91) (hg : 0 < g) {t : R}
    (ht : ((2 * g : ℕ) : R) * t = 1) (F₁ : MvPolynomial (Fin 2) R)
    (hF₁ : mvpolyLaurentCoeffDef (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁) :
    AuxNs2916 (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) := by
  obtain ⟨-, aux_sym_3246⟩ := aux_sym_5120 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_lem_4 g) (LaurentSubmoduleNs5.aux_lem_29748 hC le_rfl) (LaurentSubmoduleNs5.aux_lem_29748 hC (by omega))
  have := (aux_sym_3246 F₁ hF₁).2.1 t ht
  rwa [aux_eq_lem_2769 hg] at this

theorem mvpoly_aeval_of_laurent_lem_4 (aux_sym_5120 : auxDef_6098) {C : AuxStruct209 R g} (hC : C.AuxNs91) (hg : 0 < g)
    (hu : IsUnit (small g : R)) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (F₂ : MvPolynomial (Fin 2) R)
    (hF₂ : mvpolyLaurentCoeffDef (4 * g + 2) (4 * g + 3) (C.aux_sym_262 fun h => (b h : R)) (C.aux_sym_262 fun h => (b' h : R)) F₂)
    {y : R⸨X⸩} (hy : AuxNs2916 (4 * g ^ 2 - 1) y) :
    AuxNs2916 (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.aux_sym_262 fun h => (b h : R), C.aux_sym_262 fun h => (b' h : R)] (pderiv 1 F₂) +
      y * C.f (12 * (4 * g ^ 2 - 1) + 1)) := by
  obtain ⟨-, aux_sym_3246⟩ := aux_sym_5120 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_lem_9 g)
    (aux_lem_18870 hC (by omega) fun h => (b h : R)) (aux_lem_18870 hC (by omega) fun h => (b' h : R))
  have h4 := aux_lem_28106 hu
  have hm := (aux_sym_3246 F₂ hF₂).2.1 (↑h4.unit⁻¹ : R) h4.mul_val_inv
  set A := aeval ![C.aux_sym_262 fun h => (b h : R), C.aux_sym_262 fun h => (b' h : R)] (pderiv 1 F₂)
  have hlt := aux_lt_lem_875 hg
  have hA : ∀ n ≤ -((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ), A.coeff n = 0 := by
    intro n hn
    have hA' : A = ((4 * g + 2 : ℕ) : R) • ((↑h4.unit⁻¹ : R) • A) := by rw [smul_smul, h4.mul_val_inv, one_smul]
    have hc : (((4 * g + 2 - 1) * (4 * g + 3) : ℕ) : ℤ) < ((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [hA', HahnSeries.coeff_smul, hm.2 n (by omega), smul_zero]
  have hM : 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 := by
    have : 4 ≤ 4 * g ^ 2 := by nlinarith
    have : g ≤ g ^ 2 := by nlinarith
    omega
  have aux_sym_8200 := LaurentSubmoduleNs5.of_laurent_lem_22 hy (LaurentSubmoduleNs5.aux_lem_29748 hC hM)
  rw [show 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 by ring] at aux_sym_8200
  rw [add_comm A]
  exact of_laurent_coeff_lem_2 aux_sym_8200 hA

theorem aux_exists_lem_445 (aux_sym_5120 : auxDef_6098) {C : AuxStruct209 R g} (hC : C.AuxNs91) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) :
    ∃ d, C.mvpolyLaurentCoeffDef_3 t b b' d := by
  obtain ⟨⟨F₁, hF₁, -⟩, -⟩ := aux_sym_5120 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_lem_4 g) (LaurentSubmoduleNs5.aux_lem_29748 hC le_rfl) (LaurentSubmoduleNs5.aux_lem_29748 hC (by omega))
  have hy := mvpoly_aeval_lem_15 aux_sym_5120 hC hg ht F₁ hF₁
  obtain ⟨⟨F₂, hF₂, -⟩, -⟩ := aux_sym_5120 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_lem_9 g)
    (aux_lem_18870 hC (by omega) fun h => (b h : R)) (aux_lem_18870 hC (by omega) fun h => (b' h : R))
  have hw := mvpoly_aeval_of_laurent_lem_4 aux_sym_5120 hC hg hu b b' F₂ hF₂ hy
  obtain ⟨⟨F₃, h_step_9912, -⟩, -⟩ := aux_sym_5120 R _ _ _ _ (aux_lt_lem_334 hg) (by omega) (coprime_lem_15 _) hy hw
  exact ⟨F₃.coeff 0, F₁, F₂, F₃, _, hF₁, hF₂, rfl, h_step_9912, rfl⟩

theorem aux_eq_lem_5757 (aux_sym_5120 : auxDef_6098) {C : AuxStruct209 R g} (hC : C.AuxNs91) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d d' : R}
    (hd : C.mvpolyLaurentCoeffDef_3 t b b' d) (hd' : C.mvpolyLaurentCoeffDef_3 t b b' d') : d = d' := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  obtain ⟨F₁', F₂', F₃', y', h₁', h₂', rfl, h₃', rfl⟩ := hd'
  obtain ⟨h_step_4256, -⟩ := aux_sym_5120 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprime_lem_4 g) (LaurentSubmoduleNs5.aux_lem_29748 hC le_rfl) (LaurentSubmoduleNs5.aux_lem_29748 hC (by omega))
  obtain rfl := h_step_4256.unique h₁' h₁
  obtain ⟨h_step_48814, -⟩ := aux_sym_5120 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_lem_9 g)
    (aux_lem_18870 hC (by omega) fun h => (b h : R)) (aux_lem_18870 hC (by omega) fun h => (b' h : R))
  obtain rfl := h_step_48814.unique h₂' h₂
  have hy := mvpoly_aeval_lem_15 aux_sym_5120 hC hg ht F₁' h₁
  obtain ⟨h_step_39410, -⟩ := aux_sym_5120 R _ _ _ _ (aux_lt_lem_334 hg) (by omega) (coprime_lem_15 _) hy
    (mvpoly_aeval_of_laurent_lem_4 aux_sym_5120 hC hg hu b b' F₂' h₂ hy)
  rw [h_step_39410.unique h₃ h₃']

theorem of_ring_hom_lem_55 (aux_sym_5120 : auxDef_6098) {C : AuxStruct209 R g} (hC : C.AuxNs91) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R}
    (hd : C.mvpolyLaurentCoeffDef_3 t b b' d) {R' : Type} [CommRing R'] (ρ : R →+* R') : (C.map ρ).mvpolyLaurentCoeffDef_3 (ρ t) b b' (ρ d) := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  have hm₁ := LaurentSubmoduleNs5.aux_lem_29748 hC (j := 2 * g) le_rfl
  have hm₂ := LaurentSubmoduleNs5.aux_lem_29748 hC (j := 2 * g + 1) (by omega)
  have hb := aux_lem_18870 hC (show 2 * g ≤ 4 * g + 2 by omega) fun h => (b h : R)
  have hb' := aux_lem_18870 hC (show 2 * g ≤ 4 * g + 3 by omega) fun h => (b' h : R)
  obtain ⟨-, h_step_17466⟩ := aux_sym_5120 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) (coprime_lem_4 g) hm₁ hm₂
  obtain ⟨-, h_step_34389⟩ := aux_sym_5120 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprime_lem_9 g) hb hb'
  have hy := mvpoly_aeval_lem_15 aux_sym_5120 hC hg ht F₁ h₁
  have hw := mvpoly_aeval_of_laurent_lem_4 aux_sym_5120 hC hg hu b b' F₂ h₂ hy
  obtain ⟨-, h_step_50555⟩ := aux_sym_5120 R _ _ _ _ (aux_lt_lem_334 hg) (by omega) (coprime_lem_15 _) hy hw
  have aux_sym_875 : ∀ {a : ℕ} (c : Fin a → ℕ), (C.map ρ).aux_sym_262 (fun h => (c h : R')) = (C.aux_sym_262 fun h => (c h : R)).map ρ := by
    intro a c
    rw [← BaseChange.eq_of_laurent_ring_hom_lem_2]
    simp only [AuxStruct209.aux_sym_262, map_add, map_sum, BaseChange.eq_of_laurent_ring_hom_lem_2, BaseChange.aux_eq_lem_256, map_natCast]
    rfl
  have hf : ∀ j, (C.map ρ).f j = (C.f j).map ρ := fun _ => rfl
  have h_step_42552 : ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) =
      (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)).map ρ := by
    rw [BaseChange.aux_eq_lem_256, DerivationMvpolyNs17.mvpoly_aeval_eq_of_ring_hom_lem_10, pderiv_map]
    rfl
  have h_step_52580 : aeval ![(C.map ρ).aux_sym_262 fun h => (b h : R'), (C.map ρ).aux_sym_262 fun h => (b' h : R')] (pderiv 1 (map ρ F₂)) +
      ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) *
        (C.map ρ).f (12 * (4 * g ^ 2 - 1) + 1) =
      (aeval ![C.aux_sym_262 fun h => (b h : R), C.aux_sym_262 fun h => (b' h : R)] (pderiv 1 F₂) +
        t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)).map ρ := by
    rw [h_step_42552, aux_sym_875, aux_sym_875, hf]
    simp only [← BaseChange.eq_of_laurent_ring_hom_lem_2, map_add, map_mul]
    congr 1
    rw [show ∀ (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩), BaseChange.aux_sym_367 ρ (aeval ![y, z] P) =
      aeval ![y.map ρ, z.map ρ] (map ρ P) from fun P y z => DerivationMvpolyNs17.mvpoly_aeval_eq_of_ring_hom_lem_10 ρ P y z, pderiv_map]
    rfl
  refine ⟨map ρ F₁, map ρ F₂, map ρ F₃, _, ?_, ?_, rfl, ?_, (coeff_map ρ F₃ 0).symm⟩
  · exact (h_step_17466 F₁ h₁).1 R' ρ _ _ (of_laurent_ring_hom_lem_7 ρ hm₁) (of_laurent_ring_hom_lem_7 ρ hm₂) fun _ _ => ⟨rfl, rfl⟩
  · rw [aux_sym_875, aux_sym_875]
    exact (h_step_34389 F₂ h₂).1 R' ρ _ _ (of_laurent_ring_hom_lem_7 ρ hb) (of_laurent_ring_hom_lem_7 ρ hb') fun _ _ => ⟨rfl, rfl⟩
  · rw [h_step_52580, h_step_42552]
    exact (h_step_50555 F₃ h₃).1 R' ρ _ _ (of_laurent_ring_hom_lem_7 ρ hy) (of_laurent_ring_hom_lem_7 ρ hw) fun _ _ => ⟨rfl, rfl⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93.MvpolyLaurentNs16
