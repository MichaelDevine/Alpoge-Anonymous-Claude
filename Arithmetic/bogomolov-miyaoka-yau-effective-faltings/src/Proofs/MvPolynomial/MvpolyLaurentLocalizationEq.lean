import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
open HahnSeries (single)

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem eq_of_ring_hom_lem_452 (C : AuxStruct209 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [AuxStruct209.map]
  congr 1

private theorem eq_of_ring_hom_lem_154 (n : ℤ) (ρ : R →+* R') : (single n (1 : R)).map ρ = single n 1 := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeff_sum_eq_lem_2 (C : AuxStruct209 R g) {a : ℕ} (b : Fin a → R) (n : ℤ) :
    (C.aux_sym_262 b).coeff n = (C.f a).coeff n + ∑ h, b h * (C.f h).coeff n := by
  simp [AuxStruct209.aux_sym_262, HahnSeries.coeff_sum, HahnSeries.coeff_smul]

private theorem eq_of_ring_hom_lem_264 (C : AuxStruct209 R g) {a : ℕ} (b : Fin a → R) (ρ : R →+* R') :
    (C.map ρ).aux_sym_262 (ρ ∘ b) = (C.aux_sym_262 b).map ρ := by
  ext n
  simp [coeff_sum_eq_lem_2, AuxStruct209.map, map_sum]

private theorem eq_of_laurent_ring_hom_lem_10 (C : AuxStruct209 R g) (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (ρ : R →+* R')
    (S : Finset ℕ) (h : ∀ y, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).laurentMatrixDetDef Φ' S = ρ (C.laurentMatrixDetDef Φ S) := by
  simp only [AuxStruct209.laurentMatrixDetDef, RingHom.map_det]
  congr 1
  ext a b
  simp [AuxStruct209.map, h]

private theorem of_ring_hom_lem_222 (C : AuxStruct209 R g) (ρ : R →+* R') (h : ℕ) : (C.map ρ).aux_decl_124 h = ρ (C.aux_decl_124 h) := by
  simp [AuxStruct209.aux_decl_124, AuxStruct209.map, AuxStruct209.top]

private theorem aux_lem_18870 (C : AuxStruct209 R g) (hC : C.AuxNs91) (hm : AuxNs2916 (2 * g) (C.f (2 * g)))
    (b : Fin (2 * g) → R) : AuxNs2916 (2 * g) (C.aux_sym_262 b) := by
  have hz : ∀ (h : Fin (2 * g)) (n : ℤ), n ≤ -(2 * g : ℕ) → (C.f h).coeff n = 0 := by
    intro h n hn
    by_cases hh : h.1 ∈ C.aux_sym_7455
    · simp [hC.zero _ hh]
    · have hi : (-n).toNat ∉ C.aux_sym_7455 := fun hi => by have := (hC.range _ hi).2; omega
      have e : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      rw [e, hC.aux_sym_8234 h.1 hh _ hi]
      exact ite_eq_right_iff.mpr fun h' => absurd h'    (by omega)
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_sum_eq_lem_2, hm.1, Finset.sum_eq_zero fun h _ => by rw [hz h _ le_rfl, mul_zero], add_zero]
  · rw [coeff_sum_eq_lem_2, hm.2 n hn, Finset.sum_eq_zero fun h _ => by rw [hz h _ hn.le, mul_zero], add_zero]

private theorem aux_lem_21159 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private theorem aux_iff_lem_1112 (p : ℕ → Prop) :
    (∀ i : Fin (4 * g), p i.1) ↔ (∀ h < 2 * g, p h) ∧ ∀ h < 2 * g, p (h + 2 * g) := by
  refine ⟨fun H => ⟨fun h hh => H ⟨h, by omega⟩, fun h hh => H ⟨h + 2 * g, by omega⟩⟩, fun H i => ?_⟩
  by_cases hi : i.1 < 2 * g
  · exact H.1 _ hi
  · have := H.2 (i.1 - 2 * g) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

private theorem of_ring_hom_lem_172 (hs : IsUnit (small g : R)) (ρ : R →+* R') : IsUnit (small g : R') := by
  simpa using hs.map ρ

private theorem laurent_alg_hom_eq_of_ring_hom_lem_3 (hc : auxDef_12298) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : auxDef_8378 1 Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, auxDef_8378 1 Φ' ∧ ∀ y, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h1, h2⟩ := (((hc R).2 1).2 Φ hΦ).2.2.1 R' ρ
  exact ⟨Φ', by simpa using h1, h2⟩

theorem aux_lem_2946 : auxDef_10645 := by
  intro hs aux_sym_8119 R _ g C S hg aux_sym_4595 hC
  classical
  have hB := hs.aux_sym_9134
  by_cases hS : auxDef_2399 g S
  swap
  · refine ⟨0, 0, fun R' _ _ ρ b => ⟨fun ⟨C', hC'⟩ => absurd ?_ hS, fun h => absurd h.1 (by simp)⟩⟩
    obtain ⟨-, aux_sym_6589, h_step_2469, -⟩ := hC'.1
    rw [← h_step_2469]
    exact ⟨aux_sym_6589.card, aux_sym_6589.range⟩
  have h_step_16576 : ∀ {T : Type} [CommRing T] (D : AuxStruct209 T g), D.AuxNs91 → AuxNs2916 (2 * g) (D.f (2 * g)) :=
    fun D hD => (hB _ g D hD).2.1 _ le_rfl
  let A := MvPolynomial (Fin (2 * g)) R
  let ι : R →+* A := MvPolynomial.C
  let CA := C.map ι
  have hCA : CA.AuxNs91 := ((hB R g C hC).2.2.2.2.2.1 A ι).1
  let b' : Fin (2 * g) → A := fun h => if h.1 ∈ C.aux_sym_7455 then 0 else MvPolynomial.X h
  obtain ⟨Φ, ⟨h_step_7858, h_step_23270⟩, -⟩ := hs.root A (2 * g) (CA.aux_sym_262 b') (by omega)
    (aux_lem_21159 hg (of_ring_hom_lem_172 aux_sym_4595 ι)) (aux_lem_18870 CA hCA (h_step_16576 CA hCA) b')
  let m0 := CA.laurentMatrixDetDef Φ S
  let L := Localization.Away m0
  let κ : A →+* L := algebraMap A L
  let aux_sym_5538 := CA.map κ
  have aux_sym_7773 : aux_sym_5538.AuxNs91 := ((hB A g CA hCA).2.2.2.2.2.1 L κ).1
  obtain ⟨h_step_31058, h_step_35929, h_step_33399⟩ := laurent_alg_hom_eq_of_ring_hom_lem_3 hs.aux_sym_7914 h_step_7858 κ
  have h_step_49257 : IsUnit (aux_sym_5538.laurentMatrixDetDef h_step_31058 S) := by
    rw [eq_of_laurent_ring_hom_lem_10 CA Φ h_step_31058 κ S h_step_33399]
    exact IsLocalization.Away.algebraMap_isUnit m0
  obtain ⟨C', h_step_23189, h_step_25089, h_step_49478⟩ := (hs.move L g aux_sym_5538 1 h_step_31058 S aux_sym_7773 h_step_35929 hS).1 h_step_49257
  have h_step_33749 : aux_sym_5538.finsetDef_398 S (κ ∘ b') C' := by
    refine ⟨fun h hh => ?_, h_step_23189, h_step_25089, h_step_31058, h_step_49478, ?_⟩
    · have hh' : h.1 ∈ C.aux_sym_7455 := hh
      simp [b', hh']
    · rw [eq_of_ring_hom_lem_264 CA b' κ, h_step_33399, h_step_23270, eq_of_ring_hom_lem_154]
  have aux_sym_9614 := (aux_sym_8119 L g aux_sym_5538 hg (of_ring_hom_lem_172 aux_sym_4595 (κ.comp ι)) aux_sym_7773).1 S _ C' h_step_33749
  let num : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.1
  let den : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.2
  have hnum : ∀ z, z * κ (den z) = κ (num z) := fun z =>
    (IsLocalization.surj (Submonoid.powers m0) z).choose_spec
  have hden : ∀ z, ∃ k : ℕ, den z = m0 ^ k := fun z => by
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (IsLocalization.surj (Submonoid.powers m0) z).choose.2.2
    exact ⟨k, hk.symm⟩
  let Q : ℕ → A := fun n => if hn : n < 2 * g then (if n ∈ C.aux_sym_7455 then MvPolynomial.X ⟨n, hn⟩ else 0)
    else if n - 2 * g ∉ S then num (C'.aux_decl_124 (n - 2 * g)) else 0
  refine ⟨fun i => Q i.1, m0 * num C'.aux_sym_211, fun R' _ _ ρ b => ?_⟩
  let aux_sym_2052 : A →+* R' := MvPolynomial.eval₂Hom ρ b
  have h_step_34480 : C.map ρ = CA.map aux_sym_2052 := by
    rw [eq_of_ring_hom_lem_452, MvPolynomial.eval₂Hom_comp_C]
  have aux_sym_398 : ∀ p : A, p.eval₂ ρ b = aux_sym_2052 p := fun p => rfl
  have hX : ∀ h, aux_sym_2052 (MvPolynomial.X h) = b h := fun h => MvPolynomial.eval₂_X ρ b h
  simp only [aux_sym_398]
  have hP : (∀ i : Fin (4 * g), aux_sym_2052 (Q i.1) = 0) ↔ (∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → b h = 0) ∧
      ∀ h < 2 * g, h ∉ S → aux_sym_2052 (num (C'.aux_decl_124 h)) = 0 := by
    rw [aux_iff_lem_1112 (g := g) (fun n => aux_sym_2052 (Q n) = 0)]
    refine and_congr ⟨fun H h hh => ?_, fun H h hh => ?_⟩ (forall₂_congr fun h hh => ?_)
    · simpa [Q, hX, h.2, hh] using H h.1 h.2
    · by_cases hg' : h ∈ C.aux_sym_7455
      · simpa [Q, hX, hh, hg'] using H ⟨h, hh⟩ hg'
      · simp [Q, hh, hg']
    · have hn : ¬ (h + 2 * g < 2 * g) := by omega
      by_cases hh' : h ∈ S <;> simp [Q, hn, hh']
  have hb' : (∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → b h = 0) → aux_sym_2052 ∘ b' = b := fun H => funext fun h => by
    by_cases hh : h.1 ∈ C.aux_sym_7455 <;> simp [b', hX, hh, H]
  have key : ∀ ψ : L →+* R', ψ.comp κ = aux_sym_2052 → (∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → b h = 0) →
      (C.map ρ).finsetDef_398 S b (C'.map ψ) := by
    intro ψ hψ H
    have h1 := aux_sym_9614.2.2 R' ψ
    have e1 : aux_sym_5538.map ψ = C.map ρ := by
      rw [h_step_34480, ← hψ]
      exact eq_of_ring_hom_lem_452 CA κ ψ
    have e2 : ψ ∘ (κ ∘ b') = b := by
      rw [← Function.comp_assoc, ← RingHom.coe_comp, hψ, hb' H]
    rwa [e1, e2] at h1
  have lift : IsUnit (aux_sym_2052 m0) → ∃ ψ : L →+* R', ψ.comp κ = aux_sym_2052 := fun hu =>
    ⟨IsLocalization.Away.lift (S := L) m0 hu, IsLocalization.Away.lift_comp m0 hu⟩
  have h_step_17789 : ∀ ψ : L →+* R', ψ.comp κ = aux_sym_2052 → ∀ z, ψ z * aux_sym_2052 (den z) = aux_sym_2052 (num z) := by
    intro ψ hψ z
    have := congrArg ψ (hnum z)
    rwa [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at this
  have h_step_4120 : IsUnit (aux_sym_2052 m0) → ∀ z, IsUnit (aux_sym_2052 (den z)) := fun hu z => by
    obtain ⟨k, hk⟩ := hden z
    rw [hk, map_pow]
    exact hu.pow k
  have h_step_4656 : ∀ ψ : L →+* R', (C'.map ψ).aux_sym_211 = ψ C'.aux_sym_211 := fun ψ =>
    ((hB L g C' h_step_23189).2.2.2.2.2.1 R' ψ).2.1
  have h_step_26686 : ∀ (ψ : L →+* R') (h : ℕ), h ∉ (C'.map ψ).aux_sym_7455 ↔ h ∉ S := fun ψ h => by
    change h ∉ C'.aux_sym_7455 ↔ _
    rw [h_step_25089]
  rw [map_mul, IsUnit.mul_iff, hP]
  constructor
  · rintro ⟨C'', h_step_2799⟩
    have H : ∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → b h = 0 := h_step_2799.1.1
    obtain ⟨-, hv'', hS'', h_step_3463, hi'', h_step_23510⟩ := h_step_2799.1
    obtain ⟨h_step_13866, h_step_9251, h_step_6692⟩ := laurent_alg_hom_eq_of_ring_hom_lem_3 hs.aux_sym_7914 h_step_7858 aux_sym_2052
    have aux_sym_875 : (C.map ρ).aux_sym_262 b = (CA.aux_sym_262 b').map aux_sym_2052 := by
      rw [← eq_of_ring_hom_lem_264, hb' H, ← h_step_34480]
    have h_step_53447 : (C.map ρ).AuxNs91 := ((hB R g C hC).2.2.2.2.2.1 R' ρ).1
    have heq : h_step_13866 = h_step_3463 := (hs.root R' (2 * g) ((C.map ρ).aux_sym_262 b) (by omega)
      (aux_lem_21159 hg (of_ring_hom_lem_172 aux_sym_4595 ρ)) (aux_lem_18870 _ h_step_53447 (h_step_16576 _ h_step_53447) b)).unique
      ⟨h_step_9251, by rw [aux_sym_875, h_step_6692, h_step_23270, eq_of_ring_hom_lem_154]⟩ ⟨hi''.1, h_step_23510⟩
    have hu : IsUnit (aux_sym_2052 m0) := by
      rw [← eq_of_laurent_ring_hom_lem_10 CA Φ h_step_13866 aux_sym_2052 S h_step_6692, ← h_step_34480, heq]
      exact (hs.move R' g (C.map ρ) 1 h_step_3463 S h_step_53447 hi''.1 hS).2 ⟨C'', hv'', hS'', hi''⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    have hC'' : C'' = C'.map ψ :=
      ((aux_sym_8119 R' g (C.map ρ) hg (of_ring_hom_lem_172 aux_sym_4595 ρ) h_step_53447).1 S b _ (key ψ hψ H)).2.1 C'' h_step_2799.1
    subst hC''
    obtain ⟨-, hN, aux_sym_5952⟩ := h_step_2799
    refine ⟨⟨hu, ?_⟩, H, fun h hh hS' => ?_⟩
    · rw [← h_step_17789 ψ hψ, ← h_step_4656]
      exact aux_sym_5952.mul (h_step_4120 hu _)
    · have := hN.2 h hh ((h_step_26686 ψ h).2 hS')
      change (C'.map ψ).aux_decl_124 h = 0 at this
      rw [of_ring_hom_lem_222] at this
      rw [← h_step_17789 ψ hψ, this, zero_mul]
  · rintro ⟨⟨hu, aux_sym_5952⟩, H, hE⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    refine ⟨C'.map ψ, key ψ hψ H, ⟨?_, fun h hh hS' => ?_⟩, ?_⟩
    · change (C'.f (2 * g)).map ψ = _
      rw [aux_sym_9614.1, eq_of_ring_hom_lem_154]
    · change (C'.map ψ).aux_decl_124 h = 0
      rw [of_ring_hom_lem_222]
      have := hE h hh ((h_step_26686 ψ h).1 hS')
      rw [← h_step_17789 ψ hψ] at this
      exact (h_step_4120 hu _).mul_left_eq_zero.mp this
    · rw [h_step_4656]
      rw [← h_step_17789 ψ hψ] at aux_sym_5952
      exact isUnit_of_mul_isUnit_left aux_sym_5952

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
