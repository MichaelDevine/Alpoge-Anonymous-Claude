import Proofs.General.AuxLemmas707
import Proofs.MvPolynomial.MvpolyLaurentSubmodule

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93

open AuxNs204 DerivationMvpolyNs17 AuxNs3687 MvpolyLaurentNs12

variable {L : Type} [Field L] {g : ℕ}

private theorem aeval_mem_of_mvpoly_lem_29 {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (A : Subalgebra S T)
    {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) S) : MvPolynomial.aeval ![y, z] Q ∈ A := by
  have h : MvPolynomial.aeval ![y, z] Q ∈ Algebra.adjoin S (Set.range ![y, z]) := by
    rw [← MvPolynomial.aeval_range]
    exact ⟨Q, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hz

private theorem mvpoly_aeval_of_alg_hom_lem_2 {T : Type} [CommRing T] [Algebra L T] (A : Subalgebra L T)
    (χ : A →ₐ[L] L) {y z : T} (hy : y ∈ A) (hz : z ∈ A) (Q : MvPolynomial (Fin 2) L) :
    χ ⟨MvPolynomial.aeval ![y, z] Q, aeval_mem_of_mvpoly_lem_29 A hy hz Q⟩ =
      MvPolynomial.eval ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] Q := by
  have h1 : (⟨MvPolynomial.aeval ![y, z] Q, aeval_mem_of_mvpoly_lem_29 A hy hz Q⟩ : A) =
      MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q := by
    apply Subtype.ext
    change MvPolynomial.aeval ![y, z] Q = A.val (MvPolynomial.aeval ![(⟨y, hy⟩ : A), ⟨z, hz⟩] Q)
    have aux_sym_6589 : (fun i => A.val (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [MvPolynomial.comp_aeval_apply, aux_sym_6589]
  have aux_sym_6589 : (fun i => χ (![(⟨y, hy⟩ : A), ⟨z, hz⟩] i)) = ![χ ⟨y, hy⟩, χ ⟨z, hz⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, MvPolynomial.comp_aeval_apply, aux_sym_6589]
  rfl

private theorem aux_sym_4011 {R : Type} [CommRing R] (C : AuxStruct209 R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem aux_mem_lem_189 {R : Type} [CommRing R] (C : AuxStruct209 R g) {a : ℕ} (b : Fin a → R) : C.aux_sym_262 b ∈ C.ring :=
  C.ring.add_mem (aux_sym_4011 C _) (C.ring.sum_mem fun _ _ => mem_of_laurent_subalgebra_lem_7 _ _ (aux_sym_4011 C _))

private theorem aux_lem_18870 {R : Type} [CommRing R] {C : AuxStruct209 R g} (hC : C.AuxNs91) {a : ℕ} (ha : 2 * g ≤ a)
    (b : Fin a → R) : AuxNs2916 a (C.aux_sym_262 b) := by
  have key : ∀ n ≤ -(a : ℤ), (∑ h, b h • C.f h).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
    have := h.2
    rw [HahnSeries.coeff_smul, LaurentSubmoduleNs5.coeff_eq_lem_34 hC (LaurentSubmoduleNs5.aux_lem_3467 hC (by omega))]
    split_ifs with h'
    · omega
    · rw [smul_zero]
  have hf := LaurentSubmoduleNs5.aux_lem_29748 hC ha
  refine ⟨?_, fun n hn => ?_⟩
  · rw [AuxStruct209.aux_sym_262, HahnSeries.coeff_add, hf.1, key _ le_rfl, add_zero]
  · rw [AuxStruct209.aux_sym_262, HahnSeries.coeff_add, hf.2 n hn, key _ hn.le, add_zero]

private theorem sum_eq_lem_33 (C : AuxStruct209 L g) {a : ℕ} (b : Fin a → L) :
    (⟨C.aux_sym_262 b, aux_mem_lem_189 C b⟩ : C.ring) = auxDef_3831 C a + ∑ j, b j • auxDef_3831 C j := by
  apply Subtype.ext
  simp only [AuxStruct209.aux_sym_262, auxDef_3831, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AuxNs3968.laurent_alg_hom_eq_lem_5]
  exact (Algebra.smul_def _ _).symm

private theorem of_mvpoly_laurent_lem_7 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : auxDef_10224 a b y z F) : mvpolyLaurentCoeffDef a b y z F :=
  ⟨h.2, fun i j => by rw [h.1, HahnSeries.coeff_zero]⟩

private theorem of_mvpoly_laurent_lem_3 (hS : AuxNs347) (h_step_34467 : auxDef_6098) {C : AuxStruct209 L g} (hC : C.AuxNs91)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : L⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z)
    (h_step_32025 : y ∈ C.ring) (hzC : z ∈ C.ring) {F : MvPolynomial (Fin 2) L} (hF : mvpolyLaurentCoeffDef a b y z F) :
    auxDef_10224 a b y z F := by
  obtain ⟨G, hG⟩ := (hS.relation L a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC h_step_32025 hzC
  rwa [(h_step_34467 L a b y z ha hb hab hy hz).1.unique hF (of_mvpoly_laurent_lem_7 hG)]

private theorem of_laurent_coeff_lem_5 {R : Type} [CommRing R] {P q r : ℕ} {w y f : R⸨X⸩}
    (hw : ∀ n < -(P : ℤ), w.coeff n = 0) (hy : AuxNs2916 q y) (hf : AuxNs2916 r f) (hP : P < q + r) :
    AuxNs2916 (q + r) (w + y * f) := by
  have hm := LaurentSubmoduleNs5.of_laurent_lem_22 hy hf
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hm.1, hw _ (by push_cast; omega), zero_add]
  · rw [HahnSeries.coeff_add, hm.2 n hn, hw _ (by omega), zero_add]

private theorem aux_lem_41 [IsAlgClosed L] (hSR : AuxNs1551) {C : AuxStruct209 L g} (hC : C.AuxNs91)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) {y z : C.ring} (hy : AuxNs2916 a y.1)
    (hz : AuxNs2916 b z.1) {F : MvPolynomial (Fin 2) L} (hF : auxDef_10224 a b y.1 z.1 F) (χ : C.ring →ₐ[L] L)
    (h : MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0) :
    ∃ y₀ ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2 :=
  ⟨_, by simp [RingHom.mem_ker], (((hSR L g a b C y z F hC ha hb hab hy hz hF).2 χ).1 h).2⟩

private theorem ideal_ring_hom_le_lem_3 {C : AuxStruct209 L g} (χ : C.ring →ₐ[L] L) {y₀ : C.ring} (hy₀ : y₀ ∈ RingHom.ker χ)
    (aux_sym_5181 : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) (c : ℕ → L)
    (hc : ∀ j, auxDef_3831 C j - algebraMap L C.ring (χ (auxDef_3831 C j)) - algebraMap L C.ring (c j) * y₀ ∈
      RingHom.ker χ ^ 2)
    {a : ℕ} (τ : Fin a → L) (hk : c a + ∑ j : Fin a, c j * τ j ≠ 0) :
    RingHom.ker χ ≤ Ideal.span {(auxDef_3831 C a + ∑ j, τ j • auxDef_3831 C j) -
      algebraMap L C.ring (χ (auxDef_3831 C a + ∑ j, τ j • auxDef_3831 C j))} ⊔ RingHom.ker χ ^ 2 := by
  refine ideal_ring_hom_le_of_alg_hom_lem χ hy₀ aux_sym_5181 hk ?_
  set e : ℕ → C.ring := fun j => auxDef_3831 C j - algebraMap L C.ring (χ (auxDef_3831 C j)) with he
  have hs : ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) =
      ∑ j : Fin a, τ j • auxDef_3831 C j - algebraMap L C.ring (∑ j : Fin a, τ j * χ (auxDef_3831 C j)) -
        algebraMap L C.ring (∑ j : Fin a, c j * τ j) * y₀ := by
    rw [map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [he, Algebra.smul_def, map_mul]
    ring
  have aux_sym_6589 : χ (auxDef_3831 C a + ∑ j, τ j • auxDef_3831 C j) =
      χ (auxDef_3831 C a) + ∑ j : Fin a, τ j * χ (auxDef_3831 C j) := by
    simp [map_sum]
  have key : (auxDef_3831 C a + ∑ j, τ j • auxDef_3831 C j) -
      algebraMap L C.ring (χ (auxDef_3831 C a + ∑ j, τ j • auxDef_3831 C j)) -
        algebraMap L C.ring (c a + ∑ j : Fin a, c j * τ j) * y₀ =
      (e a - algebraMap L C.ring (c a) * y₀) +
        ∑ j : Fin a, algebraMap L C.ring (τ j) * (e j - algebraMap L C.ring (c j) * y₀) := by
    rw [hs, aux_sym_6589]
    simp only [he, map_add]
    ring
  rw [key]
  exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))

private theorem aux_le_lem_7933 (hg : 0 < g) :
    4 * g ^ 2 - 1 = (2 * g - 1) * (2 * g + 1) ∧ 0 < 4 * g ^ 2 - 1 ∧ 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g + 2 - 1) * (4 * g + 3) < 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) ∧
    4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 ∧
    (4 * g ^ 2 - 1) * (4 * g + 2) ≤ (4 * g + 2) ^ 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hM : 4 * (k + 1) ^ 2 - 1 = 4 * k ^ 2 + 8 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  rw [hM, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 4 * (k + 1) + 2 - 1 = 4 * k + 5 by omega]
  refine ⟨by ring, by omega, by nlinarith, by nlinarith, by ring, ?_⟩
  calc (4 * k ^ 2 + 8 * k + 3) * (4 * (k + 1) + 2) ≤ (4 * (k + 1) + 2) ^ 3 * (4 * (k + 1) + 2) :=
        Nat.mul_le_mul_right _ (by nlinarith)
    _ = (4 * (k + 1) + 2) ^ 4 := by ring

theorem aux_lem_10014 : auxDef_5031 := by
  intro h_step_44210 h_step_34467 L _ _ g C t hg h_step_41736 ht hC
  classical
  have hS := h_step_44210.aux_sym_10313
  have hSR := h_step_44210.aux_sym_10260
  obtain ⟨h1, h2, h3⟩ := (h_step_44210.aux_sym_3412 g).1 L C hC
  obtain ⟨h_step_43725, aux_sym_7333, hK, hlt, hsum, hMN⟩ := aux_le_lem_7933 hg
  set M := 4 * g ^ 2 - 1 with h_step_20107
  set K := 12 * M + 1 with h_step_23840
  set N := (4 * g + 2) ^ 4 with h_step_50861
  have aux_sym_8036 : ∀ k : ℕ, 0 < k → k ≤ N → (k : L) ≠ 0 := by
    intro k hk h_step_47642 h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk h_step_47642
    apply h_step_41736
    rw [small, hc, Nat.cast_mul, h0, zero_mul]
  have h_step_10567 : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      apply aux_sym_8036 (j - i) (by omega) (by omega)
      rw [Nat.cast_sub hij.le, heq, sub_self]
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have h_step_48693 : 4 * g + 2 ≤ N := Nat.le_self_pow (by norm_num) _
  have h_step_27883 : M ≤ N := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hMN
  have hu2 : IsUnit ((4 * g + 2 : ℕ) : L) := (aux_sym_8036 _ (by omega) h_step_48693).isUnit
  have h_step_50276 : (2 * g).Coprime (2 * g + 1) := by simp
  have h_step_53324 : (4 * g + 2).Coprime (4 * g + 3) := by
    rw [show 4 * g + 3 = 4 * g + 2 + 1 by ring]
    simp
  have h_step_40510 : M.Coprime (13 * M + 1) := by simp
  have h_step_40752 : AuxNs2916 (2 * g) (C.f (2 * g)) := LaurentSubmoduleNs5.aux_lem_29748 hC le_rfl
  have aux_sym_1266 : AuxNs2916 (2 * g + 1) (C.f (2 * g + 1)) := LaurentSubmoduleNs5.aux_lem_29748 hC (by omega)
  have hfK : AuxNs2916 K (C.f K) := LaurentSubmoduleNs5.aux_lem_29748 hC hK
  have h_step_28654 : ∀ F₁, mvpolyLaurentCoeffDef (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      AuxNs2916 M (t • MvPolynomial.aeval ![C.f (2 * g), C.f (2 * g + 1)] (MvPolynomial.pderiv 1 F₁)) := by
    intro F₁ hF₁
    rw [h_step_43725]
    exact ((h_step_34467 L _ _ _ _ (by omega) (by omega) h_step_50276 h_step_40752 aux_sym_1266).2 F₁ hF₁).2.1 t ht
  have h_step_51707 : ∀ (b : Fin (4 * g + 2) → L) (b' : Fin (4 * g + 3) → L) (F₂ : MvPolynomial (Fin 2) L)
      (y : L⸨X⸩), auxDef_10224 (4 * g + 2) (4 * g + 3) (C.aux_sym_262 b) (C.aux_sym_262 b') F₂ → AuxNs2916 M y →
      AuxNs2916 (13 * M + 1) (MvPolynomial.aeval ![C.aux_sym_262 b, C.aux_sym_262 b'] (MvPolynomial.pderiv 1 F₂) + y * C.f K) := by
    intro b b' F₂ y hF₂ hy
    have hm := mvpoly_aeval_of_laurent_lem (by omega) hu2 (aux_lem_18870 hC (by omega) b)
      (aux_lem_18870 hC (by omega) b') hF₂
    rw [← hsum]
    refine of_laurent_coeff_lem_5 (fun n hn => ?_) hy hfK hlt
    have h0 := hm.2 n hn
    rw [HahnSeries.coeff_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Units.ne_zero _)
  constructor
  swap
  · rintro ⟨b, b', d, -, -, ⟨F₁, F₂, F₃, y, hF₁, hF₂, hy, h_step_9912, h_step_23571⟩, hd⟩
    have h_step_33477 := aux_lem_18870 hC (by omega : 2 * g ≤ 4 * g + 2) fun h => ((b h : ℕ) : L)
    have hZ2 := aux_lem_18870 hC (by omega : 2 * g ≤ 4 * g + 3) fun h => ((b' h : ℕ) : L)
    have hR₁ := of_mvpoly_laurent_lem_3 hS h_step_34467 hC (by omega) (by omega) h_step_50276 h_step_40752 aux_sym_1266 (aux_sym_4011 C _) (aux_sym_4011 C _) hF₁
    have hR₂ := of_mvpoly_laurent_lem_3 hS h_step_34467 hC (by omega) (by omega) h_step_53324 h_step_33477 hZ2 (aux_mem_lem_189 C _)
      (aux_mem_lem_189 C _) hF₂
    have hP1 := aeval_mem_of_mvpoly_lem_29 C.ring (aux_sym_4011 C (2 * g)) (aux_sym_4011 C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    have hW := aeval_mem_of_mvpoly_lem_29 C.ring (aux_mem_lem_189 C fun h => ((b h : ℕ) : L)) (aux_mem_lem_189 C fun h => ((b' h : ℕ) : L))
      (MvPolynomial.pderiv 1 F₂)
    have h_step_32025 : y ∈ C.ring := hy ▸ mem_of_laurent_subalgebra_lem_7 _ t hP1
    have h_step_50446 : AuxNs2916 M y := hy ▸ h_step_28654 F₁ hF₁
    have h_step_9658 := h_step_51707 _ _ F₂ y hR₂ h_step_50446
    have hzC := C.ring.add_mem hW (C.ring.mul_mem h_step_32025 (aux_sym_4011 C K))
    have h_step_44588 := of_mvpoly_laurent_lem_3 hS h_step_34467 hC aux_sym_7333 (by omega) h_step_40510 h_step_50446 h_step_9658 h_step_32025 hzC h_step_9912
    have h_step_46722 := hSR L g M (13 * M + 1) C ⟨y, h_step_32025⟩ ⟨_, hzC⟩ F₃ hC aux_sym_7333 (by omega) h_step_40510 h_step_50446 h_step_9658 h_step_44588
    refine h1.2 fun χ => ?_
    by_cases h_step_12398 : χ ⟨y, h_step_32025⟩ = 0
    · refine aux_lem_41 hSR hC (by omega) (by omega) h_step_53324 (y := ⟨_, aux_mem_lem_189 C _⟩)
        (z := ⟨_, aux_mem_lem_189 C _⟩) h_step_33477 hZ2 hR₂ χ ?_
      rw [← mvpoly_aeval_of_alg_hom_lem_2 C.ring χ (aux_mem_lem_189 C _) (aux_mem_lem_189 C _)]
      intro h0
      apply hd
      rw [h_step_23571]
      refine h_step_46722.1.2 ⟨χ, h_step_12398, ?_⟩
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + ⟨y, h_step_32025⟩ * ⟨C.f K, aux_sym_4011 C K⟩ := rfl
      rw [this, map_add, map_mul, h0, h_step_12398, zero_mul, add_zero]
    · refine aux_lem_41 hSR hC (by omega) (by omega) h_step_50276 (y := ⟨_, aux_sym_4011 C _⟩)
        (z := ⟨_, aux_sym_4011 C _⟩) h_step_40752 aux_sym_1266 hR₁ χ ?_
      rw [← mvpoly_aeval_of_alg_hom_lem_2 C.ring χ (aux_sym_4011 C _) (aux_sym_4011 C _)]
      intro h0
      apply h_step_12398
      have : (⟨y, h_step_32025⟩ : C.ring) = algebraMap L C.ring t * ⟨_, hP1⟩ :=
        Subtype.ext (by
          change y = ((algebraMap L C.ring t * ⟨_, hP1⟩ : C.ring) : L⸨X⸩)
          rw [hy, AuxNs3968.laurent_alg_hom_eq_lem_5]
          rfl)
      rw [this, map_mul, AlgHom.commutes, h0, mul_zero]
  · intro h_step_7875
    obtain ⟨F₁, hR₁⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) h_step_50276 h_step_40752 aux_sym_1266).2.2.2 g C inferInstance hC
      (aux_sym_4011 C _) (aux_sym_4011 C _)
    have hP1 := aeval_mem_of_mvpoly_lem_29 C.ring (aux_sym_4011 C (2 * g)) (aux_sym_4011 C (2 * g + 1)) (MvPolynomial.pderiv 1 F₁)
    set yr : C.ring := ⟨_, mem_of_laurent_subalgebra_lem_7 _ t hP1⟩ with hyr
    have h_step_50446 : AuxNs2916 M yr.1 := h_step_28654 F₁ (of_mvpoly_laurent_lem_7 hR₁)
    obtain ⟨hy1, hy2⟩ := ne_zero_of_laurent_lem h_step_50446
    have hQ := h3 M yr (fun h => hy1 (congrArg Subtype.val h)) hy2
    have h_step_2767 : {χ : C.ring →ₐ[L] L | χ yr = 0}.Finite := Set.finite_of_encard_le_coe hQ
    set Z := h_step_2767.toFinset with h_step_28647
    have hZc : Z.card ≤ M := by
      rw [h_step_2767.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    choose y₀ hy₀ aux_sym_5181 using h1.1 h_step_7875
    have he : ∀ (χ : C.ring →ₐ[L] L) j,
        auxDef_3831 C j - algebraMap L C.ring (χ (auxDef_3831 C j)) ∈ RingHom.ker χ := fun χ j => by
      simp [RingHom.mem_ker]
    choose c hc using fun χ j => ring_hom_alg_hom_mem_of_ideal_lem χ (hy₀ χ) (aux_sym_5181 χ) (he χ j)
    have hc0 : ∀ χ, ∃ j ≤ 4 * g + 1, c χ j ≠ 0 := by
      intro χ
      by_contra! aux_sym_3246
      apply h2 χ
      refine (ideal_ring_hom_le_lem_2 hC χ).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have := hc χ j
      rw [aux_sym_3246 j (by omega), map_zero, zero_mul, sub_zero] at this
      exact this
    obtain ⟨τ, hτ⟩ := sum_ne_zero_of_finset_card_lem h_step_10567 Z (hZc.trans h_step_27883) (fun χ => c χ (4 * g + 2))
      (fun χ (j : Fin (4 * g + 2)) => c χ j) (fun χ _ => Or.inr fun aux_sym_6589 => by
        obtain ⟨j, hj, hcj⟩ := hc0 χ
        exact hcj (congrFun aux_sym_6589 ⟨j, by omega⟩))
    set bL : Fin (4 * g + 2) → L := fun h => ((τ h : ℕ) : L) with hbL
    set h_step_46485 : C.ring := ⟨C.aux_sym_262 bL, aux_mem_lem_189 C bL⟩ with h_step_11826
    have h_step_44970 : h_step_46485 = auxDef_3831 C (4 * g + 2) + ∑ j, bL j • auxDef_3831 C j := sum_eq_lem_33 C bL
    have hgen : ∀ χ ∈ Z, RingHom.ker χ ≤ Ideal.span {h_step_46485 - algebraMap L C.ring (χ h_step_46485)} ⊔ RingHom.ker χ ^ 2 := by
      intro χ hχ
      rw [h_step_44970]
      exact ideal_ring_hom_le_lem_3 χ (hy₀ χ) (aux_sym_5181 χ) (c χ) (hc χ) bL (hτ χ hχ)
    have h_step_42102 : AuxNs2916 (4 * g + 2) h_step_46485.1 := aux_lem_18870 hC (by omega) bL
    have h_step_23817 : ∀ χ : C.ring →ₐ[L] L, ∃ T : Finset (C.ring →ₐ[L] L), T.card ≤ 4 * g + 2 ∧
        ∀ χ' : C.ring →ₐ[L] L, χ' h_step_46485 = χ h_step_46485 → χ' ∈ T := by
      intro χ
      obtain ⟨hw1, aux_sym_5848⟩ := ne_zero_of_laurent_lem (laurent_alg_hom_lem_2 (by omega) h_step_42102 (χ h_step_46485))
      have hQ' := h3 (4 * g + 2) (h_step_46485 - algebraMap L C.ring (χ h_step_46485)) (fun h => hw1 (congrArg Subtype.val h)) aux_sym_5848
      have hfin := Set.finite_of_encard_le_coe hQ'
      refine ⟨hfin.toFinset, ?_, fun χ' h => ?_⟩
      · rw [hfin.encard_eq_coe_toFinset_card] at hQ'
        exact_mod_cast hQ'
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_sub, AlgHom.commutes, h]
        simp
    choose T h_step_13241 hT using h_step_23817
    set P := Z.biUnion fun χ => ((T χ).erase χ).image fun χ' => (χ, χ') with h_step_45036
    have hPc : P.card ≤ N := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun χ _ => Finset.card_image_le.trans
        (Finset.card_erase_le.trans (h_step_13241 χ))).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hZc).trans hMN
    obtain ⟨τ', hτ'⟩ := sum_ne_zero_of_finset_card_lem h_step_10567 P hPc
      (fun p => p.2 (auxDef_3831 C (4 * g + 3)) - p.1 (auxDef_3831 C (4 * g + 3)))
      (fun p (j : Fin (4 * g + 3)) => p.2 (auxDef_3831 C j) - p.1 (auxDef_3831 C j)) (fun p hp => Or.inr fun aux_sym_6589 => by
        obtain ⟨χ, -, hp'⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨χ', hχ', rfl⟩ := Finset.mem_image.1 hp'
        apply (Finset.mem_erase.1 hχ').1
        apply eq_of_alg_hom_lem_233 hC
        intro j hj
        have := congrFun aux_sym_6589 ⟨j, by omega⟩
        simpa [sub_eq_zero] using this)
    set h_step_21709 : Fin (4 * g + 3) → L := fun h => ((τ' h : ℕ) : L) with h_step_12661
    set h_step_37837 : C.ring := ⟨C.aux_sym_262 h_step_21709, aux_mem_lem_189 C h_step_21709⟩ with h_step_10876
    have h_step_55690 : AuxNs2916 (4 * g + 3) h_step_37837.1 := aux_lem_18870 hC (by omega) h_step_21709
    have h_step_27750 : ∀ ψ : C.ring →ₐ[L] L,
        ψ h_step_37837 = ψ (auxDef_3831 C (4 * g + 3)) + ∑ j : Fin (4 * g + 3), ψ (auxDef_3831 C j) * h_step_21709 j := by
      intro ψ
      have h_step_21107 : h_step_37837 = auxDef_3831 C (4 * g + 3) + ∑ j, h_step_21709 j • auxDef_3831 C j := sum_eq_lem_33 C h_step_21709
      rw [h_step_21107, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsep : ∀ χ ∈ Z, ∀ χ' : C.ring →ₐ[L] L, χ' h_step_46485 = χ h_step_46485 → χ' h_step_37837 = χ h_step_37837 → χ' = χ := by
      intro χ hχ χ' hy' hz'
      by_contra hne'
      have hp : (χ, χ') ∈ P := Finset.mem_biUnion.2
        ⟨χ, hχ, Finset.mem_image.2 ⟨χ', Finset.mem_erase.2 ⟨hne', hT χ χ' hy'⟩, rfl⟩⟩
      apply hτ' _ hp
      rw [h_step_27750, h_step_27750] at hz'
      have hs : ∑ j : Fin (4 * g + 3), (χ' (auxDef_3831 C j) - χ (auxDef_3831 C j)) * h_step_21709 j =
          ∑ j : Fin (4 * g + 3), χ' (auxDef_3831 C j) * h_step_21709 j - ∑ j : Fin (4 * g + 3), χ (auxDef_3831 C j) * h_step_21709 j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
      rw [hs]
      linear_combination hz'
    obtain ⟨F₂, hR₂⟩ := (hS.relation L _ _ _ _ (by omega) (by omega) h_step_53324 h_step_42102 h_step_55690).2.2.2 g C inferInstance hC
      h_step_46485.2 h_step_37837.2
    have hW := aeval_mem_of_mvpoly_lem_29 C.ring h_step_46485.2 h_step_37837.2 (MvPolynomial.pderiv 1 F₂)
    have h_step_9658 := h_step_51707 bL h_step_21709 F₂ yr.1 hR₂ h_step_50446
    have hzC := C.ring.add_mem hW (C.ring.mul_mem yr.2 (aux_sym_4011 C K))
    obtain ⟨F₃, h_step_44588⟩ := (hS.relation L _ _ _ _ aux_sym_7333 (by omega) h_step_40510 h_step_50446 h_step_9658).2.2.2 g C inferInstance hC yr.2 hzC
    have h_step_46722 := hSR L g M (13 * M + 1) C yr ⟨_, hzC⟩ F₃ hC aux_sym_7333 (by omega) h_step_40510 h_step_50446 h_step_9658 h_step_44588
    refine ⟨fun h => (τ h : ℕ), fun h => (τ' h : ℕ), F₃.coeff 0, fun h => (τ h).is_le, fun h => (τ' h).is_le,
      ⟨F₁, F₂, F₃, yr.1, of_mvpoly_laurent_lem_7 hR₁, of_mvpoly_laurent_lem_7 hR₂, rfl,
        of_mvpoly_laurent_lem_7 h_step_44588, rfl⟩, ?_⟩
    intro h0
    obtain ⟨χ, h_step_12398, h_step_50016⟩ := h_step_46722.1.1 h0
    have h_step_33410 : χ ∈ Z := by
      rw [h_step_28647, Set.Finite.mem_toFinset]
      exact h_step_12398
    have h_step_51038 : χ ⟨_, hW⟩ = 0 := by
      have : (⟨_, hzC⟩ : C.ring) = ⟨_, hW⟩ + yr * ⟨C.f K, aux_sym_4011 C K⟩ := rfl
      rw [this, map_add, map_mul, h_step_12398, zero_mul, add_zero] at h_step_50016
      exact h_step_50016
    have aux_sym_398 : χ ⟨_, hW⟩ = MvPolynomial.eval ![χ h_step_46485, χ h_step_37837] (MvPolynomial.pderiv 1 F₂) :=
      mvpoly_aeval_of_alg_hom_lem_2 C.ring χ h_step_46485.2 h_step_37837.2 _
    rw [aux_sym_398] at h_step_51038
    exact ((hSR L g _ _ C h_step_46485 h_step_37837 F₂ hC (by omega) (by omega) h_step_53324 h_step_42102 h_step_55690 hR₂).2 χ).2
      ⟨hsep χ h_step_33410, hgen χ h_step_33410⟩ h_step_51038

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
