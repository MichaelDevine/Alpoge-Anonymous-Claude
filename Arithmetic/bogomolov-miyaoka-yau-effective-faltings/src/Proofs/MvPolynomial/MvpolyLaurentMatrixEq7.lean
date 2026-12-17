import Proofs.General.AuxDefs43

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem ring_hom_eq_lem_38 (C : AuxStruct209 R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk aux_sym_7455 f =>
    simp only [AuxStruct209.map, AuxStruct209.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem eq_of_ring_hom_lem_103 {R' : Type} [CommRing R'] (C : AuxStruct209 R g) (ρ : R →+* R') (b : Fin (2 * g) → R) :
    (C.aux_sym_262 b).map ρ = (C.map ρ).aux_sym_262 (ρ ∘ b) := by
  ext n
  simp [AuxStruct209.aux_sym_262, AuxStruct209.map, HahnSeries.coeff_sum]

private theorem eq_of_ring_hom_lem_444 {R' : Type} [CommRing R'] (C : AuxStruct209 R g) (ρ : R →+* R') (h : ℕ) :
    (C.map ρ).aux_decl_124 h = ρ (C.aux_decl_124 h) := rfl

private theorem eq_of_laurent_ring_hom_lem_7 {R' : Type} [CommRing R'] (C : AuxStruct209 R g) (ρ : R →+* R')
    (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (hΦ : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) (S : Finset ℕ) :
    (C.map ρ).laurentMatrixDetDef Φ' S = ρ (C.laurentMatrixDetDef Φ S) := by
  unfold AuxStruct209.laurentMatrixDetDef
  rw [RingHom.map_det]
  congr 1
  ext a c
  simp [AuxStruct209.map, hΦ]

private theorem coeff_eq_lem_77 (C : AuxStruct209 R g) (hC : C.AuxNs91) (j i : ℕ) (hi : i ∉ C.aux_sym_7455) :
    (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  by_cases hj : j ∈ C.aux_sym_7455
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hC.zero j hj, hij]
  · exact hC.aux_sym_8234 j hj i hi

private theorem coeff_sum_eq_lem_25 (C : AuxStruct209 R g) (hC : C.AuxNs91) (b : Fin (2 * g) → R) (i : ℕ)
    (hi : i ∉ C.aux_sym_7455) :
    (C.aux_sym_262 b).coeff (-(i : ℤ)) = (if i = 2 * g then 1 else 0) + ∑ h : Fin (2 * g), b h * if i = h.1 then 1 else 0 := by
  simp only [AuxStruct209.aux_sym_262, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
    coeff_eq_lem_77 C hC _ i hi]

private theorem aux_lem_5520 (C : AuxStruct209 R g) (hC : C.AuxNs91) (i : ℕ) (hi : 2 * g ≤ i) : i ∉ C.aux_sym_7455 :=
  fun h => absurd (hC.range i h).2 (not_lt.mpr hi)

private theorem aux_lem_18870 (C : AuxStruct209 R g) (hC : C.AuxNs91) (b : Fin (2 * g) → R) : AuxNs2916 (2 * g) (C.aux_sym_262 b) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_sum_eq_lem_25 C hC b _ (aux_lem_5520 C hC _ le_rfl)]
    rw [Finset.sum_eq_zero (fun h _ => by simp [show 2 * g ≠ h.1 by omega]), add_zero]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
    have hi : 2 * g < i := by omega
    rw [coeff_sum_eq_lem_25 C hC b _ (aux_lem_5520 C hC _ hi.le),
      Finset.sum_eq_zero (fun h _ => by simp [show i ≠ h.1 by omega]), add_zero]
    simp [show i ≠ 2 * g by omega]

private theorem coeff_eq_lem_82 (C : AuxStruct209 R g) (hC : C.AuxNs91) (b : Fin (2 * g) → R) (h : Fin (2 * g))
    (hh : h.1 ∉ C.aux_sym_7455) : (C.aux_sym_262 b).coeff (-(h.1 : ℤ)) = b h := by
  rw [coeff_sum_eq_lem_25 C hC b _ hh]
  simp [show h.1 ≠ 2 * g by omega, Fin.val_inj]

private theorem aux_lem_21159 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit ?_ hs
  exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))

private theorem mem_of_ideal_lem_17 (aux_sym_10313 : AuxNs347) (aux_sym_7146 : ringHomDef_129) (C C₁ C₂ : AuxStruct209 R g)
    (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.AuxNs91) (b β : Fin (2 * g) → R)
    (h₁ : C.finsetDef_398 C.aux_sym_7455 b C₁) (h₂ : C₁.finsetDef_398 C.aux_sym_7455 β C₂) (I : Ideal R) (hβ : ∀ h, β h ∈ I) :
    ∃ b', C.finsetDef_398 C.aux_sym_7455 b' C₂ ∧ ∀ h, b' h - b h ∈ I := by
  obtain ⟨aux_sym_989, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩ := h₁
  obtain ⟨h_step_45916, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩ := h₂
  have hΨ : auxDef_8378 1 (Φ₁.trans Φ₂) := by
    simpa using (((aux_sym_10313.aux_sym_7914 R).2 1).2 Φ₁ hΦ₁).2.1 1 Φ₂ hΦ₂
  have hiso : C.ring.map ((Φ₁.trans Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = C₂.ring := by
    rw [← hr₂, ← hr₁, Subalgebra.map_map]
    rfl
  have h_step_932 : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((aux_sym_7146 R g C hg hs hC).1 C.aux_sym_7455 b C₁ ⟨aux_sym_989, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩).1
  have h_step_55638 : C₂.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((aux_sym_7146 R g C₁ hg hs hC₁).1 C.aux_sym_7455 β C₂ ⟨h_step_45916, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩).1
  obtain ⟨b', hb', h_step_17699⟩ := (aux_sym_7146 R g C hg hs hC).2 C₂ (Φ₁.trans Φ₂) hC₂ ⟨hΨ, hiso⟩ h_step_55638
  rw [hg₂] at hb'
  refine ⟨b', hb', fun h => ?_⟩
  by_cases hh : h.1 ∈ C.aux_sym_7455
  · rw [hb'.1 h hh, aux_sym_989 h hh, sub_zero]
    exact I.zero_mem
  have key : C₁.aux_sym_262 β = Φ₁ (C.aux_sym_262 b') := by
    apply Φ₂.injective
    rw [hf₂, ← h_step_17699]
    rfl
  have hdiff : C.aux_sym_262 b' - C.aux_sym_262 b = ∑ h', β h' • Φ₁.symm (C₁.f h') := by
    apply Φ₁.injective
    rw [map_sub, ← key, map_sum, AuxStruct209.aux_sym_262, h_step_932, ← hf₁]
    simp only [eq_of_laurent_alg_hom_lem_27, AlgEquiv.apply_symm_apply]
    abel
  have hcoeff := congrArg (fun y : R⸨X⸩ => y.coeff (-(h.1 : ℤ))) hdiff
  simp only [HahnSeries.coeff_sub, coeff_eq_lem_82 C hC _ h hh, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul] at hcoeff
  rw [hcoeff]
  exact I.sum_mem fun h' _ => I.mul_mem_right _ (hβ h')

private theorem of_ring_hom_lem_228 (aux_sym_10313 : AuxNs347) (aux_sym_7146 : ringHomDef_129) {R' : Type} [CommRing R']
    (C C₁ : AuxStruct209 R g) (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.AuxNs91) (b : Fin (2 * g) → R)
    (h₁ : C.finsetDef_398 C.aux_sym_7455 b C₁) (h_step_4656 : IsUnit C₁.aux_sym_211) (ρ : R →+* R')
    (h_step_32307 : ∀ h < 2 * g, h ∉ C.aux_sym_7455 → ρ (C₁.aux_decl_124 h) = 0) :
    (C.map ρ).AuxNs6072 C.aux_sym_7455 (ρ ∘ b) (C₁.map ρ) := by
  have hl := (aux_sym_7146 R g C hg hs hC).1 C.aux_sym_7455 b C₁ h₁
  refine ⟨hl.2.2 R' ρ, ⟨?_, fun h hh aux_sym_3898 => ?_⟩, ?_⟩
  · change (C₁.f (2 * g)).map ρ = _
    rw [hl.1]
    ext n
    simp [HahnSeries.coeff_single]
  · change (C₁.map ρ).aux_decl_124 h = 0
    rw [eq_of_ring_hom_lem_444]
    exact h_step_32307 h hh (h₁.2.2.1 ▸ aux_sym_3898)
  · rw [((aux_sym_10313.aux_sym_9134 R g C₁ h₁.2.1).2.2.2.2.2.1 R' ρ).2.1]
    exact h_step_4656.map ρ

private theorem aux_eq_lem_15396 {R' : Type} [CommRing R'] (ρ : R →+* R') (a : ℤ) :
    (single a (1 : R)).map ρ = single a (1 : R') := by
  ext n
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem eq_of_local_ring_lem (aux_sym_10313 : AuxNs347) (aux_sym_7146 : ringHomDef_129) {O : Type} [CommRing O]
    [IsLocalRing O] (C : AuxStruct209 O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.AuxNs91)
    (b : Fin (2 * g) → O) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → b h = 0) (D : AuxStruct209 (ResidueField O) g)
    (hD : (C.map (residue O)).finsetDef_398 C.aux_sym_7455 (residue O ∘ b) D) :
    ∃ C₁, C.finsetDef_398 C.aux_sym_7455 b C₁ ∧ C₁.map (residue O) = D := by
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have h_step_47369 : (C.map (residue O)).AuxNs91 :=
    ((aux_sym_10313.aux_sym_9134 O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  have hcell : auxDef_2399 g C.aux_sym_7455 := ⟨hC.card, hC.range⟩
  obtain ⟨Φ, ⟨h_step_7858, h_step_23270⟩, -⟩ := aux_sym_10313.root O (2 * g) (C.aux_sym_262 b) (by omega) (aux_lem_21159 hg hs)
    (aux_lem_18870 C hC b)
  obtain ⟨Φ', h_step_17480, h_step_9153⟩ := (((aux_sym_10313.aux_sym_7914 O).2 1).2 Φ h_step_7858).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at h_step_17480
  obtain ⟨-, h_step_38058, h_step_5815, Ψ, hΨ, h_step_6933⟩ := hD
  have h_step_11074 : Φ' ((C.map (residue O)).aux_sym_262 (residue O ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← eq_of_ring_hom_lem_103, h_step_9153, h_step_23270, aux_eq_lem_15396]
  have h_step_46189 : Φ' = Ψ := by
    obtain ⟨Θ, -, hΘ⟩ := aux_sym_10313.root (ResidueField O) (2 * g) ((C.map (residue O)).aux_sym_262 (residue O ∘ b))
      (by omega) (aux_lem_21159 hg hsk) (aux_lem_18870 _ h_step_47369 _)
    rw [hΘ Φ' ⟨h_step_17480, h_step_11074⟩, hΘ Ψ ⟨hΨ.1, h_step_6933⟩]
  have hk : IsUnit ((C.map (residue O)).laurentMatrixDetDef Ψ C.aux_sym_7455) :=
    (aux_sym_10313.move (ResidueField O) g (C.map (residue O)) 1 Ψ C.aux_sym_7455 h_step_47369 hΨ.1 hcell).mpr ⟨D, h_step_38058, h_step_5815, hΨ⟩
  rw [← h_step_46189, eq_of_laurent_ring_hom_lem_7 C (residue O) Φ Φ' h_step_9153] at hk
  have hunit : IsUnit (C.laurentMatrixDetDef Φ C.aux_sym_7455) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk.ne_zero
  obtain ⟨C₁, h_step_17715, h_step_51018, h_step_37681⟩ := (aux_sym_10313.move O g C 1 Φ C.aux_sym_7455 hC h_step_7858 hcell).mp hunit
  have h_step_33749 : C.finsetDef_398 C.aux_sym_7455 b C₁ := ⟨hb, h_step_17715, h_step_51018, Φ, h_step_37681, h_step_23270⟩
  refine ⟨C₁, h_step_33749, ?_⟩
  have aux_sym_5060 := ((aux_sym_7146 O g C hg hs hC).1 C.aux_sym_7455 b C₁ h_step_33749).2.2 (ResidueField O) (residue O)
  exact ((aux_sym_7146 (ResidueField O) g (C.map (residue O)) hg hsk h_step_47369).1 C.aux_sym_7455 (residue O ∘ b) D
    ⟨fun h hh => by simp [hb h hh], h_step_38058, h_step_5815, Ψ, hΨ, h_step_6933⟩).2.1 _ aux_sym_5060

private theorem aux_lem_16537 (aux_sym_10313 : AuxNs347) (aux_sym_7146 : ringHomDef_129) (aux_sym_962 : sumDef_3) {O : Type}
    [CommRing O] [IsLocalRing O] (C C₁ : AuxStruct209 O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.AuxNs91)
    (b : Fin (2 * g) → O) (h₁ : C.finsetDef_398 C.aux_sym_7455 b C₁) (h_step_4656 : IsUnit C₁.aux_sym_211) (n : ℕ)
    (h_step_32307 : ∀ h < 2 * g, h ∉ C.aux_sym_7455 → C₁.aux_decl_124 h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ b' C₂, C.finsetDef_398 C.aux_sym_7455 b' C₂ ∧ IsUnit C₂.aux_sym_211 ∧
      (∀ h < 2 * g, h ∉ C.aux_sym_7455 → C₂.aux_decl_124 h ∈ maximalIdeal O ^ (n + 2)) ∧
      ∀ h, b' h - b h ∈ maximalIdeal O ^ (n + 1) := by
  have h_step_17715 : C₁.AuxNs91 := h₁.2.1
  have h_step_26686 : C₁.aux_sym_7455 = C.aux_sym_7455 := h₁.2.2.1
  have hf : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((aux_sym_7146 O g C hg hs hC).1 C.aux_sym_7455 b C₁ h₁).1
  set I := maximalIdeal O ^ (n + 1) with hI
  have h_step_14577 : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Ideal.pow_le_self (by omega)
  let M : Matrix {h : Fin (2 * g) // h.1 ∉ C₁.aux_sym_7455} {h : Fin (2 * g) // h.1 ∉ C₁.aux_sym_7455} O :=
    Matrix.of fun h h' => C₁.aux_sym_71 C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
      LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h.1)))
  have hM : IsUnit M.det := h_step_4656
  let e : {h : Fin (2 * g) // h.1 ∉ C₁.aux_sym_7455} → O := fun h => -((2 * g : ℕ) : O) * C₁.aux_decl_124 h.1
  have he : ∀ h, e h ∈ I := fun h => I.mul_mem_left _ (h_step_32307 h.1.1 h.1.2 (h_step_26686 ▸ h.2))
  let β' := Matrix.mulVec M⁻¹ e
  have h_step_50028 : Matrix.mulVec M β' = e := by
    simp only [β', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  let β : Fin (2 * g) → O := fun h => if hh : h.1 ∉ C₁.aux_sym_7455 then β' ⟨h, hh⟩ else 0
  have h_step_45110 : ∀ h, β h ∈ I := by
    intro h
    by_cases hh : h.1 ∉ C₁.aux_sym_7455
    · simp only [β, hh, β', Matrix.mulVec, dotProduct]
      exact I.sum_mem fun j _ => I.mul_mem_left _ (he j)
    · simp only [β, hh, ↓reduceDIte]
      exact I.zero_mem
  have h_step_4027 : ∀ h : Fin (2 * g), h.1 ∈ C₁.aux_sym_7455 → β h = 0 := by
    intro h hh
    simp [β, hh]
  obtain ⟨C₂, hS, hcong, hnew⟩ := aux_sym_962 O g C₁ I β hg hs h_step_17715 hf h_step_14577 h_step_45110 h_step_4027
  have h_step_27113 : C₂.aux_sym_7455 = C₁.aux_sym_7455 := hS.2.2.1
  have h_step_46869 : C₂.AuxNs91 := hS.2.1
  obtain ⟨b', hb', hdiff⟩ := mem_of_ideal_lem_17 aux_sym_10313 aux_sym_7146 C C₁ C₂ hg hs hC b β h₁ (h_step_26686 ▸ hS) I h_step_45110
  refine ⟨b', C₂, hb', ?_, ?_, hdiff⟩
  · have aux_sym_5060 : C₂.map (residue O) = C₁.map (residue O) := by
      unfold AuxStruct209.map
      congr 1
      funext j
      ext w
      simp only [HahnSeries.map_coeff]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      have := hcong j (w + j)
      simp only [AuxStruct209.c, add_sub_cancel_right] at this
      exact Ideal.pow_le_self (by omega) this
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,
      ← ((aux_sym_10313.aux_sym_9134 O g C₂ h_step_46869).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1, aux_sym_5060,
      ((aux_sym_10313.aux_sym_9134 O g C₁ h_step_17715).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1,
      IsLocalRing.residue_ne_zero_iff_isUnit]
    exact h_step_4656
  · intro h hh aux_sym_3898
    have h_step_46550 : h ∉ C₁.aux_sym_7455 := h_step_26686 ▸ aux_sym_3898
    have key := hnew h hh
    have hsum : ∑ h' : Fin (2 * g), β h' * C₁.aux_sym_71 C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
        LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = e ⟨⟨h, hh⟩, h_step_46550⟩ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun h' : Fin (2 * g) => h'.1 ∉ C₁.aux_sym_7455)]
      have h0 : ∑ h' : {h' : Fin (2 * g) // ¬ h'.1 ∉ C₁.aux_sym_7455}, β h'.1 * C₁.aux_sym_71 C₁.top
          (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1.1 * LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = 0 :=
        Finset.sum_eq_zero fun h' _ => by rw [h_step_4027 h'.1 (not_not.mp h'.2), zero_mul]
      rw [h0, add_zero, ← h_step_50028]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [β, h'.2, not_false_eq_true, ↓reduceDIte, Subtype.coe_eta]
      rw [mul_comm]
    rw [hsum] at key
    have h2 : ((2 * g : ℕ) : O) * C₂.aux_decl_124 h ∈ I ^ 2 := by
      have : ((2 * g : ℕ) : O) * C₂.aux_decl_124 h =
          ((2 * g : ℕ) : O) * (C₂.aux_decl_124 h - C₁.aux_decl_124 h) - e ⟨⟨h, hh⟩, h_step_46550⟩ := by
        simp only [e]; ring
      rw [this]; exact key
    obtain ⟨u, hu⟩ := aux_lem_21159 hg hs
    have h3 : C₂.aux_decl_124 h ∈ I ^ 2 := by
      have := (I ^ 2).mul_mem_left (↑u⁻¹ : O) h2
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
    rw [hI, ← pow_mul] at h3
    exact Ideal.pow_le_pow_right (by omega) h3

private theorem aux_lem_376 {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {ι : Type}
    (b : ℕ → ι → O) (hb : ∀ n h, b (n + 1) h - b n h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ L : ι → O, ∀ n h, b n h - L h ∈ maximalIdeal O ^ n := by
  have h_step_50291 : ∀ h {m n : ℕ}, m ≤ n → b m h - b n h ∈ maximalIdeal O ^ m := by
    intro h m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := (maximalIdeal O ^ m).sub_mem ih (Ideal.pow_le_pow_right (by omega) (hb n h))
      convert this using 1
      abel
  have hL : ∀ h, ∃ L : O, ∀ n, b n h - L ∈ maximalIdeal O ^ n := by
    intro h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal O) inferInstance (f := fun n => b n h)
      (fun hmn => by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact h_step_50291 h hmn)
    exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this⟩
  choose L hL using hL
  exact ⟨L, fun n h => hL h n⟩

private theorem mvpoly_ideal_lem_6 {σ : Type} (I : Ideal R) (x : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ (Ideal.Quotient.mk I) (Ideal.Quotient.mk I ∘ x) p =
      Ideal.Quotient.mk I (MvPolynomial.eval x p) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem mvpoly_eval_mem_of_ideal_lem_2 {σ : Type} (I : Ideal R) (x y : σ → R) (hxy : ∀ i, x i - y i ∈ I)
    (p : MvPolynomial σ R) : MvPolynomial.eval x p - MvPolynomial.eval y p ∈ I := by
  rw [← Ideal.Quotient.eq, ← mvpoly_ideal_lem_6, ← mvpoly_ideal_lem_6]
  congr 1
  funext i
  exact Ideal.Quotient.eq.mpr (hxy i)

theorem aux_lem_24815 : auxDef_7020 := by
  intro aux_sym_10313 aux_sym_7146 aux_sym_8695 aux_sym_962 normalForm O _ _ _ g C hg hs hC h_step_49974
  set m := maximalIdeal O with hm
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have h_step_47369 : (C.map (residue O)).AuxNs91 :=
    ((aux_sym_10313.aux_sym_9134 O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨-, ⟨b₀, D, ⟨hD, h_step_30864, h_step_17915⟩, -⟩, -⟩ := normalForm (ResidueField O) g (C.map (residue O)) hg hsk h_step_47369 h_step_49974
  choose lift hlift using IsLocalRing.residue_surjective (R := O)
  let b : Fin (2 * g) → O := fun h => if h.1 ∈ C.aux_sym_7455 then 0 else lift (b₀ h)
  have hb : ∀ h : Fin (2 * g), h.1 ∈ C.aux_sym_7455 → b h = 0 := fun h hh => by simp [b, hh]
  have h_step_42392 : residue O ∘ b = b₀ := by
    funext h
    by_cases hh : h.1 ∈ C.aux_sym_7455
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, map_zero]
      exact (hD.1 h hh).symm
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, hlift]
  rw [← h_step_42392] at hD
  obtain ⟨C₁, hC₁, h_step_4109⟩ := eq_of_local_ring_lem aux_sym_10313 aux_sym_7146 C hg hs hC b hb D hD
  have h_step_24305 : IsUnit C₁.aux_sym_211 := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := ((aux_sym_10313.aux_sym_9134 O g C₁ hC₁.2.1).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1
    rw [← this, h_step_4109]
    exact h_step_17915.ne_zero
  have h_step_51010 : ∀ h < 2 * g, h ∉ C.aux_sym_7455 → C₁.aux_decl_124 h ∈ m ^ (0 + 1) := by
    intro h hh aux_sym_3898
    rw [zero_add, pow_one, hm, ← IsLocalRing.residue_eq_zero_iff, ← eq_of_ring_hom_lem_444, h_step_4109]
    exact h_step_30864.2 h hh (hD.2.2.1 ▸ aux_sym_3898)
  let aux_sym_8606 : ℕ → (Fin (2 * g) → O) × AuxStruct209 O g → Prop := fun n p =>
    C.finsetDef_398 C.aux_sym_7455 p.1 p.2 ∧ IsUnit p.2.aux_sym_211 ∧ ∀ h < 2 * g, h ∉ C.aux_sym_7455 → p.2.aux_decl_124 h ∈ m ^ (n + 1)
  have step : ∀ n p, aux_sym_8606 n p → ∃ q, aux_sym_8606 (n + 1) q ∧ ∀ h, q.1 h - p.1 h ∈ m ^ (n + 1) := by
    rintro n ⟨b', C'⟩ ⟨h₁, hj, he⟩
    obtain ⟨b'', C'', h₂, hj₂, he₂, hd⟩ := aux_lem_16537 aux_sym_10313 aux_sym_7146 aux_sym_962 C C' hg hs hC b' h₁ hj n he
    exact ⟨(b'', C''), ⟨h₂, hj₂, he₂⟩, hd⟩
  choose next hnext hdiff using step
  let seq : (n : ℕ) → {p // aux_sym_8606 n p} := fun n =>
    Nat.rec ⟨(b, C₁), hC₁, h_step_24305, h_step_51010⟩ (fun n p => ⟨next n p.1 p.2, hnext n p.1 p.2⟩) n
  have hseq : ∀ n h, (seq (n + 1)).1.1 h - (seq n).1.1 h ∈ m ^ (n + 1) :=
    fun n h => hdiff n (seq n).1 (seq n).2 h
  obtain ⟨L, hL⟩ := aux_lem_376 (fun n => (seq n).1.1) hseq
  obtain ⟨P, μ, hrep⟩ := aux_sym_8695 O g C C.aux_sym_7455 hg hs hC
  have aux_sym_3024 : ∀ n, IsUnit (MvPolynomial.eval (seq n).1.1 μ) ∧
      ∀ i, MvPolynomial.eval (seq n).1.1 (P i) ∈ m ^ (n + 1) := by
    intro n
    obtain ⟨hS, hU, hE⟩ := (seq n).2
    have hle : m ^ (n + 1) ≤ m := Ideal.pow_le_self (by omega)
    have aux_sym_8036 : m ^ (n + 1) ≠ ⊤ := fun htop => (maximalIdeal.isMaximal O).ne_top (top_le_iff.mp (htop ▸ hle))
    have : Nontrivial (O ⧸ m ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr aux_sym_8036
    have h_step_2799 := of_ring_hom_lem_228 aux_sym_10313 aux_sym_7146 C (seq n).1.2 hg hs hC (seq n).1.1 hS hU
      (Ideal.Quotient.mk (m ^ (n + 1))) (fun h hh aux_sym_3898 => Ideal.Quotient.eq_zero_iff_mem.mpr (hE h hh aux_sym_3898))
    obtain ⟨hunit, aux_sym_6647⟩ := (hrep (O ⧸ m ^ (n + 1)) (Ideal.Quotient.mk (m ^ (n + 1)))
      (Ideal.Quotient.mk (m ^ (n + 1)) ∘ (seq n).1.1)).mp ⟨_, h_step_2799⟩
    simp only [mvpoly_ideal_lem_6] at hunit aux_sym_6647
    refine ⟨?_, fun i => Ideal.Quotient.eq_zero_iff_mem.mp (aux_sym_6647 i)⟩
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := (hunit.map (Ideal.Quotient.factor hle)).ne_zero
    rwa [Ideal.Quotient.factor_mk] at this
  have h_step_42230 : IsUnit (MvPolynomial.eval L μ) := by
    have h1 := mvpoly_eval_mem_of_ideal_lem_2 m (seq 1).1.1 L (fun h => by have := hL 1 h; rwa [pow_one] at this) μ
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h1
    rw [← h1, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact (aux_sym_3024 1).1
  have h_step_38726 : ∀ i, MvPolynomial.eval L (P i) = 0 := by
    intro i
    apply IsHausdorff.haus (I := m) inferInstance
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 := mvpoly_eval_mem_of_ideal_lem_2 (m ^ n) ((seq n).1.1) L (hL n) (P i)
    have h2 := Ideal.pow_le_pow_right (I := m) (Nat.le_succ n) ((aux_sym_3024 n).2 i)
    have h3 := (m ^ n).sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨C', hC'⟩ := (hrep O (RingHom.id O) L).mpr ⟨h_step_42230, h_step_38726⟩
  rw [ring_hom_eq_lem_38] at hC'
  exact ⟨L, C', hC'⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
