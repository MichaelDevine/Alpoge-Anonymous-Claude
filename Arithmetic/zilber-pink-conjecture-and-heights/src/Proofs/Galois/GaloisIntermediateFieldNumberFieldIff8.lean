import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace24
import Proofs.NumberField.NumberFieldPlaceComplex7
import Proofs.Galois.GaloisNumberFieldPlaceEq39
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe13
import Proofs.Galois.GaloisNumberFieldPlaceIff6
import Proofs.Galois.GaloisNumberFieldPlace23
import Proofs.Galois.GaloisNumberFieldPlaceEq32
import Proofs.Galois.GaloisNumberFieldPlaceEq25

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma zmod_iff_of_number_field_lem {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma aux_sym_8080 {R : Type} [CommRing R] (P A : Ideal R) (hP : P.IsMaximal)
    (h : ¬ A ≤ P) : IsCoprime P A := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra aux_sym_8036
  exact h (le_sup_right.trans (hP.eq_of_le aux_sym_8036 le_sup_left).ge)

private lemma ne_of_ideal_lem_8 {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (aux_sym_5952 : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI aux_sym_5952 ⊢
  exact mul_ne_zero hI aux_sym_5952

private lemma ne_of_ideal_lem_9 {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (n : ℕ)
    (hI : I ≠ ⊥) : I ^ n ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI ⊢
  exact pow_ne_zero n hI

theorem of_galois_number_field_lem_7 (hH : numberFieldComplexDerivDef_4) (h₁ : galoisNumberFieldFinrankDef_13) (h₂ : galoisNumberFieldFinrankDef_19)
    {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (h_step_21208 : 2 < Q) {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_step_20500 : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1)
    (hunr : ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ idealDef_114 K L p →
      ¬ idealDef_114 K L' p)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (h_step_51797 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K L p → m ≤ p)
    {x y : Ideal (𝓞 K)} (hx : x.IsMaximal) (hy : y.IsMaximal) (hxm : IsCoprime x m)
    (h_step_50446 : IsCoprime y m) (hxQ : (Q : 𝓞 K) ∉ x) (h_step_49566 : (Q : 𝓞 K) ∉ y) (c : ℕ)
    (hσ : aux_decl_111 K L x = aux_decl_111 K L y ^ c)
    (ht : ((Ideal.absNorm x : ℕ) : ZMod Q) = ((Ideal.absNorm y : ℕ) : ZMod Q) ^ c)
    (h_step_26621 : orderOf (aux_decl_111 K L y) ∣ orderOf ((Ideal.absNorm y : ℕ) : ZMod Q)) :
    idealAlgHomDef K L m x (y ^ c) := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have h_step_17208 : 0 < Q := hQ.pos
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have h_step_17574 : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := h_step_17574 a
    obtain ⟨j, hj⟩ := h_step_17574 b
    refine eq_of_galois_number_field_lem_10 hζ h_step_20500 ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have hnr : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ¬ idealDef_114 K L p := by
    intro p hp aux_sym_6094 hr
    have hle := h_step_51797 p hp hr
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at aux_sym_6094
    exact hp.ne_top aux_sym_6094
  have hxL := hnr x hx hxm
  have hyL := hnr y hy h_step_50446
  have h_step_52067 := hunr x hx hxQ hxL
  have h_step_37950 := hunr y hy h_step_49566 hyL
  obtain ⟨hxr, hxz⟩ := ideal_eq_of_galois_number_field_lem_3 hζ h_step_20500 hab hab' hx hxQ hxL h_step_52067
  obtain ⟨hyr, hyz⟩ := ideal_eq_of_galois_number_field_lem_3 hζ h_step_20500 hab hab' hy h_step_49566 hyL h_step_37950
  have h_step_51189 : ∀ k : ℕ, aux_decl_111 K L' y ^ k • ζ = ζ ^ (Ideal.absNorm y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hyz, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (aux_decl_111 K L' y ^ k).restrictNormal L = aux_decl_111 K L y ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (aux_decl_111 K L' y ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) hyr
  have hxy : aux_decl_111 K L' x = aux_decl_111 K L' y ^ c := by
    refine eq_of_galois_number_field_lem_10 hζ h_step_20500 ?_ ?_
    · rw [hxr, hres, hσ]
    · rw [hxz, h_step_51189, zmod_iff_of_number_field_lem hζ h_step_17208, ht, Nat.cast_pow]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (aux_decl_111 K L' y) with h_step_41540
  set E := IntermediateField.fixedField H with h_step_41183
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have h_step_34674 : ∀ g : Gal(L'/E), g.restrictScalars K ∈ H := by
    intro g
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have h_step_51095 : ∀ (g : Gal(L'/E)) (n : ℕ), (g ^ n).restrictScalars K = (g.restrictScalars K) ^ n :=
    fun g n => map_pow (AlgEquiv.restrictScalarsHom K : Gal(L'/E) →* Gal(L'/K)) g n
  have h_step_3774 : ∀ g : Gal(L'/E), g • ζ = (g.restrictScalars K) • ζ := fun g => rfl
  have h_step_12525 : aux_decl_111 K L' x ∈ H := by rw [hxy]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) c
  have h_step_19735 : aux_decl_111 K L' y ∈ H := Subgroup.mem_zpowers _
  obtain ⟨aux_sym_703, hPx, h_step_6711⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') x
  obtain ⟨aux_sym_3715, h_step_33559, h_step_13199⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') y
  have h_step_41098 : aux_sym_703.under (𝓞 K) = x := ((Ideal.liesOver_iff _ _).mp h_step_6711).symm
  have h_step_30551 : aux_sym_3715.under (𝓞 K) = y := ((Ideal.liesOver_iff _ _).mp h_step_13199).symm
  obtain ⟨h_step_49382, h_step_55049, h_step_35875⟩ := intermediate_field_ideal_eq_of_galois_lem hab' H hx h_step_52067 h_step_12525 aux_sym_703 h_step_41098
  obtain ⟨h_step_29079, h_step_52911, h_step_10042⟩ := intermediate_field_ideal_eq_of_galois_lem hab' H hy h_step_37950 h_step_19735 aux_sym_3715 h_step_30551
  have h_step_17889 : ∀ g : Gal(L'/E), ∃ n : ℕ, g = aux_decl_111 E L' (aux_sym_3715.under (𝓞 E)) ^ n := by
    intro g
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).mpr (h_step_34674 g)
    refine ⟨n, AlgEquiv.restrictScalars_injective K ?_⟩
    rw [h_step_51095, h_step_10042]
    exact hn.symm
  have h_step_39197 : ∀ g : Gal(L'/E), g • ζ = ζ → g = 1 := by
    intro g hg
    obtain ⟨n, rfl⟩ := h_step_17889 g
    rw [h_step_3774, h_step_51095, h_step_10042] at hg
    have h2 : ζ ^ (Ideal.absNorm y) ^ n = ζ ^ 1 := by rw [pow_one, ← h_step_51189]; exact hg
    have h3 := (zmod_iff_of_number_field_lem hζ h_step_17208 _ _).mp h2
    rw [Nat.cast_pow, Nat.cast_one] at h3
    have h5 : aux_decl_111 K L y ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (h_step_26621.trans (orderOf_dvd_of_pow_eq_one h3))
    have aux_sym_10106 : aux_decl_111 K L' y ^ n = 1 := by
      refine eq_of_galois_number_field_lem_10 hζ h_step_20500 ?_ ?_
      · rw [hres, h5]
        change (1 : Gal(L/K)) = AlgEquiv.restrictNormalHom L 1
        rw [map_one]
      · rw [hg, one_smul]
    refine AlgEquiv.restrictScalars_injective K ?_
    rw [h_step_51095, h_step_10042, aux_sym_10106]
    rfl
  have : IsCyclic Gal(L'/E) := ⟨⟨aux_decl_111 E L' (aux_sym_3715.under (𝓞 E)), fun g => by
    obtain ⟨n, rfl⟩ := h_step_17889 g
    exact ⟨n, by simp⟩⟩⟩
  obtain ⟨h_step_24260, h_step_2292⟩ := complex_exists_lem_13 (G := Gal(L'/E))
  obtain ⟨m₀, hm₀, h_step_13392, aux_sym_5181⟩ :=
    ideal_iff_of_galois_number_field_lem_3 hH h₁ h₂ h_step_24260 h_step_2292 hQ h_step_21208 hζ h_step_39197
  set X := aux_sym_703.under (𝓞 E) with h_step_47152
  set Y := aux_sym_3715.under (𝓞 E) with h_step_47949
  have h_step_18763 : X.IsMaximal := Ideal.IsMaximal.under _ _
  have h_step_46200 : Y.IsMaximal := Ideal.IsMaximal.under _ _
  have hx0 : x ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hx (NumberField.RingOfIntegers.not_isField K)
  have hy0 : y ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hy (NumberField.RingOfIntegers.not_isField K)
  have h_step_54353 : X ≠ ⊥ := fun h => hx0 (by rw [← h_step_49382, h, Ideal.relNorm_bot])
  have h_step_33655 : Y ≠ ⊥ := fun h => hy0 (by rw [← h_step_29079, h, Ideal.relNorm_bot])
  have h_step_45997 : X.under (𝓞 K) = x := by rw [h_step_47152, Ideal.under_under]; exact h_step_41098
  have h_step_21911 : Y.under (𝓞 K) = y := by rw [h_step_47949, Ideal.under_under]; exact h_step_30551
  set aux_sym_6829 : Ideal (𝓞 E) := m₀ * Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) with h_step_25228
  have h_step_852 : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have h_step_37901 : aux_sym_6829 ≠ ⊥ := ne_of_ideal_lem_8 _ _ (ne_of_ideal_lem_8 _ _ hm₀ (by rwa [Ne, Ideal.span_singleton_eq_bot]))
    (Ideal.map_ne_bot_of_ne_bot hm)
  have h_step_47299 : aux_sym_6829 ≤ m₀ := Ideal.mul_le_left.trans Ideal.mul_le_left
  have h_step_50313 : aux_sym_6829 ≤ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left.trans Ideal.mul_le_right
  have h_step_1077 : aux_sym_6829 ≤ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right
  have h_step_16730 : ∀ (P : Ideal (𝓞 E)) (p : Ideal (𝓞 K)), P.IsMaximal → p.IsMaximal →
      P.under (𝓞 K) = p → (Q : 𝓞 K) ∉ p → IsCoprime p m → ¬ idealDef_114 E L' P →
      IsCoprime P aux_sym_6829 := by
    intro P p hP hp hPp hpQ aux_sym_6094 h_step_50477
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact aux_sym_8080 P _ hP (fun h => h_step_50477 ((h_step_13392 P hP).mp h))
    · refine aux_sym_8080 P _ hP (fun h => hpQ ?_)
      rw [← hPp]
      show algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P
      rw [map_natCast]
      exact h (Ideal.mem_span_singleton_self _)
    · refine aux_sym_8080 P _ hP (fun h => ?_)
      have hle : m ≤ p := by rw [← hPp]; exact Ideal.map_le_iff_le_comap.mp h
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at aux_sym_6094
      exact hp.ne_top aux_sym_6094
  have h_step_18364 : IsCoprime X aux_sym_6829 := h_step_16730 X x h_step_18763 hx h_step_45997 hxQ hxm h_step_55049
  have h_step_43800 : IsCoprime Y aux_sym_6829 := h_step_16730 Y y h_step_46200 hy h_step_21911 h_step_49566 h_step_50446 h_step_52911
  have h_step_9628 : aux_decl_111 E L' X = aux_decl_111 E L' Y ^ c :=
    AlgEquiv.restrictScalars_injective K (by rw [h_step_35875, h_step_51095, h_step_10042, hxy])
  have h_step_29054 : aux_decl_111 E L' Y ^ orderOf (aux_decl_111 K L' y) = 1 :=
    AlgEquiv.restrictScalars_injective K (by rw [h_step_51095, h_step_10042, pow_orderOf_eq_one]; rfl)
  have h_step_32608 : ∀ n : ℕ, idealComplexProdDef_2 E L' h_step_24260 (Y ^ n) = ((h_step_24260 (aux_decl_111 E L' Y ^ n) : ℂˣ) : ℂ) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, Units.val_one, Ideal.one_eq_top, eq_of_complex_lem_1106]
    | succ n ih =>
      rw [pow_succ, eq_of_ideal_complex_lem_7 h_step_24260 (ne_of_ideal_lem_9 _ _ h_step_33655) h_step_33655, ih,
        eq_of_ideal_complex_lem_6 h_step_24260 h_step_46200 h_step_33655, pow_succ, map_mul, Units.val_mul]
  have hr : 0 < orderOf (aux_decl_111 K L' y) := orderOf_pos _
  have h_step_36781 : c + c * (orderOf (aux_decl_111 K L' y) - 1) = orderOf (aux_decl_111 K L' y) * c := by
    obtain ⟨s, hs⟩ : ∃ s, orderOf (aux_decl_111 K L' y) = s + 1 := ⟨orderOf (aux_decl_111 K L' y) - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel]
    ring
  have h_step_2030 : ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I aux_sym_6829 →
      idealComplexProdDef_2 E L' h_step_24260 I = ((h_step_24260 (aux_decl_111 E L' Y ^ c) : ℂˣ) : ℂ) →
      idealAlgHomDef E L' aux_sym_6829 (I * Y ^ (c * (orderOf (aux_decl_111 K L' y) - 1))) ⊤ := by
    intro I hI hIc h_step_53703
    refine (aux_sym_5181 aux_sym_6829 h_step_37901 h_step_47299 h_step_50313 _ (ne_of_ideal_lem_8 _ _ hI (ne_of_ideal_lem_9 _ _ h_step_33655))
      (IsCoprime.mul_left hIc (IsCoprime.pow_left h_step_43800))).mp ?_
    rw [eq_of_ideal_complex_lem_7 h_step_24260 hI (ne_of_ideal_lem_9 _ _ h_step_33655), h_step_53703, h_step_32608, ← Units.val_mul, ← map_mul,
      ← pow_add, h_step_36781, pow_mul, h_step_29054, one_pow, map_one, Units.val_one]
  have hN1 := h_step_2030 X h_step_54353 h_step_18364 (by rw [eq_of_ideal_complex_lem_6 h_step_24260 h_step_18763 h_step_54353, h_step_9628])
  have hN2 := h_step_2030 (Y ^ c) (ne_of_ideal_lem_9 _ _ h_step_33655) (IsCoprime.pow_left h_step_43800) (h_step_32608 c)
  have hXY : idealAlgHomDef E L' aux_sym_6829 X (Y ^ c) :=
    aux_sym_28.of_ideal_lem_66 (ne_of_ideal_lem_9 _ _ h_step_33655)
      (aux_sym_28.of_ideal_lem_20 hN1 (aux_sym_28.of_ideal_lem_42 hN2))
  have hfin := ideal_of_galois_number_field_lem (K := K) (E := E) (L := L) (L' := L')
    (of_number_field_place_lem_5 h_step_21208 hζ) m h_step_1077 hXY
  rwa [map_pow, h_step_49382, h_step_29079] at hfin

end

end AuxNs3766

end AuxNs288
