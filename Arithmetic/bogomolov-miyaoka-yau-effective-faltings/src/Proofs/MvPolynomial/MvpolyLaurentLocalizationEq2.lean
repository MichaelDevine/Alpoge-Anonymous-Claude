import Proofs.General.AuxLemmas707
import Proofs.MvPolynomial.MvpolyLocalizationAlgHomEq
import Proofs.General.AuxLeLemmas59
import Proofs.MvPolynomial.MvpolyLaurentRingHomEqZero
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.MvPolynomial.MvpolyLaurentFinsetEq
import Proofs.MvPolynomial.MvpolyLaurentMatrixEq3

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
open AuxNs204
open HahnSeries (single)
open MvpolyLaurentNs5 MvpolyLaurentNs4

variable {g : ℕ}


section Maps

variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']

private theorem eq_of_ring_hom_lem_452 (C : AuxStruct209 A g) (ρ : A →+* A') (ρ' : A' →+* A'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem eq_of_ring_hom_lem_402 (C : AuxStruct209 A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).aux_sym_262 (ρ ∘ b) = (C.aux_sym_262 b).map ρ := by
  ext n
  simp [AuxStruct209.aux_sym_262, AuxStruct209.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem eq_of_ring_hom_lem_181 {N : ℕ} (C : AuxStruct209 A g) (ρ : A →+* A') (co : Fin N → ℕ × ℤ) (p : Fin N) :
    (C.map ρ).aux_sym_313 co p = ρ (C.aux_sym_313 co p) := rfl

private theorem aux_lem_12710 (aux_sym_10313 : AuxNs347) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : AuxNs2916 a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : auxDef_8378 1 Φ)
    (h_step_23270 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : auxDef_8378 1 Ψ)
    (h_step_6933 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', h_step_43071, hcomm⟩ := (((aux_sym_10313.aux_sym_7914 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at h_step_43071
  have h_step_16576 : AuxNs2916 a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, h_step_23270, BaseChange.eq_of_ring_hom_lem_282, map_one]
  have := (aux_sym_10313.root A' a (y.map ρ) ha hu' h_step_16576).unique ⟨hΨ, h_step_6933⟩ ⟨h_step_43071, h1⟩
  intro z
  rw [this, hcomm]

private theorem eq_of_laurent_ring_hom_lem_10 (C : AuxStruct209 A g) (ρ : A →+* A') {Φ : A⸨X⸩ → A⸨X⸩} {Ψ : A'⸨X⸩ → A'⸨X⸩}
    (h : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ) (S : Finset ℕ) :
    (C.map ρ).laurentMatrixDetDef Ψ S = ρ (C.laurentMatrixDetDef Φ S) := by
  unfold AuxStruct209.laurentMatrixDetDef
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [AuxStruct209.map, h, RingHom.mapMatrix_apply, HahnSeries.map_coeff]

private theorem aeval_eq_of_mvpoly_ring_hom_lem_29 {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

private theorem aux_eq_lem_5084 {a x y : A} (hx : a * x = 1) (hy : a * y = 1) : x = y := by
  calc x = x * (a * y) := by rw [hy, mul_one]
    _ = (a * x) * y := by ring
    _ = y := by rw [hx, one_mul]

private theorem aux_lem_21159 (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem lt_of_finset_lem_13 (hg : 0 < g) {S : Finset ℕ} (hS : auxDef_2399 g S) : S.sup id < 2 * g :=
  (Finset.sup_lt_iff (by simp; omega)).2 fun i hi => (hS.2 i hi).2

private theorem mvpoly_aeval_surjective_of_alg_hom_lem {σ V L : Type} [CommRing L] [Algebra A L] {δ : σ → A} (m : A)
    [IsLocalization.Away m L] (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ → A)) (γ : V → L) (e : σ → V)
    (i : V) (he : ∀ k, γ (e k) = algebraMap A L (δ k)) (hi : γ i = IsLocalization.Away.invSelf m) :
    Function.Surjective (aeval γ : MvPolynomial V ℤ → L) := by
  have key : ∀ q : MvPolynomial σ ℤ, aeval (γ ∘ e) q = algebraMap A L (aeval δ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, he]
  intro z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj m z
  obtain ⟨q, rfl⟩ := h a
  refine ⟨rename e q * X i ^ n, ?_⟩
  rw [map_mul, map_pow, aeval_rename, aeval_X, hi, key, ← hz]
  try simp only [map_pow]
  rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

end Maps

theorem aux_lem_20371 : auxDef_14123 := by
  intro cells aux_sym_5231 aux_sym_9467 aux_sym_8206 aux_sym_8285 aux_sym_6840 g N S₀ co hg h_step_11691 aux_sym_8282 hrange S hS
  obtain ⟨U, _, t, aux_sym_9538, ht, h_step_44638, h_step_39606, hsurj, huniv, aux_sym_7917⟩ := aux_sym_8206 g N S₀ co hg h_step_11691 hrange
  have aux_sym_10313 := cells.aux_sym_10313
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let aux_sym_5273 := aux_sym_9538.map ιB
  have hCB : aux_sym_5273.AuxNs91 := BaseChange.of_ring_hom_lem_37 ιB h_step_44638
  have h_step_20935 : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have h_step_6694 : AuxNs2916 (2 * g) (aux_sym_5273.aux_sym_262 (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    MvpolyLaurentNs16.aux_lem_18870 hCB le_rfl _
  obtain ⟨h_step_47630, ⟨h_step_6921, h_step_7588⟩, -⟩ := aux_sym_10313.root _ (2 * g) (aux_sym_5273.aux_sym_262 X) (by omega) (aux_lem_21159 hg h_step_20935) h_step_6694
  obtain ⟨m0, hm0⟩ : ∃ m, m = aux_sym_5273.laurentMatrixDetDef h_step_47630 S := ⟨_, rfl⟩
  let lam : MvPolynomial (Fin (2 * g)) U →+* Localization.Away m0 := algebraMap _ _
  let aux_sym_5538 := aux_sym_5273.map lam
  have aux_sym_7773 : aux_sym_5538.AuxNs91 := BaseChange.of_ring_hom_lem_37 lam hCB
  have h_step_14728 : (small g : Localization.Away m0) * lam (ιB t) = 1 := by
    rw [← map_natCast lam, ← map_mul, h_step_20935, map_one]
  have h_step_44036 : aux_sym_5538.aux_sym_262 (lam ∘ X) = (aux_sym_5273.aux_sym_262 X).map lam := eq_of_ring_hom_lem_402 aux_sym_5273 lam X
  obtain ⟨h_step_31058, ⟨h_step_33399, h_step_35477⟩, -⟩ := aux_sym_10313.root _ (2 * g) (aux_sym_5538.aux_sym_262 (lam ∘ X)) (by omega)
    (aux_lem_21159 hg h_step_14728) (MvpolyLaurentNs16.aux_lem_18870 aux_sym_7773 le_rfl _)
  have h_step_28624 : ∀ z, h_step_31058 (z.map lam) = (h_step_47630 z).map lam :=
    aux_lem_12710 aux_sym_10313 lam (by omega) (aux_lem_21159 hg h_step_20935) h_step_6694 h_step_6921 h_step_7588 h_step_33399 (by rw [← h_step_44036]; exact h_step_35477)
  have h_step_25647 : aux_sym_5538.laurentMatrixDetDef h_step_31058 S = lam m0 := by
    rw [eq_of_laurent_ring_hom_lem_10 aux_sym_5273 lam h_step_28624 S]
    congr 1
    exact hm0.symm
  obtain ⟨C', hC', h_step_37958, h_step_39490⟩ := (aux_sym_10313.move _ g aux_sym_5538 1 h_step_31058 S aux_sym_7773 h_step_33399 hS).1
    (by rw [h_step_25647]; exact IsLocalization.Away.algebraMap_isUnit m0)
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (aux_sym_9538.aux_sym_313 co p)) (Sum.elim X fun _ => ιB t)
  have h_step_52948 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine MvpolyLocalizationNs.mvpoly_alg_hom_surjective_lem γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (MvpolyLocalizationNs.mvpoly_alg_hom_surjective_lem_2 (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  let γ₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Localization.Away m0 :=
    Sum.elim (fun p => lam (ιB (aux_sym_9538.aux_sym_313 co p)))
      (Sum.elim (fun h => lam (X h)) ![lam (ιB t), IsLocalization.Away.invSelf (S := Localization.Away m0) m0])
  have h_step_22146 := mvpoly_aeval_surjective_of_alg_hom_lem (L := Localization.Away m0) m0 h_step_52948 γ₁
    (Sum.elim Sum.inl (Sum.elim (fun h => Sum.inr (Sum.inl h)) fun _ => Sum.inr (Sum.inr 0)) :
      Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin (2 * g) ⊕ Fin 2) (Sum.inr (Sum.inr 1))
    (fun k => by
      rcases k with p | h | i
      · rfl
      · rfl
      · rw [Fin.fin_one_eq_zero i]; rfl) rfl
  obtain ⟨h_step_20693, h_step_24295, h_step_41139, h_step_52078⟩ := aux_sym_5231.1 _ _ γ₀ h_step_52948
  obtain ⟨ν₁, hν₁, h_step_24658, h_step_16390⟩ := aux_sym_5231.1 _ _ γ₁ h_step_22146
  have hfB := aux_sym_7917 _ ιB h_step_20693 h_step_24295 (h_step_41139 (Sum.inr (Sum.inr 0))) (fun p => h_step_41139 (Sum.inl p))
  have h_step_29554 : ∀ j, aux_sym_5701 ν₁ (ex^[20 * (g + j + 1)] g) (aux_sym_5538.f j) :=
    aux_sym_7917 _ (lam.comp ιB) ν₁ hν₁ (h_step_24658 (Sum.inr (Sum.inr 0))) (fun p => h_step_24658 (Sum.inl p))
  obtain ⟨h_step_24671, h_step_54484, h_step_30683⟩ := h_step_52078 m0 _ (hm0 ▸ le_of_laurent_alg_hom_lem_5 aux_sym_9467 aux_sym_8285 h_step_20693 h_step_24295 hg hCB h_step_20935
    (h_step_41139 (Sum.inr (Sum.inr 0))) X (fun h => h_step_41139 (Sum.inr (Sum.inl h))) hfB h_step_6921 h_step_7588 S)
  have hw : aux_sym_5538.laurentMatrixDetDef h_step_31058 C'.aux_sym_7455 * IsLocalization.Away.invSelf (S := Localization.Away m0) m0 = 1 := by
    rw [h_step_37958, h_step_25647, IsLocalization.Away.mul_invSelf]
  obtain ⟨h_step_4656, hcoeff⟩ := coeff_le_of_laurent_alg_hom_lem_2 aux_sym_9467 aux_sym_8285 aux_sym_6840 ν₁ hν₁ hg aux_sym_7773 hC' h_step_14728
    (h_step_24658 (Sum.inr (Sum.inr 0))) (lam ∘ X) (fun h => h_step_24658 (Sum.inr (Sum.inl h))) h_step_29554 h_step_33399 h_step_35477 h_step_39490 hw
    (h_step_24658 (Sum.inr (Sum.inr 1)))
  obtain ⟨h_step_32476, h_step_37162, h_step_49126⟩ := h_step_16390 _ _ h_step_4656
  have htop : C'.top < 2 * g := by
    simpa [AuxStruct209.top, h_step_37958] using lt_of_finset_lem_13 hg hS
  choose h_step_53775 h_step_35896 hQe using fun h : Fin (2 * g) =>
    h_step_16390 ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) _ (hcoeff _ (by omega) _ (by
      have : (0 : ℤ) ≤ ((4 * g + 2) ^ 2 : ℤ) := by positivity
      omega))
  have aux_sym_903 : ∀ p, co p ∈ aux_sym_8337 g := fun p => by
    have : co p ∈ Set.range co := ⟨p, rfl⟩
    rw [hrange] at this
    exact this
  choose aux_sym_2497 h_step_3583 hQz using fun p : Fin N =>
    h_step_16390 (C'.aux_sym_313 co p) _ (by
      have hp := aux_sym_903 p
      simp only [aux_sym_8337, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      exact hcoeff _ (by omega) _ (by omega))
  let h_step_25668 : Fin 3 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun k => Sum.inr (Sum.inr (Fin.natAdd (2 * g) k))
  let aux_sym_5289 : Fin (2 * g) → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))
  let e₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim aux_sym_5289 fun _ => h_step_25668 0)
  let e₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim aux_sym_5289 fun i => h_step_25668 (Fin.castSucc i))
  have he₀ : Function.Injective e₀ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₀, aux_sym_5289, h_step_25668, Fin.ext_iff] at hh ⊢ <;> omega
  have he₁ : Function.Injective e₁ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₁, aux_sym_5289, h_step_25668, Fin.ext_iff] at hh ⊢ <;> omega
  let E : Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ :=
    Sum.elim ![((small g : ℕ) : MvPolynomial _ ℤ) * X (h_step_25668 0) - 1, rename e₀ h_step_24671 * X (h_step_25668 1) - 1,
        rename e₁ h_step_32476 * X (h_step_25668 2) - 1]
      (Sum.elim (fun h => if h.1 ∈ S₀ then X (aux_sym_5289 h) else 0)
        (Sum.elim (fun h => if h.1 ∉ S then rename e₁ (h_step_53775 h) else 0)
          fun p => X (Sum.inr (Sum.inl p)) - rename e₁ (aux_sym_2497 p)))
  have hL2 : 2 ≤ ex^[109 * g + 68] g :=
    le_trans (by omega) (AuxNs5327.aux_le_lem_7877 g (k := 109 * g + 68) (by omega))
  have h_step_41736 : small g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := by
    have h1 := AuxNs5327.aux_le_lem_6476 g (k := 2) le_rfl
    have h2 : ex^[2] g ≤ ex^[109 * g + 68] g := AuxNs5327.aux_mono_lem_151 g (by omega)
    have h3 : 2 ^ ex^[2] g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h_step_8288 : ∀ j, aux_sym_388 (ex^[109 * g + 68] g + 3) (E j) := by
    rintro (k | h | h | p)
    · fin_cases k
      · exact mvpoly_lem_216 h_step_41736 _
      · exact of_mvpoly_lem_418 (aux_sym_10023 he₀ h_step_54484) _
      · exact of_mvpoly_lem_418 (aux_sym_10023 he₁ h_step_37162) _
    · show aux_sym_388 _ (if h.1 ∈ S₀ then X (aux_sym_5289 h) else 0)
      split_ifs
      · exact mvpoly_lem_226 (by omega) _
      · exact mvpoly_lem_83 _
    · show aux_sym_388 _ (if h.1 ∉ S then rename e₁ (h_step_53775 h) else 0)
      split_ifs
      all_goals first
        | exact mvpoly_lem_83 _
        | exact aux_sym_6714 (s := ex^[109 * g + 68] g + 1) (by omega) (aux_sym_10023 he₁ (h_step_35896 h))
    · exact aux_sym_6714 (by omega) (of_mvpoly_lem_142 (aux_sym_10023 he₁ (h_step_3583 p)) _)
  have h_step_26588 : ex^[109 * g + 68] g + 3 ≤ aux_decl_751 g := by
    have h1 := AuxNs5327.aux_le_lem_2192 (ex^[109 * g + 68] g)
    have h2 : ex (ex^[109 * g + 68] g) = ex^[109 * g + 69] g := (Function.iterate_succ_apply' ex _ g).symm
    have h3 := AuxNs5327.aux_lt_lem_512 (g := g) (k := 109 * g + 69) (by omega)
    omega
  obtain ⟨P, hPb, hP⟩ := mvpoly_aeval_iff_of_card_lem (card_le_lem_111 co aux_sym_8282 hrange) E h_step_8288
  refine ⟨P, fun i => aux_sym_6714 h_step_26588 (hPb i), ?_⟩
  intro L R _ _ _ ρ C hC z b
  have hvu : ∀ (u : Fin 3 → R) (k : Fin 3), Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u)) (h_step_25668 k) = u k :=
    fun u k => by simp [h_step_25668]
  have hvb : ∀ (u : Fin 3 → R) (h : Fin (2 * g)),
      Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u)) (aux_sym_5289 h) = b h := fun u h => by simp [aux_sym_5289]
  have hE : ∀ u : Fin 3 → R, (∀ j, aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (E j) = 0) ↔
      ((small g : R) * u 0 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (rename e₀ h_step_24671) * u 1 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (rename e₁ h_step_32476) * u 2 = 1) ∧
      (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) ∧
      (∀ h : Fin (2 * g), h.1 ∉ S →
        aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (rename e₁ (h_step_53775 h)) = 0) ∧
      ∀ p, z p = aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (rename e₁ (aux_sym_2497 p)) := by
    intro u
    constructor
    · intro H
      refine ⟨⟨?_, ?_, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun p => ?_⟩
      · have := H (Sum.inl 0)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 1)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 2)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inr (Sum.inl h))
        simpa [E, hh, hvb] using this
      · have := H (Sum.inr (Sum.inr (Sum.inl h)))
        simpa [E, hh] using this
      · have := H (Sum.inr (Sum.inr (Sum.inr p)))
        simpa [E, sub_eq_zero] using this
    · rintro ⟨⟨h0, h1, h2⟩, aux_sym_989, heq, hz⟩ (k | h | h | p)
      · fin_cases k
        · simp [E, hvu, h0]
        · simp [E, hvu, h1]
        · simp [E, hvu, h2]
      · by_cases hh : h.1 ∈ S₀
        · simp [E, hh, hvb, aux_sym_989 h hh]
        · simp [E, hh]
      · by_cases hh : h.1 ∈ S
        · simp [E, hh]
        · simp [E, hh, heq h hh]
      · simp [E, ← hz p]
  obtain ⟨σ, hσ⟩ := huniv L C (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hC.1 hC.2.2.1 hC.2.2.2
  let h_step_23937 : MvPolynomial (Fin (2 * g)) U →+* R := MvPolynomial.eval₂Hom (ρ.comp σ) b
  have h_step_41970 : ∀ a, h_step_23937 (ιB a) = ρ (σ a) := fun a => MvPolynomial.eval₂Hom_C _ _ _
  have h_step_13949 : ∀ h, h_step_23937 (X h) = b h := fun h => MvPolynomial.eval₂Hom_X' _ _ _
  have h_step_43341 : (small g : R) * ρ (σ t) = 1 := by
    rw [← map_natCast ρ, ← map_mul, ← map_natCast σ, ← map_mul, ht, map_one, map_one]
  have h_step_17995 : IsUnit (small g : R) := ⟨⟨_, _, h_step_43341, by rw [mul_comm]; exact h_step_43341⟩, rfl⟩
  have aux_sym_8794 : C.map ρ = aux_sym_5273.map h_step_23937 := by
    rw [← hσ, eq_of_ring_hom_lem_452, eq_of_ring_hom_lem_452]
    congr 1
    exact RingHom.ext fun a => (h_step_41970 a).symm
  have h_step_18653 : (C.map ρ).AuxNs91 := BaseChange.of_ring_hom_lem_37 ρ hC.1
  have h_step_35032 : (C.map ρ).aux_sym_7455 = S₀ := hC.2.2.2
  have h_step_18633 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) →
      ∀ k, h_step_23937 (γ₀ k) = Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u)) (e₀ k) := by
    intro u hu
    rintro (p | h | i)
    · show h_step_23937 (ιB _) = ρ (C.aux_sym_313 co p)
      rw [h_step_41970, ← hσ, eq_of_ring_hom_lem_181]
    · show h_step_23937 (X h) = Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u)) (aux_sym_5289 h)
      rw [h_step_13949, hvb]
    · show h_step_23937 (ιB t) = Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u)) (h_step_25668 0)
      rw [h_step_41970, hvu, hu]
  have h_step_48683 : ∀ u : Fin 3 → R, u 0 = ρ (σ t) → ∀ hm : IsUnit (h_step_23937 m0), h_step_23937 m0 * u 1 = 1 →
      ∀ k, IsLocalization.Away.lift m0 hm (γ₁ k) =
        Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u)) (e₁ k) := by
    intro u hu hm h1
    have hψ : ∀ a, IsLocalization.Away.lift m0 hm (lam a) = h_step_23937 a := IsLocalization.Away.lift_eq m0 hm
    rintro (p | h | i)
    · show IsLocalization.Away.lift m0 hm (lam (ιB _)) = ρ (C.aux_sym_313 co p)
      rw [hψ, h_step_41970, ← hσ, eq_of_ring_hom_lem_181]
    · show IsLocalization.Away.lift m0 hm (lam (X h)) =
        Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u)) (aux_sym_5289 h)
      rw [hψ, h_step_13949, hvb]
    · fin_cases i
      · show IsLocalization.Away.lift m0 hm (lam (ιB t)) =
          Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u)) (h_step_25668 0)
        rw [hψ, h_step_41970, hvu, hu]
      · show IsLocalization.Away.lift m0 hm (IsLocalization.Away.invSelf (S := Localization.Away m0) m0) =
          Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u)) (h_step_25668 1)
        rw [hvu]
        refine aux_eq_lem_5084 (a := h_step_23937 m0) ?_ (by simpa using h1)
        rw [← hψ m0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h_step_18871 : ∀ hm : IsUnit (h_step_23937 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (C.map ρ).finsetDef_398 S b (C'.map (IsLocalization.Away.lift m0 hm)) := by
    intro hm aux_sym_989
    have h_step_18540 : C.map ρ = aux_sym_5538.map (IsLocalization.Away.lift m0 hm) := by
      rw [aux_sym_8794, eq_of_ring_hom_lem_452]
      exact congrArg aux_sym_5273.map (IsLocalization.Away.lift_comp (S := Localization.Away m0) m0 hm).symm
    have h_step_4491 : b = IsLocalization.Away.lift m0 hm ∘ (lam ∘ X) := funext fun h => by
      simp only [Function.comp_apply]
      rw [IsLocalization.Away.lift_eq, h_step_13949]
    obtain ⟨Φ', h_step_43071, hcomm⟩ := (((aux_sym_10313.aux_sym_7914 _).2 1).2 h_step_31058 h_step_33399).2.2.1 R (IsLocalization.Away.lift m0 hm)
    have hiso := BaseChange.aux_lem_110 (IsLocalization.Away.lift m0 hm) h_step_39490 h_step_43071 hcomm
    rw [map_one] at h_step_43071 hiso
    refine ⟨fun h hh => aux_sym_989 h (h_step_35032 ▸ hh), BaseChange.of_ring_hom_lem_37 _ hC', h_step_37958, Φ', by rw [h_step_18540]; exact hiso, ?_⟩
    rw [h_step_18540, h_step_4491, eq_of_ring_hom_lem_402, hcomm, h_step_35477, BaseChange.eq_of_ring_hom_lem_282, map_one]
  have normal : ∀ hm : IsUnit (h_step_23937 m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (∀ h : Fin (2 * g), h.1 ∉ S →
        IsLocalization.Away.lift m0 hm ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) = 0) →
      (C'.map (IsLocalization.Away.lift m0 hm)).AuxNs285 := by
    intro hm aux_sym_989 heq
    refine ⟨((cells.aux_sym_7146 R g (C.map ρ) hg h_step_17995 h_step_18653).1 S b _ (h_step_18871 hm aux_sym_989)).1, fun h hh hnot => ?_⟩
    exact heq ⟨h, hh⟩ (by simpa [AuxStruct209.map, h_step_37958] using hnot)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨D, hD, hDz⟩
    have aux_sym_989 : ∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0 := fun h hh => hD.1.1 h (h_step_35032.symm ▸ hh)
    obtain ⟨-, h_step_38058, h_step_5815, h_step_51885, h_step_22877, h_step_7810⟩ := hD.1
    obtain ⟨h_step_3463, h_step_49367, h_step_32385⟩ := (((aux_sym_10313.aux_sym_7914 _).2 1).2 h_step_47630 h_step_6921).2.2.1 R h_step_23937
    rw [map_one] at h_step_49367
    have h_step_34229 : (C.map ρ).aux_sym_262 b = (aux_sym_5273.aux_sym_262 X).map h_step_23937 := by
      rw [aux_sym_8794, ← eq_of_ring_hom_lem_402]
      congr 1
      exact funext fun h => (h_step_13949 h).symm
    have h_step_21346 : AuxNs2916 (2 * g) ((C.map ρ).aux_sym_262 b) := MvpolyLaurentNs16.aux_lem_18870 h_step_18653 le_rfl b
    have h_step_4284 : h_step_51885 = h_step_3463 := (aux_sym_10313.root R (2 * g) _ (by omega) (aux_lem_21159 hg h_step_43341) h_step_21346).unique
      ⟨h_step_22877.1, h_step_7810⟩ ⟨h_step_49367, by rw [h_step_34229, h_step_32385, h_step_7588, BaseChange.eq_of_ring_hom_lem_282, map_one]⟩
    have hm : IsUnit (h_step_23937 m0) := by
      have hu := (aux_sym_10313.move R g (C.map ρ) 1 h_step_51885 S h_step_18653 h_step_22877.1 hS).2 ⟨D, h_step_38058, h_step_5815, h_step_22877⟩
      rw [h_step_4284, aux_sym_8794, eq_of_laurent_ring_hom_lem_10 aux_sym_5273 h_step_23937 h_step_32385 S, ← hm0] at hu
      exact hu
    have h_step_22825 : D = C'.map (IsLocalization.Away.lift m0 hm) :=
      ((cells.aux_sym_7146 R g (C.map ρ) hg h_step_17995 h_step_18653).1 S b _ (h_step_18871 hm aux_sym_989)).2.1 D hD.1
    let u : Fin 3 → R := ![ρ (σ t), ↑hm.unit⁻¹, ↑hD.2.2.unit⁻¹]
    have hu0 : u 0 = ρ (σ t) := rfl
    have h1 : h_step_23937 m0 * u 1 = 1 := hm.mul_val_inv
    refine ⟨u, fun i => ?_⟩
    revert i
    rw [hP R]
    refine (hE u).2 ⟨⟨h_step_43341, ?_, ?_⟩, aux_sym_989, fun h hh => ?_, fun p => ?_⟩
    · rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₀ e₀ _ h_step_23937 (h_step_18633 u hu0) h_step_24671, h_step_30683]
      exact h1
    · rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₁ e₁ _ _ (h_step_48683 u hu0 hm h1) h_step_32476, h_step_49126, ← BaseChange.of_ring_hom_lem_74, ← h_step_22825]
      exact hD.2.2.mul_val_inv
    · rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₁ e₁ _ _ (h_step_48683 u hu0 hm h1) (h_step_53775 h), hQe h]
      have := hD.2.1.2 h.1 h.2 (by rw [h_step_5815]; exact hh)
      rw [h_step_22825] at this
      exact this
    · rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₁ e₁ _ _ (h_step_48683 u hu0 hm h1) (aux_sym_2497 p), hQz p, ← eq_of_ring_hom_lem_181, ← h_step_22825, hDz]
  · rintro ⟨u, hu⟩
    rw [hP R] at hu
    obtain ⟨⟨h0, h1, h2⟩, aux_sym_989, heq, hz⟩ := (hE u).1 hu
    have hu0 : u 0 = ρ (σ t) := aux_eq_lem_5084 h0 h_step_43341
    rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₀ e₀ _ h_step_23937 (h_step_18633 u hu0) h_step_24671, h_step_30683] at h1
    have hm : IsUnit (h_step_23937 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₁ e₁ _ _ (h_step_48683 u hu0 hm h1) h_step_32476, h_step_49126] at h2
    refine ⟨C'.map (IsLocalization.Away.lift m0 hm), ⟨h_step_18871 hm aux_sym_989, normal hm aux_sym_989 fun h hh => ?_, ?_⟩, ?_⟩
    · have := heq h hh
      rwa [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₁ e₁ _ _ (h_step_48683 u hu0 hm h1) (h_step_53775 h), hQe h] at this
    · rw [BaseChange.of_ring_hom_lem_74]
      exact ⟨⟨_, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    · funext p
      rw [eq_of_ring_hom_lem_181, ← hQz p, ← aeval_eq_of_mvpoly_ring_hom_lem_29 γ₁ e₁ _ _ (h_step_48683 u hu0 hm h1) (aux_sym_2497 p), ← hz p]
  · intro u hu u' hu'
    simp only [Set.mem_ofPred_eq] at hu hu'
    rw [hP R] at hu hu'
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := (hE u).1 hu
    obtain ⟨⟨h_step_51736, h_step_48525, h2'⟩, -⟩ := (hE u').1 hu'
    have hu0 : u 0 = ρ (σ t) := aux_eq_lem_5084 h0 h_step_43341
    have h_step_42436 : u' 0 = ρ (σ t) := aux_eq_lem_5084 h_step_51736 h_step_43341
    rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₀ e₀ _ h_step_23937 (h_step_18633 u hu0) h_step_24671, h_step_30683] at h1
    rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₀ e₀ _ h_step_23937 (h_step_18633 u' h_step_42436) h_step_24671, h_step_30683] at h_step_48525
    have hm : IsUnit (h_step_23937 m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₁ e₁ _ _ (h_step_48683 u hu0 hm h1) h_step_32476, h_step_49126] at h2
    rw [aeval_eq_of_mvpoly_ring_hom_lem_29 γ₁ e₁ _ _ (h_step_48683 u' h_step_42436 hm h_step_48525) h_step_32476, h_step_49126] at h2'
    funext k
    fin_cases k
    · exact hu0.trans h_step_42436.symm
    · exact aux_eq_lem_5084 h1 h_step_48525
    · exact aux_eq_lem_5084 h2 h2'

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
