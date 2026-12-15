import Proofs.CoreArithmetic.ConeWittSubspaceSystem
import Proofs.ArtinGalois.ConeSymm

noncomputable section

open MvPolynomial

namespace Arithmetic2.MilnorWood.Cone

private def IsArtinGaloisLtPred52 {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (len : ℕ) (l : Fin len) : R :=
  if h : (l : ℕ) < n then f ⟨l, h⟩ else 0

private def System.artinGaloisDef_1044 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) : Fin 4 → Fin len → R :=
  ![IsArtinGaloisLtPred52 (symm (Q.abelian_heights_le_lem_14 z) n₁) len, IsArtinGaloisLtPred52 (symm (Q.den z) n₁) len,
    IsArtinGaloisLtPred52 (symm (Q.schemes_curves_prop_lem_1272 S z) n₂) len, IsArtinGaloisLtPred52 (symm (Q.IsMatrixLinearPropPred S z) n₂) len]

private lemma artin_galois_eq_lem_8004 {L M : Type} [Field L] [Field M] (f : L →+* M)
    (O : ValuationSubring L) : ∃ O' : ValuationSubring M, O'.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, ValuationSubring.ext _ _ fun x => ⟨fun hfx => ?_, fun hx => hA ⟨x, hx⟩⟩⟩
  rw [ValuationSubring.mem_comap] at hfx
  by_contra hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have hunit : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hinv⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext (by
      simp [inv_mul_cancel₀ ((map_ne_zero f).mpr hx0)])⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map _ _ hunit)
  have : (u : L) = x := by
    have h := congrArg Subtype.val hu
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h
    field_simp at h
    exact h
  exact hx (this ▸ u.2)

private lemma val_iff_lem_254 {L M : Type} [Field L] [Field M] (f : L →+* M) (O : ValuationSubring M)
    (a b : L) : (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (a b : F), b ≠ 0 →
      (A.valuation a ≤ A.valuation b ↔ a / b ∈ A) := by
    intro F _ A a b hb
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [key _ _ _ hb, key _ _ _ ((map_ne_zero f).mpr hb), ValuationSubring.mem_comap, map_div₀]

private lemma artin_galois_iff_lem_738 {ι κ Γ : Type} [Finite κ] [Nonempty κ] [LinearOrder Γ] (f : ι → Γ) (g : κ → Γ) :
    (∃ j, ∀ i, f i ≤ g j) ↔ ∀ i, ∃ j, f i ≤ g j := by
  refine ⟨fun ⟨j, hj⟩ i => ⟨j, hj i⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max g
  exact ⟨j, fun i => (h i).elim fun j' h' => h'.trans (hj j')⟩

private lemma val_iff_of_card_lem (hS : GaloisCardValStruct) {M ι κ : Type} [Field M] [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] (O : ValuationSubring M) (a : ι → M) (b : κ → M) (c : M) {n len : ℕ}
    (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n) (hn : n ≤ len) :
    (∀ l, ∃ l', O.valuation (c ^ n.factorial * IsArtinGaloisLtPred52 (symm a n) len l) ≤
      O.valuation (IsArtinGaloisLtPred52 (symm b n) len l')) ↔ ∀ i, ∃ j, O.valuation (c * a i) ≤ O.valuation (b j) := by
  set v := O.valuation
  have hn₀ : 0 < n := Fintype.card_pos.trans_le hι
  have hfac : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  obtain ⟨hA₁, hA₂⟩ := (hS M ι a n hι).1 O
  obtain ⟨hB₁, hB₂⟩ := (hS M κ b n hκ).1 O
  have h_step_hyp_20100 : ∀ {e : Fin n → M} {k : Fin n}, IsArtinGaloisLtPred52 e len ⟨k, k.2.trans_le hn⟩ = e k := by
    intro e k
    simp [IsArtinGaloisLtPred52]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ s t : ValuationSubring.ValueGroup O, s ^ n.factorial ≤ t ^ n.factorial ↔ s ≤ t :=
    fun s t => pow_le_pow_iff_left₀ zero_le zero_le hfac
  calc (∀ l, ∃ l', v (c ^ n.factorial * IsArtinGaloisLtPred52 (symm a n) len l) ≤ v (IsArtinGaloisLtPred52 (symm b n) len l'))
      ↔ ∀ k, ∃ k', v (c ^ n.factorial * symm a n k) ≤ v (symm b n k') := by
        constructor
        · intro H k
          obtain ⟨l', hl'⟩ := H ⟨k, k.2.trans_le hn⟩
          rw [h_step_hyp_20100] at hl'
          by_cases hl : (l' : ℕ) < n
          · exact ⟨⟨l', hl⟩, by simpa [IsArtinGaloisLtPred52, hl] using hl'⟩
          · refine ⟨⟨0, hn₀⟩, hl'.trans ?_⟩
            simp [IsArtinGaloisLtPred52, hl]
        · intro H l
          by_cases hl : (l : ℕ) < n
          · obtain ⟨k', hk'⟩ := H ⟨l, hl⟩
            exact ⟨⟨k', k'.2.trans_le hn⟩, by simpa [IsArtinGaloisLtPred52, hl] using hk'⟩
          · exact ⟨⟨0, hn₀.trans_le hn⟩, by simp [IsArtinGaloisLtPred52, hl]⟩
    _ ↔ ∀ i, ∃ j, v (c * a i) ≤ v (b j) := by
        constructor
        · intro H i
          obtain ⟨k, hk⟩ := hA₁ i
          obtain ⟨k', hk'⟩ := H k
          obtain ⟨j, hj⟩ := hB₂ k'
          refine ⟨j, (deriv_coeff_nat_deg_le_lem_6 _ _).mp ?_⟩
          calc v (c * a i) ^ n.factorial = v c ^ n.factorial * v (a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v c ^ n.factorial * v (symm a n k) := by gcongr
            _ = v (c ^ n.factorial * symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v (symm b n k') := hk'
            _ ≤ v (b j) ^ n.factorial := hj
        · intro H k
          obtain ⟨i, hi⟩ := hA₂ k
          obtain ⟨j, hj⟩ := H i
          obtain ⟨k', hk'⟩ := hB₁ j
          refine ⟨k', ?_⟩
          calc v (c ^ n.factorial * symm a n k) = v c ^ n.factorial * v (symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v c ^ n.factorial * v (a i) ^ n.factorial := by gcongr
            _ = v (c * a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v (b j) ^ n.factorial := (deriv_coeff_nat_deg_le_lem_6 _ _).mpr hj
            _ ≤ v (symm b n k') := hk'

private lemma artin_galois_exists_of_card_lem_4 (hS : GaloisCardValStruct) {M ι : Type} [Field M] [Fintype ι] [Nonempty ι]
    (a : ι → M) {n len : ℕ} (hι : Fintype.card ι ≤ n) (hn : n ≤ len) (ha : ∃ i, a i ≠ 0) :
    ∃ l, IsArtinGaloisLtPred52 (symm a n) len l ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := ((hS M ι a n hι).1 ⊤).1 i
  refine ⟨⟨k, k.2.trans_le hn⟩, fun h0 => hi ?_⟩
  simp only [IsArtinGaloisLtPred52, k.2, dite_true, Fin.eta] at h0
  rw [h0, map_zero, le_zero_iff, pow_eq_zero_iff (Nat.factorial_ne_zero n)] at hk
  exact (Valuation.zero_iff _).mp hk

private lemma artin_galois_eq_lem_44 {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R') (a : ι → R) (n : ℕ)
    (k : Fin n) : f (symm a n k) = symm (f ∘ a) n k := by
  simp only [symm, map_pow, Finset.esymm_map_val, map_sum, map_prod, Function.comp_apply]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_142 {R R' σ : Type} [CommRing R] [CommRing R'] (f : R →+* R') (z : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval z P) = aeval (f ∘ z) P :=
  comp_aeval_apply (f := z) f.toIntAlgHom P

private lemma System.artin_galois_eq_lem_38 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (z : ι → Fin Q.N → R) (t : ι → Fin Q.N) : f (Q.abelian_heights_le_lem_14 z t) = Q.abelian_heights_le_lem_14 (fun i => f ∘ z i) t := by
  simp only [System.abelian_heights_le_lem_14, System.artinGaloisDef_806, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.artin_galois_eq_lem_52 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (z : ι → Fin Q.N → R) (t : ι × (ι → Fin Q.N)) :
    f (Q.den z t) = Q.den (fun i => f ∘ z i) t := by
  simp only [System.den, System.artinGaloisDef_806, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.artin_galois_eq_lem_8720 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.artin_galois_exists_lem_16 S z i p) = Q.artin_galois_exists_lem_16 S (fun i => f ∘ z i) i p := by
  obtain ⟨p₁, p₂⟩ := p
  cases p₁ <;> cases p₂ <;> simp only [System.artin_galois_exists_lem_16, Option.elim, map_mul, map_one, polynomial_rings_eq_of_mvpoly_poly_lem_142] <;> rfl

private lemma System.artin_galois_eq_lem_10178 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.schemes_curves_prop_lem_1272 S z t) = Q.schemes_curves_prop_lem_1272 S (fun i => f ∘ z i) t := by
  simp only [System.schemes_curves_prop_lem_1272, map_prod, Q.artin_galois_eq_lem_8720]

private lemma System.artin_galois_eq_lem_5910 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    f (Q.IsMatrixLinearPropPred S z t) = Q.IsMatrixLinearPropPred S (fun i => f ∘ z i) t := by
  simp only [System.IsMatrixLinearPropPred, map_mul, map_prod, Q.artin_galois_eq_lem_8720, polynomial_rings_eq_of_mvpoly_poly_lem_142]

private lemma artin_galois_eq_lem_1780 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : Fin n → R)
    (len : ℕ) (l : Fin len) : f (IsArtinGaloisLtPred52 g len l) = IsArtinGaloisLtPred52 (f ∘ g) len l := by
  unfold IsArtinGaloisLtPred52
  split_ifs <;> simp

private lemma System.artin_galois_eq_lem_2826 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι]
    [DecidableEq ι] (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) (k : Fin 4) (l : Fin len) :
    f (Q.artinGaloisDef_1044 S z n₁ n₂ len k l) = Q.artinGaloisDef_1044 S (fun i => f ∘ z i) n₁ n₂ len k l := by
  have hnum : f ∘ Q.abelian_heights_le_lem_14 z = Q.abelian_heights_le_lem_14 (fun i => f ∘ z i) := funext (Q.artin_galois_eq_lem_38 f z)
  have hden : f ∘ Q.den z = Q.den (fun i => f ∘ z i) := funext (Q.artin_galois_eq_lem_52 f z)
  have h_step_hyp_23802 : f ∘ Q.schemes_curves_prop_lem_1272 S z = Q.schemes_curves_prop_lem_1272 S (fun i => f ∘ z i) := funext (Q.artin_galois_eq_lem_10178 f S z)
  have h_step_hyp_58940 : f ∘ Q.IsMatrixLinearPropPred S z = Q.IsMatrixLinearPropPred S (fun i => f ∘ z i) := funext (Q.artin_galois_eq_lem_5910 f S z)
  fin_cases k <;>
    simp only [System.artinGaloisDef_1044, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, artin_galois_eq_lem_1780] <;>
    congr 1 <;> funext m <;> simp only [Function.comp_apply, artin_galois_eq_lem_44, hnum, hden, h_step_hyp_23802, h_step_hyp_58940]

private lemma System.artin_galois_eq_lem_7808 (hL : IsNcardIffPred) (Q : System) {K L : Type} [Field K] [Field L]
    [Algebra K L] (x : Fin Q.N → K) (σ : L ≃ₐ[K] L) :
    ∃ e : Q.forms (algebraMap K L ∘ x) ≃ Q.forms (algebraMap K L ∘ x), ∀ i, (e i).1 = (i.1.1, σ ∘ i.1.2) := by
  have hmem : ∀ τ : L ≃ₐ[K] L, ∀ i : Q.forms (algebraMap K L ∘ x),
      (i.1.1, τ ∘ i.1.2) ∈ Q.forms (algebraMap K L ∘ x) := by
    intro τ i
    have h := (hL Q L L (τ : L →+* L) (algebraMap K L ∘ x)).2.1 i.1 i.2
    have hx : (τ : L →+* L) ∘ (algebraMap K L ∘ x) = algebraMap K L ∘ x := funext fun p => τ.commutes (x p)
    rw [hx] at h
    exact h
  refine ⟨⟨fun i => ⟨_, hmem σ i⟩, fun i => ⟨_, hmem σ.symm i⟩, fun i => ?_, fun i => ?_⟩, fun i => rfl⟩ <;>
    exact Subtype.ext (Prod.ext rfl (funext fun p => by simp))

private lemma System.artin_galois_eq_lem_2198 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (z : ι → Fin Q.N → R)
    (e : ι ≃ ι) (t : ι → Fin Q.N) : Q.abelian_heights_le_lem_14 (z ∘ e) t = Q.abelian_heights_le_lem_14 z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [System.artinGaloisDef_806]

private lemma System.artin_galois_eq_lem_5628 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (t : ι × (ι → Fin Q.N)) :
    Q.den (z ∘ e) t = Q.den z (e t.1, t.2 ∘ e.symm) :=
  Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by simp [System.artinGaloisDef_806]

private lemma System.artin_galois_eq_lem_5980 (Q : System) {R ι : Type} [CommRing R] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (i : ι)
    (p : Option (Fin Q.N) × Option (Fin Q.q)) : Q.artin_galois_exists_lem_16 S (z ∘ e) i p = Q.artin_galois_exists_lem_16 S z (e i) p := by
  simp [System.artin_galois_exists_lem_16, hS]

private lemma System.artin_galois_eq_lem_2450 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    Q.schemes_curves_prop_lem_1272 S (z ∘ e) t = Q.schemes_curves_prop_lem_1272 S z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [Q.artin_galois_eq_lem_5980 S z e hS]

private lemma System.artin_galois_eq_lem_8938 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    Q.IsMatrixLinearPropPred S (z ∘ e) t = Q.IsMatrixLinearPropPred S z ((e t.1.1, t.1.2), t.2 ∘ e.symm) := by
  unfold System.IsMatrixLinearPropPred
  congr 1
  · simp [hS]
  · exact Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by
      simp [Q.artin_galois_eq_lem_5980 S z e hS]

private lemma System.artin_galois_prop_of_galois_card_lem_2 (hS : GaloisCardValStruct) (hL : IsNcardIffPred) (Q : System) {K L : Type} [Field K]
    [Field L] [Algebra K L] [IsGalois K L] (x : Fin Q.N → K) [Fintype (Q.forms (algebraMap K L ∘ x))]
    [DecidableEq (Q.forms (algebraMap K L ∘ x))] [Nonempty (Q.forms (algebraMap K L ∘ x))] [Nonempty (Fin Q.N)]
    [Nonempty (Fin Q.q)] {n₁ n₂ len : ℕ}
    (h₁ : Fintype.card (Q.forms (algebraMap K L ∘ x) × (Q.forms (algebraMap K L ∘ x) → Fin Q.N)) ≤ n₁)
    (h₁' : Fintype.card (Q.forms (algebraMap K L ∘ x) → Fin Q.N) ≤ n₁)
    (h₂ : Fintype.card ((Q.forms (algebraMap K L ∘ x) × Fin Q.q) ×
      (Q.forms (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂)
    (h₂' : Fintype.card (Q.forms (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂)
    (k : Fin 4) (l : Fin len) :
    Q.artinGaloisDef_1044 (fun i : Q.forms (algebraMap K L ∘ x) => i.1.1) (fun i => i.1.2) n₁ n₂ len k l ∈
      (algebraMap K L).range := by
  set S : Q.forms (algebraMap K L ∘ x) → Fin Q.r := fun i => i.1.1
  set z : Q.forms (algebraMap K L ∘ x) → Fin Q.N → L := fun i => i.1.2
  have key : ∀ σ : L ≃ₐ[K] L, ∃ e : Q.forms (algebraMap K L ∘ x) ≃ Q.forms (algebraMap K L ∘ x),
      (∀ i, S (e i) = S i) ∧ (fun i => (σ : L →+* L) ∘ z i) = z ∘ e := by
    intro σ
    obtain ⟨e, he⟩ := Q.artin_galois_eq_lem_7808 hL x σ
    exact ⟨e, fun i => by simp [S, he], funext fun i => by simp [z, he]⟩
  have schemes_curves_eq_lem_3492 : ∀ {n : ℕ} (a : Fin n → L), (∀ m, a m ∈ (algebraMap K L).range) →
      IsArtinGaloisLtPred52 a len l ∈ (algebraMap K L).range := by
    intro n a ha
    unfold IsArtinGaloisLtPred52
    split_ifs
    · exact ha _
    · exact zero_mem _
  fin_cases k <;> simp only [System.artinGaloisDef_1044, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    refine schemes_curves_eq_lem_3492 _ fun m => ?_
  · refine (hS L _ (Q.abelian_heights_le_lem_14 z) n₁ h₁').2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.artin_galois_eq_lem_38 (σ : L →+* L) z t
    rw [he, Q.artin_galois_eq_lem_2198] at h
    exact h
  · refine (hS L _ (Q.den z) n₁ h₁).2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.artin_galois_eq_lem_52 (σ : L →+* L) z t
    rw [he, Q.artin_galois_eq_lem_5628] at h
    exact h
  · refine (hS L _ (Q.schemes_curves_prop_lem_1272 S z) n₂ h₂').2 K (fun σ => ?_) m
    obtain ⟨e, h_sum_hyp_216, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.artin_galois_eq_lem_10178 (σ : L →+* L) S z t
    rw [he, Q.artin_galois_eq_lem_2450 S z e h_sum_hyp_216] at h
    exact h
  · refine (hS L _ (Q.IsMatrixLinearPropPred S z) n₂ h₂).2 K (fun σ => ?_) m
    obtain ⟨e, h_sum_hyp_216, he⟩ := key σ
    refine ⟨(e.prodCongr (Equiv.refl _)).prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.artin_galois_eq_lem_5910 (σ : L →+* L) S z t
    rw [he, Q.artin_galois_eq_lem_8938 S z e h_sum_hyp_216] at h
    exact h

private lemma System.ncard_le_lem_48 (hL : IsNcardIffPred) (Q : System) {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : Fin Q.N → K) (hx : Q.CombinatoricsGraphNs2 (algebraMap K L ∘ x)) :
    (Q.forms (algebraMap K (AlgebraicClosure K) ∘ x)).encard ≤ (Q.forms (algebraMap K L ∘ x)).encard := by
  let φ : AlgebraicClosure K →+* AlgebraicClosure L :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  have hφ : φ ∘ (algebraMap K (AlgebraicClosure K) ∘ x) = algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x) :=
    funext fun p => by
      change (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (algebraMap K _ (x p)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
      rfl
  calc _ ≤ (Q.forms (algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x))).encard := by
        refine Set.encard_le_encard_of_injOn (f := fun z => (z.1, φ ∘ z.2)) (fun z hz => ?_) ?_
        · have h := (hL Q _ _ φ (algebraMap K (AlgebraicClosure K) ∘ x)).2.1 z hz
          rw [hφ] at h
          exact h
        · intro z _ z' _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (funext fun p => φ.injective (congrFun h.2 p))
    _ = _ := ((hL Q L (AlgebraicClosure L) (algebraMap L _) _).2.2 hx).2.1

theorem artin_galois_eq_lem_5228 : IsArtinGaloisEqPred952 := by
  intro h_step_hyp_22306 h_step_hyp_38192 h_step_hyp_32066 h_step_hyp_15928 h_eq_hyp_244 Q K L _ _ _ _ c x hQ hx hxL hc
  classical
  let coreArithmeticDef_2134 : Fin Q.N → AlgebraicClosure K := algebraMap K (AlgebraicClosure K) ∘ x
  have hxb : Q.IsWittSubspacePropPred52 coreArithmeticDef_2134 := (h_eq_hyp_244 Q K (AlgebraicClosure K) (algebraMap K _) x).1.2 hx
  obtain ⟨hfin, T, hT⟩ := h_step_hyp_32066 Q (AlgebraicClosure K) coreArithmeticDef_2134 hQ hxb
  have : Fintype (Q.forms coreArithmeticDef_2134) := hfin.fintype
  have hcard : Fintype.card (Q.forms coreArithmeticDef_2134) ≤ c := by
    have h := (Q.ncard_le_lem_48 h_eq_hyp_244 x hxL).trans hc
    rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h
  have hbase := (hQ.point _ coreArithmeticDef_2134 hxb).1
  have : Nonempty (Q.forms coreArithmeticDef_2134) := ⟨⟨_, hbase⟩⟩
  have : Nonempty (Fin Q.N) := ⟨((hQ.point _ coreArithmeticDef_2134 hxb).2.2.1 _ hbase).choose⟩
  have : Nonempty (Fin Q.q) := ⟨hx.2.choose⟩
  let S : Q.forms coreArithmeticDef_2134 → Fin Q.r := fun i => i.1.1
  let n₁ := (Q.N + 1) ^ (c + 1) * (c + 1)
  let n₂ := Fintype.card (Q.forms coreArithmeticDef_2134 → Option (Fin Q.N) × Option (Fin Q.q)) +
    Fintype.card ((Q.forms coreArithmeticDef_2134 × Fin Q.q) × (Q.forms coreArithmeticDef_2134 → Option (Fin Q.N) × Option (Fin Q.q)))
  let len := n₁ + n₂ + Q.N
  have deriv_coeff_nat_deg_le_lem_6 : Q.N ^ Fintype.card (Q.forms coreArithmeticDef_2134) ≤ (Q.N + 1) ^ (c + 1) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h₁' : Fintype.card (Q.forms coreArithmeticDef_2134 → Fin Q.N) ≤ n₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact deriv_coeff_nat_deg_le_lem_6.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₁ : Fintype.card (Q.forms coreArithmeticDef_2134 × (Q.forms coreArithmeticDef_2134 → Fin Q.N)) ≤ n₁ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul deriv_coeff_nat_deg_le_lem_6 (by omega)
  have h₂' : Fintype.card (Q.forms coreArithmeticDef_2134 → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂ := Nat.le_add_right _ _
  have h₂ : Fintype.card ((Q.forms coreArithmeticDef_2134 × Fin Q.q) × (Q.forms coreArithmeticDef_2134 → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂ :=
    Nat.le_add_left _ _
  have hn₁ : n₁ ≤ len := by omega
  have hn₂ : n₂ ≤ len := by omega
  have hlen : 0 < len := lt_of_lt_of_le (by positivity) hn₁
  have : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
  let A : Fin 4 → Fin len → AlgebraicClosure K := Q.artinGaloisDef_1044 S (fun i => i.1.2) n₁ n₂ len
  have hA : ∀ k l, A k l ∈ (algebraMap K (AlgebraicClosure K)).range :=
    Q.artin_galois_prop_of_galois_card_lem_2 h_step_hyp_22306 h_eq_hyp_244 x h₁ h₁' h₂ h₂'
  let y : AlgebraicClosure K → K := Function.invFun (algebraMap K (AlgebraicClosure K))
  have hy : ∀ k l, algebraMap K _ (y (A k l)) = A k l := fun k l => Function.invFun_eq (hA k l)
  obtain ⟨R₀, R, j, hR₀, hT₀, hTR, hj, hρ⟩ := h_step_hyp_15928 K (AlgebraicClosure K)
    (Finset.univ.image x ∪ Finset.univ.image fun kl : Fin 4 × Fin len => y (A kl.1 kl.2)) T
  obtain ⟨xR, matrixMatrixDef_34, hxR, h_mem_hyp_2100, hspec⟩ := hT R hTR
  have hx₀ : ∀ p, x p ∈ R₀ := fun p => hT₀ (by simp)
  have hw₀ : ∀ k l, y (A k l) ∈ R₀ := fun k l =>
    hT₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, l))))
  let x' : Fin Q.N → R₀ := fun p => ⟨x p, hx₀ p⟩
  let u : Fin Q.N → R₀ := fun p => if 0 < Q.wt p then x' p ^ (Q.W / (Q.wt p).toNat) else 0
  have hu : ∀ p, (u p : K) = Q.pow x p := fun p => by
    simp only [u, System.pow]; split_ifs <;> simp [x']
  have h_step_hyp_22216 : ∀ {F : Type} [Field F] (f : R₀ →+* F) p, f (u p) = Q.pow (f ∘ x') p := fun f p => by
    simp only [u, System.pow]; split_ifs <;> simp
  let h_step_hyp_23128 : Fin 4 → Fin len → R₀ := fun k l => ⟨y (A k l), hw₀ k l⟩
  let w : Fin 5 → Fin len → R₀ := ![h_step_hyp_23128 0, h_step_hyp_23128 1, h_step_hyp_23128 2, h_step_hyp_23128 3, IsArtinGaloisLtPred52 u len]
  have hw0 : w 0 = h_step_hyp_23128 0 := rfl
  have hw1 : w 1 = h_step_hyp_23128 1 := rfl
  have core_arithmetic_exists_lem_718 : w 2 = h_step_hyp_23128 2 := rfl
  have h_le_hyp_7358 : w 3 = h_step_hyp_23128 3 := rfl
  have schemes_curves_eq_lem_3492 : ∀ {R' : Type} [Zero R'] {n : ℕ} (g : Fin n → R') (h : n ≤ len) (p : Fin n),
      IsArtinGaloisLtPred52 g len ⟨p, lt_of_lt_of_le p.2 h⟩ = g p := fun g h p => by simp [IsArtinGaloisLtPred52]
  refine ⟨R₀, x', len, w, hR₀, fun p => rfl, ?_, ?_⟩
  swap
  · ext a
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · show ((IsArtinGaloisLtPred52 u len l : R₀) : K) = 0 ∨ ∃ p, Q.pow x p = ((IsArtinGaloisLtPred52 u len l : R₀) : K)
        unfold IsArtinGaloisLtPred52
        split_ifs with h
        · exact Or.inr ⟨_, (hu _).symm⟩
        · exact Or.inl rfl
    · rintro (rfl | ⟨p, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨p, by omega⟩, ?_⟩
        show ((IsArtinGaloisLtPred52 u len ⟨p, _⟩ : R₀) : K) = _
        rw [schemes_curves_eq_lem_3492 u (by omega) p, hu]
  intro L' _ _ ρ₀
  obtain ⟨ρ, h_le_hyp_5530⟩ := hρ (AlgebraicClosure L') ((algebraMap L' (AlgebraicClosure L')).comp ρ₀)
  have key : ∀ (r : R₀) (a : R), algebraMap K (AlgebraicClosure K) r = (a : AlgebraicClosure K) →
      algebraMap L' (AlgebraicClosure L') (ρ₀ r) = ρ a := by
    intro r a h
    have : j r = a := Subtype.ext ((hj r).trans h)
    rw [← this, ← RingHom.comp_apply ρ, h_le_hyp_5530]
    rfl
  let IsMatrixLinearExistsPred624 : Q.forms coreArithmeticDef_2134 → Fin Q.N → AlgebraicClosure L' := fun i => ρ ∘ matrixMatrixDef_34 i
  obtain ⟨h_step_hyp_14354, h_step_hyp_12414⟩ := hspec (AlgebraicClosure L') ρ
  have h_step_hyp_48178 : ⇑(algebraMap L' (AlgebraicClosure L')) ∘ (⇑ρ₀ ∘ x') = ⇑ρ ∘ xR :=
    funext fun p => key _ _ (hxR p).symm
  have hzb : (fun i : Q.forms coreArithmeticDef_2134 => i.1.2) = fun i => R.val ∘ matrixMatrixDef_34 i :=
    funext fun i => funext fun p => (h_mem_hyp_2100 i p).symm
  have h_mem_hyp_3364 : ∀ k l, algebraMap L' (AlgebraicClosure L') (ρ₀ (h_step_hyp_23128 k l)) = Q.artinGaloisDef_1044 S IsMatrixLinearExistsPred624 n₁ n₂ len k l := by
    intro k l
    have h : algebraMap K _ ((h_step_hyp_23128 k l : R₀) : K) = ((Q.artinGaloisDef_1044 S matrixMatrixDef_34 n₁ n₂ len k l : R) : AlgebraicClosure K) := by
      show algebraMap K _ (y (A k l)) = _
      rw [hy]
      exact (congrArg (fun z => Q.artinGaloisDef_1044 S z n₁ n₂ len k l) hzb).trans
        (Q.artin_galois_eq_lem_2826 R.val.toRingHom S matrixMatrixDef_34 n₁ n₂ len k l).symm
    exact (key _ _ h).trans (Q.artin_galois_eq_lem_2826 _ _ _ _ _ _ _ _)
  have matrix_linear_exists_lem_288 : Q.IsWittSubspacePropPred52 (ρ₀ ∘ x') := (h_eq_hyp_244 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).1.1 (h_step_hyp_48178 ▸ h_step_hyp_14354)
  obtain ⟨hnum, hden, h_step_hyp_58940, zmodDef_48⟩ := h_step_hyp_38192 Q (AlgebraicClosure L') (Q.forms coreArithmeticDef_2134) S IsMatrixLinearExistsPred624 (ρ ∘ xR) hQ h_step_hyp_14354 h_step_hyp_12414
  have coeff_ne_zero_of_val_lem : ∀ k, (∃ l, Q.artinGaloisDef_1044 S IsMatrixLinearExistsPred624 n₁ n₂ len k l ≠ 0) → ∃ l, ρ₀ (h_step_hyp_23128 k l) ≠ 0 := by
    rintro k ⟨l, hl⟩
    exact ⟨l, fun h => hl (by rw [← h_mem_hyp_3364, h, map_zero])⟩
  have h_step_hyp_23802 : ∃ t, Q.schemes_curves_prop_lem_1272 S IsMatrixLinearExistsPred624 t ≠ 0 := by
    obtain ⟨t, ht⟩ := h_step_hyp_58940
    obtain ⟨t', h⟩ := (zmodDef_48 ⊤).1 t
    refine ⟨t', fun h0 => ht ?_⟩
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine ⟨matrix_linear_exists_lem_288, ?_, fun O => ?_⟩
  · intro i
    fin_cases i
    · exact coeff_ne_zero_of_val_lem 0 (artin_galois_exists_of_card_lem_4 h_step_hyp_22306 _ h₁' hn₁ hnum)
    · exact coeff_ne_zero_of_val_lem 1 (artin_galois_exists_of_card_lem_4 h_step_hyp_22306 _ h₁ hn₁ hden)
    · exact coeff_ne_zero_of_val_lem 2 (artin_galois_exists_of_card_lem_4 h_step_hyp_22306 _ h₂' hn₂ h_step_hyp_23802)
    · exact coeff_ne_zero_of_val_lem 3 (artin_galois_exists_of_card_lem_4 h_step_hyp_22306 _ h₂ hn₂ h_step_hyp_58940)
    · obtain ⟨p, hp, hp0⟩ := (hQ.point L' _ matrix_linear_exists_lem_288).2.2.1 _ (hQ.point L' _ matrix_linear_exists_lem_288).1
      refine ⟨⟨p, by omega⟩, ?_⟩
      show ρ₀ (IsArtinGaloisLtPred52 u len ⟨p, _⟩) ≠ 0
      rw [schemes_curves_eq_lem_3492 u (by omega) p, h_step_hyp_22216, System.pow, ite_eq_left (hQ.weights.2.2 p hp)]
      exact pow_ne_zero _ hp0
  obtain ⟨O', rfl⟩ := artin_galois_eq_lem_8004 (algebraMap L' (AlgebraicClosure L')) O
  obtain ⟨hgb, hbelow, h_step_hyp_240⟩ := zmodDef_48 O'
  have core_arithmetic_eq_lem_15176 := val_iff_lem_254 (algebraMap L' (AlgebraicClosure L')) O'
  refine ⟨fun l => ?_, fun mvpoly_poly_submodule_exists_lem_6 => ⟨fun a => ?_, ?_⟩⟩
  · have h := (val_iff_of_card_lem h_step_hyp_22306 O' (Q.IsMatrixLinearPropPred S IsMatrixLinearExistsPred624) (Q.schemes_curves_prop_lem_1272 S IsMatrixLinearExistsPred624) 1 h₂ h₂' hn₂).2
      (fun t => by simpa using hgb t)
    obtain ⟨l', hl'⟩ := h l
    refine ⟨l', (core_arithmetic_eq_lem_15176 _ _).2 ?_⟩
    rw [h_le_hyp_7358, core_arithmetic_exists_lem_718, h_mem_hyp_3364 3, h_mem_hyp_3364 2]
    simp only [one_pow, one_mul] at hl'
    exact hl'
  all_goals
    have hs := ((h_eq_hyp_244 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).2.2 mvpoly_poly_submodule_exists_lem_6).2.2 O'
  · rw [← hs.1 a, h_step_hyp_48178, hbelow, System.artinGaloisDef_40, pow_mul]
    simp_rw [core_arithmetic_eq_lem_15176, hw0, hw1, h_mem_hyp_3364]
    have h := val_iff_of_card_lem h_step_hyp_22306 O' (Q.den IsMatrixLinearExistsPred624) (Q.abelian_heights_le_lem_14 IsMatrixLinearExistsPred624)
      (algebraMap L' (AlgebraicClosure L') a ^ Q.W) h₁ h₁' hn₁
    simp only [map_mul, map_pow, h_mem_hyp_3364] at h ⊢
    exact h.symm
  · rw [← hs.2, h_step_hyp_48178, h_step_hyp_240, artin_galois_iff_lem_738, artin_galois_iff_lem_738]
    simp_rw [core_arithmetic_eq_lem_15176, core_arithmetic_exists_lem_718, h_le_hyp_7358, h_mem_hyp_3364]
    have h := val_iff_of_card_lem h_step_hyp_22306 O' (Q.schemes_curves_prop_lem_1272 S IsMatrixLinearExistsPred624) (Q.IsMatrixLinearPropPred S IsMatrixLinearExistsPred624) 1 h₂' h₂ hn₂
    simp only [one_pow, one_mul] at h
    exact h.symm

end Arithmetic2.MilnorWood.Cone
