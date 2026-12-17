import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.Cone

private def auxDef_7114 {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (len : ℕ) (l : Fin len) : R :=
  if h : (l : ℕ) < n then f ⟨l, h⟩ else 0

private def System.auxDef_8948 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) : Fin 4 → Fin len → R :=
  ![auxDef_7114 (symm (Q.aux_sym_373 z) n₁) len, auxDef_7114 (symm (Q.den z) n₁) len,
    auxDef_7114 (symm (Q.aux_sym_8494 S z) n₂) len, auxDef_7114 (symm (Q.aux_decl_173 S z) n₂) len]

private lemma comap_eq_of_ring_hom_lem_6 {L M : Type} [Field L] [Field M] (f : L →+* M)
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

private lemma comap_iff_of_ring_hom_lem_16 {L M : Type} [Field L] [Field M] (f : L →+* M) (O : ValuationSubring M)
    (a b : L) : (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (a b : F), b ≠ 0 →
      (A.valuation a ≤ A.valuation b ↔ a / b ∈ A) := by
    intro F _ A a b hb
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [key _ _ _ hb, key _ _ _ ((map_ne_zero f).mpr hb), ValuationSubring.mem_comap, map_div₀]

private lemma aux_iff_lem_1771 {ι κ Γ : Type} [Finite κ] [Nonempty κ] [LinearOrder Γ] (f : ι → Γ) (g : κ → Γ) :
    (∃ j, ∀ i, f i ≤ g j) ↔ ∀ i, ∃ j, f i ≤ g j := by
  refine ⟨fun ⟨j, hj⟩ i => ⟨j, hj i⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max g
  exact ⟨j, fun i => (h i).elim fun j' h' => h'.trans (hj j')⟩

private lemma iff_of_card_lem_3 (hS : auxDef_214) {M ι κ : Type} [Field M] [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] (O : ValuationSubring M) (a : ι → M) (b : κ → M) (c : M) {n len : ℕ}
    (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n) (hn : n ≤ len) :
    (∀ l, ∃ l', O.valuation (c ^ n.factorial * auxDef_7114 (symm a n) len l) ≤
      O.valuation (auxDef_7114 (symm b n) len l')) ↔ ∀ i, ∃ j, O.valuation (c * a i) ≤ O.valuation (b j) := by
  set v := O.valuation
  have hn₀ : 0 < n := Fintype.card_pos.trans_le hι
  have hfac : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  obtain ⟨hA₁, hA₂⟩ := (hS M ι a n hι).1 O
  obtain ⟨hB₁, hB₂⟩ := (hS M κ b n hκ).1 O
  have h_step_17782 : ∀ {e : Fin n → M} {k : Fin n}, auxDef_7114 e len ⟨k, k.2.trans_le hn⟩ = e k := by
    intro e k
    simp [auxDef_7114]
  have aux_sym_5406 : ∀ s t : ValuationSubring.ValueGroup O, s ^ n.factorial ≤ t ^ n.factorial ↔ s ≤ t :=
    fun s t => pow_le_pow_iff_left₀ zero_le zero_le hfac
  calc (∀ l, ∃ l', v (c ^ n.factorial * auxDef_7114 (symm a n) len l) ≤ v (auxDef_7114 (symm b n) len l'))
      ↔ ∀ k, ∃ k', v (c ^ n.factorial * symm a n k) ≤ v (symm b n k') := by
        constructor
        · intro H k
          obtain ⟨l', hl'⟩ := H ⟨k, k.2.trans_le hn⟩
          rw [h_step_17782] at hl'
          by_cases hl : (l' : ℕ) < n
          · exact ⟨⟨l', hl⟩, by simpa [auxDef_7114, hl] using hl'⟩
          · refine ⟨⟨0, hn₀⟩, hl'.trans ?_⟩
            simp [auxDef_7114, hl]
        · intro H l
          by_cases hl : (l : ℕ) < n
          · obtain ⟨k', hk'⟩ := H ⟨l, hl⟩
            exact ⟨⟨k', k'.2.trans_le hn⟩, by simpa [auxDef_7114, hl] using hk'⟩
          · exact ⟨⟨0, hn₀.trans_le hn⟩, by simp [auxDef_7114, hl]⟩
    _ ↔ ∀ i, ∃ j, v (c * a i) ≤ v (b j) := by
        constructor
        · intro H i
          obtain ⟨k, hk⟩ := hA₁ i
          obtain ⟨k', hk'⟩ := H k
          obtain ⟨j, hj⟩ := hB₂ k'
          refine ⟨j, (aux_sym_5406 _ _).mp ?_⟩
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
            _ ≤ v (b j) ^ n.factorial := (aux_sym_5406 _ _).mpr hj
            _ ≤ v (symm b n k') := hk'

private lemma ne_zero_of_card_lem_3 (hS : auxDef_214) {M ι : Type} [Field M] [Fintype ι] [Nonempty ι]
    (a : ι → M) {n len : ℕ} (hι : Fintype.card ι ≤ n) (hn : n ≤ len) (ha : ∃ i, a i ≠ 0) :
    ∃ l, auxDef_7114 (symm a n) len l ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := ((hS M ι a n hι).1 ⊤).1 i
  refine ⟨⟨k, k.2.trans_le hn⟩, fun h0 => hi ?_⟩
  simp only [auxDef_7114, k.2, dite_true, Fin.eta] at h0
  rw [h0, map_zero, le_zero_iff, pow_eq_zero_iff (Nat.factorial_ne_zero n)] at hk
  exact (Valuation.zero_iff _).mp hk

private lemma eq_of_ring_hom_lem_3 {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R') (a : ι → R) (n : ℕ)
    (k : Fin n) : f (symm a n k) = symm (f ∘ a) n k := by
  simp only [symm, map_pow, Finset.esymm_map_val, map_sum, map_prod, Function.comp_apply]

private lemma aeval_of_mvpoly_lem_11 {R R' σ : Type} [CommRing R] [CommRing R'] (f : R →+* R') (z : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval z P) = aeval (f ∘ z) P :=
  comp_aeval_apply (f := z) f.toIntAlgHom P

private lemma System.aux_eq_lem_69 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (z : ι → Fin Q.N → R) (t : ι → Fin Q.N) : f (Q.aux_sym_373 z t) = Q.aux_sym_373 (fun i => f ∘ z i) t := by
  simp only [System.aux_sym_373, System.auxDef_6842, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.aux_eq_lem_125 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (z : ι → Fin Q.N → R) (t : ι × (ι → Fin Q.N)) :
    f (Q.den z t) = Q.den (fun i => f ∘ z i) t := by
  simp only [System.den, System.auxDef_6842, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.eq_of_ring_hom_option_lem_7 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.aux_sym_308 S z i p) = Q.aux_sym_308 S (fun i => f ∘ z i) i p := by
  obtain ⟨p₁, p₂⟩ := p
  cases p₁ <;> cases p₂ <;> simp only [System.aux_sym_308, Option.elim, map_mul, map_one, aeval_of_mvpoly_lem_11] <;> rfl

private lemma System.eq_of_ring_hom_option_lem_8 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.aux_sym_8494 S z t) = Q.aux_sym_8494 S (fun i => f ∘ z i) t := by
  simp only [System.aux_sym_8494, map_prod, Q.eq_of_ring_hom_option_lem_7]

private lemma System.eq_of_ring_hom_option_lem_5 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    f (Q.aux_decl_173 S z t) = Q.aux_decl_173 S (fun i => f ∘ z i) t := by
  simp only [System.aux_decl_173, map_mul, map_prod, Q.eq_of_ring_hom_option_lem_7, aeval_of_mvpoly_lem_11]

private lemma eq_of_ring_hom_lem_94 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : Fin n → R)
    (len : ℕ) (l : Fin len) : f (auxDef_7114 g len l) = auxDef_7114 (f ∘ g) len l := by
  unfold auxDef_7114
  split_ifs <;> simp

private lemma System.eq_of_ring_hom_lem_138 (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι]
    [DecidableEq ι] (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) (k : Fin 4) (l : Fin len) :
    f (Q.auxDef_8948 S z n₁ n₂ len k l) = Q.auxDef_8948 S (fun i => f ∘ z i) n₁ n₂ len k l := by
  have hnum : f ∘ Q.aux_sym_373 z = Q.aux_sym_373 (fun i => f ∘ z i) := funext (Q.aux_eq_lem_69 f z)
  have hden : f ∘ Q.den z = Q.den (fun i => f ∘ z i) := funext (Q.aux_eq_lem_125 f z)
  have h_step_21078 : f ∘ Q.aux_sym_8494 S z = Q.aux_sym_8494 S (fun i => f ∘ z i) := funext (Q.eq_of_ring_hom_option_lem_8 f S z)
  have h_step_52168 : f ∘ Q.aux_decl_173 S z = Q.aux_decl_173 S (fun i => f ∘ z i) := funext (Q.eq_of_ring_hom_option_lem_5 f S z)
  fin_cases k <;>
    simp only [System.auxDef_8948, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, eq_of_ring_hom_lem_94] <;>
    congr 1 <;> funext m <;> simp only [Function.comp_apply, eq_of_ring_hom_lem_3, hnum, hden, h_step_21078, h_step_52168]

private lemma System.alg_hom_eq_lem_301 (hL : ringHomComapDef_2) (Q : System) {K L : Type} [Field K] [Field L]
    [Algebra K L] (x : Fin Q.N → K) (σ : L ≃ₐ[K] L) :
    ∃ e : Q.aux_sym_4531 (algebraMap K L ∘ x) ≃ Q.aux_sym_4531 (algebraMap K L ∘ x), ∀ i, (e i).1 = (i.1.1, σ ∘ i.1.2) := by
  have hmem : ∀ τ : L ≃ₐ[K] L, ∀ i : Q.aux_sym_4531 (algebraMap K L ∘ x),
      (i.1.1, τ ∘ i.1.2) ∈ Q.aux_sym_4531 (algebraMap K L ∘ x) := by
    intro τ i
    have h := (hL Q L L (τ : L →+* L) (algebraMap K L ∘ x)).2.1 i.1 i.2
    have hx : (τ : L →+* L) ∘ (algebraMap K L ∘ x) = algebraMap K L ∘ x := funext fun p => τ.commutes (x p)
    rw [hx] at h
    exact h
  refine ⟨⟨fun i => ⟨_, hmem σ i⟩, fun i => ⟨_, hmem σ.symm i⟩, fun i => ?_, fun i => ?_⟩, fun i => rfl⟩ <;>
    exact Subtype.ext (Prod.ext rfl (funext fun p => by simp))

private lemma System.aux_eq_lem_3625 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (z : ι → Fin Q.N → R)
    (e : ι ≃ ι) (t : ι → Fin Q.N) : Q.aux_sym_373 (z ∘ e) t = Q.aux_sym_373 z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [System.auxDef_6842]

private lemma System.aux_eq_lem_8965 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (t : ι × (ι → Fin Q.N)) :
    Q.den (z ∘ e) t = Q.den z (e t.1, t.2 ∘ e.symm) :=
  Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by simp [System.auxDef_6842]

private lemma System.eq_of_option_lem_53 (Q : System) {R ι : Type} [CommRing R] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (i : ι)
    (p : Option (Fin Q.N) × Option (Fin Q.q)) : Q.aux_sym_308 S (z ∘ e) i p = Q.aux_sym_308 S z (e i) p := by
  simp [System.aux_sym_308, hS]

private lemma System.eq_of_option_lem_21 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    Q.aux_sym_8494 S (z ∘ e) t = Q.aux_sym_8494 S z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [Q.eq_of_option_lem_53 S z e hS]

private lemma System.eq_of_option_lem_81 (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    Q.aux_decl_173 S (z ∘ e) t = Q.aux_decl_173 S z ((e t.1.1, t.1.2), t.2 ∘ e.symm) := by
  unfold System.aux_decl_173
  congr 1
  · simp [hS]
  · exact Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by
      simp [Q.eq_of_option_lem_53 S z e hS]

private lemma System.alg_hom_mem_of_galois_card_lem (hS : auxDef_214) (hL : ringHomComapDef_2) (Q : System) {K L : Type} [Field K]
    [Field L] [Algebra K L] [IsGalois K L] (x : Fin Q.N → K) [Fintype (Q.aux_sym_4531 (algebraMap K L ∘ x))]
    [DecidableEq (Q.aux_sym_4531 (algebraMap K L ∘ x))] [Nonempty (Q.aux_sym_4531 (algebraMap K L ∘ x))] [Nonempty (Fin Q.N)]
    [Nonempty (Fin Q.q)] {n₁ n₂ len : ℕ}
    (h₁ : Fintype.card (Q.aux_sym_4531 (algebraMap K L ∘ x) × (Q.aux_sym_4531 (algebraMap K L ∘ x) → Fin Q.N)) ≤ n₁)
    (h₁' : Fintype.card (Q.aux_sym_4531 (algebraMap K L ∘ x) → Fin Q.N) ≤ n₁)
    (h₂ : Fintype.card ((Q.aux_sym_4531 (algebraMap K L ∘ x) × Fin Q.q) ×
      (Q.aux_sym_4531 (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂)
    (h₂' : Fintype.card (Q.aux_sym_4531 (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂)
    (k : Fin 4) (l : Fin len) :
    Q.auxDef_8948 (fun i : Q.aux_sym_4531 (algebraMap K L ∘ x) => i.1.1) (fun i => i.1.2) n₁ n₂ len k l ∈
      (algebraMap K L).range := by
  set S : Q.aux_sym_4531 (algebraMap K L ∘ x) → Fin Q.r := fun i => i.1.1
  set z : Q.aux_sym_4531 (algebraMap K L ∘ x) → Fin Q.N → L := fun i => i.1.2
  have key : ∀ σ : L ≃ₐ[K] L, ∃ e : Q.aux_sym_4531 (algebraMap K L ∘ x) ≃ Q.aux_sym_4531 (algebraMap K L ∘ x),
      (∀ i, S (e i) = S i) ∧ (fun i => (σ : L →+* L) ∘ z i) = z ∘ e := by
    intro σ
    obtain ⟨e, he⟩ := Q.alg_hom_eq_lem_301 hL x σ
    exact ⟨e, fun i => by simp [S, he], funext fun i => by simp [z, he]⟩
  have aux_sym_9549 : ∀ {n : ℕ} (a : Fin n → L), (∀ m, a m ∈ (algebraMap K L).range) →
      auxDef_7114 a len l ∈ (algebraMap K L).range := by
    intro n a ha
    unfold auxDef_7114
    split_ifs
    · exact ha _
    · exact zero_mem _
  fin_cases k <;> simp only [System.auxDef_8948, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    refine aux_sym_9549 _ fun m => ?_
  · refine (hS L _ (Q.aux_sym_373 z) n₁ h₁').2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.aux_eq_lem_69 (σ : L →+* L) z t
    rw [he, Q.aux_eq_lem_3625] at h
    exact h
  · refine (hS L _ (Q.den z) n₁ h₁).2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.aux_eq_lem_125 (σ : L →+* L) z t
    rw [he, Q.aux_eq_lem_8965] at h
    exact h
  · refine (hS L _ (Q.aux_sym_8494 S z) n₂ h₂').2 K (fun σ => ?_) m
    obtain ⟨e, h_step_35753, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.eq_of_ring_hom_option_lem_8 (σ : L →+* L) S z t
    rw [he, Q.eq_of_option_lem_21 S z e h_step_35753] at h
    exact h
  · refine (hS L _ (Q.aux_decl_173 S z) n₂ h₂).2 K (fun σ => ?_) m
    obtain ⟨e, h_step_35753, he⟩ := key σ
    refine ⟨(e.prodCongr (Equiv.refl _)).prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.eq_of_ring_hom_option_lem_5 (σ : L →+* L) S z t
    rw [he, Q.eq_of_option_lem_81 S z e h_step_35753] at h
    exact h

private lemma System.alg_hom_le_lem_18 (hL : ringHomComapDef_2) (Q : System) {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : Fin Q.N → K) (hx : Q.AuxNs55 (algebraMap K L ∘ x)) :
    (Q.aux_sym_4531 (algebraMap K (AlgebraicClosure K) ∘ x)).encard ≤ (Q.aux_sym_4531 (algebraMap K L ∘ x)).encard := by
  let φ : AlgebraicClosure K →+* AlgebraicClosure L :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  have hφ : φ ∘ (algebraMap K (AlgebraicClosure K) ∘ x) = algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x) :=
    funext fun p => by
      change (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (algebraMap K _ (x p)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
      rfl
  calc _ ≤ (Q.aux_sym_4531 (algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x))).encard := by
        refine Set.encard_le_encard_of_injOn (f := fun z => (z.1, φ ∘ z.2)) (fun z hz => ?_) ?_
        · have h := (hL Q _ _ φ (algebraMap K (AlgebraicClosure K) ∘ x)).2.1 z hz
          rw [hφ] at h
          exact h
        · intro z _ z' _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (funext fun p => φ.injective (congrFun h.2 p))
    _ = _ := ((hL Q L (AlgebraicClosure L) (algebraMap L _) _).2.2 hx).2.1

theorem aux_lem_16869 : auxDef_5915 := by
  intro h_step_19722 h_step_33728 h_step_28285 h_step_14043 h_step_1523 Q K L _ _ _ _ c x hQ hx hxL hc
  classical
  let aux_sym_7898 : Fin Q.N → AlgebraicClosure K := algebraMap K (AlgebraicClosure K) ∘ x
  have hxb : Q.aux_decl_954 aux_sym_7898 := (h_step_1523 Q K (AlgebraicClosure K) (algebraMap K _) x).1.2 hx
  obtain ⟨hfin, T, hT⟩ := h_step_28285 Q (AlgebraicClosure K) aux_sym_7898 hQ hxb
  have : Fintype (Q.aux_sym_4531 aux_sym_7898) := hfin.fintype
  have hcard : Fintype.card (Q.aux_sym_4531 aux_sym_7898) ≤ c := by
    have h := (Q.alg_hom_le_lem_18 h_step_1523 x hxL).trans hc
    rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h
  have hbase := (hQ.point _ aux_sym_7898 hxb).1
  have : Nonempty (Q.aux_sym_4531 aux_sym_7898) := ⟨⟨_, hbase⟩⟩
  have : Nonempty (Fin Q.N) := ⟨((hQ.point _ aux_sym_7898 hxb).2.2.1 _ hbase).choose⟩
  have : Nonempty (Fin Q.q) := ⟨hx.2.choose⟩
  let S : Q.aux_sym_4531 aux_sym_7898 → Fin Q.r := fun i => i.1.1
  let n₁ := (Q.N + 1) ^ (c + 1) * (c + 1)
  let n₂ := Fintype.card (Q.aux_sym_4531 aux_sym_7898 → Option (Fin Q.N) × Option (Fin Q.q)) +
    Fintype.card ((Q.aux_sym_4531 aux_sym_7898 × Fin Q.q) × (Q.aux_sym_4531 aux_sym_7898 → Option (Fin Q.N) × Option (Fin Q.q)))
  let len := n₁ + n₂ + Q.N
  have aux_sym_5406 : Q.N ^ Fintype.card (Q.aux_sym_4531 aux_sym_7898) ≤ (Q.N + 1) ^ (c + 1) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h₁' : Fintype.card (Q.aux_sym_4531 aux_sym_7898 → Fin Q.N) ≤ n₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact aux_sym_5406.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₁ : Fintype.card (Q.aux_sym_4531 aux_sym_7898 × (Q.aux_sym_4531 aux_sym_7898 → Fin Q.N)) ≤ n₁ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul aux_sym_5406 (by omega)
  have h₂' : Fintype.card (Q.aux_sym_4531 aux_sym_7898 → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂ := Nat.le_add_right _ _
  have h₂ : Fintype.card ((Q.aux_sym_4531 aux_sym_7898 × Fin Q.q) × (Q.aux_sym_4531 aux_sym_7898 → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂ :=
    Nat.le_add_left _ _
  have hn₁ : n₁ ≤ len := by omega
  have hn₂ : n₂ ≤ len := by omega
  have hlen : 0 < len := lt_of_lt_of_le (by positivity) hn₁
  have : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
  let A : Fin 4 → Fin len → AlgebraicClosure K := Q.auxDef_8948 S (fun i => i.1.2) n₁ n₂ len
  have hA : ∀ k l, A k l ∈ (algebraMap K (AlgebraicClosure K)).range :=
    Q.alg_hom_mem_of_galois_card_lem h_step_19722 h_step_1523 x h₁ h₁' h₂ h₂'
  let y : AlgebraicClosure K → K := Function.invFun (algebraMap K (AlgebraicClosure K))
  have hy : ∀ k l, algebraMap K _ (y (A k l)) = A k l := fun k l => Function.invFun_eq (hA k l)
  obtain ⟨R₀, R, j, hR₀, hT₀, hTR, hj, hρ⟩ := h_step_14043 K (AlgebraicClosure K)
    (Finset.univ.image x ∪ Finset.univ.image fun kl : Fin 4 × Fin len => y (A kl.1 kl.2)) T
  obtain ⟨xR, aux_sym_833, hxR, h_step_27280, hspec⟩ := hT R hTR
  have hx₀ : ∀ p, x p ∈ R₀ := fun p => hT₀ (by simp)
  have hw₀ : ∀ k l, y (A k l) ∈ R₀ := fun k l =>
    hT₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, l))))
  let x' : Fin Q.N → R₀ := fun p => ⟨x p, hx₀ p⟩
  let u : Fin Q.N → R₀ := fun p => if 0 < Q.wt p then x' p ^ (Q.W / (Q.wt p).toNat) else 0
  have hu : ∀ p, (u p : K) = Q.pow x p := fun p => by
    simp only [u, System.pow]; split_ifs <;> simp [x']
  have h_step_19650 : ∀ {F : Type} [Field F] (f : R₀ →+* F) p, f (u p) = Q.pow (f ∘ x') p := fun f p => by
    simp only [u, System.pow]; split_ifs <;> simp
  let h_step_20475 : Fin 4 → Fin len → R₀ := fun k l => ⟨y (A k l), hw₀ k l⟩
  let w : Fin 5 → Fin len → R₀ := ![h_step_20475 0, h_step_20475 1, h_step_20475 2, h_step_20475 3, auxDef_7114 u len]
  have hw0 : w 0 = h_step_20475 0 := rfl
  have hw1 : w 1 = h_step_20475 1 := rfl
  have aux_sym_5848 : w 2 = h_step_20475 2 := rfl
  have h_step_26305 : w 3 = h_step_20475 3 := rfl
  have aux_sym_9549 : ∀ {R' : Type} [Zero R'] {n : ℕ} (g : Fin n → R') (h : n ≤ len) (p : Fin n),
      auxDef_7114 g len ⟨p, lt_of_lt_of_le p.2 h⟩ = g p := fun g h p => by simp [auxDef_7114]
  refine ⟨R₀, x', len, w, hR₀, fun p => rfl, ?_, ?_⟩
  swap
  · ext a
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · show ((auxDef_7114 u len l : R₀) : K) = 0 ∨ ∃ p, Q.pow x p = ((auxDef_7114 u len l : R₀) : K)
        unfold auxDef_7114
        split_ifs with h
        · exact Or.inr ⟨_, (hu _).symm⟩
        · exact Or.inl rfl
    · rintro (rfl | ⟨p, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨p, by omega⟩, ?_⟩
        show ((auxDef_7114 u len ⟨p, _⟩ : R₀) : K) = _
        rw [aux_sym_9549 u (by omega) p, hu]
  intro L' _ _ ρ₀
  obtain ⟨ρ, h_step_19899⟩ := hρ (AlgebraicClosure L') ((algebraMap L' (AlgebraicClosure L')).comp ρ₀)
  have key : ∀ (r : R₀) (a : R), algebraMap K (AlgebraicClosure K) r = (a : AlgebraicClosure K) →
      algebraMap L' (AlgebraicClosure L') (ρ₀ r) = ρ a := by
    intro r a h
    have : j r = a := Subtype.ext ((hj r).trans h)
    rw [← this, ← RingHom.comp_apply ρ, h_step_19899]
    rfl
  let aux_sym_10683 : Q.aux_sym_4531 aux_sym_7898 → Fin Q.N → AlgebraicClosure L' := fun i => ρ ∘ aux_sym_833 i
  obtain ⟨h_step_12651, h_step_10948⟩ := hspec (AlgebraicClosure L') ρ
  have h_step_42628 : ⇑(algebraMap L' (AlgebraicClosure L')) ∘ (⇑ρ₀ ∘ x') = ⇑ρ ∘ xR :=
    funext fun p => key _ _ (hxR p).symm
  have hzb : (fun i : Q.aux_sym_4531 aux_sym_7898 => i.1.2) = fun i => R.val ∘ aux_sym_833 i :=
    funext fun i => funext fun p => (h_step_27280 i p).symm
  have h_step_43837 : ∀ k l, algebraMap L' (AlgebraicClosure L') (ρ₀ (h_step_20475 k l)) = Q.auxDef_8948 S aux_sym_10683 n₁ n₂ len k l := by
    intro k l
    have h : algebraMap K _ ((h_step_20475 k l : R₀) : K) = ((Q.auxDef_8948 S aux_sym_833 n₁ n₂ len k l : R) : AlgebraicClosure K) := by
      show algebraMap K _ (y (A k l)) = _
      rw [hy]
      exact (congrArg (fun z => Q.auxDef_8948 S z n₁ n₂ len k l) hzb).trans
        (Q.eq_of_ring_hom_lem_138 R.val.toRingHom S aux_sym_833 n₁ n₂ len k l).symm
    exact (key _ _ h).trans (Q.eq_of_ring_hom_lem_138 _ _ _ _ _ _ _ _)
  have aux_sym_2202 : Q.aux_decl_954 (ρ₀ ∘ x') := (h_step_1523 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).1.1 (h_step_42628 ▸ h_step_12651)
  obtain ⟨hnum, hden, h_step_52168, aux_sym_1515⟩ := h_step_33728 Q (AlgebraicClosure L') (Q.aux_sym_4531 aux_sym_7898) S aux_sym_10683 (ρ ∘ xR) hQ h_step_12651 h_step_10948
  have aux_sym_8036 : ∀ k, (∃ l, Q.auxDef_8948 S aux_sym_10683 n₁ n₂ len k l ≠ 0) → ∃ l, ρ₀ (h_step_20475 k l) ≠ 0 := by
    rintro k ⟨l, hl⟩
    exact ⟨l, fun h => hl (by rw [← h_step_43837, h, map_zero])⟩
  have h_step_21078 : ∃ t, Q.aux_sym_8494 S aux_sym_10683 t ≠ 0 := by
    obtain ⟨t, ht⟩ := h_step_52168
    obtain ⟨t', h⟩ := (aux_sym_1515 ⊤).1 t
    refine ⟨t', fun h0 => ht ?_⟩
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine ⟨aux_sym_2202, ?_, fun O => ?_⟩
  · intro i
    fin_cases i
    · exact aux_sym_8036 0 (ne_zero_of_card_lem_3 h_step_19722 _ h₁' hn₁ hnum)
    · exact aux_sym_8036 1 (ne_zero_of_card_lem_3 h_step_19722 _ h₁ hn₁ hden)
    · exact aux_sym_8036 2 (ne_zero_of_card_lem_3 h_step_19722 _ h₂' hn₂ h_step_21078)
    · exact aux_sym_8036 3 (ne_zero_of_card_lem_3 h_step_19722 _ h₂ hn₂ h_step_52168)
    · obtain ⟨p, hp, hp0⟩ := (hQ.point L' _ aux_sym_2202).2.2.1 _ (hQ.point L' _ aux_sym_2202).1
      refine ⟨⟨p, by omega⟩, ?_⟩
      show ρ₀ (auxDef_7114 u len ⟨p, _⟩) ≠ 0
      rw [aux_sym_9549 u (by omega) p, h_step_19650, System.pow, ite_eq_left (hQ.weights.2.2 p hp)]
      exact pow_ne_zero _ hp0
  obtain ⟨O', rfl⟩ := comap_eq_of_ring_hom_lem_6 (algebraMap L' (AlgebraicClosure L')) O
  obtain ⟨hgb, hbelow, h_step_188⟩ := aux_sym_1515 O'
  have aux_sym_6589 := comap_iff_of_ring_hom_lem_16 (algebraMap L' (AlgebraicClosure L')) O'
  refine ⟨fun l => ?_, fun aux_sym_2720 => ⟨fun a => ?_, ?_⟩⟩
  · have h := (iff_of_card_lem_3 h_step_19722 O' (Q.aux_decl_173 S aux_sym_10683) (Q.aux_sym_8494 S aux_sym_10683) 1 h₂ h₂' hn₂).2
      (fun t => by simpa using hgb t)
    obtain ⟨l', hl'⟩ := h l
    refine ⟨l', (aux_sym_6589 _ _).2 ?_⟩
    rw [h_step_26305, aux_sym_5848, h_step_43837 3, h_step_43837 2]
    simp only [one_pow, one_mul] at hl'
    exact hl'
  all_goals
    have hs := ((h_step_1523 Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).2.2 aux_sym_2720).2.2 O'
  · rw [← hs.1 a, h_step_42628, hbelow, System.aux_sym_217, pow_mul]
    simp_rw [aux_sym_6589, hw0, hw1, h_step_43837]
    have h := iff_of_card_lem_3 h_step_19722 O' (Q.den aux_sym_10683) (Q.aux_sym_373 aux_sym_10683)
      (algebraMap L' (AlgebraicClosure L') a ^ Q.W) h₁ h₁' hn₁
    simp only [map_mul, map_pow, h_step_43837] at h ⊢
    exact h.symm
  · rw [← hs.2, h_step_42628, h_step_188, aux_iff_lem_1771, aux_iff_lem_1771]
    simp_rw [aux_sym_6589, aux_sym_5848, h_step_26305, h_step_43837]
    have h := iff_of_card_lem_3 h_step_19722 O' (Q.aux_sym_8494 S aux_sym_10683) (Q.aux_decl_173 S aux_sym_10683) 1 h₂' h₂ hn₂
    simp only [one_pow, one_mul] at h
    exact h.symm

end aux_sym_5167.aux_sym_7962.Cone
