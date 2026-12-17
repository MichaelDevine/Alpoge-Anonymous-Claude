import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_3096
open Polynomial

variable {L P : Type} [Field L] [CharZero L] [CommRing P] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

abbrev aux_sym_6666 (T : Fin (n + 1) → L) : Fin n → L := fun i => T i.succ
def aux_sym_5629 {σ : Type} (T : σ → L) : MvPolynomial σ ℚ →+* L :=
  (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom
@[simp] theorem mvpoly_aeval_eq_lem_44 {σ : Type} (T : σ → L) (f : MvPolynomial σ ℚ) : aux_sym_5629 T f = MvPolynomial.aeval T f := rfl
theorem mem_of_mvpoly_lem_2 {σ S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (hq : ∀ q : ℚ, (q : L) ∈ A) (f : MvPolynomial σ ℚ) : aux_sym_5629 x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hq a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using hx i)
theorem aux_lem_3772 {σ : Type} {y y' : σ → L} (h : AlgebraicIndependent ℚ y') (h1 : ∀ i, y' i = y i ∨ y' i = (y i)⁻¹) :
    aux_sym_907 (AuxNs187 y) (aux_sym_5629 y') := by
  refine of_ring_hom_subfield_lem_6 (algebraicIndependent_iff_injective_aeval.1 h) (mem_of_mvpoly_lem_2 _ (fun i => ?_) (SubfieldClass.ratCast_mem _))
    fun i => ?_
  · rcases h1 i with e | e <;> rw [e]
    exacts [aux_sym_2301 y i, inv_mem (aux_sym_2301 y i)]
  · have : y' i ∈ Subfield.closure (Set.range (aux_sym_5629 y')) := Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩
    rcases h1 i with e | e <;> rw [e] at this
    exacts [this, inv_mem_iff.1 this]
theorem mvpoly_lem_150 {σ : Type} (m : ℕ) (h : m ≠ 0) : IsUnit (m : MvPolynomial σ ℚ) := by
  simpa using (Ne.isUnit (Nat.cast_ne_zero.2 h : (m : ℚ) ≠ 0)).map (MvPolynomial.C (σ := σ) (R := ℚ))

structure AuxNs6434 (T : Fin (n + 1) → L) (O : ValuationSubring L) : Prop where
  ne : T 0 ≠ 0
  lt : O.valuation (T 0) < 1
  one : ∀ c ∈ AuxNs187 (aux_sym_6666 T), c ≠ 0 → O.valuation c = 1

theorem AuxNs6434.aux_sym_208 (h : AuxNs6434 T O) {c : L} (hc : c ∈ AuxNs187 (aux_sym_6666 T)) : c ∈ O := by
  by_cases h0 : c = 0
  · rw [h0]; exact zero_mem O
  · exact (O.valuation_le_one_iff _).1 (h.one c hc h0).le
theorem AuxNs6434.eq (h : AuxNs6434 T O) {a c c' : L} (hc : c ∈ AuxNs187 (aux_sym_6666 T)) (hc' : c' ∈ AuxNs187 (aux_sym_6666 T)) (l : O.valuation (a - c) < 1)
    (l' : O.valuation (a - c') < 1) : c = c' := by
  by_contra hn
  have := O.valuation.map_sub_lt l' l
  rw [sub_sub_sub_cancel_left, h.one _ (sub_mem hc hc') (sub_ne_zero.2 hn)] at this
  exact lt_irrefl _ this
theorem aux_sym_5500 (T : Fin (n + 1) → L) : AuxNs187 (aux_sym_6666 T) ≤ AuxNs187 T :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)

def aux_sym_5270 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
theorem mvpoly_eq_zero_lem_22 : aux_sym_5270 n (MvPolynomial.X 0) = 0 := by simp [aux_sym_5270]
theorem mvpoly_eq_lem_170 (i : Fin n) : aux_sym_5270 n (MvPolynomial.X i.succ) = MvPolynomial.X i := by simp [aux_sym_5270]
theorem mvpoly_lem_43 (J : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.X 0 ∣ J - MvPolynomial.rename Fin.succ (aux_sym_5270 n J) := by
  induction J using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mvpoly_eq_zero_lem_22]
    · rw [map_mul, mvpoly_eq_lem_170, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact hp.mul_right _
theorem mvpoly_eq_lem_158 (F : MvPolynomial (Fin n) ℤ) : aux_sym_5270 n (MvPolynomial.rename Fin.succ F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, mvpoly_eq_lem_170]
theorem ne_zero_of_mvpoly_lem_22 {J : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ J) : aux_sym_5270 n J ≠ 0 := fun e =>
  h (by simpa [e] using mvpoly_lem_43 J)
theorem mvpoly_eq_lem_178 (F : MvPolynomial (Fin n) ℤ) : aux_sym_1037 (aux_sym_6666 T) F = aux_sym_1037 T (MvPolynomial.rename Fin.succ F) := by
  rw [aeval_eq_of_mvpoly_lem_140, aeval_eq_of_mvpoly_lem_140, MvPolynomial.aeval_rename]; rfl
theorem aux_lem_30834 (h : AlgebraicIndependent ℚ T) : AlgebraicIndependent ℚ (aux_sym_6666 T) := h.comp _ (Fin.succ_injective n)

theorem Over.aux_decl_54 (h : AlgebraicIndependent ℚ T) (hO : Over (aux_sym_1037 T) (MvPolynomial.X 0) O) : AuxNs6434 T O := by
  have u : ∀ F, F ≠ 0 → O.valuation (aux_sym_1037 (aux_sym_6666 T) F) = 1 := fun F hF => by
    rw [mvpoly_eq_lem_178]
    refine hO.aux_sym_303 fun d => hF ?_
    have := map_dvd (aux_sym_5270 n) d
    rwa [mvpoly_eq_zero_lem_22, mvpoly_eq_lem_158, zero_dvd_iff] at this
  refine ⟨h.ne_zero 0, (of_mvpoly_lem_37 h hO).lt, fun c hc h0 => ?_⟩
  have hF := aux_lem_1971 (aux_lem_30834 h)
  obtain ⟨x, y, hy, e⟩ := hF.aux_sym_4111 ⟨c, hc⟩
  have hx : x ≠ 0 := by rintro rfl; exact mul_ne_zero h0 (hF.aux_sym_82 hy) (e.trans (map_zero _))
  have := congrArg O.valuation e
  rwa [map_mul, u x hx, u y hy, mul_one] at this
theorem Over.aux_lem_21176 (hO : Over (aux_sym_1037 T) (MvPolynomial.X 0) O) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    O.valuation (aux_sym_1037 T J - aux_sym_1037 (aux_sym_6666 T) (aux_sym_5270 n J)) < 1 := by
  rw [mvpoly_eq_lem_178, ← map_sub]; exact (hO _).2.2 (mvpoly_lem_43 J)

abbrev aux_sym_5939 (j : P →+* L) (s : L) : P[X] →+* L := eval₂RingHom j s
variable {j : P →+* L} {s : L}
theorem aux_eq_lem_812 : aux_sym_5939 j s X = s := eval₂_X _ _
theorem aux_eq_lem_7823 (x : P) : aux_sym_5939 j s (C x) = j x := eval₂_C _ _
theorem mem_of_poly_lem_19 {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h : ∀ x, j x ∈ A) (hs : s ∈ A) (x : P[X]) :
    aux_sym_5939 j s x ∈ A := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a => rw [coe_eval₂RingHom, eval₂_monomial]; exact mul_mem (h a) (pow_mem hs m)
theorem aux_sym_907.k (hκ : aux_sym_907 (AuxNs187 (aux_sym_6666 T)) j) (x : P) : j x ∈ AuxNs187 (aux_sym_6666 T) := by
  obtain ⟨b, hb⟩ := hκ.mem x; rw [hb]; exact b.2

theorem AuxNs6434.over (h : AuxNs6434 T O) (hκ : aux_sym_907 (AuxNs187 (aux_sym_6666 T)) j) (hs : O.valuation s < 1) : Over (aux_sym_5939 j s) X O := by
  have m := mem_of_poly_lem_19 O (fun x => h.aux_sym_208 (hκ.k x)) ((O.valuation_le_one_iff _).1 hs.le)
  have l : ∀ x, O.valuation (aux_sym_5939 j s (X * x)) < 1 := fun x => by
    rw [map_mul, map_mul, aux_eq_lem_812]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (m x))) hs
  refine fun x => ⟨m x, fun hx => ?_, by rintro ⟨y, rfl⟩; exact l y⟩
  obtain ⟨y, hy⟩ := X_dvd_sub_C (p := x)
  have := l y
  rw [← hy, map_sub, aux_eq_lem_7823] at this
  exact X_dvd_iff.2 (hκ.inj ((h.eq (hκ.k _) (zero_mem _) this (by rwa [sub_zero])).trans (map_zero j).symm))

variable [IsDomain P] [UniqueFactorizationMonoid P]

theorem AuxNs6434.aux_sym_4111 (h : AuxNs6434 T O) (hκ : aux_sym_907 (AuxNs187 (aux_sym_6666 T)) j) (hs : O.valuation s < 1) (hK : s ∈ AuxNs187 T) {c : P}
    (hc : T 0 = j c * s) : aux_sym_907 (AuxNs187 T) (aux_sym_5939 j s) := by
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hc, mul_zero])
  have m : ∀ x, aux_sym_5939 j s x ∈ Subfield.closure (Set.range (aux_sym_5939 j s)) := fun x => Subfield.subset_closure ⟨x, rfl⟩
  refine of_ring_hom_subfield_lem_6 ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (mem_of_poly_lem_19 _ (fun x => aux_sym_5500 T (hκ.k x)) hK)
    (Fin.cases ?_ fun i => ?_)
  · by_contra h0
    obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor h0 prime_X.irreducible
    rw [map_mul, map_pow, aux_eq_lem_812] at hx
    have := (h.over hκ hs).aux_sym_303 ha
    rw [(mul_eq_zero.1 hx).resolve_left (pow_ne_zero k s0), map_zero] at this
    exact zero_ne_one this
  · have := m (C c * X)
    rwa [map_mul, aux_eq_lem_7823, aux_eq_lem_812, ← hc] at this
  · obtain ⟨x, y, hy, e⟩ := hκ.aux_sym_4111 ⟨_, aux_sym_2301 (aux_sym_6666 T) i⟩
    have := div_mem (m (C x)) (m (C y))
    rwa [aux_eq_lem_7823, aux_eq_lem_7823, ← e, mul_div_cancel_right₀ _ (hκ.aux_sym_82 hy)] at this

theorem AuxNs6434.aux_lt_lem_1144 (h : AuxNs6434 T O) (hκ : aux_sym_907 (AuxNs187 (aux_sym_6666 T)) j) (b : AuxNs187 T) (hb : (b : L) ∈ O) :
    ∃ c ∈ AuxNs187 (aux_sym_6666 T), O.valuation (b - c) < 1 := by
  have hO := h.over hκ h.lt
  obtain ⟨x, y, -, e, hr⟩ := (h.aux_sym_4111 hκ h.lt (aux_sym_2301 T 0) (c := 1) (by simp)).aux_sym_27 b
  have aux_sym_3129 : j (y.coeff 0) ≠ 0 := hκ.aux_sym_82 fun e => hr X O prime_X hO hb (X_dvd_iff.2 e)
  have hx := (hO _).2.2 (X_dvd_sub_C (p := x))
  have hy := (hO _).2.2 (X_dvd_sub_C (p := y))
  rw [map_sub, aux_eq_lem_7823] at hx hy
  refine ⟨_, div_mem (hκ.k (x.coeff 0)) (hκ.k (y.coeff 0)), ?_⟩
  have e' : (b : L) - j (x.coeff 0) / j (y.coeff 0) =
      (aux_sym_5939 j (T 0) x - j (x.coeff 0) - b * (aux_sym_5939 j (T 0) y - j (y.coeff 0))) / j (y.coeff 0) := by
    rw [← e]; change _ = ((b : L) * _ - _ - _) / _; field_simp; ring
  rw [e', map_div₀, h.one _ (hκ.k _) aux_sym_3129, div_one]
  refine O.valuation.map_sub_lt hx ?_
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hb)) hy

theorem aux_lem_1295 (a : O) : IsLocalRing.residue O a = 0 ↔ O.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

theorem AuxNs6434.aux_eq_lem_5902 (h : AuxNs6434 T O) (hκ : aux_sym_907 (AuxNs187 (aux_sym_6666 T)) j) (hs : O.valuation s < 1) {b c : L}
    (hb : (aux_sym_5939 j s).IsIntegralElem b) (hc : c ∈ AuxNs187 (aux_sym_6666 T)) (l : O.valuation (b - c) < 1) : ∃ r, j r = c := by
  have hO := h.over hκ hs
  have aux_sym_7225 : b ∈ O := (aux_sym_10118 _).1 hb O fun x => (hO x).1
  let ρ := IsLocalRing.residue O
  let j' : P[X] →+* O := (aux_sym_5939 j s).codRestrict O fun x => (hO x).1
  let ι : AuxNs187 (aux_sym_6666 T) →+* O := (algebraMap (AuxNs187 (aux_sym_6666 T)) L).codRestrict O fun x => h.aux_sym_208 x.2
  let aux_sym_7353 : P →+* AuxNs187 (aux_sym_6666 T) := j.codRestrict _ hκ.k
  have e : ρ.comp j' = (ρ.comp ι).comp (aux_sym_7353.comp constantCoeff) := RingHom.ext fun x => by
    change ρ (j' x) = ρ (ι (aux_sym_7353 (x.coeff 0)))
    rw [← sub_eq_zero, ← map_sub, aux_lem_1295]
    have := (hO _).2.2 (X_dvd_sub_C (p := x))
    rwa [map_sub, aux_eq_lem_7823] at this
  obtain ⟨Q, hQ, h0⟩ := hb
  have h1 : Q.eval₂ j' ⟨b, aux_sym_7225⟩ = 0 := Subtype.ext ((hom_eval₂ Q j' O.subtype _).trans h0)
  have h2 : ρ ⟨b, aux_sym_7225⟩ = (ρ.comp ι) ⟨c, hc⟩ := by
    change _ = ρ (ι _); rw [← sub_eq_zero, ← map_sub, aux_lem_1295]; exact l
  have h3 := hom_eval₂ Q j' ρ ⟨b, aux_sym_7225⟩
  rw [h1, map_zero, e, h2, ← hom_eval₂] at h3
  have h4 := (map_eq_zero _).1 h3.symm
  refine hκ.aux_lem_10440 (b := ⟨c, hc⟩) ⟨Q.map constantCoeff, hQ.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ Q (aux_sym_7353.comp constantCoeff) (algebraMap (AuxNs187 (aux_sym_6666 T)) L) _).symm.trans (by rw [h4, map_zero])

theorem AuxNs6434.aux_sym_6938 (ext : auxDef_10730) (h : AuxNs6434 T O) (hT : AlgebraicIndependent ℚ T) {a : L} {D : ℕ} {B : ℝ} (ha : aux_sym_4240 T a D B)
    {F : MvPolynomial (Fin n) ℤ} (l : O.valuation (a - aux_sym_1037 (aux_sym_6666 T) F) < 1) : aux_sym_4958 F D B := by
  intro t r h1 h2
  have hκ := aux_lem_3772 (y := aux_sym_6666 T) (aux_lem_30834 hT) fun _ => .inl rfl
  have hO := h.over hκ h.lt
  have hi : ∀ b ∈ aux_sym_4464 T, (aux_sym_5939 (aux_sym_5629 (aux_sym_6666 T)) (T 0)).IsIntegralElem b := fun b hb => (aux_sym_10118 _).2 fun V hV =>
    aux_iff_lem_386.1 hb V (Fin.cases (by simpa using hV X) fun i => by simpa using hV (C (MvPolynomial.X i)))
      fun q => by simpa using hV (C (MvPolynomial.C q))
  let ρ : aux_sym_4464 T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    ((aux_sym_4464 T).subtype.codRestrict O fun b => (aux_sym_10118 _).1 (hi b b.2) O fun x => (hO x).1)
  have hρ : ∀ b : aux_sym_4464 T, ρ.rangeRestrict b = 0 ↔ O.valuation (b : L) < 1 := fun b =>
    Subtype.ext_iff.trans (aux_lem_1295 _)
  let aux_sym_6258 : (MvPolynomial (Fin n) ℚ)[X] →+* aux_sym_4464 T := (aux_sym_5939 (aux_sym_5629 (aux_sym_6666 T)) (T 0)).codRestrict _
    (mem_of_poly_lem_19 _ (mem_of_mvpoly_lem_2 _ (fun i => aux_sym_1568 T _) (aux_mem_lem_207 T)) (aux_sym_1568 T 0))
  obtain ⟨ψ, hψ⟩ := ext _ _ ℂ (ρ.rangeRestrict.comp aux_sym_6258) ((aux_sym_5629 t).comp constantCoeff)
    (RingHom.IsIntegral.trans _ _ (fun b => by
      obtain ⟨Q, hQ, h0⟩ := hi b b.2
      exact ⟨Q, hQ, Subtype.ext ((hom_eval₂ Q aux_sym_6258 (aux_sym_4464 T).subtype _).trans h0)⟩)
      (RingHom.isIntegral_of_surjective _ ρ.rangeRestrict_surjective)) fun x hx => by
        have := X_dvd_iff.1 ((hO x).2.1 ((hρ (aux_sym_6258 x)).1 hx))
        change aux_sym_5629 t (x.coeff 0) = 0
        rw [this, map_zero]
  have v1 : ∀ x, val (ψ.comp ρ.rangeRestrict) (aux_sym_5939 (aux_sym_5629 (aux_sym_6666 T)) (T 0) x) = aux_sym_5629 t (x.coeff 0) := fun x =>
    (aux_sym_12 _ (aux_sym_6258 x)).trans (RingHom.congr_fun hψ x)
  have v2 : ∀ i, val (ψ.comp ρ.rangeRestrict) (aux_sym_6666 T i) = t i := fun i => by simpa using v1 (C (MvPolynomial.X i))
  have v3 : val (ψ.comp ρ.rangeRestrict) (T 0) = 0 := by simpa using v1 X
  have := ha.2 (ψ.comp ρ.rangeRestrict) r h1 (Fin.cases (by rw [v3, norm_zero]; linarith) fun i => (v2 i).symm ▸ h2 i)
  have m : aux_sym_1037 (aux_sym_6666 T) F ∈ aux_sym_4464 T := aux_sym_8037 _ (fun i => aux_sym_1568 T _) F
  have e := aux_lem_432 (ψ.comp ρ.rangeRestrict) ha.aux_sym_6480 m
  rw [aux_lem_9595 _ (sub_mem ha.aux_sym_6480 m), RingHom.comp_apply, (hρ _).2 l, map_zero, eq_comm, sub_eq_zero, aeval_eq_of_mvpoly_lem_140,
    aux_sym_10227 _ fun i => aux_sym_1568 T _] at e
  simp only [v2] at e
  rwa [e] at this

variable (δ : Derivation ℤ L L)

theorem aux_eq_zero_lem_356 (q : ℚ) : δ q = 0 := by
  rw [Rat.cast_def, δ.leibniz_div, δ.map_intCast, δ.map_natCast]; simp
theorem aux_eq_zero_lem_179 (h : ∀ i, i ≠ 0 → δ (T i) = 0) {c : L} (hc : c ∈ AuxNs187 (aux_sym_6666 T)) : δ c = 0 := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _ i.succ_ne_zero
  | algebraMap x => exact aux_eq_zero_lem_356 δ x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [δ.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
theorem eq_of_poly_lem_47 (h : ∀ x, δ (j x) = 0) (hs : δ s = s) (x : P[X]) : δ (aux_sym_5939 j s x) = aux_sym_5939 j s (X * derivative x) := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial m a =>
    rw [derivative_monomial, map_mul, aux_eq_lem_812, coe_eval₂RingHom, eval₂_monomial, eval₂_monomial, δ.leibniz, h,
      δ.leibniz_pow, hs, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring

variable [IsAlgClosed L] [Algebra.IsAlgebraic (AuxNs187 T) L]

theorem aux_sym_6550 {V : ValuationSubring L} (g : L ≃ₐ[AuxNs187 T] L) {a : L} (ha : a ∈ AuxNs187 T) (h : a ∈ V) :
    a ∈ V.comap (g : L →+* L) := ValuationSubring.mem_comap.2 (by
  have : g a = a := g.commutes ⟨a, ha⟩
  rwa [RingHom.coe_coe, this])

theorem AuxNs6434.aux_sym_308 (h : AuxNs6434 T O) (hκ : aux_sym_907 (AuxNs187 (aux_sym_6666 T)) j) (hQ : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P))
    (d0 : δ (T 0) = T 0) (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {w w₀ f c : L} (hw : w ∈ AuxNs187 T) (hw₀ : w₀ ∈ AuxNs187 (aux_sym_6666 T))
    (aux_sym_6643 : w₀ ≠ 0) (hww : O.valuation (w - w₀) < 1)
    (hwI : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → w ∈ V)
    (hf : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → f ∈ V) (Λ : Finset (ℕ × ℕ)) (k : ℕ)
    (hD : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → (T 0 * w)⁻¹ ∈ V → aux_sym_687 δ Λ f ∈ V)
    (hO : ∀ g : L ≃ₐ[AuxNs187 T] L, O.valuation (g (aux_sym_687 δ Λ f)) ≤ O.valuation (T 0) ^ k)
    {ι : Type} (B : Finset ι) (g : ι → L ≃ₐ[AuxNs187 T] L) (hc : c ∈ AuxNs187 (aux_sym_6666 T))
    (l : O.valuation (∑ i ∈ B, g i (aux_sym_687 δ Λ f) / T 0 ^ k - c) < 1) : ∃ r, j r = w₀ ^ k * c := by
  obtain ⟨J, aux_sym_5952⟩ := (h.aux_sym_4111 hκ h.lt (aux_sym_2301 T 0) (c := 1) (by simp)).aux_lem_10440 (b := ⟨w, hw⟩)
    ((aux_sym_10118 _).2 fun V hV => hwI V (fun x => by simpa using hV (C x)) (by simpa using hV X))
  change _ = w at aux_sym_5952
  have e0 : j (J.coeff 0) = w₀ := h.eq (hκ.k _) hw₀ (by
    have := ((h.over hκ h.lt) _).2.2 (X_dvd_sub_C (p := J))
    rwa [map_sub, aux_eq_lem_7823, aux_sym_5952] at this) hww
  set c₀ := J.coeff 0
  have u0 := h.one _ hw₀ aux_sym_6643
  obtain ⟨s, hs⟩ : ∃ s, T 0 = w₀ * s := ⟨T 0 / w₀, by field_simp⟩
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hs, mul_zero])
  have aux_sym_9204 : s ∈ AuxNs187 T := by
    have := div_mem (aux_sym_2301 T 0) (aux_sym_5500 T hw₀)
    rwa [hs, mul_div_cancel_left₀ _ aux_sym_6643] at this
  have aux_sym_4233 : O.valuation s = O.valuation (T 0) := by rw [hs, map_mul, u0, one_mul]
  have aux_sym_4711 : δ s = s := by
    rw [hs, δ.leibniz, aux_eq_zero_lem_179 δ d1 hw₀, smul_zero, add_zero, smul_eq_mul] at d0
    exact mul_left_cancel₀ aux_sym_6643 d0
  have aux_sym_2767 := aux_sym_4233.trans_lt h.lt
  have hF := h.aux_sym_4111 hκ aux_sym_2767 aux_sym_9204 (c := c₀) (by rw [e0, hs])
  have hX := h.over hκ aux_sym_2767
  have aux_sym_8253 := eq_of_poly_lem_47 δ (fun x => aux_eq_zero_lem_179 δ d1 (hκ.k x)) aux_sym_4711
  have hK := hF.aux_sym_1508 δ fun x => ⟨_, aux_sym_8253 x⟩
  have aux_sym_7014 : aux_sym_5939 j s (C c₀ * X) = T 0 := by rw [map_mul, aux_eq_lem_7823, aux_eq_lem_812, e0, hs]
  set aux_sym_7179 : P[X] := 1 + X * J.divX.comp (C c₀ * X) with hJt
  have aux_sym_8790 : w = w₀ * aux_sym_5939 j s aux_sym_7179 := by
    have : aux_sym_5939 j s (J.divX.comp (C c₀ * X)) = aux_sym_5939 j (T 0) J.divX := by rw [← aux_sym_7014]; exact eval₂_comp _
    rw [hJt, map_add, map_mul, this, map_one, aux_eq_lem_812, ← aux_sym_5952]
    conv_lhs => rw [← divX_mul_X_add J, map_add, map_mul, aux_eq_lem_812, aux_eq_lem_7823, e0]
    linear_combination aux_sym_5939 j (T 0) J.divX * hs
  have hQ' : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P[X]) := fun m hm => by simpa using (hQ m hm).map (C (R := P))
  have h_step_38801 : aux_sym_7179 ≠ 0 := fun e => by simpa [hJt] using congrArg (coeff · 0) e
  have aux_sym_9475 : ∀ g : L ≃ₐ[AuxNs187 T] L, g (aux_sym_687 δ Λ f) / s ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow, aux_sym_4233]; exact div_le_one_of_le₀ (hO g) zero_le
  obtain ⟨m, hm⟩ := hF.clear hQ' (a := ∑ i ∈ B, g i (aux_sym_687 δ Λ f) / s ^ k) h_step_38801 fun π hπ aux_sym_10016 => by
    suffices ∃ V, Over (aux_sym_5939 j s) π V ∧ ∀ g : L ≃ₐ[AuxNs187 T] L, g (aux_sym_687 δ Λ f) / s ^ k ∈ V by
      obtain ⟨V, h1, h2⟩ := this
      refine ⟨V, h1, fun g' => ?_⟩
      have : g' s = s := g'.commutes ⟨s, aux_sym_9204⟩
      simp only [map_sum, map_div₀, map_pow, this]
      exact sum_mem fun i _ => h2 (g' * g i)
    by_cases dX : π ∣ X
    · exact ⟨O, hX.aux_lem_58 prime_X hπ dX, aux_sym_9475⟩
    obtain ⟨V, hV⟩ := aux_lem_6812 _ L (aux_sym_5939 j s) π hF.inj hπ
    refine ⟨V, hV, fun g => aux_lem_21016 (w := s ^ k) (by
      have := hV.aux_sym_303 dX
      rw [aux_eq_lem_812] at this; rw [map_pow, this, one_pow]) ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k s0)]
    have m1 : ∀ x, j x ∈ V.comap (g : L →+* L) := fun x => aux_sym_6550 g (aux_sym_5500 T (hκ.k x)) (by simpa using (hV (C x)).1)
    have aux_sym_1112 : T 0 ∈ V.comap (g : L →+* L) := aux_sym_6550 g (aux_sym_2301 T 0) (aux_sym_7014 ▸ (hV _).1)
    by_cases aux_sym_9486 : π ∣ C c₀
    · obtain ⟨q, hq⟩ := hF.mem π
      have c0 : c₀ ≠ 0 := fun e => aux_sym_6643 (by rw [← e0, e, map_zero])
      have hd : π.natDegree = 0 := by simpa using natDegree_le_of_dvd aux_sym_9486 (C_ne_zero.2 c0)
      have ld := (hV.aux_sym_8326 hF hπ (fun m hm d => hπ.not_isUnit (isUnit_of_dvd_unit d (hQ' m hm))) hq).aux_decl_142 δ
        (hV.aux_decl_95 hF hπ δ (fun x => aux_sym_8253 x ▸ (hV _).1) (by rw [aux_sym_8253, derivative_of_natDegree_zero hd]; simp))
      rw [← eq_of_alg_hom_finset_lem_5 δ g (eq_of_alg_hom_lem_238 δ hK g), ← V.valuation_le_one_iff]
      exact (le_of_finset_lem_88 δ ld Λ _).trans ((V.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hf _ m1 aux_sym_1112)))
    · refine ValuationSubring.mem_comap.1 (hD _ m1 aux_sym_1112 (aux_sym_6550 g (inv_mem (mul_mem (aux_sym_2301 T 0) hw)) ?_))
      have u1 := hV.aux_sym_303 aux_sym_9486
      have aux_sym_8753 := hV.aux_sym_303 dX
      rw [aux_eq_lem_7823, e0] at u1; rw [aux_eq_lem_812] at aux_sym_8753
      rw [← V.valuation_le_one_iff, map_inv₀, aux_sym_8790, hs, map_mul, map_mul, map_mul, u1, aux_sym_8753, hV.aux_sym_303 aux_sym_10016]; simp
  refine h.aux_eq_lem_5902 hκ aux_sym_2767 hm (mul_mem (pow_mem hw₀ k) hc) ?_
  have aux_sym_7411 : ∑ i ∈ B, g i (aux_sym_687 δ Λ f) / s ^ k ∈ O := sum_mem fun i _ => aux_sym_9475 _
  have aux_sym_10896 : ∑ i ∈ B, g i (aux_sym_687 δ Λ f) / s ^ k = w₀ ^ k * ∑ i ∈ B, g i (aux_sym_687 δ Λ f) / T 0 ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs, mul_pow]; field_simp
  have l1 := (hX _).2.2 ((show X ∣ aux_sym_7179 - 1 from ⟨_, add_sub_cancel_left _ _⟩).trans (sub_one_dvd_pow_sub_one aux_sym_7179 m))
  rw [map_sub, map_pow, map_one] at l1
  set a := ∑ i ∈ B, g i (aux_sym_687 δ Λ f) / s ^ k
  have e : aux_sym_5939 j s aux_sym_7179 ^ m * a - w₀ ^ k * c = (aux_sym_5939 j s aux_sym_7179 ^ m - 1) * a + w₀ ^ k * (∑ i ∈ B, g i (aux_sym_687 δ Λ f) / T 0 ^ k - c) := by
    linear_combination aux_sym_10896
  rw [e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 aux_sym_7411)) l1
  · rwa [map_pow, u0, one_pow, one_mul]

end aux_sym_9078.aux_sym_3096
