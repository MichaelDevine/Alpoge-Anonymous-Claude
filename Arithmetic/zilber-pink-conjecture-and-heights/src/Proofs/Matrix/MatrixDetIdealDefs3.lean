import Proofs.Derivation.DerivationMatrixSubmodule4
import Proofs.IntermediateField.IntermediateFieldValuationRingHomEq3
import Proofs.Matrix.MatrixLinearMapLocalRing

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_10933
open Matrix aux_sym_6424 IsLocalRing
open aux_sym_7836 (AuxNs4060)
section
variable {n l : ℕ} {H : AuxNs4060 n l}
variable (H) in
structure aux_sym_2949 (c : ℕ) : Prop where
  two : ∀ {R : Type} [CommRing R], IsUnit (c.factorial : R) → IsUnit (2 : R)
  aut : ∀ {R : Type} [CommRing R] {Λ} {g : aux_sym_5046 n R}, IsUnit (c.factorial : R) → g ∈ aux_sym_5566.G H Λ ⊤ → auxDef_3608 H Λ g ∧ g⁻¹ ∈ aux_sym_5566.G H Λ ⊤
  aux_sym_3679 : ∀ {R : Type} [CommRing R] [IsLocalRing R] {Λ} {g : aux_sym_5046 n R}, IsUnit (c.factorial : R) → auxDef_3608 H Λ g →
    aux_sym_5566.idealDef_9 (maximalIdeal R) g 1 → g ∈ aux_sym_5566.G H Λ ⊤
  desc : ∀ {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (τ : R →+* S) {g : aux_sym_5046 n R},
    IsUnit (c.factorial : R) → auxDef_3608 H ⊤ g → g.map τ ∈ aux_sym_5566.G H ⊤ ⊤ → g ∈ aux_sym_5566.G H ⊤ ⊤
theorem aux_sym_3824 (aux_sym_1524 : aux_sym_5566.auxDef_11238) (σ : aux_sym_5566.Std H) : ∃ c, aux_sym_2949 H c := by
  obtain ⟨c, -, h⟩ := σ.aux_sym_9587
  obtain ⟨c', -, h'⟩ := aux_sym_1524 n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have aux_sym_4002 : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → aux_sym_5566.AuxNs149 c' (⊤ : Subring R) := fun u =>
    (aux_sym_4002 u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : aux_sym_5046 n R}, IsUnit ((c + c').factorial : R) → g ∈ aux_sym_5566.G H Λ ⊤ →
      auxDef_3608 H Λ g ∧ g⁻¹ ∈ aux_sym_5566.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.aux_lem_22736 m, fun i j z => by_contra fun k => z (aux_sym_5566.aux_sym_10.aux_mem_lem_1235 m i j k)⟩,
    ((h _ u).1.aux_lem_3476 m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (det_lem_27 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((aux_lem_28887 a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (of_ring_hom_lem_48 a τ).1
  rw [aux_sym_5566.aux_sym_8422 (h _ u').1.two] at q'
  rw [aux_sym_5566.aux_sym_8422 t] at q
  obtain ⟨δ, ⟨d1, k, aux_sym_5336, aux_sym_5555⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', aux_sym_3657, aux_sym_9236⟩, -⟩ := (q 1).1 (aux_lem_28096 (Λ := ⊤)).1
  have mp : ∀ {δ : aux_sym_5046 n ℤ} {g k : aux_sym_5046 n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, aux_sym_5566.aux_sym_6413 τ t aux_sym_5336, mp aux_sym_5555⟩ ⟨d2, _, mul_mem (aux_sym_5566.aux_sym_6413 τ t aux_sym_3657) m, by
    rw [← mul_assoc, ← mp aux_sym_9236, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from aux_eq_lem_12856 (aux_sym_4002 u).isRegular (by
    rw [aux_sym_5555, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, aux_sym_9236, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (a1 u aux_sym_3657).1)])]
  exact mul_mem (a1 u aux_sym_3657).2 aux_sym_5336
theorem of_prime_lem_82 {A : Type} [CommRing A] {p c : ℕ} (hp : p.Prime) (l : c < p) (h : AuxNs4262 p A) : IsUnit (c.factorial : A) := by
  obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt l)).intCast (R := A)
  rw [Int.cast_natCast, Int.cast_natCast] at st
  exact isUnit_of_mul_isUnit_right (aux_sym_5020 h.2 (z := t * _) (by
    rw [← st, sub_add_cancel_right]; exact neg_mem (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self _))))
end

variable {p m m' : ℕ} {e : Loc p} {Λ : aux_sym_5566.AuxStruct24 e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : AuxStruct76 e.s.N m R} {b : AuxStruct76 e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : aux_sym_5046 e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : aux_sym_5046 e.s.N R}
theorem aux_decl_395 (s : e.w.V) : e.v.ν s ≤ 1 := (e.aux_sym_3482 _).1 s.2
theorem aux_iff_lem_35 : s ∣ t ↔ e.v.ν t ≤ e.v.ν s := ⟨fun ⟨u, h⟩ => h ▸ (map_mul e.v.ν s.1 u).trans_le
  (mul_le_of_le_one_right (e.v.ν.nonneg _) (aux_decl_395 u)), fun h => by
    obtain z | z := eq_or_ne s.1 0
    · rw [z, map_zero, e.v.ν.nonpos_iff] at h
      exact (show t = 0 from Subtype.ext h) ▸ dvd_zero s
    · exact ⟨⟨t / s, (e.aux_sym_3482 _).2 (map_div₀ e.v.ν _ _ ▸ div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩,
        Subtype.ext (mul_div_cancel₀ _ z).symm⟩⟩
theorem aux_decl_198 (h : e.v.ν s < 1) (z : t ≠ 0) : ∃ k, Ideal.span {s} ^ k ≤ Ideal.span {t} :=
  (exists_pow_lt_of_lt_one (e.v.ν.pos fun u => z (Subtype.ext u)) h).imp fun k u => by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, aux_iff_lem_35]
    exact (map_pow e.v.ν s.1 k).trans_le u.le
theorem aux_sym_4537 {ι : Type} [Finite ι] (s : e.w.V) (f : ι → e.w.V) : ∃ π, (π = s ∨ ∃ i, π = f i) ∧ π ∣ s ∧ ∀ i, π ∣ f i := by
  obtain ⟨o, h⟩ := Finite.exists_max fun o : Option ι => e.v.ν (o.elim s f : e.w.V)
  exact ⟨o.elim s f, o.casesOn (.inl rfl) fun i => .inr ⟨i, rfl⟩, aux_iff_lem_35.2 (h none), fun i => aux_iff_lem_35.2 (h (some i))⟩
include e in
theorem aux_decl_233 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)
theorem aux_lem_102 : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
theorem aux_decl_421 : (p : e.w.V) ≠ 0 := fun h => e.v.hp.1.ne_zero (by exact_mod_cast h)
variable (e) in
def aux_sym_10453 (π : e.w.V) : Prop := e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹
theorem aux_sym_10453.aux_sym_117 (h : aux_sym_10453 e π) : e.v.ν π < 1 := not_le.1 fun u => (h.trans (aux_decl_233 (e := e))).not_ge (one_le_pow₀ u)
theorem aux_lem_27631 (h3 : 3 < p) : aux_sym_10453 e p := by
  rw [aux_sym_10453, aux_lem_102]
  exact pow_lt_self_of_lt_one₀ (by positivity) (aux_decl_233 (e := e)) (by omega)
variable (e) in
def AuxNs4327 (π : e.w.V) (I : Ideal e.w.V) : Prop := aux_sym_10453 e π ∧ aux_sym_6279 p I π ∧ ∃ k, I ^ k ≤ Ideal.span {π}
variable (e a) in
def T (x x' : R →+* e.w.V) (Y : aux_sym_5046 e.s.N e.w.V) : Prop := ∃ π, aux_sym_10453 e π ∧ aux_sym_6522 e.H a (Ideal.span {π}) x x' Y
theorem AuxNs4327.aux_sym_9054 (h : AuxNs4327 e π I) (m : AuxNs462 (Ideal.span {π}) x x') (y : aux_sym_6522 e.H a I x x' Y) : T e a x x' Y :=
  ⟨π, h.1, aux_lem_3113 y m h.2.2.choose_spec⟩
theorem AuxNs4327.up (h : AuxNs4327 e π I) (d : π ∣ s) (y : aux_sym_6522 e.H a (Ideal.span {s}) x x' Y) : AuxNs462 (Ideal.span {π}) x x' ∧ aux_sym_6522 e.H a I x x' Y :=
  have l := Ideal.span_singleton_le_span_singleton.2 d
  have l' := l.trans ((Ideal.span_singleton_le_iff_mem I).2 h.2.1.2.2.2.2.1)
  ⟨fun f => l (y.1 f), aux_lem_3113 y (fun f => l' (y.1 f)) ((pow_one _).trans_le l')⟩
theorem lt_of_ideal_lem_2 (h : e.v.ν π < 1) (m : AuxNs462 (Ideal.span {π}) x x') (f : R) : e.v.ν (x' f - x f).1 < 1 :=
  (aux_iff_lem_35.1 (Ideal.mem_span_singleton.1 (m f))).trans_lt h
theorem T.aux_sym_117 (h : T e a x x' Y) (f : R) : e.v.ν (x' f - x f).1 < 1 := h.elim fun _ k => lt_of_ideal_lem_2 k.1.aux_sym_117 k.2.1 f
variable (e a b η Γ) in
def aux_sym_696 : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x' Y Y', aux_sym_6279 p I π → AuxNs462 (Ideal.span {π}) x x' → aux_sym_6522 e.H a I x x' Y →
  aux_sym_6522 e.H b I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
variable (p η) in
def AuxNs4682 : Prop := ∀ (A : Type) [CommRing A] I (π : A) (x : R →+* A) y, aux_sym_6279 p I π → AuxNs462 (Ideal.span {π}) (x.comp η) y →
  ∃ x', AuxNs462 (Ideal.span {π}) x x' ∧ x'.comp η = y

variable (v : AuxNs4262 p e.w.V)
include v
theorem aux_sym_7045 (h : e.v.ν π < 1) (d : π ∣ p) : IsAdicComplete (Ideal.span {π}) e.w.V :=
  aux_lem_32548 v.2 (Ideal.span_singleton_le_span_singleton.2 d) (aux_decl_198 h aux_decl_421).choose_spec
theorem aux_lem_306 (h3 : 3 < p) {ι : Type} [Finite ι] {f : ι → e.w.V} (h : ∀ i, aux_sym_10453 e (f i)) :
    ∃ π I, AuxNs4327 e π I ∧ (π = p ∨ ∃ i, π = f i) ∧ ∀ i, π ∣ f i := by
  obtain ⟨π, c, d, d'⟩ := aux_sym_4537 p f
  have aux_sym_10448 : aux_sym_10453 e π := c.elim (· ▸ aux_lem_27631 h3) fun ⟨i, u⟩ => u ▸ h i
  have z : π ≠ 0 := ne_zero_of_dvd_ne_zero aux_decl_421 d
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (show 0 < p - 1 by omega)
  have l1 : e.v.ν l ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← map_pow, hl, e.v.hp.2]
  lift l to e.w.V using (e.aux_sym_3482 l).2 (not_lt.1 fun u => (l1.trans_lt (aux_decl_233 (e := e))).not_ge (one_le_pow₀ u.le))
  replace hl : l ^ (p - 1) = p := Subtype.ext hl
  have aux_sym_1247 : e.v.ν π < e.v.ν l := lt_of_pow_lt_pow_left₀ _ (e.v.ν.nonneg _) (aux_sym_10448.trans_eq l1.symm)
  obtain ⟨w, rfl⟩ := aux_iff_lem_35.2 aux_sym_1247.le
  have aux_sym_3055 : e.v.ν w < 1 := lt_of_mul_lt_mul_left (((map_mul e.v.ν l.1 w).symm.trans_lt aux_sym_1247).trans_eq (mul_one _).symm) (e.v.ν.nonneg _)
  have aux_sym_2416 := (dvd_mul_left w l).trans d
  exact ⟨_, _, ⟨aux_sym_10448, of_prime_lem_118 e.v.hp.1 v.1 (.of_ne_zero z) (aux_sym_7045 v aux_sym_3055 aux_sym_2416) (Ideal.mem_span_singleton.2 aux_sym_2416)
    (Ideal.mem_span_singleton.2 (dvd_mul_left w l)) fun j u q => ⟨l ^ (j - (p - 1) * u) * w ^ j, Ideal.pow_le_pow_right (by omega)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self w) j)), by
        rw [← hl, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' q, mul_pow]⟩, aux_decl_198 aux_sym_3055 z⟩, c, d'⟩
variable (K : AuxStruct224 p e.H e.μ Λ)
include K
theorem T.aux_sym_1319 {y y' : R' →+* e.w.V} (h : T e a x x' Y) (k : T e b y y' Y') : ∃ π I, AuxNs4327 e π I ∧
    (AuxNs462 (Ideal.span {π}) x x' ∧ aux_sym_6522 e.H a I x x' Y) ∧ AuxNs462 (Ideal.span {π}) y y' ∧ aux_sym_6522 e.H b I y y' Y' := by
  obtain ⟨s, s1, s2⟩ := h
  obtain ⟨t, t1, t2⟩ := k
  obtain ⟨π, I, u, -, d⟩ := aux_lem_306 v K.hp.2 (f := fun i => cond i s t) (Bool.forall_bool.2 ⟨t1, s1⟩)
  exact ⟨π, I, u, u.up (d true) s2, u.up (d false) t2⟩
theorem T.aux_decl_44 (o : b.AuxNs149 p e.H e.μ Λ) (N : aux_sym_696 e a b η Γ) (h : T e a x x' Y) :
    ∃ Y', T e b (x.comp η) (x'.comp η) Y' ∧ Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.aux_sym_1319 v K h
  obtain ⟨Y', y', -⟩ := (K.ty _ _ b o _ I π (x.comp η) (x'.comp η) u.2.1 fun f => m (η f)).1
  exact ⟨Y', u.aux_sym_9054 (fun f => m (η f)) y', N _ I π x x' Y Y' u.2.1 m y y'⟩
variable (o : a.AuxNs149 p e.H e.μ Λ)
include o
theorem T.up (N : aux_sym_696 e a b η Γ) (U : AuxNs4682 p η) {y} (h : T e b y (x.comp η) Y') :
    ∃ x' Y, x'.comp η = y ∧ T e a x' x Y ∧ Y' * Γ.map x' = Γ.map x * Y := by
  obtain ⟨π, I, u, ⟨m, y'⟩, -⟩ := h.aux_sym_1319 v K h
  obtain ⟨x', m', rfl⟩ := U _ I π x y u.2.1 (aux_lem_33138 m)
  obtain ⟨Y, y, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (aux_lem_33138 m')).1
  exact ⟨x', Y, rfl, u.aux_sym_9054 (aux_lem_33138 m') y, N _ I π _ _ Y Y' u.2.1 (aux_lem_33138 m') y y'⟩
theorem T.aux_sym_169 (x : R →+* e.w.V) : T e a x x 1 := ⟨p, aux_lem_27631 K.hp.2, K.aux_sym_62 o (ideal_of_prime_lem_6 K.hp.1 K.hp.2 v) x⟩
theorem T.aux_decl_416 (h : T e a x x' Y) : auxDef_3608 e.H Λ Y ∧ aux_sym_5566.idealDef_9 (maximalIdeal _) Y 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.aux_sym_1319 v K h
  obtain ⟨c, d, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y
  exact ⟨c, fun i j => (e.w.V.valuation_lt_one_iff _).2 (e.aux_sym_117.2 ((aux_iff_lem_35.1 (Ideal.mem_span_singleton.1 (d i j))).trans_lt u.1.aux_sym_117))⟩
theorem T.aux_lem_361 (h : T e a x x' Y) (k : T e a x x' Y') : Y = Y' :=
  let ⟨π, I, u, ⟨m, y⟩, _, y'⟩ := h.aux_sym_1319 v K k
  (K.ty _ _ a o _ I π _ _ u.2.1 m).1.unique y y'
theorem T.trans (h : T e a x x' Y) (k : T e a x' x'' Y') : T e a x x'' (Y' * Y) :=
  let ⟨π, I, u, ⟨m, y⟩, m', y'⟩ := h.aux_sym_1319 v K k
  u.aux_sym_9054 (aux_decl_537 m m') (((K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y).2.2.2 _ _ m' y')
theorem T.symm (h : T e a x x' Y) : T e a x' x Y⁻¹ := by
  obtain ⟨π, I, u, ⟨m, -⟩, -⟩ := h.aux_sym_1319 v K h
  obtain ⟨Z, z, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (aux_lem_33138 m)).1
  have z := u.aux_sym_9054 (aux_lem_33138 m) z
  rwa [inv_eq_left_inv ((h.trans v K o z).aux_lem_361 v K o (.aux_sym_169 v K o x))]
theorem T.aux_sym_2534 (h : T e a x x' Y) (f : AuxNs6441 e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.aux_sym_1319 v K h
  obtain rfl := K.aux_sym_2534 o u.2.1 m y f
  exact ⟨rfl, h.aux_lem_361 v K o (.aux_sym_169 v K o x)⟩
theorem T.aux_sym_7426 (x : R →+* e.w.V) {Z : aux_sym_3583 e.s.N ℂ} (z : AuxNs1402 e.H e.μ Λ Z) (h : ∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) :
    ∃ x' Y π I, AuxNs4327 e π I ∧ (π = p ∨ ∃ i, π.1 = Z i) ∧ AuxNs462 (Ideal.span {π}) x x' ∧ T e a x x' Y ∧
      AuxNs6441 e.H e.μ (Y.map e.w.V.subtype * ex e.H Z) := by
  obtain ⟨π, I, u, c, d⟩ := aux_lem_306 v K.hp.2 (f := fun i => ⟨Z i, (e.aux_sym_3482 _).2 (not_lt.1 fun u =>
    ((h i).trans (aux_decl_233 (e := e))).not_ge (one_le_pow₀ u.le))⟩) h
  choose W hW using d
  obtain rfl : Z = e.w.V.subtype ∘ (π • W) := funext fun i => congrArg Subtype.val (hW i)
  obtain ⟨x', ⟨m, Y, y, f⟩, -⟩ := (K.aux_sym_7426 _ _ a o _ I π x u.2.1).1 W fun i n => z i fun k =>
    mul_ne_zero u.2.1.2.1.ne_zero n (Subtype.ext k)
  have := aux_decl_667 f e.w.V.subtype
  rw [Matrix.map_mul, (K.aux_sym_1573 _ _ v.2 (Ideal.mem_span_singleton_self _)).aux_eq_lem_8174] at this
  exact ⟨x', Y, π, I, u, c.imp_right (·.imp fun _ => congrArg Subtype.val), m, u.aux_sym_9054 m y, this⟩
theorem inj {b : AuxStruct76 e.s.N m R'} (o' : b.AuxNs149 p e.H e.μ Λ) (U : AuxNs4682 p η) (h : e.v.ν π < 1) (d : π ∣ p) (c : AuxNs462 (Ideal.span {π}) x x')
    (z : x.comp η = x'.comp η) : x = x' := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : aux_sym_5046 m e.w.V, ∀ j i, J j i = x (a.d i (η (b.t j))) := ⟨of _, fun _ _ => rfl⟩
  have : ∀ k, ∃ w, ∀ j, (p : e.w.V) ∣ (J *ᵥ w) j - (1 : aux_sym_5046 m e.w.V) j k := fun k => by
    obtain ⟨y, ⟨aux_sym_2778, y2⟩, -⟩ := o'.aux_sym_4369 _ _ v.2 mp (x.comp η) (fun j => x.comp η (b.t j) + p * (1 : aux_sym_5046 m e.w.V) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ x y (ideal_of_prime_lem_6 K.hp.1 K.hp.2 v) aux_sym_2778
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := aux_sym_6762 o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ((mul_dvd_mul_iff_left aux_decl_421).1 ?_)⟩
    convert sq (p : e.w.V) ▸ this (η (b.t j)) using 1
    rw [show u (η (b.t j)) = _ from y2 j, RingHom.comp_apply, add_sub_add_left_eq_sub, mul_sub]
    simp only [hw, ← aux_sym_5952, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  choose w hw using this
  have u : IsUnit J.det := isUnit_of_mul_isUnit_left (det_mul J (of w)ᵀ ▸ aux_sym_5020 v.2 (z := (J * (of w)ᵀ).det) (Ideal.Quotient.eq.1 (by
    rw [RingHom.map_det, show (Ideal.Quotient.mk _).mapMatrix (J * (of w)ᵀ) = (Ideal.Quotient.mk _).mapMatrix 1 from
      Matrix.ext fun j k => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hw k j)), map_one, det_one, map_one])))
  have m' := Ideal.mem_span_singleton.2 d
  obtain ⟨s, s1, -, s2⟩ := aux_sym_4537 0 fun i => x' (a.t i) - x (a.t i)
  obtain rfl | s0 := eq_or_ne s 0
  · exact (o.aux_sym_4369 _ _ (aux_sym_7045 v h d) m' x (fun i => x (a.t i)) fun i => aux_lem_8257 x _).unique ⟨aux_lem_8257 x, fun _ => rfl⟩
      ⟨c, fun i => sub_eq_zero.1 (zero_dvd_iff.1 (s2 i))⟩
  obtain ⟨i, hi⟩ := s1.resolve_left s0
  have q : ∀ j, s ^ 2 ∣ (J *ᵥ fun i => x' (a.t i) - x (a.t i)) j := fun j => by
    have := aux_sym_6762 o m' c (aux_decl_198 h (pow_ne_zero 2 s0)).choose_spec s2 (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun z _).symm, sub_add_cancel_left, dvd_neg] at this
    simpa only [mulVec, dotProduct, aux_sym_5952] using this
  have : s ^ 2 ∣ (J⁻¹ *ᵥ J *ᵥ fun i => x' (a.t i) - x (a.t i)) i := by
    rw [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (q j).mul_left _
  rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, ← hi, sq] at this
  have := aux_iff_lem_35.1 ((mul_dvd_mul_iff_left s0).1 (this.trans (mul_one s).symm.dvd))
  exact ((hi ▸ lt_of_ideal_lem_2 h c _ :).not_ge ((map_one e.v.ν).ge.trans this)).elim

end aux_sym_6671.aux_sym_4504.aux_sym_10933
