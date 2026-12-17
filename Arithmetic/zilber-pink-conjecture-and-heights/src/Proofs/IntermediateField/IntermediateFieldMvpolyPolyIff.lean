import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly63

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_3096
open MvPolynomial

variable {σ L : Type} [Field L]

theorem aux_iff_lem_1163 {s : Set L} {a : L} : a ∈ IC s ↔ ∀ O : ValuationSubring L, (∀ x ∈ s, x ∈ O) → a ∈ O := by
  rw [IC, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact ⟨fun h O hO => h ⟨O, hO⟩, fun h O => h O.1 O.2⟩

theorem iff_of_ring_hom_lem_21 {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    a ∈ IC (Set.range j) ↔ j.IsIntegralElem a := by
  have e : Subring.closure (Set.range j) = j.range := by rw [← RingHom.coe_range, Subring.closure_eq]
  unfold IC; rw [e]
  have hc : (algebraMap j.range L).comp j.rangeRestrict = j := rfl
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j.rangeRestrict)
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ j.rangeRestrict_surjective p)) hp
    refine ⟨q, hm, ?_⟩
    rw [← hq, Polynomial.eval₂_map, hc] at h
    exact h
  · rintro ⟨p, hp, h⟩
    exact ⟨p.map j.rangeRestrict, hp.map _, by rw [Polynomial.eval₂_map, hc]; exact h⟩

theorem aux_sym_10118 {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    j.IsIntegralElem a ↔ ∀ O : ValuationSubring L, (∀ x, j x ∈ O) → a ∈ O := by
  rw [← iff_of_ring_hom_lem_21, aux_iff_lem_1163]; simp only [Set.forall_mem_range]

theorem aux_iff_lem_131 {T : σ → L} {a : L} : a ∈ aux_decl_700 T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → a ∈ O := by
  rw [aux_decl_700, aux_iff_lem_1163]; simp only [Set.forall_mem_range]

theorem aux_iff_lem_386 {T : σ → L} {a : L} :
    a ∈ aux_sym_4464 T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → a ∈ O := by
  rw [aux_sym_4464, aux_iff_lem_1163]
  refine forall_congr' fun O => ⟨fun h h1 h2 => h ?_, fun h h1 => h (fun i => h1 _ (.inl ⟨i, rfl⟩)) fun q => h1 _ (.inr ⟨q, rfl⟩)⟩
  rintro x (⟨i, rfl⟩ | ⟨q, rfl⟩)
  exacts [h1 i, h2 q]

theorem aux_mem_lem_2043 {T : σ → L} {a : L} (h : a ∈ aux_decl_700 T) : a ∈ aux_sym_4464 T := aux_iff_lem_386.2 fun O h1 _ => aux_iff_lem_131.1 h O h1
theorem aux_mem_lem_689 (T : σ → L) (i : σ) : T i ∈ aux_decl_700 T := aux_iff_lem_131.2 fun _ h => h i
theorem aux_sym_1568 (T : σ → L) (i : σ) : T i ∈ aux_sym_4464 T := aux_mem_lem_2043 (aux_mem_lem_689 T i)
theorem aux_mem_lem_207 (T : σ → L) (q : ℚ) : (q : L) ∈ aux_sym_4464 T := aux_iff_lem_386.2 fun _ _ h => h q

theorem aux_sym_8037 {S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (f : MvPolynomial σ ℤ) : aeval x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

@[simp] theorem aeval_eq_of_mvpoly_lem_140 (T : σ → L) (f : MvPolynomial σ ℤ) : aux_sym_1037 T f = aeval T f := rfl

theorem aux_iff_lem_1957 {T : σ → L} {a : L} : a ∈ aux_decl_700 T ↔ (aux_sym_1037 T).IsIntegralElem a := by
  rw [aux_iff_lem_131, aux_sym_10118]
  exact forall_congr' fun O => ⟨fun h h1 => h fun i => by simpa using h1 (X i), fun h h1 => h fun f => aux_sym_8037 O h1 f⟩

theorem mem_of_poly_coeff_lem_7 (O : ValuationSubring L) {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ O) {a : L}
    (h : p.eval a = 0) : a ∈ O := by
  have : O.subtype.IsIntegralElem a := by
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O.subtype)
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩) hp
    exact ⟨q, hm, by rw [← Polynomial.eval_map, hq, h]⟩
  exact (aux_sym_10118 _).1 this O fun x => x.2

theorem mem_of_poly_coeff_lem_13 {s : Set L} {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ IC s) {a : L}
    (h : p.eval a = 0) : a ∈ IC s :=
  aux_iff_lem_1163.2 fun O hO => mem_of_poly_coeff_lem_7 O hp (fun k => aux_iff_lem_1163.1 (hc k) O hO) h

theorem mem_of_ring_hom_lem_37 {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ aux_decl_700 T) : g a ∈ aux_decl_700 T :=
  aux_iff_lem_131.2 fun O h1 => ValuationSubring.mem_comap.1 <| aux_iff_lem_131.1 h (O.comap g) fun i =>
    ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i)

theorem mem_of_ring_hom_lem_7 {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ aux_sym_4464 T) : g a ∈ aux_sym_4464 T :=
  aux_iff_lem_386.2 fun O h1 h2 => ValuationSubring.mem_comap.1 <| aux_iff_lem_386.1 h (O.comap g)
    (fun i => ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i))
    fun q => ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact h2 q)

section val
variable {F : Type} [Field F] {A : Subring L} (φ : A →+* F) {a b : L}
theorem aux_lem_9595 (h : a ∈ A) : val φ a = φ ⟨a, h⟩ := dif_pos h
@[simp] theorem aux_sym_12 (x : A) : val φ (x : L) = φ x := dif_pos x.2
theorem aux_lem_530 (ha : a ∈ A) (hb : b ∈ A) : val φ (a + b) = val φ a + val φ b := by
  rw [aux_lem_9595 φ ha, aux_lem_9595 φ hb, ← map_add]; exact aux_lem_9595 φ (add_mem ha hb)
theorem aux_lem_585 (ha : a ∈ A) (hb : b ∈ A) : val φ (a * b) = val φ a * val φ b := by
  rw [aux_lem_9595 φ ha, aux_lem_9595 φ hb, ← map_mul]; exact aux_lem_9595 φ (mul_mem ha hb)
theorem aux_lem_432 (ha : a ∈ A) (hb : b ∈ A) : val φ (a - b) = val φ a - val φ b := by
  rw [aux_lem_9595 φ ha, aux_lem_9595 φ hb, ← map_sub]; exact aux_lem_9595 φ (sub_mem ha hb)
theorem aux_eq_lem_77 (ha : a ∈ A) : val φ (-a) = -val φ a := by
  rw [aux_lem_9595 φ ha, ← map_neg]; exact aux_lem_9595 φ (neg_mem ha)
theorem aux_lem_531 (ha : a ∈ A) (n : ℕ) : val φ (a ^ n) = val φ a ^ n := by
  rw [aux_lem_9595 φ ha, ← map_pow]; exact aux_lem_9595 φ (pow_mem ha n)
@[simp] theorem aux_sym_290 : val φ 0 = 0 := by rw [← map_zero φ]; exact aux_lem_9595 φ (zero_mem A)
@[simp] theorem aux_lem_319 : val φ 1 = 1 := by rw [← map_one φ]; exact aux_lem_9595 φ (one_mem A)
@[simp] theorem aux_eq_lem_60 (n : ℤ) : val φ (n : L) = n := by
  rw [← map_intCast φ n]; exact aux_lem_9595 φ (intCast_mem A n)
@[simp] theorem aux_eq_lem_4 (n : ℕ) : val φ (n : L) = n := by
  rw [← map_natCast φ n]; exact aux_lem_9595 φ (natCast_mem A n)
theorem sum_lem_4 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∑ i ∈ s, f i) = ∑ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, aux_lem_530 φ (h i (Finset.mem_insert_self _ _)) (sum_mem h'), ih h']
theorem aux_lem_14696 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∏ i ∈ s, f i) = ∏ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, aux_lem_585 φ (h i (Finset.mem_insert_self _ _)) (prod_mem h'), ih h']
theorem aux_sym_10227 {x : σ → L} (hx : ∀ i, x i ∈ A) (f : MvPolynomial σ ℤ) :
    val φ (aeval x f) = aeval (fun i => val φ (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, aux_lem_530 φ (aux_sym_8037 A hx p) (aux_sym_8037 A hx q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, aux_lem_585 φ (aux_sym_8037 A hx p) (hx i), hp]
end val

theorem aux_lem_804 {x B B' ρ : ℝ} {D D' : ℕ} (h0 : 0 ≤ x) (h : x ≤ B * ρ ^ D) (hρ : 1 ≤ ρ) (hD : D ≤ D') (hB : B ≤ B') :
    x ≤ B' * ρ ^ D' := by
  have hp : 0 < ρ ^ D := pow_pos (by linarith) D
  have hB0 : 0 ≤ B := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hp
    linarith
  exact h.trans (mul_le_mul hB (pow_le_pow_right₀ hρ hD) hp.le (hB0.trans hB))

theorem aux_lem_9406 {x y : ℂ} {B B' ρ : ℝ} {D D' : ℕ} (h : ‖x‖ ≤ B * ρ ^ D) (h' : ‖y‖ ≤ B' * ρ ^ D') :
    ‖x * y‖ ≤ B * B' * ρ ^ (D + D') := by
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)

namespace aux_sym_4958
variable {f g : MvPolynomial σ ℤ} {D D' : ℕ} {B B' : ℝ}
theorem mono (h : aux_sym_4958 f D B) (hD : D ≤ D') (hB : B ≤ B') : aux_sym_4958 f D' B' :=
  fun t ρ h1 h2 => aux_lem_804 (norm_nonneg _) (h t ρ h1 h2) h1 hD hB
theorem aux_sym_189 (h : aux_sym_4958 f D B) : 0 ≤ B := by
  have := (norm_nonneg _).trans (h 0 1 le_rfl (by simp)); simpa using this
theorem add (h : aux_sym_4958 f D B) (h' : aux_sym_4958 g D B') : aux_sym_4958 (f + g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem aux_sym_60 (h : aux_sym_4958 f D B) (h' : aux_sym_4958 g D B') : aux_sym_4958 (f - g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem mul (h : aux_sym_4958 f D B) (h' : aux_sym_4958 g D' B') : aux_sym_4958 (f * g) (D + D') (B * B') := fun t ρ h1 h2 => by
  rw [map_mul]; exact aux_lem_9406 (h t ρ h1 h2) (h' t ρ h1 h2)
theorem X (i : σ) : aux_sym_4958 (X i) 1 1 := fun t ρ _ h2 => by simpa using h2 i
theorem C (n : ℤ) : aux_sym_4958 (C n : MvPolynomial σ ℤ) 0 |(n : ℝ)| := fun t ρ _ _ => by simp
theorem aux_sym_62 : aux_sym_4958 (1 : MvPolynomial σ ℤ) 0 1 := fun t ρ _ _ => by simp
theorem pow (h : aux_sym_4958 f D B) (n : ℕ) : aux_sym_4958 (f ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using aux_sym_62
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem aux_sym_39 {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, aux_sym_4958 (f i) D B) :
    aux_sym_4958 (∑ i ∈ s, f i) D (s.card * B) := fun t ρ h1 h2 => by
  rw [map_sum, mul_assoc, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi t ρ h1 h2)
theorem comp {τ : Type} {x : σ → MvPolynomial τ ℤ} {E : ℕ} {W : ℝ} (h : aux_sym_4958 f D B) (hW : 1 ≤ W)
    (hx : ∀ i, aux_sym_4958 (x i) E W) : aux_sym_4958 (aeval x f) (E * D) (B * W ^ D) := fun t ρ h1 h2 => by
  have := h (fun i => aeval t (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
    fun i => hx i t ρ h1 h2
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← comp_aeval_apply] at this
  exact this
end aux_sym_4958

namespace aux_sym_4240
variable {T : σ → L} {a b : L} {D D' : ℕ} {B B' : ℝ}
theorem aux_sym_6480 (h : aux_sym_4240 T a D B) : a ∈ aux_sym_4464 T := aux_mem_lem_2043 h.1
theorem mono (h : aux_sym_4240 T a D B) (hD : D ≤ D') (hB : B ≤ B') : aux_sym_4240 T a D' B' :=
  ⟨h.1, fun φ ρ h1 h2 => aux_lem_804 (norm_nonneg _) (h.2 φ ρ h1 h2) h1 hD hB⟩
theorem add (h : aux_sym_4240 T a D B) (h' : aux_sym_4240 T b D B') : aux_sym_4240 T (a + b) D (B + B') :=
  ⟨add_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [aux_lem_530 φ h.aux_sym_6480 h'.aux_sym_6480, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem aux_sym_60 (h : aux_sym_4240 T a D B) (h' : aux_sym_4240 T b D B') : aux_sym_4240 T (a - b) D (B + B') :=
  ⟨sub_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [aux_lem_432 φ h.aux_sym_6480 h'.aux_sym_6480, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem aux_sym_191 (h : aux_sym_4240 T a D B) : aux_sym_4240 T (-a) D B :=
  ⟨neg_mem h.1, fun φ ρ h1 h2 => by rw [aux_eq_lem_77 φ h.aux_sym_6480, norm_neg]; exact h.2 φ ρ h1 h2⟩
theorem mul (h : aux_sym_4240 T a D B) (h' : aux_sym_4240 T b D' B') : aux_sym_4240 T (a * b) (D + D') (B * B') :=
  ⟨mul_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [aux_lem_585 φ h.aux_sym_6480 h'.aux_sym_6480]; exact aux_lem_9406 (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2)⟩
theorem aux_sym_62 : aux_sym_4240 T 1 0 1 := ⟨one_mem _, fun φ ρ _ _ => by simp⟩
theorem aux_lem_279 (n : ℤ) : aux_sym_4240 T (n : L) 0 |(n : ℝ)| := ⟨intCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem natCast (n : ℕ) : aux_sym_4240 T (n : L) 0 n := ⟨natCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem aux_sym_353 (i : σ) : aux_sym_4240 T (T i) 1 1 := ⟨aux_mem_lem_689 T i, fun φ ρ _ h2 => by simpa using h2 i⟩
theorem pow (h : aux_sym_4240 T a D B) (n : ℕ) : aux_sym_4240 T (a ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using aux_sym_62
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem aux_sym_39 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, aux_sym_4240 T (f i) D B) :
    aux_sym_4240 T (∑ i ∈ s, f i) D (s.card * B) :=
  ⟨sum_mem fun i hi => (h i hi).1, fun φ ρ h1 h2 => by
    rw [sum_lem_4 φ s fun i hi => (h i hi).aux_sym_6480, mul_assoc, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2 φ ρ h1 h2)⟩
theorem aux_decl_100 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, aux_sym_4240 T (f i) D B) :
    aux_sym_4240 T (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_62
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', Nat.succ_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem comp {τ : Type} {f : MvPolynomial τ ℤ} {x : τ → L} {E : ℕ} {W : ℝ} (h : aux_sym_4958 f D B) (hW : 1 ≤ W)
    (hx : ∀ i, aux_sym_4240 T (x i) E W) : aux_sym_4240 T (aeval x f) (E * D) (B * W ^ D) :=
  ⟨aux_sym_8037 _ (fun i => (hx i).1) f, fun φ ρ h1 h2 => by
    have := h (fun i => val φ (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
      fun i => (hx i).2 φ ρ h1 h2
    rw [mul_pow, ← pow_mul, ← mul_assoc] at this
    rw [aux_sym_10227 φ fun i => (hx i).aux_sym_6480]
    exact this⟩
theorem aux_decl_80 {f : MvPolynomial σ ℤ} (h : aux_sym_4958 f D B) : aux_sym_4240 T (aeval T f) D B := by
  simpa using comp h le_rfl (aux_sym_353 (T := T))
theorem map (h : aux_sym_4240 T a D B) (g : L →+* L) (hg : ∀ i, g (T i) = T i) : aux_sym_4240 T (g a) D B := by
  refine ⟨mem_of_ring_hom_lem_37 g hg h.1, fun φ ρ h1 h2 => ?_⟩
  have e : ∀ b ∈ aux_sym_4464 T, val (φ.comp (g.restrict (aux_sym_4464 T) (aux_sym_4464 T) fun x hx => mem_of_ring_hom_lem_7 g hg hx)) b = val φ (g b) :=
    fun b hb => by rw [aux_lem_9595 _ hb, aux_lem_9595 _ (mem_of_ring_hom_lem_7 g hg hb)]; rfl
  rw [← e a h.aux_sym_6480]
  exact h.2 _ ρ h1 fun i => by rw [e _ (aux_sym_1568 T i), hg]; exact h2 i
end aux_sym_4240

section
variable [CharZero L] {T : σ → L}
theorem aux_sym_2301 (T : σ → L) (i : σ) : T i ∈ AuxNs187 T := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
theorem eq_of_alg_hom_lem_170 (g : L ≃ₐ[AuxNs187 T] L) (i : σ) : g (T i) = T i := g.commutes ⟨T i, aux_sym_2301 T i⟩
theorem aux_sym_4240.aux_decl_416 {a : L} {D : ℕ} {B : ℝ} (h : aux_sym_4240 T a D B) (g : L ≃ₐ[AuxNs187 T] L) : aux_sym_4240 T (g a) D B :=
  h.map (g : L →+* L) (eq_of_alg_hom_lem_170 g)
theorem aux_injective_lem_138 (h : AlgebraicIndependent ℚ T) : Function.Injective (aux_sym_1037 T) :=
  algebraicIndependent_iff_injective_aeval.1 (h.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int)
end

end aux_sym_9078.aux_sym_3096
