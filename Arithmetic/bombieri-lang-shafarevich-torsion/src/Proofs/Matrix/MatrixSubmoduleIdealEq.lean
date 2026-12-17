import Proofs.Valuation.ValuationMatrixRingHom

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6397
open Matrix aux_sym_9078.aux_sym_6091
variable {g : ℕ}

lemma aux_eq_lem_7846 (a b : AuxStruct24 g) : aux_sym_251 a b = ∑ j, (a (.inr j) * b (.inl j) - a (.inl j) * b (.inr j)) := by
  have : J (Fin g) ℤ *ᵥ b = Sum.elim (fun j => - b (.inr j)) (fun j => b (.inl j)) := by
    rw [J, fromBlocks_mulVec]; ext (j | j) <;> simp [neg_mulVec]
  rw [aux_sym_251, this, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]; ring
lemma aux_eq_lem_10861 (a b : AuxStruct24 g) : aux_sym_251 b a = -aux_sym_251 a b := by
  rw [aux_eq_lem_7846, aux_eq_lem_7846, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
@[simp] lemma aux_eq_zero_lem_2045 (a : AuxStruct24 g) : aux_sym_251 a a = 0 := by have := aux_eq_lem_10861 a a; omega
@[simp] lemma aux_eq_lem_9358 (a b c : AuxStruct24 g) : aux_sym_251 (a + b) c = aux_sym_251 a c + aux_sym_251 b c := by simp [aux_sym_251, add_dotProduct]
@[simp] lemma aux_eq_lem_2747 (a b c : AuxStruct24 g) : aux_sym_251 a (b + c) = aux_sym_251 a b + aux_sym_251 a c := by
  simp [aux_sym_251, mulVec_add, dotProduct_add]
@[simp] lemma aux_eq_lem_6916 (k : ℤ) (a b : AuxStruct24 g) : aux_sym_251 (k • a) b = k * aux_sym_251 a b := by
  rw [aux_sym_251, aux_sym_251, smul_dotProduct, smul_eq_mul]
@[simp] lemma aux_eq_lem_12349 (k : ℤ) (a b : AuxStruct24 g) : aux_sym_251 a (k • b) = k * aux_sym_251 a b := by
  rw [aux_sym_251, aux_sym_251, mulVec_smul, dotProduct_smul, smul_eq_mul]
@[simp] lemma aux_eq_lem_9258 (a b : AuxStruct24 g) : aux_sym_251 (-a) b = -aux_sym_251 a b := by simp [aux_sym_251]
@[simp] lemma aux_eq_lem_16438 (a b : AuxStruct24 g) : aux_sym_251 a (-b) = -aux_sym_251 a b := by simp [aux_sym_251, mulVec_neg]
@[simp] lemma aux_eq_lem_3595 (a b c : AuxStruct24 g) : aux_sym_251 (a - b) c = aux_sym_251 a c - aux_sym_251 b c := by
  rw [sub_eq_add_neg, aux_eq_lem_9358, aux_eq_lem_9258]; ring
@[simp] lemma aux_eq_lem_13305 (a b c : AuxStruct24 g) : aux_sym_251 a (b - c) = aux_sym_251 a b - aux_sym_251 a c := by
  rw [sub_eq_add_neg, aux_eq_lem_2747, aux_eq_lem_16438]; ring
@[simp] lemma aux_eq_zero_lem_1293 (a : AuxStruct24 g) : aux_sym_251 0 a = 0 := by simp [aux_sym_251]
@[simp] lemma aux_eq_zero_lem_278 (a : AuxStruct24 g) : aux_sym_251 a 0 = 0 := by simp [aux_sym_251]
lemma aux_eq_lem_16489 (k : ℤ) (n : AuxStruct24 g) : aux_sym_178 (k • n) = k ^ 2 * aux_sym_178 n := by
  rw [aux_sym_178, aux_sym_178, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : AuxStruct24 g → F}

lemma aux_eq_lem_7851 (S : aux_sym_10109 h ζ u) (a : ℤ) : ζ a * ζ (-a) = 1 := by rw [← S.aux_sym_7340, add_neg_cancel, S.z0]
lemma aux_lem_5595 (S : aux_sym_10109 h ζ u) (a : ℤ) : IsUnit (ζ a) := IsUnit.of_mul_eq_one _ (aux_eq_lem_7851 S a)
lemma aux_eq_lem_6015 (S : aux_sym_10109 h ζ u) (a : ℤ) (n : ℕ) : ζ (n * a) = ζ a ^ n := by
  induction n with
  | zero => simp [S.z0]
  | succ n ih => rw [pow_succ, ← ih, ← S.aux_sym_7340]; congr 1; push_cast; ring
lemma aux_lem_1546 (S : aux_sym_10109 h ζ u) {t : ℤ} (ht : ζ t = 1) (n : ℤ) : ζ (t * n) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [mul_comm, aux_eq_lem_6015 S, ht, one_pow]
  · have := aux_eq_lem_7851 S (k * t)
    rw [aux_eq_lem_6015 S, ht, one_pow, one_mul] at this
    rw [← this]; congr 1; ring
lemma aux_eq_lem_8996 (S : aux_sym_10109 h ζ u) (n : ℤ) : ζ (8 * h ^ 2 * n) = 1 := by
  refine aux_lem_1546 S ?_ n
  have : 8 * h ^ 2 = 4 * h ^ 2 + 4 * h ^ 2 := by ring
  rw [this, S.aux_sym_7340, S.fld_1435]; ring
lemma aux_eq_lem_14873 (S : aux_sym_10109 h ζ u) {a b : ℤ} (n : ℤ) (e : a = b + 8 * h ^ 2 * n) : ζ a = ζ b := by
  rw [e, S.aux_sym_7340, aux_eq_lem_8996 S, mul_one]
lemma aux_eq_lem_15237 (S : aux_sym_10109 h ζ u) (a n : AuxStruct24 g) : u (a + (4 * h) • n) = ζ (4 * h * aux_sym_251 n a) * u a := by
  have : (4 * h) • n = (2 * h) • ((2 : ℤ) • n) := by module
  rw [this, S.aux_sym_5201, aux_eq_lem_16489, aux_eq_lem_6916]
  congr 1
  exact aux_eq_lem_14873 S (2 * aux_sym_178 n) (by ring)

lemma of_ring_hom_lem_171 {F' : Type} [CommRing F'] (S : aux_sym_10109 h ζ u) (f : F →+* F') :
    aux_sym_10109 h (fun n => f (ζ n)) (fun a => f (u a)) where
  z0 := by simp [S.z0]
  aux_sym_7340 a b := by simp [S.aux_sym_7340]
  fld_1435 := by simp [S.fld_1435]
  even a := by simp [S.even]
  aux_sym_5201 a n := by simp only [S.aux_sym_5201, map_mul]
  aux_sym_4782 := S.aux_sym_4782.imp fun s R a b c d y e => by
    have := congrArg f (R a b c d y e)
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using this
lemma of_ring_hom_lem_185 {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : aux_sym_10109 h (fun n => f (ζ n)) (fun a => f (u a))) : aux_sym_10109 h ζ u where
  z0 := hf (by simpa using S.z0)
  aux_sym_7340 a b := hf (by simpa using S.aux_sym_7340 a b)
  fld_1435 := hf (by simpa using S.fld_1435)
  even a := hf (S.even a)
  aux_sym_5201 a n := hf (by simpa only [map_mul] using S.aux_sym_5201 a n)
  aux_sym_4782 := S.aux_sym_4782.imp fun s R a b c d y e => hf (by
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)
lemma aux_lem_15725 (S : aux_sym_10109 h ζ u) (κ : F) : aux_sym_10109 h ζ (fun a => κ * u a) where
  z0 := S.z0
  aux_sym_7340 := S.aux_sym_7340
  fld_1435 := S.fld_1435
  even a := by simp [S.even]
  aux_sym_5201 a n := by simp only [S.aux_sym_5201]; ring
  aux_sym_4782 := S.aux_sym_4782.imp fun s R a b c d y e => by
    have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
    simp only [Finset.mul_sum] at this
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))
lemma aux_lem_25932 (k : ℤ) (S : aux_sym_10109 (k * h) ζ u) :
    aux_sym_10109 h (fun n => ζ (k ^ 2 * n)) (fun a => u (k • a)) where
  z0 := by simp [S.z0]
  aux_sym_7340 a b := by rw [mul_add, S.aux_sym_7340]
  fld_1435 := by rw [← S.fld_1435]; congr 1; ring
  even a := by rw [smul_neg, S.even]
  aux_sym_5201 a n := by
    have : k • (a + (2 * h) • n) = k • a + (2 * (k * h)) • n := by module
    rw [this, S.aux_sym_5201, aux_eq_lem_12349]; congr 2; ring
  aux_sym_4782 := S.aux_sym_4782.imp fun s R a b c d y e => by
    have e' : k • a + k • b + k • c + k • d + (2 : ℤ) • (k • y) = 0 := by
      have := congrArg (fun t => k • t) e
      simp only [smul_zero] at this
      rw [← this]; module
    rw [R _ _ _ _ _ e']
    refine Finset.sum_congr rfl fun m _ => ?_
    have q : ∀ x : AuxStruct24 g, k • x + k • y + (k * h) • aux_sym_106 m = k • (x + y + h • aux_sym_106 m) := fun x => by module
    rw [q, q, q, q, aux_eq_lem_6916]; congr 2; ring
lemma aux_lem_15095 (k : ℤ) (H : aux_sym_1148 (k * h) u) : aux_sym_1148 h (fun a => u (k • a)) := fun a => by
  obtain ⟨m, hm⟩ := H (k • a)
  refine ⟨m, ?_⟩
  have : k • (a + h • m) = k • a + (k * h) • m := by module
  simpa only [this] using hm
end ring

lemma aux_lem_13734 {α : Type} (f : AuxStruct24 g → α) {N : ℤ} (hN : N ≠ 0) (hf : ∀ a n, f (a + N • n) = f a) :
    (Set.range f).Finite := by
  refine ((Set.finite_Icc (0 : AuxStruct24 g) fun _ => |N|).image f).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨fun i => a i % N, ⟨fun i => Int.emod_nonneg _ hN, fun i => (Int.emod_lt_abs _ hN).le⟩, ?_⟩
  rw [← hf _ fun i => a i / N]
  congr 1; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Int.emod_add_mul_ediv _ _
lemma aux_lem_12891 {α : Type} [LinearOrder α] (f : AuxStruct24 g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_max_image _ id (aux_lem_13734 f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩
lemma aux_le_lem_4557 {α : Type} [LinearOrder α] (f : AuxStruct24 g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f a ≤ f b := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_min_image _ id (aux_lem_13734 f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩

lemma aux_sym_10211 {Q ι : Type} [AddCommGroup Q] (p : ι → Q) (hf : (Set.range p).Finite)
    (h : ∀ a, ∃ b c, p a = (2 : ℤ) • (p b + p c)) : ∃ D : ℕ, Odd D ∧ ∀ a, D • p a = 0 := by
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (Submodule.span ℤ (Set.range p)) (Submodule.fg_span hf) (by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, c, e⟩ := h a
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
        (add_mem (Submodule.subset_span ⟨b, rfl⟩) (Submodule.subset_span ⟨c, rfl⟩)))
  rw [Ideal.mem_span_singleton] at hr
  refine ⟨r.natAbs, ?_, fun a => ?_⟩
  · rw [Int.natAbs_odd]; obtain ⟨k, hk⟩ := hr; exact ⟨k, by omega⟩
  · have := h0 _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq r with e | e
    · rw [← e]; exact this
    · rw [← neg_eq_zero, ← neg_smul, ← e]; exact this

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

structure AuxNs3956 (h : ℤ) (φ ψ : AuxStruct24 g → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  aux_sym_4782 : ∀ a b c d y : AuxStruct24 g, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : AuxStruct24 g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • m) * φ (b + y + h • m) * φ (c + y + h • m) * φ (d + y + h • m)
  le : ∀ a m, φ (a + h • m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • m) = ψ a
variable {h l : ℤ} {φ ψ : AuxStruct24 g → Γ}

lemma AuxNs3956.aux_sym_4613 (T : AuxNs3956 h φ ψ) (a b m : AuxStruct24 g) (e : b = a + h • m) : φ b ≤ ψ a := e ▸ T.le a m
lemma AuxNs3956.aux_sym_9722 (T : AuxNs3956 h φ ψ) (a b m : AuxStruct24 g) (e : b = -(a + h • m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma AuxNs3956.aux_sym_5201 (T : AuxNs3956 h φ ψ) (a n : AuxStruct24 g) : ψ (a + h • n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • n)
    rw [← hm]; exact T.aux_sym_4613 _ _ (n + m) (by module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.aux_sym_4613 _ _ (m - n) (by module)

lemma AuxNs3956.aux_le_lem_5151 (T : AuxNs3956 (2 * l) φ ψ) (X Y : AuxStruct24 g) :
    ∃ s : AuxStruct24 g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 ≤ (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨aux_sym_1112, h2⟩ := T.ex (X - Y)
  obtain ⟨aux_sym_9946, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + aux_sym_1112 + (2 : ℤ) • aux_sym_9946 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.aux_sym_4782 (X + Y + (2 * l) • m1) (X - Y + (2 * l) • aux_sym_1112) (0 + (2 * l) • aux_sym_9946)
    (0 + (2 * l) • aux_sym_9946) (-X - l • s) (by rw [hs]; module)
  rw [h1, h2, h3] at hm
  refine ⟨s, hm.trans ?_⟩
  have e1 := T.aux_sym_4613 (Y + l • s) (X + Y + (2 * l) • m1 + (-X - l • s) + (2 * l) • m) (m1 + m - s) (by module)
  have e2 := T.aux_sym_9722 (Y + l • s) (X - Y + (2 * l) • aux_sym_1112 + (-X - l • s) + (2 * l) • m) (-aux_sym_1112 - m) (by module)
  have aux_sym_7858 := T.aux_sym_9722 (X + l • s) (0 + (2 * l) • aux_sym_9946 + (-X - l • s) + (2 * l) • m) (-aux_sym_9946 - m) (by module)
  calc _ ≤ ψ (Y + l • s) * ψ (Y + l • s) * ψ (X + l • s) * ψ (X + l • s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) aux_sym_7858) aux_sym_7858
    _ = _ := by rw [sq]; ac_rfl
lemma AuxNs3956.aux_le_lem_7901 (T : AuxNs3956 (2 * l) φ ψ) (X Y s : AuxStruct24 g) :
    (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • s)
  obtain ⟨aux_sym_6544, h2⟩ := T.ex (Y + l • s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • s + (2 * l) • n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • s + (2 * l) • aux_sym_6544 := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.aux_sym_4782 p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.aux_sym_4613 0 (p + -p + (2 * l) • m) m (by module)
  have e2 := T.aux_sym_9722 (X - Y) (q + -p + (2 * l) • m) (n1 - aux_sym_6544 - m) (by rw [hp, hq]; module)
  have aux_sym_7858 := T.aux_sym_9722 (X + Y) (-q + -p + (2 * l) • m) (s + n1 + aux_sym_6544 - m) (by rw [hp, hq]; module)
  calc _ = ψ (X + l • s) * ψ (X + l • s) * ψ (Y + l • s) * ψ (Y + l • s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2) aux_sym_7858
    _ = _ := by ac_rfl
lemma AuxNs3956.aux_sym_2003 (T : AuxNs3956 (2 * l) φ ψ) (X Y : AuxStruct24 g) :
    ∃ s : AuxStruct24 g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨s, hs⟩ := T.aux_le_lem_5151 X Y
  exact ⟨s, le_antisymm hs (T.aux_le_lem_7901 X Y s)⟩

lemma AuxNs3956.aux_decl_120 (T : AuxNs3956 (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) (H : Subgroup Γˣ)
    (hc : ∀ c, Units.mk0 _ (h0 (l • c)) ∈ H) : ∃ D : ℕ, Odd D ∧ ∀ a, Units.mk0 _ (h0 a) ^ D ∈ H := by
  obtain ⟨k, hk⟩ := hl
  let p : AuxStruct24 g → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (h0 a))
  have p1 : ∀ c, p (l • c) = 1 := fun c => (QuotientGroup.eq_one_iff _).2 (hc c)
  have p0 : p 0 = 1 := by simpa using p1 0
  obtain ⟨D, hD, hp⟩ := aux_sym_10211 (fun a => Additive.ofMul (p a))
    (aux_lem_13734 _ (N := 2 * l) (by omega) fun a n => by simp only [p, T.aux_sym_5201]) fun a => by
      obtain ⟨s, hs⟩ := T.aux_sym_2003 ((-k) • a + l • a) ((-k) • a)
      have e1 : (-k) • a + l • a + (-k) • a = a := by rw [hk]; module
      have e2 : (-k) • a + l • a - (-k) • a = l • a := by module
      rw [e1, e2] at hs
      refine ⟨(-k) • a + l • a + l • s, (-k) • a + l • s, ?_⟩
      have : p a * p (l • a) * p 0 * p 0 = (p ((-k) • a + l • a + l • s) * p ((-k) • a + l • s)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext; simpa using hs
      rw [p1, p0, mul_one, mul_one, mul_one] at this
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul]
  refine ⟨D, hD, fun a => ?_⟩
  have := hp a
  rw [← ofMul_pow, ofMul_eq_zero] at this
  exact (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)

lemma AuxNs3956.aux_decl_369 (T : AuxNs3956 (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, ∃ n : ℤ, ψ (l • c) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, ∃ k : ℤ, ψ a ^ (D * e) = t ^ k := by
  obtain ⟨D, hD, hp⟩ := T.aux_decl_120 hl h0 ((Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)) fun c => by
    obtain ⟨n, hn⟩ := hc c
    exact ⟨n, by ext; simpa using hn.symm⟩
  refine ⟨D, hD, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hp a
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]; simpa using this.symm

lemma AuxNs3956.aux_decl_173 (T : AuxNs3956 (2 * l) φ ψ) (hl : l ≠ 0) (h0 : ∀ a, ψ a ≠ 0) (hc : ∀ c, ψ (l • c) = 1)
    (a : AuxStruct24 g) : ψ a = 1 := by
  have z : ψ 0 = 1 := by simpa using hc 0
  have up : ∀ a, ψ a ≤ 1 := by
    obtain ⟨b, hb⟩ := aux_lem_12891 ψ (N := 2 * l) (by omega) T.aux_sym_5201
    have := T.aux_le_lem_7901 b b 0
    rw [smul_zero, add_zero, sub_self, z, mul_one, mul_one, mul_one] at this
    have h3 : ψ b ^ 3 * ψ b ≤ 1 * ψ b := by
      rw [one_mul]; refine le_trans (le_of_eq ?_) (this.trans (hb _)); rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 b))
    exact fun a => (hb a).trans ((pow_le_one_iff_of_nonneg zero_le' (by norm_num)).1 h4)
  have key : ∀ a, ∃ s, ∀ s', ψ (a + l • s') ≤ ψ (a + l • s) := fun a =>
    aux_lem_12891 (fun s => ψ (a + l • s)) (N := 2) (by norm_num) fun s n => by
      have : a + l • (s + (2 : ℤ) • n) = a + l • s + (2 * l) • n := by module
      rw [this, T.aux_sym_5201]
  choose s hs using key
  obtain ⟨b, hb⟩ := aux_le_lem_4557 (fun a => ψ (a + l • s a)) hl fun a n => by
    apply le_antisymm
    · refine le_trans (le_of_eq ?_) (hs a (n + s (a + l • n))); congr 1; module
    · refine le_trans (le_of_eq ?_) (hs (a + l • n) (s a - n)); congr 1; module
  have hb1 : 1 ≤ ψ (b + l • s b) := by
    obtain ⟨r, hr⟩ := T.aux_le_lem_5151 (b + l • s (b + b)) b
    have e1 : b + l • s (b + b) + b = b + b + l • s (b + b) := by module
    have e2 : b + l • s (b + b) - b = l • s (b + b) := by module
    have aux_sym_7858 : b + l • s (b + b) + l • r = b + l • (s (b + b) + r) := by module
    rw [e1, e2, aux_sym_7858, hc, z, mul_one, mul_one, mul_one] at hr
    have h3 : 1 * ψ (b + l • s b) ≤ ψ (b + l • s b) ^ 3 * ψ (b + l • s b) := by
      rw [one_mul]
      refine ((hb _).trans hr).trans (le_trans (pow_le_pow_left₀ zero_le' (mul_le_mul' (hs _ _) (hs _ _)) 2)
        (le_of_eq ?_))
      rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 _))
    exact (one_le_pow_iff_of_nonneg zero_le' (by norm_num)).1 h4
  have h1 : ψ (a + l • s a) = 1 := le_antisymm (up _) (hb1.trans (hb a))
  have := T.aux_le_lem_7901 (a + l • s a) (l • s a) 0
  rw [smul_zero, add_zero, add_zero, h1, hc, z, add_sub_cancel_right] at this
  refine le_antisymm (up a) ?_
  simp only [mul_one, one_pow] at this
  exact this.trans (mul_le_of_le_one_left' (up _))
end trop

end aux_sym_9078.aux_sym_6397
