import Proofs.NumberField.NumberFieldMatrixFinrank27
import Proofs.Matrix.MatrixComplexComap

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Matrix

variable {g k m n : ℕ} {L : AddSubgroup (aux_sym_9092 (Fin g))} {a a' a'' b b' l t : aux_sym_9092 (Fin g)}

theorem aux_eq_lem_8864 (a b : aux_sym_9092 (Fin g)) : aux_sym_152 (a + b) = aux_sym_152 a + aux_sym_152 b := by ext <;> simp [aux_sym_152]

theorem aux_eq_zero_lem_1114 : aux_sym_152 (0 : aux_sym_9092 (Fin g)) = 0 := by ext <;> simp [aux_sym_152]

theorem aux_eq_lem_10400 (c : ℚ) (a : aux_sym_9092 (Fin g)) : aux_sym_152 (c • a) = (c : ℝ) • aux_sym_152 a := by ext <;> simp [aux_sym_152]

theorem aux_eq_lem_14763 (c : ℕ) (a : aux_sym_9092 (Fin g)) : aux_sym_152 (c • a) = (c : ℝ) • aux_sym_152 a := by ext <;> simp [aux_sym_152]

theorem aux_sym_5661 (b : aux_sym_6119 (Fin g) m) : aux_sym_152 (aux_sym_9366 b) = aux_sym_283 b := by ext <;> simp [aux_sym_152, aux_sym_9366, aux_sym_283]

theorem aux_sym_6777 (a b : aux_sym_9092 (Fin g)) : sym (aux_sym_152 a) (aux_sym_152 b) = aux_sym_4960 a b := by simp [sym, aux_sym_4960, aux_sym_152, dotProduct]

theorem aux_eq_lem_6020 (a a' b : aux_sym_9092 (Fin g)) : aux_sym_4960 (a + a') b = aux_sym_4960 a b + aux_sym_4960 a' b := by simp [aux_sym_4960]; ring

theorem aux_eq_lem_12042 (a b b' : aux_sym_9092 (Fin g)) : aux_sym_4960 a (b + b') = aux_sym_4960 a b + aux_sym_4960 a b' := by simp [aux_sym_4960]; ring

theorem aux_eq_lem_8144 (c : ℚ) (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 (c • a) b = c * aux_sym_4960 a b := by simp [aux_sym_4960]; ring

theorem aux_eq_lem_5202 (c : ℚ) (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 a (c • b) = c * aux_sym_4960 a b := by simp [aux_sym_4960]; ring

theorem aux_eq_lem_9292 (c : ℕ) (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 (c • a) b = c * aux_sym_4960 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_8144]

theorem aux_eq_lem_7463 (c : ℕ) (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 a (c • b) = c * aux_sym_4960 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_5202]

theorem aux_eq_lem_15781 (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 a b = -aux_sym_4960 b a := by simp [aux_sym_4960, dotProduct_comm]

theorem aux_eq_lem_4417 (n₀ : n ≠ 0) (a : aux_sym_9092 (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def auxDef_9362 (l : (Fin g → ℤ) × (Fin g → ℤ)) : aux_sym_9092 (Fin g) := (fun i => l.1 i, fun i => l.2 i)

theorem aux_eq_lem_2621 (l : (Fin g → ℤ) × (Fin g → ℤ)) : aux_sym_152 (auxDef_9362 l) = aux_sym_5846 l := by
  ext <;> simp [aux_sym_152, aux_sym_5846, auxDef_9362]

theorem aux_iff_lem_994 : a ∈ AuxStruct291 (Fin g) ↔ ∃ l, a = auxDef_9362 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [auxDef_9362, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [auxDef_9362]⟩, fun i _ => ⟨l.2 i, by simp [auxDef_9362]⟩⟩

theorem aux_mem_lem_1041 (l : (Fin g → ℤ) × (Fin g → ℤ)) : auxDef_9362 l ∈ AuxStruct291 (Fin g) :=
  aux_iff_lem_994.2 ⟨l, rfl⟩

theorem aux_injective_lem_113 : Function.Injective (aux_sym_152 : aux_sym_9092 (Fin g) → V (Fin g)) := fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem aux_eq_lem_5783 (ha : a ∈ AuxStruct291 (Fin g)) (hb : b ∈ AuxStruct291 (Fin g)) : ∃ z : ℤ, aux_sym_4960 a b = z := by
  obtain ⟨l, rfl⟩ := aux_iff_lem_994.1 ha
  obtain ⟨l', rfl⟩ := aux_iff_lem_994.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [aux_sym_4960, auxDef_9362, dotProduct]⟩

theorem aux_mem_lem_899 (h : ∀ l ∈ AuxStruct291 (Fin g), ∃ z : ℤ, aux_sym_4960 l a = z) : a ∈ AuxStruct291 (Fin g) := by
  obtain ⟨l, e⟩ := aux_eq_lem_6472 (x := aux_sym_152 a) fun l => (h _ (aux_mem_lem_1041 l)).imp fun z hz => by
    rw [← aux_eq_lem_2621, aux_sym_6777, hz, Rat.cast_intCast]
  exact aux_iff_lem_994.2 ⟨l, aux_injective_lem_113 (by rw [e, aux_eq_lem_2621])⟩

theorem aux_eq_lem_14071 {x : V (Fin g)} (h : IsRat x) : ∃ a, aux_sym_152 a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • auxDef_9362 l, by
    rw [aux_eq_lem_10400, aux_eq_lem_2621, ← h, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem aux_ne_zero_lem_80 (a : aux_sym_9092 (Fin g)) : ∃ n ≠ 0, n • a ∈ AuxStruct291 (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem aux_mem_lem_2785 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace AuxNs3684
variable {u v : AddMonoid.End (aux_sym_9092 (Fin g) ⧸ L)}

theorem add (h : AuxNs3684 u n a a') (h' : AuxNs3684 u n b b') : AuxNs3684 u n (a + b) (a' + b') := by
  rw [AuxNs3684, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem aux_lem_143 (h : AuxNs3684 u n a a') (c : ℕ) : AuxNs3684 u n (c • a) (c • a') := by
  rw [AuxNs3684, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, map_nsmul, h]

theorem aux_lem_203 (h : AuxNs3684 u (n * m) a a') : AuxNs3684 u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [AuxNs3684, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : AuxNs3684 u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : AuxNs3684 u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [aux_eq_lem_4417 (right_ne_zero_of_mul n₀)] using h.aux_lem_203.aux_lem_143 c

theorem aux_lem_190 (h : AuxNs3684 u n a a') (h' : AuxNs3684 u n a a'') (n₀ : n ≠ 0) : ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, aux_eq_lem_4417 n₀, aux_eq_lem_4417 n₀, add_neg_cancel_left]⟩

theorem aux_mem_lem_30 (h : AuxNs3684 u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).aux_lem_143 m
  rw [AuxNs3684, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem aux_lem_43 (h : AuxNs3684 (v * u) n a a'') (h' : AuxNs3684 u n a a') : AuxNs3684 v n a' a'' := by
  rw [AuxNs3684, ← h', ← h]
  rfl

end AuxNs3684

namespace AuxNs3983
variable {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ : Γ}

variable (X) in
theorem aux_ne_zero_lem_470 (a : aux_sym_9092 (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := aux_ne_zero_lem_80 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem aux_eq_lem_5783 (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, aux_sym_4960 a b = z :=
  AuxNs4304.aux_eq_lem_5783 (X.le ha) (X.le hb)

theorem aux_lem_10226 (σ : Γ) (n₀ : n ≠ 0) (a : aux_sym_9092 (Fin g)) : ∃ a', AuxNs3684 (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : aux_sym_9092 (Fin g)))
  exact ⟨n • y, by rw [AuxNs3684, smul_comm, aux_eq_lem_4417 n₀, hy]⟩

theorem AuxNs3684.aux_sym_339 {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : AuxNs3684 (X.action σ) n a a') : AuxNs3684 (X.action σ) m a a' :=
  h.mono n₀ hm

theorem aux_lem_3974 (h : AuxNs3684 (X.action σ) n a a') : AuxNs3684 (X.action σ⁻¹) n a' a :=
  AuxNs3684.aux_lem_43 (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem aux_mem_lem_1015 (σ : Γ) (n₀ : n ≠ 0) (a' : aux_sym_9092 (Fin g)) :
    ∃ a, AuxNs3684 (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (aux_lem_10226 σ⁻¹ n₀ a').imp fun _ h => ⟨by simpa only [inv_inv] using aux_lem_3974 h, fun _ => h.aux_mem_lem_30 n₀⟩

theorem aux_eq_lem_10131 {b b' : aux_sym_9092 (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (hb : n • b ∈ X.lattice)
    (h : AuxNs3684 (X.action σ) (2 * n) a a') (h' : AuxNs3684 (X.action σ) (2 * n) b b') :
    σ.1 (ex (aux_sym_4960 a b : ℚ)) = ex (aux_sym_4960 a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := aux_lem_10226 (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := aux_lem_10226 (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.aux_lem_190 (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.aux_lem_190 (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := aux_eq_lem_5783 (h.aux_mem_lem_30 n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := aux_eq_lem_5783 hl (h'.aux_mem_lem_30 n₁ hb)
  obtain ⟨z₃, h₃⟩ := aux_eq_lem_5783 hl hl'
  refine aux_sym_6445.eq_of_complex_lem_13 (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [aux_eq_lem_9292] at h₁
  rw [aux_eq_lem_7463] at h₂
  simp only [aux_eq_lem_6020, aux_eq_lem_12042, aux_eq_lem_9292, aux_eq_lem_7463, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end AuxNs3983

end AuxNs4304
