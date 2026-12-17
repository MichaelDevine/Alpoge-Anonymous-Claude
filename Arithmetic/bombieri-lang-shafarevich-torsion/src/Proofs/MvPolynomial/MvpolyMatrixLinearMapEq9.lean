import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.MvPolynomial.MvpolyMatrixFinsetEq3
import Proofs.Matrix.MatrixComplex4
import Proofs.MvPolynomial.MvpolyMatrixRingHom20

namespace aux_sym_2950.T.MvpolyMatrixNs21

open Matrix MvPolynomial AuxNs2092.K aux_sym_1701
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : aux_sym_9092 (Fin g) → k}

open MvpolyMatrixNs4 in
theorem aux_eq_lem_9838 (h : AuxNs5024 r e θ) {m : ℕ} (m0 : m ≠ 0) (a : aux_sym_9092 (Fin g)) {l} (hl : l ∈ AuxStruct291 (Fin g)) :
    aux_sym_10744 m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + aux_sym_4960 a l)) • aux_sym_10744 m e θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * aux_sym_829 _ (aux_sym_9366 b) l = z := by
    obtain ⟨w, rfl⟩ := aux_iff_lem_550.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, aux_eq_lem_13742 m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← aux_eq_lem_9959, aux_sym_4960, aux_sym_7502, dotProduct]⟩
  rw [Pi.smul_apply, aux_sym_10744, aux_sym_10744, smul_add, add_right_comm, h.aux_sym_5201 _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)), ← aux_eq_lem_5100 h z, ← h.add,
    ← hz]
  congr 2
  simp only [aux_eq_lem_9959, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem aux_eq_lem_13508 {T I : Type} [AddCommGroup T] {x : T → I → k} (h : MvpolyEvalProdStruct2 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, MvpolyMatrixNs54.aux_sym_226 h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev aux_sym_6222 : AddSubgroup ℚ := AddSubgroup.zmultiples 1

theorem aux_iff_lem_1567 {t : ℚ} : t ∈ aux_sym_6222 ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

theorem aux_iff_lem_550 {a : aux_sym_9092 (Fin g)} : a ∈ AuxStruct291 (Fin g) ↔ (∀ i, a.1 i ∈ aux_sym_6222) ∧ ∀ i, a.2 i ∈ aux_sym_6222 := by
  simp only [AuxStruct291, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

theorem aux_lem_12502 {u v : Fin g → ℚ} (hu : ∀ i, u i ∈ aux_sym_6222) (aux_sym_6589 : ∀ i, v i ∈ aux_sym_6222) : u ⬝ᵥ v ∈ aux_sym_6222 :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := aux_iff_lem_1567.1 (hu i)
    obtain ⟨y, hy⟩ := aux_iff_lem_1567.1 (aux_sym_6589 i)
    exact aux_iff_lem_1567.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

theorem aux_lem_21247 {a b : aux_sym_9092 (Fin g)} (ha : a ∈ AuxStruct291 (Fin g)) (hb : b ∈ AuxStruct291 (Fin g)) : aux_sym_4960 a b ∈ aux_sym_6222 :=
  sub_mem (aux_lem_12502 (aux_iff_lem_550.1 ha).1 (aux_iff_lem_550.1 hb).2) (aux_lem_12502 (aux_iff_lem_550.1 ha).2 (aux_iff_lem_550.1 hb).1)

theorem aux_mem_lem_2038 {a : aux_sym_9092 (Fin g)} (h : ∀ w ∈ AuxStruct291 (Fin g), aux_sym_4960 w a ∈ aux_sym_6222) : a ∈ AuxStruct291 (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ aux_sym_6222 := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine aux_iff_lem_550.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [aux_sym_4960] using h (0, Pi.single i 1) (aux_iff_lem_550.2 ⟨fun _ => zero_mem _, s i⟩)
  · simpa [aux_sym_4960] using h (Pi.single i 1, 0) (aux_iff_lem_550.2 ⟨s i, fun _ => zero_mem _⟩)

theorem aux_eq_lem_3373 (t : ℚ) (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 (t • a) b = t * aux_sym_4960 a b := by
  simp [aux_sym_4960, mul_sub]

theorem aux_eq_lem_2956 (t : ℚ) (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 a (t • b) = t * aux_sym_4960 a b := by
  simp [aux_sym_4960, mul_sub]

theorem aux_eq_lem_7316 (a a' b : aux_sym_9092 (Fin g)) : aux_sym_4960 (a + a') b = aux_sym_4960 a b + aux_sym_4960 a' b := by
  simp only [aux_sym_4960, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem aux_eq_lem_9500 (a b : aux_sym_9092 (Fin g)) : aux_sym_4960 a b = -aux_sym_4960 b a := by
  simp only [aux_sym_4960, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem aux_eq_zero_lem_711 (b : aux_sym_9092 (Fin g)) : aux_sym_4960 0 b = 0 := by simp [aux_sym_4960]

theorem aux_lem_30983 {M : ℕ} (hM : M ≠ 0) {u : aux_sym_9092 (Fin g)} (hu : M • u ∈ AuxStruct291 (Fin g)) :
    ∃ b : aux_sym_6119 (Fin g) M, u - aux_sym_9366 b ∈ AuxStruct291 (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ aux_sym_6222 → ∃ j : Fin M, t - (j : ℚ) / M ∈ aux_sym_6222 := fun t ht => by
    obtain ⟨z, hz⟩ := aux_iff_lem_1567.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, aux_iff_lem_1567.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((aux_iff_lem_550.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((aux_iff_lem_550.1 hu).2 i)
  exact ⟨(b₁, b₂), aux_iff_lem_550.2 ⟨h₁, h₂⟩⟩

section
variable (h : AuxNs5024 r e θ)
include h

theorem aux_sym_3256 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem aux_eq_lem_14014 (t : ℚ) : e t * e (-t) = 1 := by rw [← h.add, add_neg_cancel, aux_sym_3256 h]

theorem aux_ne_zero_lem_626 (t : ℚ) : e t ≠ 0 := left_ne_zero_of_mul_eq_one (aux_eq_lem_14014 h t)

theorem aux_eq_lem_851 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [aux_sym_3256 h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

theorem aux_iff_lem_515 (z : ℤ) (t : ℚ) : e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← aux_eq_lem_851 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := aux_eq_lem_14014 h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

theorem aux_eq_lem_5100 {t : ℚ} (ht : t ∈ aux_sym_6222) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := aux_iff_lem_1567.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, aux_iff_lem_515 h, this, one_pow]

theorem aux_lem_4247 (he : AuxNs5902 e) {m : ℕ} (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ aux_sym_6222)
    (h₁ : e (2 * t) = 1) : t ∈ aux_sym_6222 := by
  obtain ⟨z, hz⟩ := aux_iff_lem_1567.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by rw [hz]; field_simp, aux_iff_lem_515 h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact aux_iff_lem_1567.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

theorem aux_sym_302 (h₀ : (r : k) ≠ 0) (hs : AuxNs2836 r θ) (he : AuxNs5902 e) {a : aux_sym_9092 (Fin g)}
    (ha : r • a ∈ AuxStruct291 (Fin g)) {c : k} (hc : aux_sym_10744 (r ^ 2) e θ a = c • aux_sym_10744 (r ^ 2) e θ 0) :
    a ∈ AuxStruct291 (Fin g) := by
  have aux_sym_6612 : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_6612
  have hl : r ^ 2 • a ∈ AuxStruct291 (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ AuxStruct291 (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * aux_sym_4960 u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := hs u
    obtain ⟨b, hb⟩ := aux_lem_30983 (pow_ne_zero 2 aux_sym_6612) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem aux_sym_8407 r))
    have p1 := h.aux_sym_5201 (aux_sym_9366 b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (aux_sym_9366 b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ aux_sym_6691)
    have aux_sym_838 := congrFun hc b
    simp only [aux_sym_10744, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at aux_sym_838
    rw [add_comm, h.aux_sym_5201 _ _ hl, aux_eq_lem_9500 _ 0, aux_eq_zero_lem_711, neg_zero, aux_sym_3256 h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at aux_sym_838
    have aux_sym_2364 : aux_sym_4960 β (r ^ 2 • a) ∈ aux_sym_6222 := by
      have := aux_lem_21247 aux_sym_8407 ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, aux_eq_lem_3373, ← aux_eq_lem_2956, Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have aux_sym_7726 := aux_eq_lem_5100 h (sub_mem (aux_lem_21247 hb hl) aux_sym_2364)
    have aux_sym_8279 : aux_sym_4960 u (r ^ 2 • a) = aux_sym_4960 (aux_sym_9366 b) (r ^ 2 • a) +
        (aux_sym_4960 (u + β - aux_sym_9366 b) (r ^ 2 • a) - aux_sym_4960 β (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← aux_eq_lem_7316, add_sub_cancel, aux_eq_lem_7316, add_sub_cancel_right]
    rw [aux_sym_8279, mul_add, h.add, aux_sym_7726, mul_one, ← aux_sym_838, h.add, two_mul, h.add]
    ring
  have aux_sym_5270 := key 0 (by simp)
  rw [aux_eq_zero_lem_711, mul_zero, aux_sym_3256 h, mul_one] at aux_sym_5270
  refine aux_mem_lem_2038 fun w hw => aux_lem_4247 h he h₀ ?_ ?_
  · rw [← aux_eq_lem_2956, Nat.cast_smul_eq_nsmul]
    exact aux_lem_21247 hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← aux_sym_5270, mul_eq_left₀ (aux_ne_zero_lem_626 h _), aux_eq_lem_3373, ← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_2956, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem aux_eq_lem_13525 {T I : Type} [AddCommGroup T] {x : T → I → k} (h : MvpolyEvalProdStruct2 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, aux_eq_lem_13508 h e]
  ring

theorem inj (h : AuxNs5024 r e θ) (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : AuxNs2836 r θ) (he : AuxNs5902 e)
    {a : aux_sym_9092 (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ AuxStruct291 (Fin g)) {c : k}
    (hc : aux_sym_10744 (r ^ 2) e θ a = c • aux_sym_10744 (r ^ 2) e θ 0) : a ∈ AuxStruct291 (Fin g) := by
  have L := aux_lem_13437 h hr.two_le h₀ hs
  have aux_sym_5201 := fun a l hl => aux_eq_lem_9838 h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => aux_sym_302 h h₀ hs he (a := a) ha (c := c) hc
  generalize aux_sym_10744 (r ^ 2) e θ = x at L aux_sym_5201 st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => aux_eq_lem_13525 L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := aux_eq_lem_13508 L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have aux_sym_5336 := q w w
    have aux_sym_5555 := q w (y - w)
    rw [e1, sub_self] at aux_sym_5336
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at aux_sym_5555
    rw [aux_sym_5336, aux_sym_5555]
  have z0 := C0 0
  have it : ∀ n : ℕ, ∃ K : k, ∀ y, x (y + n • a) = (K * (C y / C 0) ^ n) • x y := fun n => by
    induction n with
    | zero => exact ⟨1, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * C (n • a), fun y => ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm _ a, hC, hK, smul_smul, eq_div_of_mul_eq z0 (ad y _)]
      congr 1
      ring
  have aux_sym_9569 : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (aux_sym_5201 0 _ ha))
  rw [div_self z0, one_pow, mul_one, aux_eq_zero_lem_711, add_zero] at K1
  have four : r ^ 4 • a ∈ AuxStruct291 (Fin g) := aux_mem_lem_2038 fun l hl => aux_lem_4247 h he hm (by
    rw [← aux_eq_lem_2956, Nat.cast_smul_eq_nsmul, smul_comm]
    exact aux_lem_21247 hl (nsmul_mem ha _)) (by
    have aux_sym_5336 := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (aux_sym_5201 _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (aux_ne_zero_lem_626 h _), ← aux_sym_9569, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, aux_eq_lem_3373, ← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_2956, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at aux_sym_5336
    have aux_sym_5555 := aux_sym_5201 a l hl
    have aux_sym_3657 := aux_sym_5201 0 l hl
    have aux_sym_9236 := hC 0
    rw [add_zero] at aux_sym_9236
    rw [zero_add, aux_eq_zero_lem_711, add_zero] at aux_sym_3657
    rw [hC, aux_sym_3657, aux_sym_9236, smul_smul, smul_smul, aux_sym_5336, mul_add, h.add, aux_eq_lem_9500 a] at aux_sym_5555
    have aux_sym_4183 : e ((r ^ 2 : ℕ) ^ 2 * aux_sym_4960 l a) = e ((r ^ 2 : ℕ) ^ 2 * -aux_sym_4960 l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (aux_ne_zero_lem_626 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ aux_sym_5555)
    have aux_sym_7150 := aux_eq_lem_14014 h ((r ^ 2 : ℕ) ^ 2 * aux_sym_4960 l a)
    rw [← mul_neg, ← aux_sym_4183, ← h.add] at aux_sym_7150
    rw [← aux_sym_7150, ← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_2956]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ AuxStruct291 (Fin g) → a ∈ AuxStruct291 (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end aux_sym_2950.T.MvpolyMatrixNs21
