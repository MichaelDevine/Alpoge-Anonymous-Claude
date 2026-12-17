import Proofs.MvPolynomial.MvpolyMatrixRingHom27
import Proofs.Polynomial.PolyMatrixDetDefs2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly87
import Proofs.NumberField.NumberFieldMatrixFinrankIff2

section

section
open aux_sym_4781.AuxNs3047
namespace aux_sym_4781.AuxNs5210

open Matrix MvPolynomial
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : auxDef_12653 (Fin g) → k}

theorem aux_lem_3981 (h : AuxNs2352 r e θ) {m : ℕ} (m0 : m ≠ 0)
    (a : auxDef_12653 (Fin g)) {l} (hl : l ∈ auxDef_6338 (Fin g)) :
    auxDef_12635 m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + auxDef_2073 a l)) • auxDef_12635 m e θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * linearMapDef_52 _ (auxDef_8180 b) l = z := by
    obtain ⟨w, rfl⟩ := aux_iff_lem_1884.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, aux_eq_lem_14103 m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← aux_eq_lem_12395, auxDef_2073, auxDef_2182, dotProduct]⟩
  rw [Pi.smul_apply, auxDef_12635, auxDef_12635, smul_add, add_right_comm,
    h.aux_sym_5201 _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)),
      ← aux_eq_lem_8613 h z, ← h.add,
    ← hz]
  congr 2
  simp only [aux_eq_lem_12395, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

private theorem aux_eq_lem_7532 {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : MvpolyEvalProdStruct r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, eval_eq_of_mvpoly_lem_38 h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev auxDef_6456 : AddSubgroup ℚ := AddSubgroup.zmultiples 1

private theorem aux_iff_lem_1653 {t : ℚ} : t ∈ auxDef_6456 ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

private theorem aux_iff_lem_746 {a : auxDef_12653 (Fin g)} :
    a ∈ auxDef_6338 (Fin g) ↔ (∀ i, a.1 i ∈ auxDef_6456) ∧ ∀ i, a.2 i ∈ auxDef_6456 := by
  simp only [auxDef_6338, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

private theorem aux_mem_lem_462 {u v : Fin g → ℚ} (hu : ∀ i,
    u i ∈ auxDef_6456) (aux_sym_6589 : ∀ i,
    v i ∈ auxDef_6456) : u ⬝ᵥ v ∈ auxDef_6456 :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := aux_iff_lem_1653.1 (hu i)
    obtain ⟨y, hy⟩ := aux_iff_lem_1653.1 (aux_sym_6589 i)
    exact aux_iff_lem_1653.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

private theorem aux_mem_lem_1603 {a b : auxDef_12653 (Fin g)} (ha : a ∈ auxDef_6338
    (Fin g))
    (hb : b ∈ auxDef_6338 (Fin g)) : auxDef_2073 a b ∈ auxDef_6456 :=
  sub_mem (aux_mem_lem_462 (aux_iff_lem_746.1 ha).1
    (aux_iff_lem_746.1 hb).2) (aux_mem_lem_462
    (aux_iff_lem_746.1 ha).2 (aux_iff_lem_746.1 hb).1)

private theorem aux_mem_lem_2185 {a : auxDef_12653 (Fin g)} (h : ∀ w ∈ auxDef_6338
    (Fin g), auxDef_2073 w a ∈ auxDef_6456) : a ∈ auxDef_6338 (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ auxDef_6456 := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine aux_iff_lem_746.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [auxDef_2073] using h (0, Pi.single i 1) (aux_iff_lem_746.2 ⟨fun _ =>
      zero_mem _, s i⟩)
  · simpa [auxDef_2073] using h (Pi.single i 1, 0) (aux_iff_lem_746.2 ⟨s i, fun _ =>
      zero_mem _⟩)

private theorem aux_eq_lem_7583 (t : ℚ) (a b : auxDef_12653 (Fin g)) :
    auxDef_2073 (t • a) b = t * auxDef_2073 a b := by
  simp [auxDef_2073, mul_sub]

private theorem aux_eq_lem_11832 (t : ℚ) (a b : auxDef_12653 (Fin g)) :
    auxDef_2073 a (t • b) = t * auxDef_2073 a b := by
  simp [auxDef_2073, mul_sub]

private theorem aux_eq_lem_8782 (a a' b : auxDef_12653 (Fin g)) :
    auxDef_2073 (a + a') b = auxDef_2073 a b + auxDef_2073 a' b := by
  simp only [auxDef_2073, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

private theorem aux_eq_lem_9918 (a b : auxDef_12653 (Fin g)) :
    auxDef_2073 a b = -auxDef_2073 b a := by
  simp only [auxDef_2073, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

private theorem aux_eq_zero_lem_44 (b : auxDef_12653 (Fin g)) : auxDef_2073 0 b = 0 := by
  simp [auxDef_2073]

private theorem aux_mem_lem_313 {M : ℕ} (hM : M ≠ 0) {u : auxDef_12653 (Fin g)}
    (hu : M • u ∈ auxDef_6338 (Fin g)) :
    ∃ b : auxDef_246 (Fin g) M, u - auxDef_8180 b ∈ auxDef_6338 (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ auxDef_6456 → ∃ j : Fin M, t - (j : ℚ) / M ∈ auxDef_6456 :=
    fun t ht => by
    obtain ⟨z, hz⟩ := aux_iff_lem_1653.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, aux_iff_lem_1653.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((aux_iff_lem_746.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((aux_iff_lem_746.1 hu).2 i)
  exact ⟨(b₁, b₂), aux_iff_lem_746.2 ⟨h₁, h₂⟩⟩

section
variable (h : AuxNs2352 r e θ)
include h

private theorem aux_eq_lem_2558 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

private theorem aux_eq_lem_7383 (t : ℚ) : e t * e (-t) = 1 := by
  rw [← h.add, add_neg_cancel, aux_eq_lem_2558 h]

private theorem aux_ne_zero_lem_1104 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one (aux_eq_lem_7383 h t)

private theorem aux_eq_lem_5119 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [aux_eq_lem_2558 h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

private theorem aux_iff_lem_607 (z : ℤ) (t : ℚ) :
    e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← aux_eq_lem_5119 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := aux_eq_lem_7383 h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

private theorem aux_eq_lem_3301 {t : ℚ} (ht : t ∈ auxDef_6456) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := aux_iff_lem_1653.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, aux_iff_lem_607 h, this, one_pow]

private theorem aux_mem_lem_2405 (he : auxDef_13039 e) {m : ℕ}
    (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ auxDef_6456)
    (h₁ : e (2 * t) = 1) : t ∈ auxDef_6456 := by
  obtain ⟨z, hz⟩ := aux_iff_lem_1653.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by
    rw [hz]; field_simp, aux_iff_lem_607 h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact aux_iff_lem_1653.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

private theorem aux_mem_lem_770 (h₀ : (r : k) ≠ 0)
    (hs : auxDef_5806 r θ) (he : auxDef_13039 e) {a : auxDef_12653 (Fin g)}
    (ha : r • a ∈ auxDef_6338 (Fin g)) {c : k}
      (hc : auxDef_12635 (r ^ 2) e θ a = c • auxDef_12635 (r ^ 2) e θ 0) :
    a ∈ auxDef_6338 (Fin g) := by
  have aux_sym_6612 : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_6612
  have hl : r ^ 2 • a ∈ auxDef_6338 (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ auxDef_6338 (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * auxDef_2073 u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := hs u
    obtain ⟨b, hb⟩ := aux_mem_lem_313 (pow_ne_zero 2 aux_sym_6612) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem aux_sym_8407 r))
    have p1 := h.aux_sym_5201 (auxDef_8180 b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (auxDef_8180 b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ aux_sym_6691)
    have aux_sym_838 := congrFun hc b
    simp only [auxDef_12635, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at aux_sym_838
    rw [add_comm, h.aux_sym_5201 _ _ hl, aux_eq_lem_9918 _ 0, aux_eq_zero_lem_44, neg_zero,
      aux_eq_lem_2558 h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at aux_sym_838
    have aux_sym_2364 : auxDef_2073 β (r ^ 2 • a) ∈ auxDef_6456 := by
      have := aux_mem_lem_1603 aux_sym_8407 ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, aux_eq_lem_7583, ← aux_eq_lem_11832,
        Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have aux_sym_7726 := aux_eq_lem_3301 h (sub_mem (aux_mem_lem_1603 hb hl) aux_sym_2364)
    have aux_sym_8279 : auxDef_2073 u (r ^ 2 • a) = auxDef_2073 (auxDef_8180 b) (r ^ 2 • a) +
        (auxDef_2073 (u + β - auxDef_8180 b) (r ^ 2 • a) - auxDef_2073 β
          (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← aux_eq_lem_8782, add_sub_cancel, aux_eq_lem_8782,
        add_sub_cancel_right]
    rw [aux_sym_8279, mul_add, h.add, aux_sym_7726, mul_one, ← aux_sym_838, h.add, two_mul, h.add]
    ring
  have aux_sym_5270 := key 0 (by simp)
  rw [aux_eq_zero_lem_44, mul_zero, aux_eq_lem_2558 h, mul_one] at aux_sym_5270
  refine aux_mem_lem_2185 fun w hw =>
    aux_mem_lem_2405 h he h₀ ?_ ?_
  · rw [← aux_eq_lem_11832, Nat.cast_smul_eq_nsmul]
    exact aux_mem_lem_1603 hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← aux_sym_5270, mul_eq_left₀ (aux_ne_zero_lem_1104 h _), aux_eq_lem_7583,
      ← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_11832, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem aux_eq_lem_3419 {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : MvpolyEvalProdStruct r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, aux_eq_lem_7532 h e]
  ring

theorem mem_of_prime_lem_18 (h : AuxNs2352 r e θ) (hr : r.Prime)
    (h₀ : (r : k) ≠ 0) (hs : auxDef_5806 r θ) (he : auxDef_13039 e)
    {a : auxDef_12653 (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ auxDef_6338 (Fin g))
      {c : k}
    (hc : auxDef_12635 (r ^ 2) e θ a = c • auxDef_12635 (r ^ 2) e θ 0) :
      a ∈ auxDef_6338 (Fin g) := by
  have L := aux_lem_23202 h hr.two_le h₀ hs
  have aux_sym_5201 := fun a l hl => aux_lem_3981 h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => aux_mem_lem_770 h h₀ hs he
    (a := a) ha (c := c) hc
  generalize auxDef_12635 (r ^ 2) e θ = x at L aux_sym_5201 st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => aux_eq_lem_3419 L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := aux_eq_lem_7532 L (hC y) z i j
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
  rw [div_self z0, one_pow, mul_one, aux_eq_zero_lem_44, add_zero] at K1
  have four : r ^ 4 • a ∈ auxDef_6338 (Fin g) :=
    aux_mem_lem_2185 fun l hl => aux_mem_lem_2405 h he hm (by
    rw [← aux_eq_lem_11832, Nat.cast_smul_eq_nsmul, smul_comm]
    exact aux_mem_lem_1603 hl (nsmul_mem ha _)) (by
    have aux_sym_5336 := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (aux_sym_5201 _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (aux_ne_zero_lem_1104 h _), ← aux_sym_9569,
      ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, aux_eq_lem_7583, ← Nat.cast_smul_eq_nsmul ℚ,
        aux_eq_lem_11832, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at aux_sym_5336
    have aux_sym_5555 := aux_sym_5201 a l hl
    have aux_sym_3657 := aux_sym_5201 0 l hl
    have aux_sym_9236 := hC 0
    rw [add_zero] at aux_sym_9236
    rw [zero_add, aux_eq_zero_lem_44, add_zero] at aux_sym_3657
    rw [hC, aux_sym_3657, aux_sym_9236, smul_smul, smul_smul, aux_sym_5336, mul_add, h.add, aux_eq_lem_9918 a] at aux_sym_5555
    have aux_sym_4183 : e ((r ^ 2 : ℕ) ^ 2 * auxDef_2073 l a) = e ((r ^ 2 : ℕ) ^ 2 * -auxDef_2073 l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (aux_ne_zero_lem_1104 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ aux_sym_5555)
    have aux_sym_7150 := aux_eq_lem_7383 h ((r ^ 2 : ℕ) ^ 2 * auxDef_2073 l a)
    rw [← mul_neg, ← aux_sym_4183, ← h.add] at aux_sym_7150
    rw [← aux_sym_7150, ← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_11832]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ auxDef_6338 (Fin g) → a ∈ auxDef_6338 (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end aux_sym_4781.AuxNs5210

end

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ} {B : AuxNs4790 M}
    {w : B.X ⟶ B.X}
  {j : auxDef_5114 (Fin g) →+ AuxNs5425 B (e.comp (algebraMap M auxDef_6726))} {σ : RingAut ℂ}

theorem mem_of_prime_lem_9 {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : auxDef_12653 (Fin g) → k} (h : AuxNs2352 r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : auxDef_5806 r θ) (he : auxDef_13039 E)
      {a : auxDef_12653 (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ auxDef_6338 _) {c : k}
    (hc : auxDef_12635 (r ^ 2) E θ a = c • auxDef_12635 (r ^ 2) E θ 0) : a ∈ auxDef_6338 _ :=
  mem_of_prime_lem_18 h hr h₀ hs he hm ha hc

end aux_sym_4781.AuxNs5210

end

end

section

section
open aux_sym_4781.AuxNs92
open Matrix Module

noncomputable section
namespace aux_sym_4781.AuxNs5210.AuxNs3220

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : auxDef_12653 n →
    k}

theorem aux_eq_lem_6372 (h : AuxNs2352 2 E θ) (a : auxDef_12653 n) {l}
    (hl : l ∈ auxDef_6338 n) :
    auxDef_12635 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + auxDef_2073 a l)) • auxDef_12635 4 E θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * linearMapDef_52 _ (auxDef_8180 b) l = z := by
    obtain ⟨w, rfl⟩ := aux_iff_lem_1884.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul,
      aux_eq_lem_14103 four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← aux_eq_lem_12395, auxDef_2073, auxDef_2182, dotProduct]⟩
  rw [Pi.smul_apply, auxDef_12635, auxDef_12635, smul_add, add_right_comm,
    h.aux_sym_5201 _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)),
      ← aux_eq_lem_8613 h z, ← h.add,
    ← hz]
  congr 2
  simp only [aux_eq_lem_12395, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem aux_ne_zero_lem_424 (a : auxDef_12653 n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ auxDef_6338 n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _),
      aux_iff_lem_500.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end aux_sym_4781.AuxNs5210.AuxNs3220

namespace aux_sym_4781.AuxNs5210.AuxNs3220

variable {e : auxDef_6726 →+* ℂ} {ε : ℚ → auxDef_6726}

theorem eq_of_number_field_lem_11 {n : Type} [Fintype n] [DecidableEq n]
    {L : intermediateFieldDef_80} [NumberField L] (Y : MatrixRingHomComplexStruct2 L e ε n) {τ : auxDef_8156 L}
    (f : auxDef_13098 Y.Φ τ (2 * 4 ^ 2)) {a a' : auxDef_12653 n} (u : Y.Φ τ a = a') :
    ∃ c : auxDef_6726, ∀ b, τ.1 (auxDef_12635 4 ε Y.θ a b) = c * auxDef_12635 4 ε Y.θ a' b := by
  have h := Y.aux_sym_7835.aux_sym_2332 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := aux_ne_zero_lem_424 a
  obtain ⟨U, u₁, aux_sym_2424, u₃⟩ := aux_eq_lem_10549 Y.aux_sym_7835 τ (N := 2 * 4 ^ 2 * m) (by
    positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ auxDef_6338 n :=
    aux_mem_lem_365 (dvd_mul_left _ _) hm
  have w := aux_eq_lem_6372 h a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((aux_sym_2424 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := aux_mem_lem_1873 four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := eq_of_linear_map_lem_13 h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • auxDef_8180 b ∈ auxDef_6338 n :=
    aux_mem_lem_365 ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ auxDef_6338 n :=
    smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [auxDef_12635, auxDef_12635, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.aux_sym_5201 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (ε (auxDef_2073 (auxDef_8180 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [aux_eq_lem_12395, map_add, LinearMap.add_apply]
  linear_combination aux_eq_lem_4472 y (4 • U a)

end aux_sym_4781.AuxNs5210.AuxNs3220

end

end

section
open aux_sym_4781.AuxNs3047
open Matrix Polynomial
noncomputable section
namespace aux_sym_4781.AuxNs5210.AuxNs3220

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : auxDef_12653 (Fin g) → k}
  {φ : AddMonoid.End (auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g))} (h : AuxNs3894 E θ)
    (t : (2 : k) ≠ 0) (s : auxDef_5806 2 θ) (r : auxDef_13039 E)
include h t s r

theorem aux_eq_lem_1000 (z : (N : k) ≠ 0) {b b' : auxDef_12653 (Fin g)}
    (o : N • ((b : auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g)) - b') = 0) {c : k}
    (e : auxDef_12635 4 E θ b = c • auxDef_12635 4 E θ b') :
      (b : auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g)) = b' := by
  obtain ⟨d, e⟩ :=
    aux_eq_lem_3419 (aux_lem_23202 h.aux_sym_2332 le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (mem_of_prime_lem_9 h.aux_sym_2332 Nat.prime_two t s
    r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end aux_sym_4781.AuxNs5210.AuxNs3220

end

end

end
