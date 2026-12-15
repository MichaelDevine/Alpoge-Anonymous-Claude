import Proofs.WittSubspace.WittSubspaceNs492WittSubspace748
import Proofs.CombinatoricsGraph.ArtinGaloisNs1422PolynomialRingsNs1338
import Proofs.ArtinGalois.TorusFourierNs22ArtinGaloisLe
import Proofs.MatrixLinear.TorusFourierNs22MatrixLinearNe

section

section
open ExplicitBounds.WittSubspaceNs492
namespace ExplicitBounds.TorusFourierNs22

open Matrix MvPolynomial
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : WittSubspaceStruct296 (Fin g) → k}

theorem core_arithmetic_ne_zero_of_matrix_lem_2 (h : ArtinGaloisNs1016 r e θ) {m : ℕ} (m0 : m ≠ 0)
    (a : WittSubspaceStruct296 (Fin g)) {l} (hl : l ∈ submoduleMatrixPrimeDef (Fin g)) :
    wittSubspaceDef_944 m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + wittSubspaceDef_194 a l)) • wittSubspaceDef_944 m e θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * matrixLinearDef_620 _ (wittSubspaceDef_624 b) l = z := by
    obtain ⟨w, rfl⟩ := matrix_linear_iff_lem_1168.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, matrix_linear_eq_lem_11934 m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← matrix_linear_eq_lem_10550, wittSubspaceDef_194, IsMatrixLinearIffPred24, dotProduct]⟩
  rw [Pi.smul_apply, wittSubspaceDef_944, wittSubspaceDef_944, smul_add, add_right_comm,
    h.convex_measure_exists_lem_240 _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)),
      ← matrix_linear_eq_lem_7392 h z, ← h.add,
    ← hz]
  congr 2
  simp only [matrix_linear_eq_lem_10550, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

private theorem schemes_curves_eq_lem_1856 {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : WittSubspaceStruct80 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, witt_subspace_eq_of_mvpoly_poly_lem_256 h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev IsSchemesCurvesIffPred16 : AddSubgroup ℚ := AddSubgroup.zmultiples 1

private theorem schemes_curves_iff_lem_196 {t : ℚ} : t ∈ IsSchemesCurvesIffPred16 ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

private theorem schemes_curves_iff_lem_90 {a : WittSubspaceStruct296 (Fin g)} :
    a ∈ submoduleMatrixPrimeDef (Fin g) ↔ (∀ i, a.1 i ∈ IsSchemesCurvesIffPred16) ∧ ∀ i, a.2 i ∈ IsSchemesCurvesIffPred16 := by
  simp only [submoduleMatrixPrimeDef, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

private theorem schemes_curves_mem_lem_84 {u v : Fin g → ℚ} (hu : ∀ i,
    u i ∈ IsSchemesCurvesIffPred16) (core_arithmetic_eq_lem_15176 : ∀ i,
    v i ∈ IsSchemesCurvesIffPred16) : u ⬝ᵥ v ∈ IsSchemesCurvesIffPred16 :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := schemes_curves_iff_lem_196.1 (hu i)
    obtain ⟨y, hy⟩ := schemes_curves_iff_lem_196.1 (core_arithmetic_eq_lem_15176 i)
    exact schemes_curves_iff_lem_196.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

private theorem schemes_curves_mem_lem_266 {a b : WittSubspaceStruct296 (Fin g)} (ha : a ∈ submoduleMatrixPrimeDef
    (Fin g))
    (hb : b ∈ submoduleMatrixPrimeDef (Fin g)) : wittSubspaceDef_194 a b ∈ IsSchemesCurvesIffPred16 :=
  sub_mem (schemes_curves_mem_lem_84 (schemes_curves_iff_lem_90.1 ha).1
    (schemes_curves_iff_lem_90.1 hb).2) (schemes_curves_mem_lem_84
    (schemes_curves_iff_lem_90.1 ha).2 (schemes_curves_iff_lem_90.1 hb).1)

private theorem schemes_curves_mem_lem_340 {a : WittSubspaceStruct296 (Fin g)} (h : ∀ w ∈ submoduleMatrixPrimeDef
    (Fin g), wittSubspaceDef_194 w a ∈ IsSchemesCurvesIffPred16) : a ∈ submoduleMatrixPrimeDef (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ IsSchemesCurvesIffPred16 := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine schemes_curves_iff_lem_90.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [wittSubspaceDef_194] using h (0, Pi.single i 1) (schemes_curves_iff_lem_90.2 ⟨fun _ =>
      zero_mem _, s i⟩)
  · simpa [wittSubspaceDef_194] using h (Pi.single i 1, 0) (schemes_curves_iff_lem_90.2 ⟨s i, fun _ =>
      zero_mem _⟩)

private theorem schemes_curves_eq_lem_1880 (t : ℚ) (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 (t • a) b = t * wittSubspaceDef_194 a b := by
  simp [wittSubspaceDef_194, mul_sub]

private theorem schemes_curves_eq_lem_2890 (t : ℚ) (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 a (t • b) = t * wittSubspaceDef_194 a b := by
  simp [wittSubspaceDef_194, mul_sub]

private theorem schemes_curves_eq_lem_2190 (a a' b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 (a + a') b = wittSubspaceDef_194 a b + wittSubspaceDef_194 a' b := by
  simp only [wittSubspaceDef_194, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

private theorem schemes_curves_eq_lem_2454 (a b : WittSubspaceStruct296 (Fin g)) :
    wittSubspaceDef_194 a b = -wittSubspaceDef_194 b a := by
  simp only [wittSubspaceDef_194, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

private theorem schemes_curves_exists_lem_10 (b : WittSubspaceStruct296 (Fin g)) : wittSubspaceDef_194 0 b = 0 := by
  simp [wittSubspaceDef_194]

private theorem schemes_curves_mem_lem_56 {M : ℕ} (hM : M ≠ 0) {u : WittSubspaceStruct296 (Fin g)}
    (hu : M • u ∈ submoduleMatrixPrimeDef (Fin g)) :
    ∃ b : CoreArithmeticStruct10 (Fin g) M, u - wittSubspaceDef_624 b ∈ submoduleMatrixPrimeDef (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ IsSchemesCurvesIffPred16 → ∃ j : Fin M, t - (j : ℚ) / M ∈ IsSchemesCurvesIffPred16 :=
    fun t ht => by
    obtain ⟨z, hz⟩ := schemes_curves_iff_lem_196.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, schemes_curves_iff_lem_196.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((schemes_curves_iff_lem_90.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((schemes_curves_iff_lem_90.1 hu).2 i)
  exact ⟨(b₁, b₂), schemes_curves_iff_lem_90.2 ⟨h₁, h₂⟩⟩

section
variable (h : ArtinGaloisNs1016 r e θ)
include h

private theorem schemes_curves_eq_lem_574 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

private theorem schemes_curves_ne_zero_lem_84 (t : ℚ) : e t * e (-t) = 1 := by
  rw [← h.add, add_neg_cancel, schemes_curves_eq_lem_574 h]

private theorem schemes_curves_ne_zero_lem_184 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one (schemes_curves_ne_zero_lem_84 h t)

private theorem abs_iff_lem_74 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [schemes_curves_eq_lem_574 h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

private theorem schemes_curves_iff_lem_78 (z : ℤ) (t : ℚ) :
    e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← abs_iff_lem_74 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := schemes_curves_ne_zero_lem_84 h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

private theorem schemes_curves_eq_lem_762 {t : ℚ} (ht : t ∈ IsSchemesCurvesIffPred16) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := schemes_curves_iff_lem_196.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, schemes_curves_iff_lem_78 h, this, one_pow]

private theorem schemes_curves_mem_lem_388 (he : IsMvpolyPolyWeightedHomogNeZeroPred2 e) {m : ℕ}
    (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ IsSchemesCurvesIffPred16)
    (h₁ : e (2 * t) = 1) : t ∈ IsSchemesCurvesIffPred16 := by
  obtain ⟨z, hz⟩ := schemes_curves_iff_lem_196.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by
    rw [hz]; field_simp, schemes_curves_iff_lem_78 h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact schemes_curves_iff_lem_196.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

private theorem schemes_curves_mem_lem_152 (h₀ : (r : k) ≠ 0)
    (hs : IsWittSubspaceExistsPred124 r θ) (he : IsMvpolyPolyWeightedHomogNeZeroPred2 e) {a : WittSubspaceStruct296 (Fin g)}
    (ha : r • a ∈ submoduleMatrixPrimeDef (Fin g)) {c : k}
      (hc : wittSubspaceDef_944 (r ^ 2) e θ a = c • wittSubspaceDef_944 (r ^ 2) e θ 0) :
    a ∈ submoduleMatrixPrimeDef (Fin g) := by
  have abelianHeightsDef_526 : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 abelianHeightsDef_526
  have hl : r ^ 2 • a ∈ submoduleMatrixPrimeDef (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ submoduleMatrixPrimeDef (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * wittSubspaceDef_194 u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hs u
    obtain ⟨b, hb⟩ := schemes_curves_mem_lem_56 (pow_ne_zero 2 abelianHeightsDef_526) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem mvpoly_poly_eq_lem_1986 r))
    have p1 := h.convex_measure_exists_lem_240 (wittSubspaceDef_624 b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (wittSubspaceDef_624 b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ polynomial_rings_eq_lem_4406)
    have core_arithmetic_ne_zero_lem_70 := congrFun hc b
    simp only [wittSubspaceDef_944, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at core_arithmetic_ne_zero_lem_70
    rw [add_comm, h.convex_measure_exists_lem_240 _ _ hl, schemes_curves_eq_lem_2454 _ 0, schemes_curves_exists_lem_10, neg_zero,
      schemes_curves_eq_lem_574 h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at core_arithmetic_ne_zero_lem_70
    have matrix_linear_le_lem_512 : wittSubspaceDef_194 β (r ^ 2 • a) ∈ IsSchemesCurvesIffPred16 := by
      have := schemes_curves_mem_lem_266 mvpoly_poly_eq_lem_1986 ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, schemes_curves_eq_lem_1880, ← schemes_curves_eq_lem_2890,
        Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have core_arithmetic_iff_lem_736 := schemes_curves_eq_lem_762 h (sub_mem (schemes_curves_mem_lem_266 hb hl) matrix_linear_le_lem_512)
    have matrix_linear_eq_lem_10522 : wittSubspaceDef_194 u (r ^ 2 • a) = wittSubspaceDef_194 (wittSubspaceDef_624 b) (r ^ 2 • a) +
        (wittSubspaceDef_194 (u + β - wittSubspaceDef_624 b) (r ^ 2 • a) - wittSubspaceDef_194 β
          (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← schemes_curves_eq_lem_2190, add_sub_cancel, schemes_curves_eq_lem_2190,
        add_sub_cancel_right]
    rw [matrix_linear_eq_lem_10522, mul_add, h.add, core_arithmetic_iff_lem_736, mul_one, ← core_arithmetic_ne_zero_lem_70, h.add, two_mul, h.add]
    ring
  have linear_recurrence_eq_lem_476 := key 0 (by simp)
  rw [schemes_curves_exists_lem_10, mul_zero, schemes_curves_eq_lem_574 h, mul_one] at linear_recurrence_eq_lem_476
  refine schemes_curves_mem_lem_340 fun w hw =>
    schemes_curves_mem_lem_388 h he h₀ ?_ ?_
  · rw [← schemes_curves_eq_lem_2890, Nat.cast_smul_eq_nsmul]
    exact schemes_curves_mem_lem_266 hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← linear_recurrence_eq_lem_476, mul_eq_left₀ (schemes_curves_ne_zero_lem_184 h _), schemes_curves_eq_lem_1880,
      ← Nat.cast_smul_eq_nsmul ℚ, schemes_curves_eq_lem_2890, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem schemes_curves_eq_lem_798 {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : WittSubspaceStruct80 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, schemes_curves_eq_lem_1856 h e]
  ring

theorem schemes_curves_mem_of_prime_lem_4 (h : ArtinGaloisNs1016 r e θ) (hr : r.Prime)
    (h₀ : (r : k) ≠ 0) (hs : IsWittSubspaceExistsPred124 r θ) (he : IsMvpolyPolyWeightedHomogNeZeroPred2 e)
    {a : WittSubspaceStruct296 (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ submoduleMatrixPrimeDef (Fin g))
      {c : k}
    (hc : wittSubspaceDef_944 (r ^ 2) e θ a = c • wittSubspaceDef_944 (r ^ 2) e θ 0) :
      a ∈ submoduleMatrixPrimeDef (Fin g) := by
  have L := witt_subspace_prop_lem_696 h hr.two_le h₀ hs
  have convex_measure_exists_lem_240 := fun a l hl => core_arithmetic_ne_zero_of_matrix_lem_2 h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => schemes_curves_mem_lem_152 h h₀ hs he
    (a := a) ha (c := c) hc
  generalize wittSubspaceDef_944 (r ^ 2) e θ = x at L convex_measure_exists_lem_240 st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => schemes_curves_eq_lem_798 L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := schemes_curves_eq_lem_1856 L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have linear_recurrence_eq_lem_486 := q w w
    have linear_recurrence_eq_lem_500 := q w (y - w)
    rw [e1, sub_self] at linear_recurrence_eq_lem_486
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at linear_recurrence_eq_lem_500
    rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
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
  have tensorPower : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (convex_measure_exists_lem_240 0 _ ha))
  rw [div_self z0, one_pow, mul_one, schemes_curves_exists_lem_10, add_zero] at K1
  have four : r ^ 4 • a ∈ submoduleMatrixPrimeDef (Fin g) :=
    schemes_curves_mem_lem_340 fun l hl => schemes_curves_mem_lem_388 h he hm (by
    rw [← schemes_curves_eq_lem_2890, Nat.cast_smul_eq_nsmul, smul_comm]
    exact schemes_curves_mem_lem_266 hl (nsmul_mem ha _)) (by
    have linear_recurrence_eq_lem_486 := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (convex_measure_exists_lem_240 _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (schemes_curves_ne_zero_lem_184 h _), ← tensorPower,
      ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, schemes_curves_eq_lem_1880, ← Nat.cast_smul_eq_nsmul ℚ,
        schemes_curves_eq_lem_2890, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_500 := convex_measure_exists_lem_240 a l hl
    have linear_recurrence_eq_lem_320 := convex_measure_exists_lem_240 0 l hl
    have linear_recurrence_eq_lem_844 := hC 0
    rw [add_zero] at linear_recurrence_eq_lem_844
    rw [zero_add, schemes_curves_exists_lem_10, add_zero] at linear_recurrence_eq_lem_320
    rw [hC, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, smul_smul, smul_smul, linear_recurrence_eq_lem_486, mul_add, h.add, schemes_curves_eq_lem_2454 a] at linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_372 : e ((r ^ 2 : ℕ) ^ 2 * wittSubspaceDef_194 l a) = e ((r ^ 2 : ℕ) ^ 2 * -wittSubspaceDef_194 l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (schemes_curves_ne_zero_lem_184 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ linear_recurrence_eq_lem_500)
    have core_arithmetic_le_of_matrix_zmod_lem := schemes_curves_ne_zero_lem_84 h ((r ^ 2 : ℕ) ^ 2 * wittSubspaceDef_194 l a)
    rw [← mul_neg, ← linear_recurrence_eq_lem_372, ← h.add] at core_arithmetic_le_of_matrix_zmod_lem
    rw [← core_arithmetic_le_of_matrix_zmod_lem, ← Nat.cast_smul_eq_nsmul ℚ, schemes_curves_eq_lem_2890]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ submoduleMatrixPrimeDef (Fin g) → a ∈ submoduleMatrixPrimeDef (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end ExplicitBounds.TorusFourierNs22

end

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}

theorem schemes_curves_mem_of_prime_lem_2 {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : WittSubspaceStruct296 (Fin g) → k} (h : ArtinGaloisNs1016 r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : IsWittSubspaceExistsPred124 r θ) (he : IsMvpolyPolyWeightedHomogNeZeroPred2 E)
      {a : WittSubspaceStruct296 (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ submoduleMatrixPrimeDef _) {c : k}
    (hc : wittSubspaceDef_944 (r ^ 2) E θ a = c • wittSubspaceDef_944 (r ^ 2) E θ 0) : a ∈ submoduleMatrixPrimeDef _ :=
  schemes_curves_mem_of_prime_lem_4 h hr h₀ hs he hm ha hc

end ExplicitBounds.TorusFourierNs22

end

end

section

section
open ExplicitBounds.PolynomialRingsNs24
open Matrix Module

noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : WittSubspaceStruct296 n →
    k}

theorem schemes_curves_eq_lem_1570 (h : ArtinGaloisNs1016 2 E θ) (a : WittSubspaceStruct296 n) {l}
    (hl : l ∈ submoduleMatrixPrimeDef n) :
    wittSubspaceDef_944 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + wittSubspaceDef_194 a l)) • wittSubspaceDef_944 4 E θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * matrixLinearDef_620 _ (wittSubspaceDef_624 b) l = z := by
    obtain ⟨w, rfl⟩ := matrix_linear_iff_lem_1168.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul,
      matrix_linear_eq_lem_11934 four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← matrix_linear_eq_lem_10550, wittSubspaceDef_194, IsMatrixLinearIffPred24, dotProduct]⟩
  rw [Pi.smul_apply, wittSubspaceDef_944, wittSubspaceDef_944, smul_add, add_right_comm,
    h.convex_measure_exists_lem_240 _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)),
      ← matrix_linear_eq_lem_7392 h z, ← h.add,
    ← hz]
  congr 2
  simp only [matrix_linear_eq_lem_10550, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem schemes_curves_ne_zero_lem_76 (a : WittSubspaceStruct296 n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ submoduleMatrixPrimeDef n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _),
      complex_analytic_eq_lem_222.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ → artinGaloisDef_782}

theorem schemes_curves_eq_lem_700 {n : Type} [Fintype n] [DecidableEq n]
    {L : artinGaloisDef_1604} [NumberField L] (Y : MatrixLinearStruct148 L e ε n) {τ : primeDef_158 L}
    (f : IsArtinGaloisPropPred146 Y.Φ τ (2 * 4 ^ 2)) {a a' : WittSubspaceStruct296 n} (u : Y.Φ τ a = a') :
    ∃ c : artinGaloisDef_782, ∀ b, τ.1 (wittSubspaceDef_944 4 ε Y.θ a b) = c * wittSubspaceDef_944 4 ε Y.θ a' b := by
  have h := Y.IsIntegralExistsPred.matrixDef_210 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := schemes_curves_ne_zero_lem_76 a
  obtain ⟨U, u₁, tensorLiouvilleDef_56, u₃⟩ := artin_galois_exists_lem_656 Y.IsIntegralExistsPred τ (N := 2 * 4 ^ 2 * m) (by
    positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ submoduleMatrixPrimeDef n :=
    artin_galois_mem_lem_204 (dvd_mul_left _ _) hm
  have w := schemes_curves_eq_lem_1570 h a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((tensorLiouvilleDef_56 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := matrix_linear_mem_lem_1900 four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := matrix_linear_exists_lem_262 h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • wittSubspaceDef_624 b ∈ submoduleMatrixPrimeDef n :=
    artin_galois_mem_lem_204 ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ submoduleMatrixPrimeDef n :=
    smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [wittSubspaceDef_944, wittSubspaceDef_944, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.convex_measure_exists_lem_240 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (ε (wittSubspaceDef_194 (wittSubspaceDef_624 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [matrix_linear_eq_lem_10550, map_add, LinearMap.add_apply]
  linear_combination matrix_linear_eq_lem_3696 y (4 • U a)

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

section
open ExplicitBounds.WittSubspaceNs492
open Matrix Polynomial
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : WittSubspaceStruct296 (Fin g) → k}
  {φ : AddMonoid.End (WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g))} (h : PolynomialRingsNs1338 E θ)
    (t : (2 : k) ≠ 0) (s : IsWittSubspaceExistsPred124 2 θ) (r : IsMvpolyPolyWeightedHomogNeZeroPred2 E)
include h t s r

theorem schemes_curves_eq_lem_212 (z : (N : k) ≠ 0) {b b' : WittSubspaceStruct296 (Fin g)}
    (o : N • ((b : WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g)) - b') = 0) {c : k}
    (e : wittSubspaceDef_944 4 E θ b = c • wittSubspaceDef_944 4 E θ b') :
      (b : WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g)) = b' := by
  obtain ⟨d, e⟩ :=
    schemes_curves_eq_lem_798 (witt_subspace_prop_lem_696 h.matrixDef_210 le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (schemes_curves_mem_of_prime_lem_2 h.matrixDef_210 Nat.prime_two t s
    r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

end
