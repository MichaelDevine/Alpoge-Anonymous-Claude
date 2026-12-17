import Proofs.MvPolynomial.MvpolyMatrixSubmodule2

namespace aux_sym_1701

open Matrix MvPolynomial AuxNs2092.K
variable {n : Type} [Fintype n] [DecidableEq n]
namespace MvpolyMatrixNs8

def T (n : Type) (m : ℕ) : AddSubgroup (aux_sym_9092 n) := (AuxStruct291 n).comap (nsmulAddMonoidHom m)

omit [Fintype n] [DecidableEq n] in
theorem aux_sym_10381 {m m' : ℕ} (h : m ∣ m') : T n m ≤ T n m' := fun a ha => by
  obtain ⟨c, rfl⟩ := h
  change (m * c) • a ∈ AuxStruct291 n
  rw [mul_comm, mul_smul]
  exact (AuxStruct291 n).nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem aux_mem_lem_1203 {m r : ℕ} (hr : r ≠ 0) {a : aux_sym_9092 n} (h : a ∈ T n m) : (r : ℚ)⁻¹ • a ∈ T n (m * r) := by
  change (m * r) • _ ∈ AuxStruct291 n
  rwa [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ (Nat.cast_ne_zero.2 hr)]

omit [DecidableEq n] in
theorem aux_lem_89 {m : ℕ} (hm : m ≠ 0) :
    ∃ F : Set (aux_sym_9092 n), F.Finite ∧ ∀ a ∈ T n m, ∃ t ∈ F, a - t ∈ AuxStruct291 n := by
  let A : Set ℚ := (fun k : ℤ => (k : ℚ) / m) '' Set.Ico 0 m
  have hA : A.Finite := (Set.finite_Ico _ _).image _
  have m0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have k : ∀ x : ℚ, m • x ∈ AddSubgroup.zmultiples (1 : ℚ) →
      ∃ t ∈ A, x - t ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x ⟨z, hz⟩
    refine ⟨_, ⟨z % m, ⟨Int.emod_nonneg _ m0, Int.emod_lt_of_pos _ (by omega)⟩, rfl⟩, z / m, ?_⟩
    have := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv z m)
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hz ⊢
    have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    field_simp
    linear_combination this + hz
  refine ⟨_, (Set.Finite.pi' fun _ : n => hA).prod (Set.Finite.pi' fun _ : n => hA), fun a ha => ?_⟩
  choose t t1 t2 using fun i => k _ (ha.1 i trivial)
  choose s s1 s2 using fun i => k _ (ha.2 i trivial)
  exact ⟨(t, s), ⟨t1, s1⟩, fun i _ => t2 i, fun i _ => s2 i⟩

omit [DecidableEq n] in
theorem aux_lem_165 {m : ℕ} (hm : m ≠ 0) {g : aux_sym_9092 n → ℝ} (hg : ∀ a, ∀ l ∈ AuxStruct291 n, g (a + l) = g a) :
    ∃ a ∈ T n m, ∀ a' ∈ T n m, g a' ≤ g a := by
  obtain ⟨F, f1, f2⟩ := aux_lem_89 (n := n) hm
  have : (g '' T n m).Finite := (f1.image g).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, t1, t2⟩ := f2 a ha
    exact ⟨t, t1, by rw [← hg t _ t2, add_sub_cancel]⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this ⟨_, 0, zero_mem _, rfl⟩
  exact ⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩

theorem aux_lem_20466 {A : Type} {ρ m M : ℝ} (hρ : 1 < ρ) (hm : 0 < m) {S : Set A} (hS : S.Nonempty)
    {g : A → ℝ} (h : ∀ a ∈ S, m ≤ g a ∧ g a ≤ M ∧ (g a = 0 ∨ ∃ z : ℤ, g a = ρ ^ z)) :
    (∃ a ∈ S, ∀ a' ∈ S, g a' ≤ g a) ∧ ∃ a ∈ S, ∀ a' ∈ S, g a ≤ g a' := by
  obtain ⟨z₁, h₁, -⟩ := exists_mem_Ico_zpow hm hρ
  obtain ⟨z₂, -, h₂⟩ := exists_mem_Ico_zpow (hm.trans_le (le_max_left m M)) hρ
  have : (g '' S).Finite := ((Set.finite_Icc z₁ (z₂ + 1)).image (ρ ^ ·)).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657 | ⟨z, aux_sym_3657⟩⟩ := h a ha
    · linarith
    · rw [aux_sym_3657] at aux_sym_5336 aux_sym_5555
      exact ⟨z, ⟨(zpow_le_zpow_iff_right₀ hρ).1 (h₁.trans aux_sym_5336), (zpow_le_zpow_iff_right₀ hρ).1
        (aux_sym_5555.trans ((le_max_right m M).trans h₂.le))⟩, aux_sym_3657.symm⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this (hS.image g)
  obtain ⟨_, ⟨b, hb, rfl⟩, k'⟩ := Set.exists_min_image _ id this (hS.image g)
  exact ⟨⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩, b, hb, fun a' h => k' _ ⟨a', h, rfl⟩⟩

omit [DecidableEq n] in
theorem aux_decl_21 {q : ℕ} {f : aux_sym_9092 n → ℝ} (aux_sym_1305 : ∀ a, 0 ≤ f a) (f1 : ∀ a, f (-a) = f a)
    (f2 : ∀ a, ∀ l ∈ AuxStruct291 n, f (a + l) = f a)
    (aux_sym_6736 : ∀ z c s, s = ((q + 2 : ℕ) : ℚ)⁻¹ • (z + (2 * q + 3) • c) → ∃ β ∈ T n (q + 2),
      f z * f c ^ (2 * q + 3) ≤ f (z - s + β) * f (c - s + β) ^ (2 * q + 3))
    (aux_sym_7689 : ∀ a b c s, s = b + ((q + 2 : ℕ) : ℚ)⁻¹ • q • c → ∃ β ∈ T n (q + 2),
      f a * (f a * (f b ^ (q + 2) * f c ^ q)) ≤
        f (a - s + β) * (f (-a - s + β) * (f (b - s + β) ^ (q + 2) * f (c - s + β) ^ q)))
    {j : ℕ} {C : ℝ} (hl : ∀ a, ∀ b ∈ T n ((q + 2) ^ (j + 1)),
      ∃ b' ∈ T n ((q + 2) ^ j), 0 < f (a + b') ∧ f (a + b) ≤ C * f (a + b'))
    {N : ℕ} (hN : N ≠ 0) {ρ : ℝ} (hρ : 1 < ρ)
    (aux_sym_6589 : ∀ i, ∀ a ∈ T n (N * (q + 2) ^ i), f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z) :
    ∃ M, 0 < M ∧ ∀ a ∈ T n N, (∀ b ∈ T n (q + 2), f (a + b) ≤ M) ∧
      ∃ b ∈ T n (q + 2), f (a + b) = M := by
  set r := q + 2 with hr
  have aux_sym_6612 : r ≠ 0 := by omega
  have aux_sym_816 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_6612
  have p0 : ∀ i, r ^ i ≠ 0 := fun i => pow_ne_zero i aux_sym_6612
  let W : ℕ → AddSubgroup (aux_sym_9092 n) := fun i => T n (N * r ^ i)
  have aux_sym_3730 : Monotone W := fun i i' h => aux_sym_10381 (mul_dvd_mul_left N (pow_dvd_pow r h))
  have aux_sym_4504 : ∀ {i i'}, i ≤ i' → T n (r ^ i) ≤ W i' := fun h =>
    aux_sym_10381 ((pow_dvd_pow r h).mul_left N)
  have L1 : ∀ i, T n r ≤ T n (r ^ (i + 1)) := fun i => aux_sym_10381 (dvd_pow_self r i.succ_ne_zero)
  have aux_sym_5268 : ∀ {i a}, a ∈ T n (r ^ i) → (r : ℚ)⁻¹ • a ∈ T n (r ^ (i + 1)) := fun h => aux_mem_lem_1203 aux_sym_6612 h
  let V := ⨆ i, W i
  have aux_sym_10141 : ∀ {a}, a ∈ V ↔ ∃ i, a ∈ W i := AddSubgroup.mem_iSup_of_directed aux_sym_3730.directed_le
  have aux_sym_3085 : ∀ {i}, T n (r ^ i) ≤ V := fun {i} => (aux_sym_4504 le_rfl).trans (le_iSup W i)
  have h_step_29905 : T n r ≤ V := (L1 0).trans aux_sym_3085
  have aux_sym_1152 : ∀ {a}, a ∈ V → (r : ℚ)⁻¹ • a ∈ V := fun h => by
    obtain ⟨i, hi⟩ := aux_sym_10141.1 h
    exact aux_sym_10141.2 ⟨i + 1, by simpa only [W, pow_succ, mul_assoc] using aux_mem_lem_1203 aux_sym_6612 hi⟩
  have h_step_5452 : ∀ a ∈ V, f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z := fun a h => (aux_sym_10141.1 h).elim fun i => aux_sym_6589 i a
  choose B aux_sym_10729 aux_sym_7296 using fun i a => aux_lem_165 (p0 i) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, f2 _ l hl]
  let φ : ℕ → aux_sym_9092 n → ℝ := fun i a => f (a + B i a)
  have aux_sym_2220 : ∀ a b, ∀ l ∈ AuxStruct291 n, f (a + l + b) = f (a + b) := fun a b l hl => by
    rw [add_right_comm, f2 _ l hl]
  have h_step_48764 : ∀ i a, ∀ l ∈ AuxStruct291 n, φ i (a + l) = φ i a := fun i a l hl => le_antisymm
    ((aux_sym_2220 a _ l hl).trans_le (aux_sym_7296 i a _ (aux_sym_10729 i _)))
    ((aux_sym_2220 a _ l hl).symm.trans_le (aux_sym_7296 i (a + l) _ (aux_sym_10729 i a)))
  obtain ⟨c₀, c1, c2, -⟩ := hl 0 0 (zero_mem _)
  rw [zero_add] at c2
  have up : ∃ K, ∀ a ∈ V, f a ≤ K := by
    refine ⟨max 1 (φ (j + 1) 0 ^ (q + 3) / f c₀ ^ q), fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := aux_sym_10141.1 h
    obtain ⟨a, a1, a2⟩ := aux_lem_165 (mul_ne_zero hN (p0 (i + j + 1))) f2
    refine (a2 a' (aux_sym_3730 (by omega) hi)).trans (le_max_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_))
    replace h1 := (not_le.1 h1).le
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_sym_7689 a a c₀ _ rfl
    have t1 := aux_sym_5268 (nsmul_mem c1 q)
    generalize (r : ℚ)⁻¹ • q • c₀ = t at t1 aux_sym_6691
    have t2 : t ∈ W (i + j + 1) := aux_sym_4504 (by omega) t1
    have aux_sym_5404 : β ∈ W (i + j + 1) := aux_sym_4504 (by omega) (L1 j aux_sym_8407)
    have e1 : f (a - (a + t) + β) ≤ φ (j + 1) 0 := by
      convert aux_sym_7296 (j + 1) 0 _ (sub_mem (L1 j aux_sym_8407) t1) using 2
      abel
    have e2 := a2 _ (add_mem (sub_mem (neg_mem a1) (add_mem a1 t2)) aux_sym_5404)
    have aux_sym_7858 := a2 _ (add_mem (sub_mem (aux_sym_4504 (by omega) c1) (add_mem a1 t2)) aux_sym_5404)
    have aux_sym_755 : f a ^ (q + 1) * (f a ^ 3 * f c₀ ^ q) ≤ f a ^ (q + 1) * φ (j + 1) 0 ^ (q + 3) := by
      calc _ = f a * (f a * (f a ^ r * f c₀ ^ q)) := by rw [hr]; ring
        _ ≤ φ (j + 1) 0 * (f a * (φ (j + 1) 0 ^ r * f a ^ q)) := aux_sym_6691.trans (mul_le_mul e1
          (mul_le_mul e2 (mul_le_mul (pow_le_pow_left₀ (aux_sym_1305 _) e1 _) (pow_le_pow_left₀ (aux_sym_1305 _) aux_sym_7858 _)
            (pow_nonneg (aux_sym_1305 _) _) (pow_nonneg (aux_sym_1305 _) _)) (mul_nonneg (pow_nonneg (aux_sym_1305 _) _)
              (pow_nonneg (aux_sym_1305 _) _)) (aux_sym_1305 _)) (mul_nonneg (aux_sym_1305 _) (mul_nonneg (pow_nonneg (aux_sym_1305 _) _)
                (pow_nonneg (aux_sym_1305 _) _))) (aux_sym_1305 _))
        _ = _ := by rw [hr]; ring
    rw [le_div_iff₀ (pow_pos c2 q)]
    refine le_trans ?_ (le_of_mul_le_mul_left aux_sym_755 (pow_pos (by linarith) _))
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 three_ne_zero) (pow_pos c2 q).le
  obtain ⟨K, hK⟩ := up
  obtain ⟨⟨c, ⟨aux_sym_3048, aux_sym_10146⟩, aux_sym_10046⟩, -⟩ := aux_lem_20466 hρ c2 (S := {a | a ∈ V ∧ f c₀ ≤ f a})
    ⟨c₀, aux_sym_3085 c1, le_rfl⟩ fun a h => ⟨h.2, hK a h.1, h_step_5452 a h.1⟩
  have M0 : 0 < f c := c2.trans_le aux_sym_10146
  have hM : ∀ a ∈ V, f a ≤ f c := fun a h =>
    (le_total (f c₀) (f a)).elim (fun k => aux_sym_10046 a ⟨h, k⟩) fun k => k.trans aux_sym_10146
  have I : ∀ i, ∀ a ∈ V, ∀ y ∈ V, φ i (r • (y - a) - (2 * q + 3) • y) * f y ^ (2 * q + 3) ≤
      f c * φ (i + 1) a ^ (2 * q + 3) := fun i a ha y hy => by
    have h_step_9564 : r • (y - a) - (2 * q + 3) • y ∈ V :=
      sub_mem (nsmul_mem (sub_mem hy ha) _) (nsmul_mem hy _)
    have x1 := aux_sym_10729 i (r • (y - a) - (2 * q + 3) • y)
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_sym_6736 (r • (y - a) - (2 * q + 3) • y + B i (r • (y - a) - (2 * q + 3) • y)) y
      (y - a + (r : ℚ)⁻¹ • B i (r • (y - a) - (2 * q + 3) • y)) (by
        rw [add_right_comm, sub_add_cancel, smul_add, ← Nat.cast_smul_eq_nsmul ℚ r,
          inv_smul_smul₀ aux_sym_816])
    refine aux_sym_6691.trans (mul_le_mul (hM _ (add_mem (sub_mem (add_mem h_step_9564 (aux_sym_3085 x1))
      (add_mem (sub_mem hy ha) (aux_sym_3085 (aux_sym_5268 x1)))) (h_step_29905 aux_sym_8407))) (pow_le_pow_left₀ (aux_sym_1305 _) ?_ _)
      (pow_nonneg (aux_sym_1305 _) _) M0.le)
    exact (congrArg f (by abel)).trans_le (aux_sym_7296 (i + 1) a _ (sub_mem (L1 i aux_sym_8407) (aux_sym_5268 x1)))
  have aux_sym_5027 : ∀ a, 0 < φ j a := fun a => by
    obtain ⟨b, aux_sym_5336, aux_sym_5555, -⟩ := hl a 0 (zero_mem _)
    exact aux_sym_5555.trans_le (aux_sym_7296 j a b aux_sym_5336)
  have h_step_16198 : ∀ a, φ (j + 1) a ≤ max C 1 * φ j a := fun a => by
    obtain ⟨b, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := hl a _ (aux_sym_10729 (j + 1) a)
    exact aux_sym_3657.trans (mul_le_mul (le_max_left _ _) (aux_sym_7296 j a b aux_sym_5336) aux_sym_5555.le (by positivity))
  have lo : ∃ m, 0 < m ∧ ∀ a ∈ V, m ≤ φ j a := by
    refine ⟨min 1 (f c₀ ^ (2 * q + 3) / (f c * max C 1 ^ (2 * q + 3))), by positivity,
      fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := aux_sym_10141.1 h
    obtain ⟨a, a1, a2⟩ := aux_lem_165 (mul_ne_zero hN (p0 (i + j))) (g := fun a => -φ j a)
      fun a l hl => by rw [h_step_48764 j a l hl]
    simp only [neg_le_neg_iff] at a2
    refine le_trans (min_le_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_)) (a2 a' (aux_sym_3730 (by omega) hi))
    replace h1 := (not_le.1 h1).le
    have aux_sym_4544 : c₀ ∈ W (i + j) := aux_sym_4504 (by omega) c1
    have e1 := a2 _ (sub_mem (nsmul_mem (sub_mem aux_sym_4544 a1) r) (nsmul_mem aux_sym_4544 (2 * q + 3)))
    have e2 := I j a (le_iSup W _ a1) c₀ (aux_sym_3085 c1)
    have aux_sym_7858 := aux_sym_5027 a
    have aux_sym_755 : φ j a * f c₀ ^ (2 * q + 3) ≤
        φ j a * (φ j a ^ (2 * q + 2) * (f c * max C 1 ^ (2 * q + 3))) :=
      calc _ ≤ _ := mul_le_mul_of_nonneg_right e1 (pow_pos c2 _).le
        _ ≤ _ := e2
        _ ≤ f c * (max C 1 * φ j a) ^ (2 * q + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (aux_sym_1305 _) (h_step_16198 a) _) M0.le
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    exact (le_of_mul_le_mul_left aux_sym_755 aux_sym_7858).trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one aux_sym_7858.le h1 (by omega)) (by positivity))
  obtain ⟨m, m0, hm⟩ := lo
  have val : ∀ i, ∀ a ∈ V, m ≤ φ (j + i) a ∧ φ (j + i) a ≤ f c ∧
      (φ (j + i) a = 0 ∨ ∃ z : ℤ, φ (j + i) a = ρ ^ z) := fun i a h =>
    ⟨(hm a h).trans (aux_sym_7296 _ a _ (aux_sym_10381 (pow_dvd_pow r (by omega)) (aux_sym_10729 j a))),
      hM _ (add_mem h (aux_sym_3085 (aux_sym_10729 _ _))), h_step_5452 _ (add_mem h (aux_sym_3085 (aux_sym_10729 _ _)))⟩
  choose u u1 aux_sym_8753 using fun i => (aux_lem_20466 hρ m0 (S := (V : Set (aux_sym_9092 n))) ⟨0, V.zero_mem⟩ (val i)).2
  obtain ⟨⟨i, -, hi⟩, -⟩ := aux_lem_20466 hρ m0 (S := Set.univ) ⟨0, trivial⟩
    (g := fun i => φ (j + i) (u i)) fun i _ => val i _ (u1 i)
  have top : ∀ a ∈ V, ∃ x ∈ T n (r ^ (j + (i + 1))), f (a + x) = f c := fun a h => by
    refine ⟨_, aux_sym_10729 _ a, le_antisymm (val (i + 1) a h).2.1 (le_trans ?_ (aux_sym_8753 (i + 1) a h))⟩
    have e1 := I (j + i) _ (u1 (i + 1)) c aux_sym_3048
    have e2 := (hi (i + 1) trivial).trans (aux_sym_8753 i _ (sub_mem (nsmul_mem (sub_mem aux_sym_3048 (u1 (i + 1))) r)
      (nsmul_mem aux_sym_3048 (2 * q + 3))))
    have aux_sym_7858 := m0.trans_le (val (i + 1) _ (u1 (i + 1))).1
    have aux_sym_755 := (mul_le_mul_of_nonneg_right e2 (pow_pos M0 (2 * q + 3)).le).trans e1
    change _ ≤ f c * φ (j + (i + 1)) _ ^ _ at aux_sym_755
    generalize φ (j + (i + 1)) (u (i + 1)) = μ at aux_sym_7858 aux_sym_755
    refine le_of_pow_le_pow_left₀ (n := 2 * q + 2) (by omega) aux_sym_7858.le
      (le_of_mul_le_mul_left ?_ (mul_pos aux_sym_7858 M0))
    exact (by ring : _ = _).trans_le (aux_sym_755.trans_eq (by ring))
  have tV := aux_sym_1152 (nsmul_mem aux_sym_3048 q)
  have step : ∀ a ∈ V, ∀ b ∈ V, f a = f c → f b = f c →
      ∃ β ∈ T n r, f (a - (b + (r : ℚ)⁻¹ • q • c) + β) = f c := fun a ha b hb e e' => by
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_sym_7689 a b c _ rfl
    have k : ∀ x ∈ V, f (x - (b + (r : ℚ)⁻¹ • q • c) + β) ≤ f c := fun x hx =>
      hM _ (add_mem (sub_mem hx (add_mem hb tV)) (h_step_29905 aux_sym_8407))
    refine ⟨β, aux_sym_8407, le_antisymm (k a ha) (le_of_mul_le_mul_right (a := f c * (f c ^ r * f c ^ q))
      ?_ (by positivity))⟩
    rw [e, e'] at aux_sym_6691
    refine aux_sym_6691.trans (mul_le_mul_of_nonneg_left (mul_le_mul (k _ (neg_mem ha)) (mul_le_mul
      (pow_le_pow_left₀ (aux_sym_1305 _) (k b hb) _) (pow_le_pow_left₀ (aux_sym_1305 _) (k c aux_sym_3048) _)
      (pow_nonneg (aux_sym_1305 _) _) (by positivity)) (mul_nonneg (pow_nonneg (aux_sym_1305 _) _)
        (pow_nonneg (aux_sym_1305 _) _)) M0.le) (aux_sym_1305 _))
  generalize (r : ℚ)⁻¹ • q • c = t at tV step
  let H : aux_sym_9092 n → Prop := fun a => a ∈ V ∧ ∃ β ∈ T n r, f (a + t + β) = f c
  have Ha : ∀ a b, H a → H b → H (a + b) := by
    rintro a b ⟨a1, α, a2, a3⟩ ⟨aux_sym_8407, β, aux_sym_6691, aux_sym_5404⟩
    obtain ⟨γ, g1, g2⟩ := step _ (add_mem (add_mem a1 tV) (h_step_29905 a2)) _
      (neg_mem (add_mem (add_mem aux_sym_8407 tV) (h_step_29905 aux_sym_6691))) a3 ((f1 _).trans aux_sym_5404)
    refine ⟨add_mem a1 aux_sym_8407, α + β + γ, add_mem (add_mem a2 aux_sym_6691) g1, ?_⟩
    convert g2 using 2
    abel
  have Hn : ∀ a k, H a → H ((k + 1) • a) := fun a k h => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [succ_nsmul]; exact Ha _ _ ih h
  have all : ∀ a ∈ V, H a := fun a h => by
    have : ∀ k, ∃ a' ∈ V, r ^ k • a' = a := fun k => by
      induction k with
      | zero => exact ⟨a, h, by simp⟩
      | succ k ih =>
        obtain ⟨a', aux_sym_5336, aux_sym_5555⟩ := ih
        exact ⟨_, aux_sym_1152 aux_sym_5336, by
          rw [pow_succ, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ aux_sym_816, aux_sym_5555]⟩
    obtain ⟨a', aux_sym_5336, aux_sym_5555⟩ := this (j + (i + 1))
    obtain ⟨x, x1, aux_sym_9368⟩ := top _ (add_mem aux_sym_5336 tV)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (p0 (j + (i + 1)))
    obtain ⟨-, β, aux_sym_8407, aux_sym_6691⟩ := Hn (a' + x) k ⟨add_mem aux_sym_5336 (aux_sym_3085 x1), 0, zero_mem _, by
      rw [add_zero, add_right_comm, aux_sym_9368]⟩
    rw [← Nat.succ_eq_add_one, ← hk, smul_add, aux_sym_5555, add_right_comm a, add_right_comm _ _ β,
      f2 _ (_ • x) x1] at aux_sym_6691
    exact ⟨h, β, aux_sym_8407, aux_sym_6691⟩
  refine ⟨f c, M0, fun a ha => ?_⟩
  have aux_sym_9279 : a ∈ V := aux_sym_10141.2 ⟨0, by simpa [W] using ha⟩
  obtain ⟨-, β, aux_sym_8407, aux_sym_6691⟩ := all _ (sub_mem aux_sym_9279 tV)
  exact ⟨fun b hb => hM _ (add_mem aux_sym_9279 (h_step_29905 hb)), β, aux_sym_8407, by rwa [sub_add_cancel] at aux_sym_6691⟩

variable {k : Type} [NormedField k] {r : ℕ} {e : ℚ → k} {θ : aux_sym_9092 n → k}

theorem norm_eq_lem_112 (h : AuxNs5024 r e θ) (s : ℚ) : ‖e s‖ = 1 := by
  have e1 : ‖e 1‖ = 1 := by simp [h.one]
  have e0 : ‖e 0‖ = 1 := by
    have := congrArg norm (h.add 1 0)
    rwa [add_zero, norm_mul, e1, one_mul, eq_comm] at this
  have p : ∀ (m : ℕ) t, ‖e (m * t)‖ = ‖e t‖ ^ m := fun m t => by
    induction m with
    | zero => simpa using e0
    | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, norm_mul, ih, pow_succ]
  have z : ∀ m : ℕ, ‖e m‖ = 1 := fun m => by simpa [e1] using p m 1
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) s.den_ne_zero, ← p, mul_comm, Rat.mul_den_eq_num]
  obtain ⟨m, k | k⟩ := s.num.eq_nat_or_neg <;> rw [k]
  · exact z m
  · have := congrArg norm (h.add (-m) m)
    rw [neg_add_cancel, norm_mul, z, e0, mul_one] at this
    simpa using this.symm

theorem aux_sym_9317 [IsUltrametricDist k] (h : AuxNs5024 r e θ) (hr : r ≠ 0) (h₁ : ‖(r : k)‖ = 1) {ι : Type}
    [Fintype ι] (hι : Fintype.card ι = 2 * r) (v : ι → aux_sym_9092 n) :
    ∃ β ∈ T n r, ∏ i, ‖θ (v i)‖ ≤ ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + β)‖ := by
  have aux_sym_816 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have : NeZero r := ⟨hr⟩
  let σ := (Fintype.equivFinOfCardEq hι).symm
  obtain ⟨c, hc⟩ := h.aux_sym_9317
  have e1 := congrArg norm (hc fun i => v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j)
  have e2 : ∑ i, (v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j) = -∑ j, v j := by
    rw [Finset.sum_sub_distrib, σ.sum_comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ aux_sym_816, two_smul]
    abel
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : aux_sym_6119 n r =>
    ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + aux_sym_9366 b)‖
  refine ⟨aux_sym_9366 b, ⟨fun i _ => ⟨(b.1 i : ℕ), ?_⟩, fun i _ => ⟨(b.2 i : ℕ), ?_⟩⟩, ?_⟩
  · simp [aux_sym_9366, mul_div_cancel₀ _ aux_sym_816]
  · simp [aux_sym_9366, mul_div_cancel₀ _ aux_sym_816]
  simp only [e2, smul_neg, sub_neg_eq_add, sub_add_cancel, norm_mul, norm_pow, h₁, one_pow, one_mul,
    norm_prod] at e1
  rw [← σ.prod_comp, e1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b' _ => ?_
  rw [norm_mul, norm_eq_lem_112 h, one_mul, norm_prod]
  exact (σ.prod_comp fun i => ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + aux_sym_9366 b')‖).trans_le (hb b')

end MvpolyMatrixNs8

open MvpolyMatrixNs8 in
theorem AuxNs5024.aux_decl_429 {k : Type} [NormedField k] [IsUltrametricDist k] {r : ℕ} {e : ℚ → k}
    {θ : aux_sym_9092 n → k} (h : AuxNs5024 r e θ) (hr : 2 ≤ r) (h₁ : ‖(r : k)‖ = 1) (h₂ : AuxNs1402 r θ)
    (h₃ : ∀ N : ℕ, N ≠ 0 → ∃ ρ : ℝ, 1 < ρ ∧ ∀ a j, (N * r ^ j) • a ∈ AuxStruct291 n →
      θ a = 0 ∨ ∃ z : ℤ, ‖θ a‖ = ρ ^ z) :
    ∃ a₀, θ a₀ ≠ 0 ∧ ∀ a, ‖θ a‖ ≤ ‖θ a₀‖ ∧ ∃ b, r • b ∈ AuxStruct291 n ∧ ‖θ (a + b)‖ = ‖θ a₀‖ := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨j, C, hl⟩ := h₂
  have aux_sym_816 : ((q + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have f2 : ∀ a, ∀ l ∈ AuxStruct291 n, ‖θ (a + l)‖ = ‖θ a‖ := fun a l hl => by
    rw [h.aux_sym_5201 a l hl, norm_mul, norm_eq_lem_112 h, one_mul]
  have key : ∀ N : ℕ, N ≠ 0 → ∃ M, 0 < M ∧ ∀ a ∈ T n N, (∀ b ∈ T n (q + 2), ‖θ (a + b)‖ ≤ M) ∧
      ∃ b ∈ T n (q + 2), ‖θ (a + b)‖ = M := fun N hN => by
    obtain ⟨ρ, hρ, aux_sym_6589⟩ := h₃ N hN
    refine aux_decl_21 (f := fun a => ‖θ a‖) (fun _ => norm_nonneg _) (fun a => by rw [h.even]) f2 ?_ ?_
      (j := j) (C := C) (fun a b hb => (hl a b hb).imp fun _ k =>
        ⟨k.1, norm_pos_iff.2 k.2.1, k.2.2⟩) hN hρ
      fun i a ha => (aux_sym_6589 a i ha).imp_left norm_eq_zero.2
    · rintro z c _ rfl
      simpa only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
        MvpolyMatrixNs8.aux_sym_9317 h (by omega) h₁ (ι := Option (Fin (2 * q + 3))) (by simp; ring) fun o => o.elim z fun _ => c
    · rintro a b c _ rfl
      have := MvpolyMatrixNs8.aux_sym_9317 h (by omega) h₁ (ι := Option (Option (Fin (q + 2) ⊕ Fin q))) (by simp; ring)
        fun o => o.elim a fun o => o.elim (-a) (Sum.elim (fun _ => b) fun _ => c)
      simp only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum_type,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h.even, add_neg_cancel_left] at this
      rwa [smul_add, ← Nat.cast_smul_eq_nsmul ℚ (q + 2), inv_smul_smul₀ aux_sym_816] at this
  obtain ⟨M, M0, hM⟩ := key 1 one_ne_zero
  obtain ⟨aux_sym_5336, a₀, aux_sym_5555, aux_sym_3657⟩ := hM 0 (zero_mem _)
  simp only [zero_add] at aux_sym_5336 aux_sym_3657
  refine ⟨a₀, norm_pos_iff.1 (aux_sym_3657 ▸ M0), fun a => ?_⟩
  obtain ⟨N, hN, ha⟩ : ∃ N : ℕ, N ≠ 0 ∧ a ∈ T n N := by
    have : ∀ (x : ℚ) (N : ℕ), x.den ∣ N → N • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
      rintro x _ ⟨c, rfl⟩
      exact ⟨c * x.num, by simp [← Rat.mul_den_eq_num]; ring⟩
    exact ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _), fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)⟩
  obtain ⟨M', -, hM'⟩ := key N hN
  obtain ⟨aux_sym_9236, b, aux_sym_4183, aux_sym_7150⟩ := hM' 0 (zero_mem _)
  simp only [zero_add] at aux_sym_9236 aux_sym_7150
  obtain rfl : M' = ‖θ a₀‖ := le_antisymm (aux_sym_7150 ▸ aux_sym_3657 ▸ aux_sym_5336 b aux_sym_4183) (aux_sym_9236 _ aux_sym_5555)
  exact ⟨by simpa using (hM' a ha).1 0 (zero_mem _), (hM' a ha).2⟩

end aux_sym_1701
