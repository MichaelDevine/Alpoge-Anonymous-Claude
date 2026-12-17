module
public import Proofs.Matrix.MatrixDetRingHomEq15

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace AuxNs3512.H

theorem zmod_prime_exists_lem {n : ℕ} (h : Squarefree n) (n1 : n ≠ 1) (B : ℕ) : ∃ q > B, q.Prime ∧ ¬IsSquare ((n : ℤ) : ZMod q) := by
  obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd n1
  have co := Nat.coprime_of_squarefree_mul h
  have m0 : m ≠ 0 := right_ne_zero_of_mul h.ne_zero
  have := Fact.mk hl
  obtain ⟨k, r, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ : ∃ k r : ℕ, k ≠ 0 ∧ r.Coprime k ∧ r ≡ 1 [MOD 4 * m] ∧
      ∀ q, q % 4 = 1 → q ≡ r [MOD k] → jacobiSym l q = -1 := by
    by_cases e : l = 2
    · subst e
      obtain ⟨s, rfl⟩ := co.odd_of_left
      refine ⟨8, 1 + 4 * (2 * s + 1), by norm_num, Nat.Coprime.pow_right 3 (Nat.coprime_two_right.2 (by grind)),
        by simp [Nat.ModEq], fun q a b => ?_⟩
      rw [jacobiSym.mod_right' 2 (by grind), show q % (4 * 2) = 5 by unfold Nat.ModEq at b; omega]
      norm_num
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by rwa [ZMod.ringChar_zmod_n])
    obtain ⟨r, r1, r2⟩ := Nat.chineseRemainder (n := l) (m := 4 * m)
      ((Nat.Coprime.pow_right 2 ((Nat.coprime_primes hl Nat.prime_two).2 e)).mul_right co) a.val 1
    have aux_sym_5026 : (r : ZMod l) = a := ((ZMod.natCast_eq_natCast_iff _ _ _).2 r1).trans (ZMod.natCast_zmod_val a)
    refine ⟨l, r, hl.ne_zero, (hl.coprime_iff_not_dvd.2 fun d => ha ?_).symm, r2, fun q a b => ?_⟩
    · rw [← aux_sym_5026, (ZMod.natCast_eq_zero_iff _ _).2 d]; exact .zero
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hl.odd_of_ne_two e) a,
        ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 b, aux_sym_5026]
      exact ha
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := Nat.forall_exists_prime_gt_and_modEq B (q := k * (4 * m)) (a := r) (by positivity)
    (aux_sym_5336.mul_right (Nat.coprime_of_mul_modEq_one 1 (by simpa using aux_sym_5555)))
  have a := (aux_sym_4257.of_mul_left k).trans aux_sym_5555
  have b : q % 4 = 1 := a.of_mul_right m
  refine ⟨q, aux_sym_1323, aux_sym_1492, ZMod.nonsquare_of_jacobiSym_eq_neg_one ?_⟩
  rw [Nat.cast_mul, jacobiSym.mul_left, aux_sym_3657 q b (aux_sym_4257.of_mul_right _), jacobiSym.mod_right' m (by grind), a,
    Nat.mod_eq_of_lt (by omega), jacobiSym.one_right, mul_one]

variable {p : ℕ} [Fact p.Prime] {φ A B : matrixZmodDef_42 p} {P Q : aux_sym_2504} {X : aux_sym_10380}

theorem AuxStruct196.mul (a : AuxStruct196 φ A) (b : AuxStruct196 φ B) : AuxStruct196 φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [mul_assoc, b, mul_smul_comm, ← mul_assoc, a, smul_mul_assoc, smul_smul, mul_assoc]⟩

theorem AuxStruct196.aux_decl_76 (n : φ ≠ 0) (d : A.det ≠ 0) (a : AuxStruct196 φ A) : AuxStruct196 φ A.adjugate := by
  obtain ⟨c, a⟩ := a
  have := congrArg (A.adjugate * · * A.adjugate) a
  simp only [← mul_assoc, adjugate_mul, mul_smul_comm, smul_mul_assoc, one_mul] at this
  rw [mul_assoc _ A, mul_adjugate, mul_smul_one, smul_comm, smul_right_inj d] at this
  refine ⟨c⁻¹, (eq_inv_smul_iff₀ fun z => n ?_).2 this.symm⟩
  rwa [z, zero_smul, ((isUnit_iff_isUnit_det A).2 d.isUnit).mul_right_eq_zero] at a

theorem AuxStruct196.aux_lem_287 {k : ZMod p} (h : k ≠ 0) (a : AuxStruct196 φ (k • A)) : AuxStruct196 φ A :=
  a.imp fun c e => smul_right_injective _ h (by simpa [smul_comm k c] using e)

def AuxNs414 (φ A : matrixZmodDef_42 p) (D : ℤ) : Prop :=
  ¬(p : ℤ) ∣ D ∧ AuxStruct196 φ A ∨ φ.det = 0 ∧ (p : ℤ) ∣ D ∧ ¬(p : ℤ) ^ 2 ∣ D ∧ ∃ c : ZMod p, A = c • φ

theorem AuxNs414.det (t : AuxNs414 φ A X.det) (h : 0 < X.det) : X.det = (if (p : ℤ) ∣ X.det then p else 1) * aux_sym_92 p X := by
  have hp := (Fact.out : p.Prime)
  have e := aux_lem_137 p h
  generalize X.det.natAbs.factorization p = a at e
  have n : ¬(p : ℤ) ∣ aux_sym_92 p X := mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_ordCompl hp (Int.natAbs_ne_zero.2 h.ne'))
  generalize aux_sym_92 p X = m at e n
  rw [e] at t ⊢
  obtain _ | _ | a := a
  · simp [n]
  · simp
  · have : (p : ℤ) ^ 2 ∣ (p ^ (a + 1 + 1) * m : ℕ) := ⟨p ^ a * m, by push_cast; ring⟩
    exact (t.elim (·.1 ((dvd_pow_self _ two_ne_zero).trans this)) (·.2.2.1 this)).elim

theorem aux_le_lem_2107 {t a : ℝ} (a0 : 0 < a) (h : 1 ≤ t * a ^ 2) (c : Prop) : (if c then 6 / √t else 0) ≤ 6 * a := by
  split_ifs
  · rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ a0 (le_sqrt_of_sq_le ?_)) (by norm_num)
    rwa [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  · positivity

theorem aux_decl_311 {r : ℝ} (h : 1 ≤ r) : ∃ n : ℕ, 1 ≤ n ∧ n ≤ r ∧ r ≤ 2 * n :=
  ⟨⌊r⌋₊, (Nat.one_le_floor_iff _).2 h, Nat.floor_le (by linarith), by
    have : (1 : ℝ) ≤ ⌊r⌋₊ := Nat.one_le_cast.2 ((Nat.one_le_floor_iff _).2 h)
    linarith [Nat.lt_floor_add_one r]⟩

def AuxNs2555 (τ τ' : ℍ) (S : Set (matrixZmodDef_42 p)) (ε : ℝ) : Prop := ∃ (i y n : ℕ) (T : Finset (Sub p)), 1 ≤ n ∧ n ^ 4 ≤ y ∧
  y ≤ p ^ (4 - i) ∧ T.card ≤ 577 ∧ (∀ U ∈ T, AuxNs2220 i U ∧ 1 + aux_sym_199 i y U τ τ' ≤ n * ε) ∧ ∀ M ∈ S, ∃ U ∈ T, M ∈ U

theorem AuxNs2555.mono {τ τ' : ℍ} {S S' : Set (matrixZmodDef_42 p)} {ε ε' : ℝ} (h : AuxNs2555 τ τ' S ε) (s : S' ⊆ S) (e : ε ≤ ε') :
    AuxNs2555 τ τ' S' ε' :=
  let ⟨i, y, n, T, a, b, c, d, f, g⟩ := h
  ⟨i, y, n, T, a, b, c, d, fun U u => ⟨(f U u).1, (f U u).2.trans (by gcongr)⟩, fun M m => g M (s m)⟩

def aux_sym_7570 (φ B : matrixZmodDef_42 p) (X : aux_sym_10380) (τ τ' : ℍ) : Set (matrixZmodDef_42 p) :=
  {M | M.det ≠ 0 ∧ AuxStruct196 φ (B⁻¹ * M) ∧ (aux_sym_9908 X τ τ' → ¬(p : ℤ) ∣ X.det →
    (aux_sym_27 p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, aux_sym_27 p X.adjugate * M ≠ k • 1)}

theorem aux_sym_352 (hp : 37 ≤ p) (n0 : φ ≠ 0) (t0 : φ.trace = 0) {τ τ' : ℍ} (cm : auxDef_3070 τ) (d : B.det ≠ 0)
    (h : (∀ Y, ¬aux_sym_9908 Y τ τ') ∨ AuxNs369 X ∧ aux_sym_9908 X τ τ') :
    AuxNs2555 τ τ' (aux_sym_7570 φ B X τ τ')
      (50 / aux_sym_8905 φ + if aux_sym_9908 X τ τ' ∧ AuxNs414 φ (B⁻¹ * aux_sym_27 p X) X.det then
        50 / p ^ (1 / 12 : ℝ) * (aux_sym_92 p X : ℝ) ^ (-1 / 4 : ℝ) else 0) := by
  obtain ⟨W, V, a, b, c, f, k⟩ := la hp n0 t0 ((X.det : ZMod p) ^ 12)
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have d1 : (1 : matrixZmodDef_42 p).det ≠ 0 := by simp
  have on : ∀ A : matrixZmodDef_42 p, A = B * (B⁻¹ * A) * 1 := fun A => by
    rw [mul_one, mul_nonsing_inv_cancel_left _ _ d.isUnit]
  have aux_sym_9439 : ∀ A : matrixZmodDef_42 p, A.det ≠ 0 → (B⁻¹ * A).det ≠ 0 := fun A h => by simp [h, d]
  obtain ⟨r, hr, r1⟩ : ∃ r : ℝ, (p : ℝ) = r ^ 12 ∧ 1 ≤ r :=
    ⟨_, (rpow_inv_natCast_pow (by linarith) (by norm_num)).symm, one_le_rpow p1 (by positivity)⟩
  have aux_sym_5381 : ∀ (k : ℕ) (s : ℝ), 12 * s = k → (p : ℝ) ^ s = r ^ k := fun k s e => by
    rw [hr, ← rpow_natCast, ← rpow_mul (by linarith), ← rpow_natCast, ← e]; norm_num
  obtain ⟨i, κ, hi, hκ, aux_sym_10199, aux_sym_7502⟩ : ∃ i κ : ℕ, (if φ.det = 0 then 3 else 2) = i ∧ aux_sym_8905 φ = r ^ (3 * κ) ∧ 4 - i = κ ∧
      (κ = 1 ∧ φ.det = 0 ∨ κ = 2 ∧ φ.det ≠ 0) := by
    unfold aux_sym_8905
    split_ifs with z
    exacts [⟨_, 1, rfl, aux_sym_5381 _ _ (by norm_num), rfl, .inl ⟨rfl, z⟩⟩, ⟨_, 2, rfl, aux_sym_5381 _ _ (by norm_num), rfl, .inr ⟨rfl, z⟩⟩]
  rw [hi] at c
  rw [hκ, aux_sym_5381 1 _ (by norm_num), pow_one]
  have aux_sym_4323 : ∀ (y n : ℕ) (ε : ℝ), 1 ≤ n → n ^ 4 ≤ y → y ≤ p ^ κ → (∀ U ∈ W, 1 + aux_sym_199 i y (aux_sym_192 B 1 U) τ τ' ≤ n * ε) →
      AuxNs2555 τ τ' {M | M.det ≠ 0 ∧ AuxStruct196 φ (B⁻¹ * M)} ε := fun y n ε a1 a2 a3 aux_sym_6438 =>
    ⟨i, y, n, W.image (aux_sym_192 B 1), a1, a2, aux_sym_10199 ▸ a3, Finset.card_image_le.trans (by omega),
      Finset.forall_mem_image.2 fun U u => ⟨of_det_lem_22 d d1 (c U u).1, aux_sym_6438 U u⟩, fun M m =>
        (k _ (aux_sym_9439 _ m.1) m.2).1.elim fun U u => ⟨_, Finset.mem_image_of_mem _ u.1, on M ▸ (aux_iff_lem_1137 d d1).2 u.2⟩⟩
  obtain ⟨n, n1, aux_sym_6544, aux_sym_1186⟩ := aux_decl_311 (one_le_pow₀ r1 (n := 3 * κ))
  have gen : ∀ t : ℝ, 0 ≤ t → (∀ U ∈ W, aux_sym_199 i (p ^ κ) (aux_sym_192 B 1 U) τ τ' ≤ 24 + 12 * (r ^ (3 * κ) * t)) →
      AuxNs2555 τ τ' {M | M.det ≠ 0 ∧ AuxStruct196 φ (B⁻¹ * M)} (50 / r ^ (3 * κ) + 24 * t) := fun t t1 m =>
    aux_sym_4323 _ n _ n1 (by
      have := pow_le_pow_left₀ (by positivity) aux_sym_6544 4
      rw [← pow_mul, show 3 * κ * 4 = 12 * κ by ring, pow_mul, ← hr] at this
      exact_mod_cast this) le_rfl fun U u => by
      have : 25 ≤ n * (50 / r ^ (3 * κ)) := by rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
      linarith [m U u, mul_le_mul_of_nonneg_right aux_sym_1186 t1]
  rcases h with h | ⟨pr, h⟩
  · exact (gen 0 le_rfl fun U u => by simp [aux_eq_zero_lem_125 h]).mono (fun M m => ⟨m.1, m.2.1⟩) (by simp [h X])
  have D1 : (1 : ℝ) ≤ X.det := by exact_mod_cast h.1
  have aux_sym_4960 : √((p ^ κ : ℕ) : ℝ) = r ^ (6 * κ) := by
    rw [Nat.cast_pow, hr, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; ring
  have aux_sym_2765 := fun U : Sub p => aux_le_lem_9002 (i := i) (y := p ^ κ) (U := aux_sym_192 B 1 U) cm pr h (Nat.one_le_pow _ _ (by omega)) (aux_sym_10199 ▸ le_rfl)
  rw [aux_sym_4960] at aux_sym_2765
  simp only [aux_sym_10199, Nat.cast_pow, div_self (show (p : ℝ) ^ κ ≠ 0 by positivity), one_mul] at aux_sym_2765
  rw [on (aux_sym_27 p X), hr] at aux_sym_2765
  simp only [aux_iff_lem_1137 d d1, iff_of_det_lem_2 d d1] at aux_sym_2765
  replace aux_sym_2765 : ∀ U : Sub p, aux_sym_199 i (p ^ κ) (aux_sym_192 B 1 U) τ τ' ≤ 12 + (if B⁻¹ * aux_sym_27 p X ∈ U then 6 / √(X.det / r ^ (6 * κ))
      else 0) + if AuxNs2332 U (B⁻¹ * aux_sym_27 p X) then 6 / √(X.det * r ^ (6 * κ) / (r ^ 12) ^ 2) else 0 :=
    fun U => by convert aux_sym_2765 U
  have aux_sym_9684 : ¬(p : ℤ) ∣ X.det → (aux_sym_27 p X).det ≠ 0 := fun z => aux_sym_615 p X ▸ mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z
  have aux_sym_7644 : (p : ℤ) ∣ X.det → r ^ 12 ≤ X.det := fun z => by rw [← hr]; exact_mod_cast Int.le_of_dvd h.1 z
  have rk : r ^ (6 * κ) ≤ r ^ 12 := pow_le_pow_right₀ r1 (by omega)
  by_cases ty : AuxNs414 φ (B⁻¹ * aux_sym_27 p X) X.det
  swap
  · refine (gen 0 le_rfl fun U u => (aux_sym_2765 U).trans ?_).mono (fun M m => ⟨m.1, m.2.1⟩) (by simp [ty])
    by_cases z : (p : ℤ) ∣ X.det
    · have := aux_le_lem_2107 (t := X.det / r ^ (6 * κ)) one_pos (by
        rw [one_pow, mul_one, le_div_iff₀ (by positivity)]; linarith [aux_sym_7644 z]) (B⁻¹ * aux_sym_27 p X ∈ U)
      by_cases aux_sym_9551 : AuxNs2332 U (B⁻¹ * aux_sym_27 p X)
      · have := aux_le_lem_2107 (t := X.det * r ^ (6 * κ) / (r ^ 12) ^ 2) one_pos (by
          rw [one_pow, mul_one, le_div_iff₀ (by positivity), one_mul]
          rcases aux_sym_7502 with ⟨-, e⟩ | ⟨rfl, -⟩
          · have : (p : ℝ) ^ 2 ≤ X.det := by
              exact_mod_cast Int.le_of_dvd h.1 (by_contra fun w => ty (.inr ⟨e, z, w, (c U u).2.2 e _ aux_sym_9551⟩))
            exact (hr ▸ this).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ r1))
          · exact sq (r ^ 12) ▸ mul_le_mul_of_nonneg_right (aux_sym_7644 z) (by positivity)) (AuxNs2332 U (B⁻¹ * aux_sym_27 p X))
        linarith
      · rw [if_neg aux_sym_9551]; linarith
    · have := not_or.1 fun w => ty (.inl ⟨z, (c U u).2.1 _ (aux_sym_9439 _ (aux_sym_9684 z)) w⟩)
      rw [if_neg this.1, if_neg this.2]; norm_num
  rw [if_pos ⟨h, ty⟩]
  have aux_sym_1348 := congrArg (Int.cast (R := ℝ)) (ty.det h.1)
  have aux_sym_6713 : (0 : ℝ) < aux_sym_92 p X := Nat.cast_pos.2 (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 h.1.ne'))
  obtain ⟨s, hs, s0, s1⟩ : ∃ s : ℝ, (aux_sym_92 p X : ℝ) ^ (-1 / 4 : ℝ) = s ∧ 0 < s ∧ aux_sym_92 p X * s ^ 4 = 1 := ⟨_, rfl, by positivity, by
    rw [← rpow_natCast, ← rpow_mul aux_sym_6713.le]; norm_num [rpow_neg_one, aux_sym_6713.ne']⟩
  rw [hs]
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_ite, Nat.cast_one, hr] at aux_sym_1348
  generalize (aux_sym_92 p X : ℝ) = m at aux_sym_1348 aux_sym_6713 s1
  have aux_sym_6612 : 0 < r := by linarith
  rcases le_total (r * s) 1 with l | l
  · refine (gen (s ^ 2) (by positivity) fun U u => (aux_sym_2765 U).trans ?_).mono (fun M m => ⟨m.1, m.2.1⟩) (by
      rw [add_le_add_iff_left, div_mul_eq_mul_div, le_div_iff₀ aux_sym_6612]; nlinarith)
    have a0 : 0 < r ^ (3 * κ) * s ^ 2 := by positivity
    have := aux_le_lem_2107 (t := X.det / r ^ (6 * κ)) a0 (by
      rw [show X.det / r ^ (6 * κ) * (r ^ (3 * κ) * s ^ 2) ^ 2 = X.det * s ^ 4 by field_simp; ring, aux_sym_1348, mul_assoc, s1]
      split_ifs <;> simp [one_le_pow₀ r1]) (B⁻¹ * aux_sym_27 p X ∈ U)
    by_cases aux_sym_9551 : AuxNs2332 U (B⁻¹ * aux_sym_27 p X)
    · have := aux_le_lem_2107 (t := X.det * r ^ (6 * κ) / (r ^ 12) ^ 2) a0 (by
        rcases aux_sym_7502 with ⟨rfl, e⟩ | ⟨rfl, e⟩
        · rw [aux_sym_1348, if_pos (by_contra fun z => aux_sym_9439 _ (aux_sym_9684 z) (((c U u).2.2 e _ aux_sym_9551).elim fun t w => by simp [w, e])), ← s1]
          exact le_of_eq (by field_simp; ring)
        · rw [aux_sym_1348, if_neg (ty.resolve_right fun w => e w.1).1, one_mul, ← s1]
          exact le_of_eq (by field_simp; ring)) (AuxNs2332 U (B⁻¹ * aux_sym_27 p X))
      linarith
    · rw [if_neg aux_sym_9551]; linarith
  obtain ⟨n, n1, aux_sym_6544, aux_sym_1186⟩ := aux_decl_311 (one_le_pow₀ r1 (n := 2))
  have aux_sym_9071 : (n : ℝ) ^ 4 ≤ r ^ 8 := (pow_le_pow_left₀ (by positivity) aux_sym_6544 4).trans_eq (by ring)
  have aux_sym_9878 : n ^ 4 ≤ p := by exact_mod_cast (aux_sym_9071.trans (pow_le_pow_right₀ r1 (by norm_num))).trans_eq hr.symm
  have h_step_50395 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have aux_sym_7584 : √((n ^ 4 : ℕ) : ℝ) = n ^ 2 := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; push_cast; ring
  have fin : (25 : ℝ) ≤ n * (50 / r ^ (3 * κ) + 50 / r * s) := by
    have : 25 ≤ n * (50 / r * s) := by
      rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ aux_sym_6612]
      nlinarith [mul_le_mul_of_nonneg_right aux_sym_1186 s0.le]
    exact this.trans (by gcongr; exact le_add_of_nonneg_left (by positivity))
  have aux_sym_6223 : (n : ℝ) ^ 6 ≤ r ^ 12 := (pow_le_pow_left₀ (by positivity) aux_sym_6544 6).trans_eq (by ring)
  have aux_sym_9551 : ∀ (j : ℕ) (c : Prop), r ^ 12 * (p : ℝ) ^ 2 ≤ X.det * (p ^ j) ^ 2 →
      ((n ^ 4 : ℕ) : ℝ) / p ^ j * (if c then 6 / √(X.det * n ^ 2 / p ^ 2) else 0) ≤ 6 := fun j c w =>
    (mul_le_mul_of_nonneg_left (aux_le_lem_2107 (a := p ^ j / n ^ 4) (by positivity) (by
      rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
      calc (p : ℝ) ^ 2 * (n ^ 4) ^ 2 = n ^ 6 * p ^ 2 * n ^ 2 := by ring
        _ ≤ (X.det : ℝ) * (p ^ j) ^ 2 * n ^ 2 := by gcongr ?_ * _; exact le_trans (by gcongr) w
        _ = _ := by ring) c) (by positivity)).trans_eq (by push_cast; field_simp)
  rcases ty with ⟨z, nm⟩ | ⟨e, z, -⟩
  · have x := aux_sym_9684 z
    refine ⟨2, n ^ 4, n, V.image (aux_sym_192 (aux_sym_27 p X) 1), n1, le_rfl, aux_sym_9878.trans (Nat.le_self_pow (by omega) p),
      Finset.card_image_le.trans b, Finset.forall_mem_image.2 fun U u => ⟨of_det_lem_22 x d1 (f U u).1, ?_⟩, fun M m => ?_⟩
    · have := aux_le_lem_9002 (i := 2) (y := n ^ 4) (U := aux_sym_192 (aux_sym_27 p X) 1 U) cm pr h (Nat.one_le_pow _ _ n1)
        (aux_sym_9878.trans (Nat.le_self_pow (by omega) p))
      rw [if_neg fun w => (f U u).2 ((aux_iff_lem_1137 x d1).1 (by rwa [mul_one, mul_one])), aux_sym_7584] at this
      linarith [aux_sym_9551 (4 - 2) (AuxNs2332 (aux_sym_192 (aux_sym_27 p X) 1 U) (aux_sym_27 p X)) (by
        rw [← hr]; exact le_trans (by rw [← pow_succ', ← pow_mul]; exact pow_le_pow_right₀ p1 (by norm_num))
          (le_mul_of_one_le_left (by positivity) D1))]
    · obtain ⟨U, u, w⟩ := (k _ (by simp [matrix_eq_lem_332, det_adjugate, x, m.1]) (AuxStruct196.aux_lem_287 (k := (B⁻¹).det) (by simp [d]) (by
        have := (nm.aux_decl_76 n0 (aux_sym_9439 _ x)).mul m.2.1
        rwa [adjugate_mul_distrib, mul_assoc, ← mul_assoc _ B⁻¹, adjugate_mul, smul_one_mul, mul_smul_comm,
          ← matrix_eq_lem_332] at this))).2 (m.2.2 h z).1 (m.2.2 h z).2
      refine ⟨_, Finset.mem_image_of_mem _ u, (Submodule.smul_mem_iff _ x).1 ?_⟩
      have := (aux_iff_lem_1137 x d1).2 w
      rwa [mul_one, ← mul_assoc, matrix_eq_lem_332, mul_adjugate, smul_one_mul] at this
  · obtain rfl : κ = 1 := (aux_sym_7502.resolve_right (·.2 e)).1
    refine (aux_sym_4323 _ n _ n1 le_rfl (by rwa [pow_one]) fun U u => ?_).mono (fun M m => ⟨m.1, m.2.1⟩) le_rfl
    have := aux_le_lem_9002 (i := i) (y := n ^ 4) (U := aux_sym_192 B 1 U) cm pr h (Nat.one_le_pow _ _ n1) (by rwa [aux_sym_10199, pow_one])
    rw [aux_sym_7584, aux_sym_10199] at this
    linarith [aux_sym_9551 1 (AuxNs2332 (aux_sym_192 B 1 U) (aux_sym_27 p X)) (by rw [pow_one]; gcongr; exact aux_sym_7644 z),
      aux_le_lem_2107 (t := X.det / n ^ 2) one_pos (by
        rw [one_pow, mul_one, one_le_div (by positivity)]
        exact (pow_le_pow_right₀ h_step_50395 (by norm_num)).trans (aux_sym_6223.trans (aux_sym_7644 z))) (aux_sym_27 p X ∈ aux_sym_192 B 1 U)]

end AuxNs3512.H
