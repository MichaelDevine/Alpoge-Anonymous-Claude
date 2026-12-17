import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe58

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594.I
open Matrix Complex aux_sym_2832.aux_sym_7288
open aux_sym_2859 (aux_sym_165 aux_sym_529 aux_sym_53 aux_sym_1065 aux_sym_4578 auxDef_13887 aux_sym_8482)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} {g r : ℕ}

theorem aux_sym_8549 (a1 : aux_sym_2859.AuxNs76) (aux_sym_1912 : aux_sym_2859.aux_sym_5345) : matrixDef_173 := fun ι _ _ E J θ g T ⟨s, _, q⟩ P => by
  by_contra! h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 T.ne
  have k : ∀ y, aux_sym_1065 E y θ ≠ 0 := fun y e => hb (by simpa [aux_sym_1065, aux_ne_zero_lem_412] using congrFun e (b - y))
  refine (aux_sym_1912 ι E J _ _ ((a1 ι E J).2.1 P θ T.aux_sym_5811) ((a1 ι E J).2.1 (-P) θ T.aux_sym_5811) fun x => ?_).elim (k _) (k _)
  have := q (x + P) (-(x + -P)) b (-b)
  rw [show (1 / 2 : ℝ) • (x + P + -(x + -P) + b + -b) = P by module, T.even, T.even] at this
  simp only [aux_sym_1065, h, mul_zero, zero_mul, Finset.sum_const_zero] at this
  rw [aux_sym_1065, aux_sym_1065, mul_mul_mul_comm, (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (pow_ne_zero _ two_ne_zero))).resolve_right hb)).resolve_right hb, mul_zero]

theorem aux_lem_16944 (T : aux_sym_4578 E J θ) (y p : ι → ℝ) : aux_sym_1065 E (-y) θ (-p) = aux_sym_1065 E y θ p := by
  rw [aux_sym_1065, aux_sym_1065, ← neg_add, T.even, aux_sym_165, mulVec_neg, neg_dotProduct_neg, aux_sym_165]

def aux_sym_10153 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (x : (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ)) : ℂ := aux_sym_1065 E x.1 θ x.2.1 * exp (x.2.2 ⬝ᵥ S *ᵥ x.2.2)

theorem aux_sym_4782 (T : aux_sym_4578 E J θ) (Q : auxDef_13887 g E θ) (S : Matrix (Fin r) (Fin r) ℂ) : ∃ s : (ι → Fin 2) → ℂ,
    (∀ h, s h ^ 4 = 1) ∧ ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
      2 ^ g * (aux_sym_10153 E θ S a * aux_sym_10153 E θ S b * aux_sym_10153 E θ S c * aux_sym_10153 E θ S d) = ∑ h, s h * aux_sym_2859.aux_sym_2758 (aux_sym_165 E (aux_sym_8482 h) y.1) *
        (aux_sym_10153 E θ S (a + y + (aux_sym_8482 h, 0)) * aux_sym_10153 E θ S (b + y + (aux_sym_8482 h, 0)) * aux_sym_10153 E θ S (c + y + (aux_sym_8482 h, 0)) *
          aux_sym_10153 E θ S (d + y + (aux_sym_8482 h, 0))) := by
  obtain ⟨s, s1, q⟩ := Q
  have : ∀ h, ∃ z : ℂ, z ^ 4 = 1 ∧ ∀ p, aux_sym_1065 E (aux_sym_8482 h) θ (-p) = z * aux_sym_1065 E (aux_sym_8482 h) θ p := fun h => by
    obtain ⟨z, aux_sym_7014, e⟩ := aux_lem_7705 T two_pos (fun i => -((h i : ℕ) : ℤ)) fun i => ((h i : ℕ) : ℤ)
    rw [show aux_sym_53 2 (fun i => -((h i : ℕ) : ℤ)) = -aux_sym_8482 h from funext fun i => by simp [aux_sym_53, aux_sym_8482, neg_div],
      show aux_sym_53 2 _ = aux_sym_8482 h from funext fun i => by simp [aux_sym_53, aux_sym_8482]; ring] at e
    exact ⟨z, aux_sym_7014, fun p => by rw [← aux_lem_16944 T, neg_neg, e]; rfl⟩
  choose z aux_sym_7014 aux_sym_619 using this
  refine ⟨fun h => s h * z h ^ 3, fun h => by
    rw [mul_pow, pow_right_comm, aux_sym_7014]; obtain e | e := s1 h <;> norm_num [e], ?_⟩
  rintro ⟨fa, pa, aux_sym_9440⟩ ⟨fb, pb, aux_sym_9404⟩ ⟨aux_sym_3081, pc, aux_sym_9701⟩ d ⟨aux_sym_10730, aux_sym_10818, my⟩ e
  obtain rfl : d = (-(fa + fb + aux_sym_3081 + aux_sym_10730 + aux_sym_10730), -(pa + pb + pc + aux_sym_10818 + aux_sym_10818), -(aux_sym_9440 + aux_sym_9404 + aux_sym_9701 + my + my)) := by
    rw [two_zsmul, add_right_comm, ← add_assoc] at e
    exact eq_neg_of_add_eq_zero_right e
  clear e
  obtain ⟨fd, h1⟩ : ∃ x, x = -(fa + fb + aux_sym_3081 + aux_sym_10730 + aux_sym_10730) := ⟨_, rfl⟩
  obtain ⟨pd, h2⟩ : ∃ x, x = -(pa + pb + pc + aux_sym_10818 + aux_sym_10818) := ⟨_, rfl⟩
  have := q (pa + fa) (-(pb + fb)) (-(pc + aux_sym_3081)) (-(pd + fd))
  rw [T.even, T.even, T.even,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) + -(pc + aux_sym_3081) + -(pd + fd)) = pa + aux_sym_10818 + (fa + aux_sym_10730) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) - -(pc + aux_sym_3081) - -(pd + fd)) = -(pb + aux_sym_10818 + (fb + aux_sym_10730)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) + -(pc + aux_sym_3081) - -(pd + fd)) = -(pc + aux_sym_10818 + (aux_sym_3081 + aux_sym_10730)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) - -(pc + aux_sym_3081) + -(pd + fd)) = -(pd + aux_sym_10818 + (fd + aux_sym_10730)) by
      rw [h1, h2]; module] at this
  simp only [aux_sym_619] at this
  simp only [aux_sym_10153, Prod.mk_add_mk, add_zero, ← h1, ← h2, aux_sym_1065, aux_sym_2859.aux_sym_2758, add_assoc (_ + aux_sym_10818),
    show ∀ a b x : ℂ, exp a * x * exp b = exp (a + b) * x from fun a b x => by rw [exp_add]; ring] at this ⊢
  rw [show ∀ x a b c d a' b' c' d' : ℂ, x * (a * a' * (b * b') * (c * c') * (d * d')) =
    a * b * c * d * (x * (a' * b' * c' * d')) by intros; ring, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show ∀ x s z a b c d a' b' c' d' : ℂ, x * (s * (a * a' * (z * (b * b')) * (z * (c * c')) * (z * (d * d')))) =
    x * a * b * c * d * (s * z ^ 3 * (a' * b' * c' * d')) by intros; ring,
    show ∀ x s a b c d a' b' c' d' : ℂ, s * x * (a * a' * (b * b') * (c * c') * (d * d')) =
    x * a * b * c * d * (s * (a' * b' * c' * d')) by intros; ring]
  simp only [← exp_add, h1, h2, aux_sym_165, mulVec_add, mulVec_neg, dotProduct_add, add_dotProduct, dotProduct_neg,
    neg_dotProduct]
  congr 2
  push_cast
  ring

theorem aux_lem_504 {Γ α : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t b} (p : AuxNs5604 ν t) {f : α → ℂ}
    (h : ∀ i, ν (f i) ≤ b) (s : Finset α) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ', mul_assoc]
    exact (p.2 _ _).trans (mul_le_mul' le_rfl (max_le ((h i).trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' p.1 _))) ih))

theorem aux_sym_4960 : auxDef_5618 := fun ι _ _ E J θ g H n r v S c₀ T Q nz H0 n0 h0 Γ _ ν t p => by
  intro ψ
  obtain ⟨s, s1, q⟩ := aux_sym_4782 T Q S
  have aux_sym_3759 : 0 < 4 * H * n := by positivity
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  let em : (ι → ℤ) × (Fin r → ℤ) →+ (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ) := AddMonoidHom.mk'
    (fun a => (aux_sym_53 (4 * H * n) a.1, v *ᵥ aux_sym_529 a.2, fun j => (a.2 j : ℂ))) fun a b => Prod.ext (aux_eq_lem_16499 _ _ _) (Prod.ext
      ((congrArg (v *ᵥ ·) (funext fun j => Int.cast_add _ _)).trans (mulVec_add v (aux_sym_529 a.2) (aux_sym_529 b.2))) (funext fun j => Int.cast_add _ _))
  have aux_sym_7167 : ∀ m, em ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) = (aux_sym_53 (4 * H) m, 0) := fun m =>
    Prod.ext ((congrArg (aux_sym_53 · (n • m)) (mul_comm _ n)).trans (aux_eq_lem_14646 n0 _ m)) (Prod.ext ((congrArg (v *ᵥ ·) (funext fun j => by simp [aux_sym_529])).trans
      (mulVec_zero _)) (funext fun j => by simp [em]))
  have aux_sym_4350 : ∀ h : ι → Fin 2, aux_sym_53 (4 * H) ((2 * H : ℤ) • fun i => ((h i : ℕ) : ℤ)) = aux_sym_8482 h := fun h => funext fun i => by
    have : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 H0.ne'
    simp only [aux_sym_53, aux_sym_8482, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have aux_sym_725 : ∀ c : ι → Fin (4 * H), ((fun i => ((n * c i : ℕ) : ℤ), 0) : (ι → ℤ) × (Fin r → ℤ)) =
      (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) fun i => ((c i : ℕ) : ℤ) := fun c =>
    Prod.ext (funext fun i => by simp) (by simp)
  have u1 : ∀ a, aux_decl_79 E θ (4 * H * n) v S a = aux_sym_10153 E θ S (em a) := fun _ => rfl
  have aux_sym_8753 : ∀ a m, ∃ c, ν (aux_decl_79 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)) =
      ν (aux_decl_79 E θ (4 * H * n) v S (a + (fun i => ((n * (c : ι → Fin (4 * H)) i : ℕ) : ℤ), 0))) := fun a m => by
    have aux_sym_1090 : (0 : ℤ) < (4 * H : ℕ) := by positivity
    obtain ⟨z, aux_sym_7014, e⟩ := aux_lem_7705 T aux_sym_3759 (a.1 + n • m) fun i => -(m i / (4 * H : ℕ))
    refine ⟨fun i => ⟨(m i % (4 * H : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ aux_sym_1090.ne')).2
      (Int.emod_lt_of_pos _ aux_sym_1090)⟩, ?_⟩
    simp only [aux_decl_79, AddMonoidHom.smul_apply, AddMonoidHom.inl_apply, Prod.smul_mk, smul_zero, Prod.fst_add,
      Prod.snd_add, e, Pi.smul_apply, smul_eq_mul, map_mul, eq_of_complex_lem_729 ν (by positivity) aux_sym_7014, one_mul]
    congr 4
    ext i
    change a.1 i + n * m i + (4 * H * n : ℕ) * -(m i / (4 * H : ℕ)) = a.1 i + (n * (m i % (4 * H : ℕ)).toNat : ℕ)
    rw [Nat.cast_mul n, Int.toNat_of_nonneg (Int.emod_nonneg _ aux_sym_1090.ne'), Nat.cast_mul _ n, Int.emod_def]
    ring
  have aux_sym_10939 : ∀ c : ι → Fin (4 * H), aux_decl_79 E θ (4 * H * n) v S (0 + (fun i => ((n * c i : ℕ) : ℤ), 0)) =
      aux_decl_224 E θ (4 * H) 0 c := fun c => by rw [zero_add, u1, aux_sym_725, aux_sym_7167]; simp [aux_sym_10153, aux_decl_224]
  have u4 : ∀ a, ∃ m, aux_decl_79 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) ((2 * H : ℤ) • m)) ≠ 0 :=
    fun a => (nz ((em a).2.1 + (em a).1)).elim fun h hh => ⟨_, by
      rw [u1, map_add, aux_sym_7167, aux_sym_4350]
      simpa [aux_sym_10153, aux_sym_1065, aux_ne_zero_lem_412, add_assoc] using hh⟩
  have le : ∀ a m, ν (aux_decl_79 E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) /
      aux_decl_224 E θ (4 * H) 0 c₀) ≤ ψ a := fun a m => by
    obtain ⟨c, e⟩ := aux_sym_8753 a m
    rw [map_div₀, e, ← map_div₀]
    exact aux_le_lem_4264 ν (fun c : ι → Fin (4 * H) => aux_decl_79 E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) /
      aux_decl_224 E θ (4 * H) 0 c₀) c
  refine ⟨⟨⟨one_le_mul_of_one_le_of_one_le (one_le_pow_of_one_le' p.1 _) (one_le_pow_of_one_le'
    ((map_one ν).ge.trans (aux_le_lem_4264 ν ![1, 1 / 2] 0)) _), le_trans (by simp [aux_sym_638, h0]) (aux_le_lem_4264 ν _ (c₀, c₀))⟩,
    fun a => by simp only [u1, map_neg, aux_sym_10153, Prod.fst_neg, Prod.snd_neg, aux_lem_16944 T, mulVec_neg, neg_dotProduct_neg],
    fun a b c d y e => ?_, le, fun a => (aux_lem_15822 ν _ : ∃ c : ι → Fin (4 * H), ψ a = _).elim fun c e => ⟨_, by rw [← aux_sym_725 c]; exact e.symm⟩,
    aux_lem_18451 fun c => aux_sym_10939 c ▸ aux_le_lem_4264 ν (aux_sym_638 _) (c, c₀), fun m => ?_⟩, fun a => (u4 a).elim fun m h =>
      ((zero_lt_iff.2 ((map_ne_zero ν).2 (div_ne_zero h h0))).trans_le (le a _)).ne'⟩
  · have := q (em a) (em b) (em c) (em d) (em y) (by simpa only [map_add, map_zsmul, map_zero] using congrArg em e)
    obtain ⟨h, -, hm⟩ := Finset.exists_max_image Finset.univ (fun h => ν (aux_sym_10153 E θ S (em a + em y + (aux_sym_8482 h, 0)) *
      aux_sym_10153 E θ S (em b + em y + (aux_sym_8482 h, 0)) * aux_sym_10153 E θ S (em c + em y + (aux_sym_8482 h, 0)) *
        aux_sym_10153 E θ S (em d + em y + (aux_sym_8482 h, 0)))) Finset.univ_nonempty
    refine ⟨fun i => ((h i : ℕ) : ℤ), ?_⟩
    simp only [← map_zsmul, u1, map_add, aux_sym_7167, aux_sym_4350, map_div₀, div_mul_div_comm, ← map_mul]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero g two_ne_zero)).2 this, map_mul, mul_right_comm, mul_comm, ← inv_pow,
      map_pow, ← one_div]
    refine mul_le_mul' ((aux_lem_504 p (fun h => ?_) _).trans_eq (congrArg (t ^ · * _) (by simp)))
      (pow_le_pow_left' (aux_le_lem_4264 ν ![1, 1 / 2] 1) g)
    have r1 := aux_sym_2859.D.aux_eq_lem_15002 E one_pos aux_sym_3759 (fun i => ((h i : ℕ) : ℤ)) y.1
    rw [show aux_sym_165 E (aux_sym_53 1 _) _ / 2 = aux_sym_165 E (aux_sym_8482 h) (em y).1 by
      simp [aux_sym_165, aux_sym_53, aux_sym_8482, dotProduct, Finset.sum_div, em, div_mul_eq_mul_div]] at r1
    rw [map_mul, map_mul, eq_of_complex_lem_729 ν four_ne_zero (s1 h), eq_of_complex_lem_729 ν (by positivity) r1, one_mul, one_mul]
    exact hm h (Finset.mem_univ _)
  · obtain ⟨m', h⟩ := u4 ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)
    obtain ⟨c, e⟩ := aux_sym_8753 0 (m + (2 : ℤ) • (H : ℤ) • m')
    rw [← map_add, mul_smul, ← map_ne_zero ν] at h
    rw [zero_add, aux_sym_10939] at e
    refine ⟨(H : ℤ) • m', le_trans ?_ (mul_le_mul' (aux_le_lem_4264 ν _ (c₀, c)) le_rfl)⟩
    rw [aux_sym_638, map_div₀, map_div₀, ← e, div_mul_div_cancel₀ h, div_self ((map_ne_zero ν).2 h0)]

end aux_sym_2832.aux_sym_2594.I
