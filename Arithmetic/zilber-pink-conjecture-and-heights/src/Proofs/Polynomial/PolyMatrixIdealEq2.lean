import Proofs.Matrix.MatrixLinearMapLocalRingMem6
import Proofs.Galois.GaloisIntermediateFieldNumberField55
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open AuxNs2424 (auxDef_8242 AuxNs6111)
variable {ν μ : Fin l → ℤ} {Λ : AuxStruct24 l} {g g' : aux_sym_5046 n R} {A : Subring R} {ϖ : Rˣ}

theorem aux_eq_lem_9752 (ν) (ϖ : Rˣ) : H.aux_sym_9569 (-ν) ϖ * H.aux_sym_9569 ν ϖ = 1 := mul_eq_one_comm.1 (aux_sym_10.aux_eq_lem_1721 ν ϖ)
theorem aux_iff_lem_405 : auxDef_8242 H Λ A ϖ ν g ↔ g ∈ G H Λ A ∧ ∃ y ∈ G H Λ A, g * H.aux_sym_9569 ν ϖ = H.aux_sym_9569 ν ϖ * y := and_congr_right fun _ =>
  ⟨fun h => ⟨_, h, by rw [← mul_assoc, ← mul_assoc, aux_sym_10.aux_eq_lem_1721, one_mul]⟩, fun ⟨y, a, b⟩ => by rwa [mul_assoc, b, ← mul_assoc, aux_eq_lem_9752, one_mul]⟩
variable (H Λ A ϖ ν) in
def AuxNs6851 : Submonoid (aux_sym_5046 n R) where
  carrier := {g | auxDef_8242 H Λ A ϖ ν g}
  one_mem' := aux_iff_lem_405.2 ⟨one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := fun a b => let ⟨a1, _, a2, a3⟩ := aux_iff_lem_405.1 a; let ⟨aux_sym_8407, _, aux_sym_6691, aux_sym_5404⟩ := aux_iff_lem_405.1 b
    aux_iff_lem_405.2 ⟨mul_mem a1 aux_sym_8407, _, mul_mem a2 aux_sym_6691, by rw [mul_assoc, aux_sym_5404, ← mul_assoc, a3, mul_assoc]⟩
theorem aux_mem_lem_2770 {i} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) (hb : (ϖ ^ (-(H.wt i ⬝ᵥ ν)) : Rˣ) * a ∈ A) :
    x H i a ∈ AuxNs6851 H ν Λ A ϖ := ⟨aux_mem_lem_2281 hi h ha, by rw [aux_eq_lem_6558, mul_assoc, aux_eq_lem_9752, mul_one, dotProduct_neg]; exact aux_mem_lem_2281 hi h hb⟩
theorem aux_le_lem_7036 : G H (aux_sym_1389 Λ ν) A ≤ AuxNs6851 H ν Λ A ϖ := fun _ h =>
  aux_iff_lem_405.2 ⟨aux_lem_12449 inf_le_left h, _, aux_lem_12449 inf_le_left h, aux_sym_10.aux_eq_lem_6796 h (fun _ a => a.2) ϖ⟩
theorem aux_le_lem_2775 (h : ϖ.1 ∈ A) {ρ} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ -ν) : aux_sym_10408 H Λ A ρ ≤ AuxNs6851 H ν Λ A ϖ :=
  aux_sym_2393 fun i a b _ c => aux_mem_lem_2770 a b.1 c (mul_mem (aux_sym_10.aux_mem_lem_2558 h (dotProduct_neg (H.wt i) ν ▸ r i b.2)) c)
theorem AuxStruct77.aux_eq_lem_9640 (γ : AuxStruct77 H R) (h : g ∈ AuxNs6851 H ν Λ A ϖ) : ∃ g' ∈ AuxNs6851 H ν Λ A ϖ, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨a1, y, a2, a3⟩ := aux_iff_lem_405.1 h
  obtain ⟨g', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := γ.aux_lem_3476 a1
  obtain ⟨y', c1, c2, -⟩ := γ.aux_lem_3476 a2
  exact ⟨g', aux_iff_lem_405.2 ⟨aux_sym_8407, y', c1, by rw [← mul_one (g' * _), ← c2, mul_assoc, ← mul_assoc _ y, ← a3, mul_assoc, ← mul_assoc, aux_sym_5404, one_mul]⟩, aux_sym_6691, aux_sym_5404⟩
theorem aux_sym_8465.aux_sym_8017 [IsLocalRing A] (γ : aux_sym_8465 H A) (δ : AuxNs1249 H A) (h : ϖ.1 ∈ A) (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A)
    (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : AuxNs6111 H Λ A ϖ μ g) :
    ∃ μ', aux_sym_8668 H Λ μ μ' ∧ ∃ k ∈ AuxNs6851 H ν Λ A ϖ, ∃ k' ∈ G H Λ A, g = k * H.aux_sym_9569 μ' ϖ * k' := by
  obtain ⟨_, aux_sym_5270, k', aux_sym_5555, rfl⟩ := hg
  obtain ⟨k, aux_sym_5336, rfl⟩ := aux_sym_10.aux_lem_1765 γ.two aux_sym_5270
  obtain ⟨ρ, r1, r2, -⟩ := γ.aux_sym_8325.refine (-ν)
  obtain ⟨η, e1, e2, -⟩ := γ.aux_sym_8325.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, aux_sym_7098⟩, y, aux_sym_2778, v, v1, y2, rfl⟩ := γ.local_ring_eq_lem_17 δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) aux_sym_5336
  obtain ⟨μ', hμ⟩ := aux_sym_10.aux_decl_343 w μ
  obtain ⟨-, z, aux_sym_7014, aux_sym_619⟩ := aux_iff_lem_405.1 (mul_mem (Submonoid.mem_comap.1 (γ.aux_decl_255 δ (IsLocalRing.residue A) (M := (AuxNs6851 H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (aux_sym_1708 A.subtype γ.two i c ▸ aux_mem_lem_2770 a b c.2 (by
      have := mul_mem (aux_sym_10.aux_mem_lem_2558 h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => aux_le_lem_7036 (aux_sym_10.aux_sym_5801 γ.two (aux_lem_7219 a))) aux_sym_2778 y2)) (aux_le_lem_2775 h e2 (aux_sym_10.aux_mem_lem_1301 γ.two v1)))
  refine ⟨μ', ⟨_, aux_sym_7098, hμ⟩, _, aux_le_lem_2775 h r2 (aux_sym_10.aux_mem_lem_1301 γ.two u1), _, mul_mem (mul_mem (aux_sym_10.aux_sym_5801 γ.two s1) aux_sym_7014) aux_sym_5555, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), aux_sym_619, ← mul_assoc, mul_assoc _ _ (H.aux_sym_9569 μ ϖ),
    (of_ring_hom_lem_12 A.subtype s2).aux_sym_9569 hμ]
  simp only [mul_assoc]

theorem AuxNs149.le {c c' : ℕ} (h : AuxNs149 c' A) (e : c ≤ c') : AuxNs149 c A := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial e
  exact ⟨b * d, mul_mem h1 (natCast_mem A d), by rw [← h2, hd]; push_cast; ring⟩
theorem aux_lem_3510 (aux_sym_1814 : auxDef_11512) : AuxNs2424.auxDef_3104 := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.aux_sym_9587
  obtain ⟨c', -, h2⟩ := aux_sym_1814 n l H σ
  refine ⟨c + c', by omega, fun Λ F _ O ϖ aux_sym_3308 ok μ ν b m aux_sym_3055 aux_sym_2416 => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.aux_sym_303
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, AuxNs6111 H Λ O.toSubring ϖ ν (H.aux_sym_9569 ν' ϖ) → aux_sym_8668 H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, AuxNs6111 H Λ O.toSubring ϖ ν g → ∃ η, aux_sym_8668 H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        AuxNs6111 H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, aux_sym_5336, k', aux_sym_5555, rfl⟩
      obtain ⟨η, a, d⟩ := σ.aux_sym_94 Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.eq_of_subring_lem_8 a
      obtain ⟨s', aux_sym_7098, aux_sym_9858, -⟩ := γ'.aux_lem_3476 s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, aux_sym_10.aux_lt_lem_574 q z⟩, _, mul_mem aux_sym_5336 s1, _,
        mul_mem aux_sym_7098 aux_sym_5555, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, aux_sym_9858, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.aux_sym_9569 ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ aux_sym_3308 (ok.le le_add_self) _ (aux_lem_7219 (aux_sym_10.subring_mem_lem_12 ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := aux_sym_3308
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.aux_sym_8017 (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, aux_sym_6438⟩ := nb (-ν) _ aux_sym_2416
  have aux_sym_5270 : H.aux_sym_9569 ν ϖ * k * H.aux_sym_9569 (-ν) ϖ ∈ AuxNs6851 H ν Λ O.toSubring ϖ :=
    aux_iff_lem_405.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, aux_eq_lem_9752, mul_one]⟩
  obtain ⟨r, r1, r2, aux_sym_1252⟩ := γ'.aux_eq_lem_9640 aux_sym_5270
  have aux_sym_6135 : r * b * H.aux_sym_9569 ν ϖ = H.aux_sym_9569 (ν + μ') ϖ * y := by
    rw [← aux_lem_19528, ← one_mul (_ * y), ← aux_sym_1252, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.aux_sym_9569 (-ν) ϖ), ← mul_assoc (H.aux_sym_9569 (-ν) ϖ),
      aux_eq_lem_9752, one_mul, mul_assoc _ k, ← mul_assoc k, ← aux_sym_6438, ← mul_assoc (H.aux_sym_9569 ν ϖ), ← mul_assoc (H.aux_sym_9569 ν ϖ), aux_sym_10.aux_eq_lem_1721, one_mul]
  obtain ⟨μ'', aux_sym_8407, t, aux_sym_6691, z, aux_sym_5404, aux_sym_9087⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, aux_sym_5336, k', aux_sym_5555, rfl⟩ := aux_sym_3055
    exact ⟨_, mul_mem r1.1 aux_sym_5336, k', aux_sym_5555, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ AuxNs6851 H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.aux_sym_9569 η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.aux_sym_9569 ν ϖ = H.aux_sym_9569 (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.aux_eq_lem_9640 p
    obtain ⟨-, y', aux_sym_2778, y2⟩ := aux_iff_lem_405.1 t1
    refine ⟨_, mul_mem aux_sym_2778 a3, ?_⟩
    rw [sub_eq_neg_add, ← aux_lem_19528, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← aux_sym_6135, e]
    simp only [← mul_assoc t', ← mul_assoc (H.aux_sym_9569 (-η) ϖ), t2, aux_eq_lem_9752, one_mul]
  obtain ⟨y', aux_sym_2778, y2⟩ := q aux_sym_6691 aux_sym_9087
  obtain ⟨y'', h_step_28263, aux_sym_9215, -⟩ := γ'.aux_lem_3476 aux_sym_2778
  obtain ⟨s, s1, s2⟩ := γ.eq_of_subring_lem_8 (σ.aux_lem_16919 (Λ := Λ) (ν := ν + μ') (σ.aux_lem_26785 (p := (· ≤ 1)) a1.symm m1) (σ.aux_lem_26785 (p := (· ≤ 1)) aux_sym_8407.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, aux_sym_5404, y'', h_step_28263, by rw [y2, mul_assoc, aux_sym_9215, mul_one]⟩))
  obtain ⟨s', aux_sym_7098, aux_sym_9858, -⟩ := γ'.aux_lem_3476 (aux_lem_12449 inf_le_left s1)
  have aux_sym_7089 : r * b = t * s * H.aux_sym_9569 μ' ϖ * (s' * z) := by rw [aux_sym_9087, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, aux_sym_9858, one_mul]
  have aux_sym_4226 := mul_mem aux_sym_6691 (aux_le_lem_7036 s1)
  exact ⟨μ', _, _, _, γ.eq_of_subring_lem_8 a1, aux_sym_5270, aux_sym_4226, aux_iff_lem_405.2 ⟨mul_mem aux_sym_7098 aux_sym_5404, by simpa only [add_sub_cancel_right] using q aux_sym_4226 aux_sym_7089⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← aux_sym_7089, ← mul_assoc, r2, one_mul]⟩

open Polynomial in
theorem aux_lem_14305 (aux_sym_6037 : listProdDef_5) : AuxNs2424.polyRingHomEvalDef_5 := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.aux_sym_9587
  obtain ⟨c', -, h2⟩ := aux_sym_6037 n l H σ
  refine ⟨c + 2 * c', by omega, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have aux_sym_8863 : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : aux_sym_5046 n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ AuxNs6851 H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, aux_le_lem_7036 (aux_lem_7219 ?_)⟩
    exact (aux_sym_10381 fun ν u a b => Submonoid.mem_comap.2 (aux_sym_10593 C ν u ▸ aux_mem_lem_1549 ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, aux_sym_838, aux_sym_2364⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, aux_sym_1708 _ t2, aux_sym_6691]; simp [mul_assoc], by rw [map_mul, aux_sym_1708 _ t2, aux_sym_5404]; simp [aux_eq_lem_213],
      mul_mem (aux_mem_lem_2770 p1 p2 (mul_mem (cm _ aux_sym_838) aux_sym_8863) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ aux_sym_2364) aux_sym_8863)) aux_sym_9087⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : aux_sym_5046 n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, aux_sym_7816, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := aux_sym_8407 a j
    rw [List.length_cons]; omega

end aux_sym_6671.aux_sym_5566
