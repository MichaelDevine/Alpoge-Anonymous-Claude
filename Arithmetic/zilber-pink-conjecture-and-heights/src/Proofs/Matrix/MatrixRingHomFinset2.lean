import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
import Proofs.Matrix.MatrixDetIdealEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5168
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
variable {n l p N : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {g g' u G' Γ : aux_sym_5046 n A} {Z x : aux_sym_3583 n A}
variable (H μ) in
def aux_sym_8744 (g : aux_sym_5046 n A) : aux_sym_5046 n A := of fun i j => if H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ then g i j else 0
variable (H μ) in
def AuxStruct114 (g : aux_sym_5046 n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ → g i j = 0
theorem aux_iff_lem_952 : AuxNs6441 H (-μ) g ↔ ∀ i j, H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ → g i j = 0 := by simp only [AuxNs6441, dotProduct_neg, neg_lt_neg_iff]
theorem aux_lem_5703 (a : AuxNs6441 H (-μ) g) (b : AuxNs6441 H (-μ) g') : aux_sym_8744 H μ (g * g') = aux_sym_8744 H μ g * aux_sym_8744 H μ g' := by
  ext i j
  rw [aux_iff_lem_952] at a b
  simp only [aux_sym_8744, of_apply, Matrix.mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy (H.wt m ⬝ᵥ μ) (H.wt i ⬝ᵥ μ) with c | c | c
    · simp [a i m c]
    · rw [if_pos c.symm, if_pos (c.trans h)]
    · simp [b m j (h ▸ c)]
  · exact (Finset.sum_eq_zero fun m _ => by
      split_ifs with c d
      exacts [absurd (c.trans d) h, mul_zero _, zero_mul _, zero_mul _]).symm
theorem AuxStruct114.eq (a : AuxStruct114 H μ g) : aux_sym_8744 H μ g = g := Matrix.ext fun i j => by
  rw [aux_sym_8744, of_apply]; split_ifs with h
  exacts [rfl, (a i j h).symm]
theorem AuxStruct114.lo (a : AuxStruct114 H μ g) : AuxNs6441 H (-μ) g := aux_iff_lem_952.2 fun i j h => a i j h.ne'
theorem aux_lem_21118 : AuxStruct114 H μ (aux_sym_8744 H μ g) := fun _ _ h => if_neg h
theorem aux_lem_15447 (d : Fin n → A) : AuxStruct114 H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h (e ▸ rfl)
theorem aux_lem_30019 : aux_sym_8744 H μ (g.map φ) = (aux_sym_8744 H μ g).map φ := Matrix.ext fun i j => by simp [aux_sym_8744, apply_ite φ]
theorem aux_iff_lem_517 : AuxStruct114 H μ g ↔ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ aux_sym_5566.aux_sym_1389 ⊤ μ := forall₂_congr fun i j =>
  not_imp_comm.trans (imp_congr_right fun _ => by
    rw [← sub_eq_zero, ← sub_dotProduct]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
theorem AuxStruct114.aux_sym_2935 (a : AuxStruct114 H μ g) : Commute g (aux_sym_2935 p H μ A) := Matrix.ext fun i j => by
  rw [aux_sym_4504.aux_sym_2935, mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
  · rw [c]
  · rw [a i j c, mul_zero, mul_zero]
theorem aux_eq_lem_13584 {s : ℕ} (h : ∀ i, x i ≠ 0 → H.wt i ⬝ᵥ μ + s = 1) : (aux_sym_2935 p H μ A ^ N) *ᵥ x = (p : A) ^ (s * N) • x := funext fun i => by
  rw [aux_sym_2935, diagonal_pow, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, pow_mul]
  by_cases c : x i = 0
  · rw [c, mul_zero, mul_zero]
  · rw [show (1 - H.wt i ⬝ᵥ μ).toNat = s by have := h i c; omega]
variable (E : aux_sym_6424.AuxStruct77 H μ A)
include E
omit E in
theorem aux_lem_1198 (z : AuxNs1402 H μ ⊤ Z) : AuxNs6441 H (-μ) (ex H Z) ∧ aux_sym_8744 H μ (ex H Z) = 1 := by
  have a := aux_sym_6424.AuxStruct77.lo z
  have b := a.mul (U := {s | s ⬝ᵥ μ = -2}) a fun s (c : _ = _) t (d : _ = _) => by rw [Set.mem_setOf, add_dotProduct, c, d]; rfl
  have q : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : aux_sym_5046 n A) i j := fun i j h => by
    rw [ex, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, pow_two,
      not_not.1 (mt (a i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)),
      not_not.1 (mt (b i j) (by rw [Set.mem_setOf, sub_dotProduct]; omega)), smul_zero, add_zero, add_zero]
  refine ⟨aux_iff_lem_952.2 fun i j h => (q i j h.le).trans (one_apply_ne fun e => h.ne (e ▸ rfl)), Matrix.ext fun i j => ?_⟩
  rw [aux_sym_8744, of_apply]; split_ifs with h
  exacts [q i j h.ge, (one_apply_ne fun e : i = j => h (e ▸ rfl)).symm]
variable (r : IsRegular (p : A))
include r
theorem aux_decl_979 (N : ℕ) : ∀ g, auxDef_3608 H ⊤ g → AuxNs6441 H (-μ) g → ∃ g', auxDef_3608 H ⊤ g' ∧ aux_sym_2935 p H μ A ^ N * g = g' * aux_sym_2935 p H μ A ^ N := by
  induction N with
  | zero => exact fun g a _ => ⟨g, a, by simp⟩
  | succ N ih =>
    intro g a b
    have e := E.aux_sym_191.aux_eq_lem_3176 (p := p) b
    obtain ⟨g', c, d⟩ := ih _ (E.aux_sym_191.aux_lem_28637 r a e) (aux_iff_lem_1697.2 (aux_lem_16939 (aux_iff_lem_1697.1 b)))
    have f : aux_sym_2935 p H μ A * g = aux_sym_76 p H (-μ) g * aux_sym_2935 p H μ A := aux_eq_lem_12856 (r.pow 2) (by
      have h := E.aux_eq_lem_639 (p := p)
      have h' := (aux_lem_15447 _).aux_sym_2935.eq.trans h
      rw [← mul_one (_ * g), ← mul_smul_comm, ← h', ← one_mul (aux_sym_76 p H (-μ) g * _), ← smul_mul_assoc, ← h, mul_assoc, mul_assoc,
        ← mul_assoc g, ← mul_assoc (aux_sym_2935 p H (-μ) A), ← e]
      rfl)
    exact ⟨g', c, by rw [pow_succ, mul_assoc, f, ← mul_assoc, d, mul_assoc]⟩
theorem aux_eq_lem_16637 (a : auxDef_3608 H ⊤ g) (b : AuxNs6441 H (-μ) g) (N : ℕ) : ∃ k, auxDef_3608 H ⊤ k ∧ aux_decl_495 φ (aux_sym_2935 p H μ A * g) N = k * aux_sym_2935 p H μ A ^ N := by
  induction N with
  | zero => exact ⟨1, aux_lem_28096, by simp [aux_decl_495]⟩
  | succ N ih =>
    obtain ⟨k, c, d⟩ := ih
    obtain ⟨g', e, f⟩ := aux_decl_979 E r (N + 1) g a b
    exact ⟨_, aux_lem_31527 (of_ring_hom_lem_48 c φ) e, by
      rw [aux_decl_495, d, Matrix.map_mul, Matrix.map_pow, eq_of_ring_hom_lem_222, mul_assoc, ← mul_assoc _ _ g, ← pow_succ, f, mul_assoc]⟩
theorem split (a : aux_sym_10408 p H ⊤ N Γ) (b : AuxNs6441 H (-μ) Γ) : aux_sym_10408 p H (aux_sym_5566.aux_sym_1389 ⊤ μ) N (aux_sym_8744 H μ Γ) ∧
    ∃ k, auxDef_3608 H ⊤ k ∧ aux_sym_2935 p H μ A ^ N * Γ = k * (aux_sym_2935 p H μ A ^ N * aux_sym_8744 H μ Γ) := by
  have y := E.aux_lem_31126 r a b
  generalize hY : Γ *ᵥ E.h - (p : A) ^ N • E.h = Y at y
  have y' : AuxNs1402 H μ ⊤ (-Y) := fun i h => y i (neg_ne_zero.1 h)
  have d : ∀ N, aux_sym_10408 p H ⊤ N (aux_sym_2935 p H μ A ^ N) := fun N => by
    induction N with
    | zero => exact aux_lem_9638 aux_lem_28096
    | succ N ih => exact pow_succ (aux_sym_2935 p H μ A) N ▸ aux_lem_9223 ih (E.aux_lem_18806 ⟨1, aux_lem_28096, (mul_one _).symm⟩)
  have dg : AuxStruct114 H μ (aux_sym_2935 p H μ A ^ N) := by rw [aux_sym_2935, diagonal_pow]; exact aux_lem_15447 _
  have t := (aux_lem_9223 (aux_lem_9638 (p := p) (E.aux_lem_4144 y')) (aux_lem_9223 (d N) a)).1
  have t1 := t E.h
  rw [← mulVec_mulVec, ← mulVec_mulVec, eq_add_of_sub_eq hY, mulVec_add, mulVec_smul, aux_eq_lem_13584 (s := 2) fun i h => by rw [(y i h).1]; rfl,
    aux_eq_lem_13584 (s := 1) fun i h => by rw [show H.wt i = 0 from E.aux_lem_11758 i h, zero_dotProduct]; rfl, smul_smul, ← pow_add, one_mul, two_mul,
    ← smul_add, mulVec_smul, mulVec_add, E.aux_lem_1198 y' y, E.aux_eq_lem_10024 y', add_comm E.h, add_neg_cancel_left, L.aux_sym_8511, smul_mul_assoc,
    zero_add, E.aux_eq_lem_6403] at t1
  have t2 : AuxStruct114 H μ (ex H (-Y) * (aux_sym_2935 p H μ A ^ N * Γ)) := fun i j h => by
    have := congrFun (congrFun (aux_eq_lem_12856 (r.pow _) t1) i) j
    rw [aux_sym_6867, mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul, ← Int.cast_sub] at this
    refine (isUnit_of_dvd_unit ?_ E.aux_sym_843).mul_right_eq_zero.1 this
    have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
    have : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ ∣ 6 := by
      generalize hz : H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = z
      obtain rfl | rfl | rfl | rfl : z = -2 ∨ z = -1 ∨ z = 1 ∨ z = 2 := by omega
      all_goals decide
    exact_mod_cast Int.cast_dvd_cast (α := A) _ _ this
  have aux_sym_9222 := t2.eq
  rw [aux_lem_5703 (aux_lem_1198 y').1 (aux_sym_3805 dg.lo b), aux_lem_5703 dg.lo b, (aux_lem_1198 y').2, one_mul, dg.eq] at aux_sym_9222
  obtain ⟨Γ', e⟩ := a.2.1
  have aux_sym_5923 := isRegular_of_isLeftRegular_det (aux_sym_5810 r a).left
  have s : AuxStruct114 H μ ((p : A) ^ (2 * N) • (1 : aux_sym_5046 n A)) := by rw [smul_one_eq_diagonal]; exact aux_lem_15447 _
  have b' : AuxNs6441 H (-μ) Γ' := of_det_lem_7 b (aux_sym_5810 r a) (by
    rw [show Γ' * Γ = (p : A) ^ (2 * N) • 1 from aux_sym_5923.left (by
      dsimp only; rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])]
    exact s.lo)
  refine ⟨⟨fun x => (isRegular_of_isLeftRegular_det (aux_sym_5810 r (d N)).left).left (aux_eq_lem_12856 (r.pow N) ?_),
    ⟨aux_sym_8744 H μ Γ', by rw [← aux_lem_5703 b b', e, s.eq]⟩, aux_iff_lem_517.1 aux_lem_21118⟩, _, E.aux_lem_4144 y, by
      rw [aux_sym_9222, ← mul_assoc, mul_eq_one_comm.1 (E.aux_eq_lem_14751 y), one_mul]⟩
  have := t x
  rw [← aux_sym_9222, ← mulVec_mulVec, ← mul_assoc (ad _ _ _), ← (d N).1, zero_add, pow_add, mul_smul, mul_assoc, smul_mul_assoc, mul_assoc] at this
  dsimp only
  rw [mul_smul_comm, this]
omit r in
theorem aux_sym_27 (P : AuxNs4262 p A) (z : AuxNs1402 H μ ⊤ Z) (hu : auxDef_3608 H (aux_sym_5566.aux_sym_1389 ⊤ μ) u) (h : IsUnit (aux_decl_814 H μ G'))
    (q : Pair p H μ ⊤ φ N (aux_sym_2935 p H μ A * ex H Z * u) G' Γ) : ∃ Γ₀ w k, aux_sym_10408 p H (aux_sym_5566.aux_sym_1389 ⊤ μ) N Γ₀ ∧ Γ₀.map φ * u = w * Γ₀ ∧
      auxDef_3608 H ⊤ k ∧ aux_sym_7757 φ (aux_sym_2935 p H μ A * ex H Z * u) Γ N = k * (Γ₀ * aux_sym_2935 p H μ A ^ N) := by
  rw [mul_assoc] at q ⊢
  obtain ⟨k, g, aux_sym_5336, -, g1, g2, c⟩ := E.aux_sym_156 P φ q.wn.2 h
  have u1 := aux_iff_lem_517.2 hu.2
  have c1 := aux_sym_828 q.aux_sym_1126 c
  have aux_sym_3389 := aux_sym_3805 (aux_lem_1198 z).1 u1.lo
  have b := E.aux_decl_171 P g1 aux_sym_3389 g2 c1 (det_lem_27 (aux_lem_31527 (E.aux_lem_4144 z) ⟨hu.1, fun _ _ _ => trivial⟩))
  obtain ⟨a, k', aux_sym_5555, e⟩ := split E P.1 (N := N) (by simpa using aux_lem_9223 (aux_lem_9638 (p := p) aux_sym_5336) q.up) b
  obtain ⟨k'', aux_sym_3657, e'⟩ := aux_eq_lem_16637 (φ := φ) E P.1 g1 g2 N
  have dg : AuxStruct114 H μ (aux_sym_2935 p H μ A) := aux_lem_15447 _
  have c2 := congrArg (aux_sym_8744 H μ) c1
  rw [aux_lem_5703 (aux_sym_3805 dg.lo g2) b, aux_lem_5703 dg.lo g2, aux_lem_5703 (aux_decl_667 b φ) (aux_sym_3805 dg.lo aux_sym_3389), aux_lem_5703 dg.lo aux_sym_3389, aux_lem_5703 (aux_lem_1198 z).1 u1.lo,
    (aux_lem_1198 z).2, one_mul, dg.eq, u1.eq, ← mul_assoc (aux_sym_8744 H μ _), aux_lem_21118.aux_sym_2935.eq, aux_lem_30019, mul_assoc, mul_assoc] at c2
  have aux_sym_9236 := of_ring_hom_lem_48 aux_sym_5336 (φ ^ N : A →+* A)
  refine ⟨_, _, _, a, (aux_eq_lem_12943 P.1 c2).symm, aux_lem_31527 (aux_lem_28887 aux_sym_9236) (aux_lem_31527 aux_sym_3657 aux_sym_5555), ?_⟩
  rw [(aux_lem_21118.aux_sym_2935.pow_right N).eq, mul_assoc, mul_assoc, ← e, ← mul_assoc k'', ← e', ring_hom_eq_lem_82 c1, Matrix.map_mul, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (det_lem_27 aux_sym_9236), aux_sym_7757]
end aux_sym_6671.AuxNs5168
