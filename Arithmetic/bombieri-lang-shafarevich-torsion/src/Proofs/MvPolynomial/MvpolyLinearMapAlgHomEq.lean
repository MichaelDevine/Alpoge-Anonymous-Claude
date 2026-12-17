import Proofs.Measure.MeasureIntegrableIntegral
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace aux_sym_4033.aux_sym_8701
namespace AuxNs249
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {U U' V V' W W' : Module.End ℂ S}

theorem aux_lem_361 (h : AuxStruct17 U V) (h' : AuxStruct17 U V') : V = V' :=
  LinearMap.ext fun v => ext_inner_left ℂ fun u => (h u v).symm.trans (h' u v)

theorem add (h : AuxStruct17 U U') (h' : AuxStruct17 V V') : AuxStruct17 (U + V) (U' + V') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h, h']

theorem aux_sym_60 (h : AuxStruct17 U U') (h' : AuxStruct17 V V') : AuxStruct17 (U - V) (U' - V') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h, h']

theorem smul (a : ℂ) (h : AuxStruct17 U U') : AuxStruct17 (a • U) (starRingEnd ℂ a • U') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h]

theorem mul (h : AuxStruct17 U U') (h' : AuxStruct17 V V') : AuxStruct17 (U * V) (V' * U') := fun u v => (h (V u) v).trans (h' u (U' v))

theorem aux_sym_1028 (h : AuxStruct17 U U') (h' : AuxStruct17 V V') (h'' : AuxStruct17 W W') (e : U * V - V * U = W) : V' * U' - U' * V' = W' :=
  aux_lem_361 (e ▸ aux_sym_60 (mul h h') (mul h' h)) h''

theorem aux_lem_290 (h : AuxStruct17 U U') (h' : AuxStruct17 V V') (c : Commute U V) : Commute U' V' :=
  aux_lem_361 (mul h' h) (c.eq ▸ mul h h')

theorem aux_sym_1914 (h : AuxStruct17 U U') (u : S) : ((‖U u‖ ^ 2 : ℝ) : ℂ) = ⟪u, (U' * U) u⟫_ℂ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U u)).symm.trans (h u (U u))

theorem aux_lem_415 (h : AuxStruct17 U U') (c : Commute U U') (u : S) : ‖U' u‖ = ‖U u‖ := by
  have e := aux_sym_1914 h.symm u
  rw [c.eq, ← aux_sym_1914 h u, Complex.ofReal_inj] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

theorem aux_decl_365 (h : AuxStruct17 U U') (e : U * U' + U' * U = 1) (u : S) : ‖U u‖ ≤ ‖u‖ ∧ ‖U' u‖ ≤ ‖u‖ := by
  have a : ‖U' u‖ ^ 2 + ‖U u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_add, aux_sym_1914 h u, aux_sym_1914 h.symm u, ← inner_add_right, ← LinearMap.add_apply, e, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U' u‖]) (norm_nonneg u) |>.2, abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U u‖]) (norm_nonneg u) |>.2⟩

theorem aux_sym_1508 (m : aux_sym_7951 n →ₐ[ℂ] Module.End ℂ S) (i : Fin n) (h : ∀ j, U * m (X j) - m (X j) * U = if i = j then 1 else 0) (g : aux_sym_7951 n) :
    U * m g - m g * U = m (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, algHom_C, Algebra.commutes, sub_self]
  | add p q hp hq => rw [map_add, map_add, map_add, ← hp, ← hq]; noncomm_ring
  | mul_X p j hp =>
    have e : m (pderiv i (X j)) = U * m (X j) - m (X j) * U := by
      rw [h]
      split_ifs with q
      · rw [q, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (Ne.symm q), map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, ← hp, e]
    noncomm_ring

theorem aux_sym_1126 (m : aux_sym_7951 n →ₐ[ℂ] Module.End ℂ S) (h : ∀ j, Commute U (m (X j))) (g : aux_sym_7951 n) : Commute U (m g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [algHom_C]; exact (Algebra.commutes a U).symm
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul_right (h j)
end AuxNs249

open AuxNs249 in
theorem aux_lem_28200 : AuxNs263 := by
  intro n S _ _ M
  have ad := M.alg.adj
  have aux_sym_9440 := M.aux_sym_9170
  have aux_sym_8942 : ∀ i j, Commute (M.c (.inl i)) (M.c' (.inr j)) := fun i j => sub_eq_zero.1 ((M.alg.fld_115 _ _).trans (by simp))
  have aux_sym_1168 : ∀ i j, Commute (M.c (.inr i)) (M.c' (.inl j)) := fun i j => sub_eq_zero.1 ((M.alg.fld_115 _ _).trans (by simp))
  have aux_sym_5243 : ∀ i j, M.c (.inl i) * M.c' (.inl j) - M.c' (.inl j) * M.c (.inl i) = if i = j then 1 else 0 := fun i j => (M.alg.fld_115 _ _).trans (by simp)
  have rr : ∀ i j, M.c (.inr j) * M.c' (.inr i) - M.c' (.inr i) * M.c (.inr j) = if i = j then 1 else 0 := fun i j => (M.alg.fld_115 _ _).trans (by simp [eq_comm])
  have pa : ∀ i, AuxStruct17 (M.p i) (M.p' i) := fun i => by
    have := smul (1 / 2 : ℂ) (aux_sym_60 (ad (.inl i)) (ad (.inr i)).symm)
    rwa [map_div₀, map_one, map_ofNat] at this
  have mm : ∀ g h, Commute (M.m g) (M.m h) := fun g h => (Commute.all g h).map M.m
  have c1 : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) := fun i => aux_sym_1508 M.m i fun j => by
    rw [M.fld_1794, ← aux_sym_5243, mul_add, add_mul, (M.alg.comm _ _).eq]
    abel
  have c2 : ∀ i g, Commute (M.c (.inr i)) (M.m g) := fun i => aux_sym_1126 M.m fun j => M.fld_1794 j ▸ (aux_sym_1168 i j).add_right (M.alg.comm _ _)
  have aux_sym_10146 : ∀ i g, Commute (M.c' (.inl i)) (M.m g) := fun i => aux_sym_1126 M.m fun j => M.fld_1794 j ▸ (M.alg.comm' _ _).add_right (aux_sym_1168 j i).symm
  have aux_sym_10046 : ∀ i g, M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g) := fun i g => by
    rw [← aux_sym_1508 (U := -M.c' (.inr i)) M.m i (fun j => by
      rw [M.fld_1794, ← rr, neg_mul, mul_neg, mul_add, add_mul, (M.alg.comm' _ _).eq]
      abel) g]
    noncomm_ring
  have d1 := fun i g => aux_sym_1028 (aux_sym_9440 g) (ad (.inr i)).symm (aux_sym_9440 _) (aux_sym_10046 i g)
  have aux_sym_5663 := fun i g => aux_sym_1028 (ad (.inl i)) (aux_sym_9440 g) (aux_sym_9440 _) (c1 i g)
  have aux_sym_1112 : ∀ g h, Commute (M.m g) (M.m' h) := fun g h => (aux_sym_1126 M.m (fun j => sub_eq_zero.1 (by
    rw [M.fld_1794, ← sub_self (M.m' (pderiv j h))]
    nth_rw 1 [← aux_sym_5663 j h]
    rw [← d1 j h]
    noncomm_ring)) g).symm
  have p1 : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) := fun i g => by
    have e : (M.c (.inl i) - M.c' (.inr i)) * M.m g - M.m g * (M.c (.inl i) - M.c' (.inr i)) = M.m (pderiv i g) + M.m (pderiv i g) := by
      nth_rw 1 [← c1 i g]
      rw [← aux_sym_10046 i g]
      noncomm_ring
    rw [AuxNs400.p, smul_mul_assoc, mul_smul_comm, ← smul_sub, e, smul_add, ← add_smul, add_halves, one_smul]
  have p2 : ∀ i g, Commute (M.p' i) (M.m g) := fun i g => ((aux_sym_10146 i g).sub_left (c2 i g)).smul_left _
  have aux_sym_1323 : ∀ i j, Commute (M.p i) (M.p j) := fun i j =>
    ((((M.alg.comm _ _).sub_right (aux_sym_8942 i j)).sub_left ((aux_sym_8942 j i).symm.sub_right (M.alg.comm' _ _))).smul_left _).smul_right _
  have aux_sym_1492 : ∀ i j, Commute (M.p i) (M.p' j) := fun i j => by
    have e : Commute (M.c (.inl i) - M.c' (.inr i)) (M.c' (.inl j) - M.c (.inr j)) := sub_eq_zero.1 (by
      rw [← sub_eq_zero.2 ((aux_sym_5243 i j).trans (rr i j).symm), mul_sub, sub_mul, sub_mul, mul_sub, sub_mul, sub_mul, (M.alg.comm (.inl i) (.inr j)).eq, (M.alg.comm' (.inr i) (.inl j)).eq]
      abel)
    exact (e.smul_left _).smul_right _
  have e1 : ∀ s g, Commute (M.e s) (M.m g) := fun s => aux_sym_1126 M.m fun j => M.fld_1794 j ▸ (M.aux_sym_4538 s _).2.1.add_right (M.aux_sym_4538 s _).1
  have aux_sym_7858 : ∀ s g, Commute (M.e' s) (M.m g) := fun s => aux_sym_1126 M.m fun j => M.fld_1794 j ▸ (M.aux_sym_4538 s _).2.2.2.add_right (M.aux_sym_4538 s _).2.2.1
  exact
    { fld_1593 := pa
      add' := fun g h => aux_lem_361 (aux_sym_9440 _) (map_add M.m g h ▸ add (aux_sym_9440 g) (aux_sym_9440 h))
      aux_sym_7795 := fun a g => aux_lem_361 (aux_sym_9440 _) (map_smul M.m a g ▸ smul a (aux_sym_9440 g))
      mul' := fun g h => aux_lem_361 (aux_sym_9440 _) (by rw [mul_comm g, map_mul]; exact mul (aux_sym_9440 h) (aux_sym_9440 g))
      one' := aux_lem_361 (aux_sym_9440 _) (by rw [map_one]; exact fun _ _ => rfl)
      X' := fun i => aux_lem_361 (aux_sym_9440 _) (M.fld_1794 i ▸ add (ad _).symm (ad _))
      mm := fun g h => ⟨mm g h, aux_sym_1112 g h, aux_lem_290 (aux_sym_9440 g) (aux_sym_9440 h) (mm g h)⟩
      cm := fun i g => ⟨c1 i g, c2 i g, aux_sym_10146 i g, aux_sym_10046 i g⟩
      aux_sym_8320 := fun i g => ⟨d1 i g, aux_lem_290 (ad _).symm (aux_sym_9440 g) (aux_sym_10146 i g), aux_lem_290 (ad _) (aux_sym_9440 g) (c2 i g), aux_sym_5663 i g⟩
      pm := fun i g => ⟨p1 i g, p2 i g, aux_lem_290 (pa i).symm (aux_sym_9440 g) (p2 i g), aux_sym_1028 (pa i) (aux_sym_9440 g) (aux_sym_9440 _) (p1 i g)⟩
      pp := fun i j => ⟨aux_sym_1323 i j, aux_sym_1492 i j, aux_lem_290 (pa i) (pa j) (aux_sym_1323 i j)⟩
      em := fun s g => ⟨e1 s g, aux_lem_290 (M.aux_sym_1814.adj s).symm (aux_sym_9440 g) (aux_sym_7858 s g), aux_sym_7858 s g, aux_lem_290 (M.aux_sym_1814.adj s) (aux_sym_9440 g) (e1 s g)⟩
      aux_sym_2 := fun s i => ⟨((M.aux_sym_4538 s _).1.sub_right (M.aux_sym_4538 s _).2.1).smul_right _, ((M.aux_sym_4538 s _).2.1.sub_right (M.aux_sym_4538 s _).1).smul_right _,
        ((M.aux_sym_4538 s _).2.2.1.sub_right (M.aux_sym_4538 s _).2.2.2).smul_right _, ((M.aux_sym_4538 s _).2.2.2.sub_right (M.aux_sym_4538 s _).2.2.1).smul_right _⟩
      enorm := fun s => aux_decl_365 (M.aux_sym_1814.adj s) ((M.aux_sym_1814.aux_sym_1814 s s).trans (by simp))
      aux_sym_10002 := fun g => aux_lem_415 (aux_sym_9440 g) (aux_sym_1112 g g)
      aux_sym_1470 := fun i => aux_lem_415 (pa i) (aux_sym_1492 i i) }

end aux_sym_4033.aux_sym_8701
