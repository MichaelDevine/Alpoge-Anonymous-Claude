import Proofs.Matrix.MatrixIdealLocalRing13
import Proofs.Matrix.MatrixDetTraceNeZero11

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5566
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_5566
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (AuxNs1249 aux_sym_87 auxDef_3015)
variable {N l R : ℕ} {H : AuxNs4060 N l}

theorem aux_lem_7301 {K : Type} [Field K] {w : auxDef_3015 l} {g g' : aux_sym_5046 N K} (s : aux_sym_9970 H w g g') (δ : AuxNs1249 H K) {r : Fin N → Fin N}
    (e : ∀ a, H.wt (r a) = w (H.wt a)) : AuxStruct196 H H r g' :=
  have m := s.mon.aux_decl_130 s.inv
  have i : g' * g = 1 := mul_eq_one_comm.1 s.inv
  ⟨δ, s.hm.aux_decl_130 s.inv, fun a p =>
    have z : H.wt (r a) ≠ 0 := fun z => p (w.map_eq_zero_iff.1 ((e a).symm.trans z))
    have c := m.aux_sym_139 z (i := a) (by rw [e, w.symm_apply_apply])
    ⟨z, let ⟨b, f⟩ := aux_sym_10.aux_ne_zero_lem_562 i (r a); not_not.1 (mt (c b) f) ▸ f, c, fun j f => m a j fun u =>
      f (H.one _ _ (by rw [e, u, w.apply_symm_apply]) z).symm⟩,
  fun a j p q => m a j fun u => q (w.symm.map_eq_zero_iff.1 (u.symm.trans p)), fun a k p => by
    have := congrFun₂ i a a
    rwa [mul_apply, Finset.sum_eq_single_of_mem (r a) (Finset.mem_univ _) fun c _ u => by rw [s.mon.aux_sym_139 (by simp [p]) (e a) c u, mul_zero],
      s.aux_sym_2804 _ a k p (e a), mul_one, one_apply_eq] at this⟩
theorem aux_eq_lem_13442 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : auxDef_3015 l} (d : ∀ b, ∃ a, H.wt a = w (H.wt b)) (c : ℕ) (e : aux_sym_6157 R 6 ≤ c) : ∃ δ δ' : aux_sym_5046 N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : aux_sym_5046 N k, aux_sym_9970 H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → aux_sym_9970 H w (aux_sym_43 r δ) (aux_sym_43 r δ') := by
  choose r hr using d
  obtain ⟨D', δ', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := den σ s s h r
  have aux_sym_1902 : 5 * R + 9 ≤ R ^ 5 := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 5))
  obtain ⟨D, hD⟩ : ∃ D, D = (aux_sym_9261 H.L ℤ).det * D' := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (aux_sym_9261 H.L ℤ).adjugate * (δ'ᵀ * aux_sym_9261 H.L ℤ) := ⟨_, rfl⟩
  have a1 : aux_sym_7419 R (2 * R ^ 5) D := hD ▸ ((det_lem_48 h s.1 s.aux_sym_9261).mul aux_sym_8407).le h
  have a2 : ∀ a b, aux_sym_7419 R (2 * R ^ 5) (δ a b) := fun a b => hδ ▸ (aux_lem_16979 s.1 (fun i j => by
    rw [adjugate_apply]
    refine det_lem_48 (d := 4) h s.1 fun a b => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [aux_lem_20130 h, aux_lem_21789, s.aux_sym_9261 a b]) (aux_lem_16979 (A := δ'ᵀ) s.1 (fun i j => aux_sym_6691 j i) s.aux_sym_9261) a b).le h
  replace aux_sym_8407 : aux_sym_7419 R (2 * R ^ 5) D' := aux_sym_8407.le h
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (aux_lem_24504 σ s h ((aux_le_lem_3308 h (by omega)).trans e) k u).2.1
  obtain ⟨aux_sym_10146, aux_sym_10046⟩ := aux_sym_5404 k g' (aux_lem_7301 q γ hr)
  have c1 : (D : k) ≠ 0 := by rw [hD, Int.cast_mul, ← det_eq_lem_81]; exact mul_ne_zero γ.aux_sym_9261.ne_zero aux_sym_10146
  have c2 : δ.map (Int.cast : ℤ → k) = (D : k) • g := by
    have t : g'ᵀ * aux_sym_9261 H.L k = aux_sym_9261 H.L k * g := by
      conv_lhs => rw [← q.hm.aux_sym_9261 q.inv, ← mul_assoc, ← mul_assoc, ← transpose_mul, q.inv, transpose_one, one_mul]
    change (Int.castRingHom k).mapMatrix δ = _
    rw [hδ, hD, map_mul, map_mul, RingHom.map_adjugate, show (Int.castRingHom k).mapMatrix (aux_sym_9261 H.L ℤ) = aux_sym_9261 H.L k from
      Matrix.ext fun _ _ => by simp [aux_sym_9261], show (Int.castRingHom k).mapMatrix δ'ᵀ = (D' : k) • g'ᵀ from congrArg transpose aux_sym_10046,
      smul_mul_assoc, t, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, Int.cast_mul, det_eq_lem_81, mul_comm]
  have aux_sym_5882 : 4 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, aux_sym_7419 R (4 * R ^ 5 + 8) x → aux_sym_7419 R (4 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (aux_sym_9398 u o (((a.aux_sym_60 h b).aux_sym_8248 h aux_sym_5882).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, aux_sym_7419 R (2 * R ^ 5) D → (D : k) ≠ 0 → ∀ δ : aux_sym_5046 N ℤ, ∃ y : A, y * D = 1 ∧ aux_sym_43 x (((c.factorial : ℤ) / D) • δ) = aux_sym_43 y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.aux_sym_8248 h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [aux_sym_43, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, aux_sym_2778, y2⟩ := i D a1 c1 δ
  obtain ⟨y', h_step_28263, aux_sym_9215⟩ := i D' aux_sym_8407 aux_sym_10146 δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ aux_sym_10046
  rw [y2, aux_sym_9215]
  refine ⟨Matrix.ext fun a b => ?_, aux_lem_1673 fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((aux_lem_16979 s.1 a2 aux_sym_6691 a b).le h) (((a1.mul aux_sym_8407).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [aux_lem_20130 h, aux_lem_21789])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [aux_sym_43, aux_sym_43, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, aux_sym_2778, h_step_28263, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (aux_lem_16979 s.1 a2 (s.c j) a b)).le h) ((aux_lem_16979 (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => sum_lem_37 (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [aux_sym_7816] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [aux_sym_7816]
    simp only [aux_sym_43, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, aux_sym_2778, one_mul]
  · simp [aux_sym_43, z ((a2 a b).le h) aux_lem_21789 (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [aux_sym_43, z ((a2 a b).le h) (a1.le h) (by rw [en, q.aux_sym_2804 a b j p f, mul_one])] using aux_sym_2778
theorem aux_le_lem_6938 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) : ∃ c ≤ aux_sym_6157 R 7, 0 < c ∧ ∀ (A : Type) [CommRing A], IsUnit (c.factorial : A) →
    aux_sym_8465 H A ∧ AuxNs1249 H A ∧ aux_sym_1905 H A ∧ aux_sym_4373 H A := ⟨_, le_rfl, Nat.pow_pos (by omega), fun A _ u =>
  let ⟨a, b, c⟩ := aux_lem_24504 σ s h (aux_le_lem_3308 h (by omega)) A u
  ⟨a, b, c, fun k i φ _ t t' q => let ⟨_, _, e⟩ := aux_eq_lem_13442 σ s h (aux_eq_lem_7985 q.mon q.inv) _ (aux_le_lem_3308 h (by omega : 6 ≤ 7))
    ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, t, t', q⟩ A _ u.exists_right_inv.choose_spec⟩⟩⟩

end aux_sym_4729.aux_sym_5566
