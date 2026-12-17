import Proofs.NumberField.NumberFieldMvpolyFinrank40
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly43
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero16
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe9
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_9078.aux_sym_3096.aux_sym_787
open MvPolynomial
theorem aux_le_lem_5856 {m C C' a e : ℕ} (he : e ≤ 64) (ha : a ≤ 2 * C + 5) (h : C' ≤ (512 * 64 ^ m * (e * C + 1)) ^ m) :
    a * C' * e + 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ (m + 1) := by
  have p : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 512 * 64 ^ m * (e * C + 1) ≤ 512 * 64 ^ (m + 1) * (C + 1) := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    nlinarith
  have h2 := h.trans (Nat.pow_le_pow_left h1 m)
  have h3 : 320 * (C + 1) + 1 ≤ 512 * 64 ^ (m + 1) * (C + 1) := by rw [pow_succ]; nlinarith
  have h4 : 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ m := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ (512 * 64 ^ (m + 1) * (C + 1))]
  generalize (512 * 64 ^ (m + 1) * (C + 1)) ^ m = V at h2 h4
  have h5 : a * C' * e ≤ 5 * (C + 1) * V * 64 := by gcongr; omega
  nlinarith [Nat.mul_le_mul_left V h3]
theorem aux_lem_8764 (h1 : aux_sym_918) (hS : mvpolyPolyCoeffDef_3) (h0 : auxDef_6) (h4 : aux_sym_9345) : ∃ e : ℕ, e ≤ 64 ∧ ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → AuxNs30 f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (aux_sym_444 : Fin m → L)
      (ev : aux_sym_4464 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → AuxNs400 S' X Z T aux_sym_444 ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), AuxNs400 S (X ^ e) Z T ξ ev N' := by
  have p2 := aux_sym_3620.aux_sym_1315.aux_decl_6.add aux_sym_3620.aux_sym_1315.aux_decl_6
  have pr : aux_sym_3620.aux_sym_1315 _ fun X => aux_sym_638 (X + X) := ((((((aux_sym_3620.aux_sym_1315.const 2).mul p2).mul p2).add p2).add (aux_sym_3620.aux_sym_1315.const 1)).add
    (p2.mul ((p2.mul p2).add p2))).add p2
  obtain ⟨e, e₁, he⟩ := aux_sym_3620.aux_sym_1315.ex <| (pr.add (p2.mul p2)).add ((aux_sym_3620.aux_sym_1315.const 8).mul aux_sym_3620.aux_sym_1315.aux_decl_6)
  refine ⟨e, by rw [e₁]; decide, fun m F _ _ _ S f Y aux_sym_1305 hf hS0 => ?_⟩
  clear e₁ pr
  obtain ⟨c, N₁, Q, aux_sym_3759, hc, nd, aux_sym_5730, lc, hQ, h_step_9477⟩ := aux_sym_4519 h1 hS aux_sym_1305 hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T aux_sym_444 ev N X Z aux_sym_5471 h_step_7287 M => ?_⟩
  have he : aux_sym_638 (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X aux_sym_5471
  refine ⟨by omega, ?_⟩
  have aux_sym_8599 : ∀ i, c i ≤ 2 ^ X := fun i => aux_lem_19769 (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have h_step_5013 : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, aux_sym_6643, aux_sym_3055⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = aux_sym_444 j :=
    ⟨Fin.cons 0 fun j => aux_sym_444 j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have h_step_5294 : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := aux_le_lem_10267 M.le (aux_sym_8599 0)
  have hw : ∀ i, aux_sym_1830 T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [aux_sym_6643, mul_zero]; exact aux_lem_4565) fun j => by
    rw [Nat.cast_mul, mul_assoc, aux_sym_3055]; exact aux_lem_22566 (M.hs j) (Nat.le_add_right _ _)
  have aux_sym_7043 : ∀ i, w i ∈ aux_sym_4464 T := fun i => aux_mem_lem_304 h_step_5294 (hw i).aux_sym_6480
  have aux_sym_3482 : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [aux_sym_6643, aux_sym_290]; field_simp; simp) fun j => by
    have := M.aux_sym_4299 j
    rw [← aux_sym_3055, aux_lem_585 ev (natCast_mem _ _) (aux_sym_7043 _), aux_eq_lem_4] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, aux_sym_9551⟩ := poly_coeff_iff_of_mvpoly_lem w (s := 0) nd lc aux_sym_3759 (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, aux_sym_2003, ht, aux_sym_3879⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aux_sym_8037 _ aux_sym_7043 _) (aux_mem_lem_207 T _)) (by
      have a := h_step_9477 F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [aux_sym_3482] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, aux_lem_585 ev (aux_sym_8037 _ aux_sym_7043 _) (aux_mem_lem_207 T _), aux_sym_10227 ev aux_sym_7043, aux_eq_lem_16560, Polynomial.coeff_map, aeval_eq_of_mvpoly_lem_140]
      ring)
  have hQ' : ∀ k, AuxNs30 (Q.coeff k) (X + X) := fun k => aux_sym_2248 (hQ k) (by omega)
  have hr := aux_lem_31490 h1 h4 M.basis nd (by omega) lc aux_sym_3759 hQ' h_step_5294 hν hw aux_lem_4565 (by simp) ((aux_sym_9551 t).1 ht)
  have hA := aux_le_lem_7480 hν (le_of_mvpoly_lem_169 (lc ▸ hQ' _))
  have aux_sym_2105 : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos h_step_5294 _) (Int.natAbs_pos.2 aux_sym_3759)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA aux_sym_2105
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos h_step_5294 aux_sym_2105, aux_lem_19769 (aux_le_lem_10267 hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (aux_sym_8621 _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact aux_lem_22566 (aux_lem_2519 (Y := aux_sym_638 (X + X) + (X + X) * (X + X) + 4 * X) (aux_lem_22566 (aux_lem_24192 (aux_lem_14170 hA) (hw i)) (by omega))
      (aux_lem_22566 (aux_lem_24192 (aux_lem_14170 (aux_le_lem_10267 hν (aux_sym_8599 i))) hr) (by omega))) (by omega)
  · rw [aux_lem_530 ev (aux_sym_7043 i) (mul_mem (natCast_mem _ _) aux_sym_2003), aux_lem_585 ev (natCast_mem _ _) aux_sym_2003, aux_eq_lem_4, aux_sym_3879, aux_sym_3482]
  · obtain ⟨G, hG, h_step_37178⟩ := M.poly j
    have aux_sym_9368 : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, aux_sym_2248 (aeval_of_mvpoly_lem_72 hG fun i => mvpoly_lem_32 (aux_sym_8599 0) (aux_sym_8599 i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← h_step_37178]
    congr 2
    funext i
    simp [aux_sym_6643, ← aux_sym_3055]
    ring
  · have al : Algebra.IsAlgebraic (AuxNs187 T) L := M.basis.isAlgebraic_field
    have := intermediate_field_lem_11 (K := AuxNs187 T) aux_sym_444
    have h_step_15634 : ∀ i, w i ∈ IntermediateField.adjoin (AuxNs187 T) (Set.range aux_sym_444) :=
      Fin.cases (aux_sym_6643 ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (aux_sym_3055 j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := aux_sym_10494 (K := IntermediateField.adjoin (AuxNs187 T) (Set.range aux_sym_444)) pm.ne_zero (fun k => by
      rw [aux_sym_2659, pc]; exact mul_mem (aux_sym_8037 _ h_step_15634 _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [aux_sym_2659] at r1
    refine ((aux_lem_13426 _).trans r1).mono subset_rfl (aux_lem_3985 (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (AuxNs187 T) (Set.range aux_sym_444))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, h_step_15634 i⟩ : IntermediateField.adjoin (AuxNs187 T) (Set.range aux_sym_444)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))
theorem ring_hom_le_lem_8 (h1 : aux_sym_918) (hS : mvpolyPolyCoeffDef_3) (h0 : auxDef_6) (h4 : aux_sym_9345) : ∀ m C : ℕ, ∃ C' : ℕ, C' ≤ (512 * 64 ^ m * (C + 1)) ^ m ∧
    ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
    2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
      (ev : aux_sym_4464 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ AuxNs400 S X (X ^ C) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := aux_lem_8764 h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, by simp, fun F _ _ _ S P aux_sym_3199 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := aux_sym_7162 h0 S (Z := P ^ C) aux_sym_3199 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', b₁, ih⟩ := ih (e * C)
    have aux_sym_10198 : aux_sym_3620.aux_sym_1315 C fun P => P ^ C := fun _ _ => le_rfl
    obtain ⟨a, e₁, ha⟩ := aux_sym_3620.aux_sym_1315.ex <| (((aux_sym_10198.add (aux_sym_3620.aux_sym_1315.const 2)).mul aux_sym_10198).add aux_sym_10198).add aux_sym_3620.aux_sym_1315.aux_decl_6
    refine ⟨a * C' * e + 1, aux_le_lem_5856 b₀ (by omega) b₁, fun F _ _ _ S P aux_sym_3199 => ?_⟩
    clear e₁ b₁
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := aux_sym_7162 h0 S aux_sym_3199 h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, aux_sym_1305⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ aux_sym_1305 hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P aux_sym_3199
    obtain ⟨r, X, L, _, _, _, T, aux_sym_444, ev, N, aux_sym_5985, aux_sym_4627, aux_sym_8566, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨h_step_11141, ξ, N', M'⟩ := st _ L T aux_sym_444 ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left aux_sym_8566 e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
theorem aux_lem_30515 (h1 : aux_sym_918) (hS : mvpolyPolyCoeffDef_3) (h0 : auxDef_6) (h4 : aux_sym_9345) : ringHomDef_13 := fun m C R₀ hR hm₀ hC₀ =>
  let ⟨C', b, h⟩ := ring_hom_le_lem_8 h1 hS h0 h4 m C
  ⟨C', b.trans (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hm₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hC₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), h⟩
end aux_sym_9078.aux_sym_3096.aux_sym_787
end

section
namespace aux_sym_9078.aux_sym_3096
open Polynomial
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}
theorem aux_lem_31857 (p1 : aux_sym_918) (sh : mvpolyPolyCoeffDef_3) (h3 : aux_sym_5587) (aux_sym_10106 : aux_sym_515) (aux_sym_4688 : ringHomDef_13) : mvpolyRingHomAevalDef_8 := by
  intro m C R₀ hR hm₀ hC₀
  let aux_sym_5055 : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let aux_sym_10569 : ℕ → ℕ := fun X => 8 * (aux_sym_5055 X * aux_sym_5055 X)
  obtain ⟨c, b₀, hc⟩ : ∃ c, c ≤ R₀ ∧ ∀ W, 2 ≤ W → (fun X => 4 * (aux_sym_10569 X * X) + 4 * (X * aux_sym_5055 X) + 4 * aux_sym_5055 X) W ≤ W ^ c := by
    have aux_sym_4166 := aux_sym_3620.aux_sym_1315.aux_decl_6.mul aux_sym_3620.aux_sym_1315.aux_decl_6
    have aux_sym_5053 : aux_sym_3620.aux_sym_1315 _ aux_sym_5055 := (((((aux_sym_4166.add (aux_sym_3620.aux_sym_1315.const 2)).mul aux_sym_4166).add ((aux_sym_3620.aux_sym_1315.aux_decl_6.add (aux_sym_3620.aux_sym_1315.const 1)).mul aux_sym_3620.aux_sym_1315.aux_decl_6)).add aux_sym_4166).add
      aux_sym_3620.aux_sym_1315.aux_decl_6).add (aux_sym_3620.aux_sym_1315.const 3)
    refine ⟨_, ?_, (((aux_sym_3620.aux_sym_1315.const 4).mul (((aux_sym_3620.aux_sym_1315.const 8).mul (aux_sym_5053.mul aux_sym_5053)).mul aux_sym_3620.aux_sym_1315.aux_decl_6)).add ((aux_sym_3620.aux_sym_1315.const 4).mul (aux_sym_3620.aux_sym_1315.aux_decl_6.mul aux_sym_5053))).add
      ((aux_sym_3620.aux_sym_1315.const 4).mul aux_sym_5053)⟩
    exact le_trans (by decide) hR
  obtain ⟨C', b₁, aux_sym_4688⟩ := aux_sym_4688 m (c * (C + 1)) _ (hR.E 1) (aux_sym_3620.aux_sym_8093 1 hm₀) (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 b₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 hC₀)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done))
  rw [aux_sym_3620.aux_eq_lem_9873] at b₁
  refine ⟨C' * c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 4 b₀)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 4) b₁)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | with_reducible apply aux_sym_3620.Le.card_lem_84
      | with_reducible apply aux_sym_3620.Le.card_lem_21
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_⟩
  clear b₁
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, aux_sym_5985, aux_sym_4627, aux_sym_8566, M⟩ := aux_sym_4688 F S P hP
  have hc : 4 * (aux_sym_10569 X * X) + 4 * (X * aux_sym_5055 X) + 4 * aux_sym_5055 X ≤ X ^ c := hc X (by omega)
  have aux_sym_7821 : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left aux_sym_8566 c
  have hA : aux_sym_5055 X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : aux_sym_10569 X = 8 * (aux_sym_5055 X * aux_sym_5055 X) := rfl
  generalize aux_sym_5055 X = A at *
  have := M.basis.isAlgebraic_field
  choose aux_sym_4881 aux_sym_6872 h_step_37178 using M.poly
  have h_step_40291 : ∀ i, ξ i ∈ aux_sym_4464 T := fun i => aux_mem_lem_2309 M.pos (M.hs i).aux_sym_6480
  have : FiniteDimensional (AuxNs187 T) (IntermediateField.adjoin (AuxNs187 T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : aux_sym_377 T (N * ξ i₀) ≤ X := (poly_finrank_le_of_intermediate_field_lem_7 (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (AuxNs187 T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, aux_sym_9551, aux_sym_6886⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have aux_sym_6886 : ∀ k, aux_sym_4958 (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (aux_sym_6886 X _ (aux_sym_6212 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((aux_sym_5701.aux_sym_105 X).pow dg).2
  have aux_sym_4746 : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) aux_sym_9551
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.aux_sym_4299, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), aux_sym_290])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval aux_sym_4881 f) = aux_sym_1037 T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [h_step_37178]; rfl
  have bN := aux_sym_5701.aux_decl_157 M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, aux_sym_1855⟩ : ∃ Q, aux_sym_4958 Q (X ^ c) (2 ^ X ^ c) ∧ aux_sym_1037 T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have aux_sym_1581 : ∀ n : ℤ, n.natAbs = N → aux_sym_4958 (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (aux_sym_4958.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval aux_sym_4881 (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((aux_sym_1581 _ (by simp)).mul (aux_sym_4958.aux_sym_39 _ fun k hk =>
        ((aux_sym_6886 (k + 1)).comp (aux_sym_6212 X) aux_sym_6872).mul ((((aux_sym_1581 _ (by simp)).mul (aux_sym_4958.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((aux_sym_5701.aux_sym_5862 X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((aux_sym_5701.aux_sym_5862 X).mul ((aux_sym_5701.aux_sym_121 (Finset.card_range X).le).mul (((aux_sym_5701.aux_sym_5862 _).mul ((aux_sym_5701.aux_sym_5862 X).pow le_rfl)).mul
        (aux_sym_5701.aux_sym_5862 _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (aux_sym_1037 T) (N * ξ i₀) = 0 := by rw [← eval_map, aux_sym_9551, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have aux_sym_1498 := aux_sym_6886 0
  generalize p.coeff 0 = G at aux_sym_4746 aux_sym_1855 aux_sym_1498
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => aux_sym_4746 (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ aux_sym_1498 : aux_sym_4958 (MvPolynomial.C g) _ _).mono le_rfl ((aux_sym_5701.aux_sym_5862 _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) aux_sym_1855
      rw [hg, aux_lem_585 ev (h_step_40291 _) (aux_sym_8037 _ h_step_40291 Q), aux_sym_10227 ev h_step_40291] at this
      simpa [M.aux_sym_4299] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, h_step_5294, he, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := sh _ G aux_sym_4746
  have aux_sym_3888 := (p1 _ _ _ _ aux_sym_1498).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have aux_sym_4181 : ∀ j, aux_sym_4958 (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), aux_sym_4958 (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((aux_sym_4958.C _).mul (aux_sym_4958.X k)).mono (by omega) (by simpa using (aux_sym_5701.aux_sym_121 ((he i).2.trans (Nat.succ_le_succ aux_sym_3888))).2)
    exact Fin.cases (aux_sym_1498.mono (by omega) ((aux_sym_5701.aux_sym_5862 _).le (by omega))) fun j =>
      ((this _ _).aux_sym_60 (this _ _)).mono le_rfl (((aux_sym_5701.aux_sym_5862 _).add (aux_sym_5701.aux_sym_5862 _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => aux_sym_1037 T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have aux_sym_10544 := eval_eq_lem_119 e G b (T 0 / e 0)
  simp only [← eT] at aux_sym_10544
  change _ = T' 0 at aux_sym_10544
  obtain ⟨N', n0, n1, aux_sym_6544⟩ := aux_sym_302 (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using aux_sym_4240.aux_sym_256 (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (aux_sym_4240.aux_sym_353 (T := T') j.succ).mono (by omega) (aux_sym_6212 A))
    (fun i => (he i).2.trans (by omega)) h_step_5294 (Nat.pos_of_ne_zero d0) (by omega) aux_sym_1323 aux_sym_1492 (fun k => (aux_sym_4257 _ _ aux_sym_1498 k).mono
      (by omega) (by
        have := (((aux_sym_5701.aux_sym_121 (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (aux_sym_5701.aux_sym_5862 ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((aux_sym_4240.aux_sym_353 0).mono (by omega) (aux_sym_6212 A)) aux_sym_10544
  simp only [← eT, ← hB] at n1 aux_sym_6544
  have aux_sym_9778 : ∀ i, T i ∈ aux_sym_4464 T' := fun i => aux_mem_lem_2309 n0 (aux_sym_6544 i).aux_sym_6480
  have eA : aux_sym_4464 T' = aux_sym_4464 T := le_antisymm
    (fun a ha => aux_iff_lem_386.2 fun O h1 h2 => aux_iff_lem_386.1 ha O (fun j => aux_sym_8037 O h1 _) h2)
    fun a ha => aux_iff_lem_386.2 fun O h1 h2 => aux_iff_lem_386.1 ha O (fun j => aux_iff_lem_386.1 (aux_sym_9778 j) O h1 h2) h2
  have bs := aux_sym_4025 M.basis aux_sym_9778
  obtain ⟨aux_sym_6025, aux_sym_398⟩ : ∃ aux_sym_6025 : aux_sym_4464 T' →+* F, ∀ a, val aux_sym_6025 a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have aux_sym_5336 : AuxNs187 T' ≤ AuxNs187 T := aux_lem_2681 fun j => aux_sym_8037 _ (aux_sym_2301 T) _
  have aux_sym_5555 : AuxNs187 T ≤ AuxNs187 ξ := aux_lem_2681 fun j => h_step_37178 j ▸ aux_sym_8037 _ (aux_sym_2301 ξ) _
  have aux_sym_9925 : ∀ i, b i ∈ AuxNs187 T' := Fin.cases (zero_mem _) fun j => div_mem (aux_sym_2301 T' _) (natCast_mem _ _)
  have bN' := aux_sym_5701.aux_decl_157 n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, aux_sym_6025, N' ^ X * N, aux_sym_5985, by omega, aux_sym_7821, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (aux_sym_398 _).trans (M.aux_sym_4299 i), fun j => ⟨_, ((aux_sym_4181 j).comp (aux_sym_6212 X) aux_sym_6872).mono (by omega)
      (((aux_sym_5701.aux_sym_5862 A).mul ((aux_sym_5701.aux_sym_5862 X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, aux_sym_1855⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (aux_sym_226 n0 (aux_sym_6212 _) aux_sym_6544 ((aux_sym_10106 _ L T M.basis _ X _ (aux_sym_6212 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((aux_sym_5701.aux_sym_5862 X).mul ((aux_sym_5701.aux_sym_5862 _).pow le_rfl))).le (by omega))
  · have r1 := aux_sym_8621 aux_sym_5336 (div_mem (aux_sym_2301 T 0) (natCast_mem _ (e 0))) aux_sym_9925 eT (p := map (aux_sym_1037 b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, aux_sym_1492, coeff_C_of_ne_zero d0] at this
        simp [h_step_5294] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aux_sym_8037 _ aux_sym_9925 _) (by split_ifs; exacts [aux_sym_2301 T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans aux_sym_10544).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [aux_eq_lem_9286 aux_sym_5555] at r2
    rw [aux_eq_lem_9286 (aux_sym_5336.trans aux_sym_5555), ← IntermediateField.relfinrank_mul_relfinrank aux_sym_5336 aux_sym_5555, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (aux_sym_1323.trans_le aux_sym_3888)))).trans (by omega)
  · have aux_sym_7014 : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at aux_sym_7014
    have := M.indep _ ((sf.comp (aux_sym_6212 A) aux_sym_4181).mono (by omega) (((aux_sym_5701.aux_sym_5862 _).mul ((aux_sym_5701.aux_sym_5862 A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [aux_sym_398]
      simp only [T', aeval_eq_of_mvpoly_lem_140, aux_sym_10227 ev (aux_sym_1568 T)])
    refine aux_injective_lem_138 bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)
end aux_sym_9078.aux_sym_3096
end
