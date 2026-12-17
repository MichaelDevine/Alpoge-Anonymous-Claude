import Proofs.IntermediateField.IntermediateFieldMvpolyPoly3
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_3096.aux_sym_787
open MvPolynomial

theorem aux_sym_4519 (h1 : aux_sym_918) (hS : mvpolyPolyCoeffDef_3) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {Y : ℕ} (aux_sym_1305 : f ≠ 0) (hf : AuxNs30 f Y) :
    ∃ (c : τ → ℕ) (N : ℤ) (Q : Polynomial (MvPolynomial τ ℤ)), N ≠ 0 ∧ (∀ i, 0 < c i ∧ c i ≤ 2 ^ Y) ∧
      Q.natDegree = f.totalDegree ∧ f.totalDegree ≤ Y ∧ Q.coeff f.totalDegree = C N ∧
      (∀ k, AuxNs30 (Q.coeff k) ((Y + 2) * Y + Y)) ∧ ∀ (L : Type) [Field L] (w : τ → L) (t : L),
        (Q.map (aux_sym_1037 w)).eval t = aeval (fun i => w i + c i * t) f := by
  obtain ⟨c, N, aux_sym_3759, hc, a, b, d⟩ := hS τ f aux_sym_1305
  have hd := (h1 τ f _ _ hf).1
  refine ⟨c, N, _, aux_sym_3759, fun i => ⟨(hc i).1, ((hc i).2.trans (Nat.succ_le_succ hd)).trans Nat.lt_two_pow_self⟩, a, hd, b,
    fun k => (d _ _ hf k).mono (Nat.le_add_left _ _) ?_, fun L _ w t => mvpoly_poly_eq_lem_55 w c t f⟩
  have : (Y : ℝ) + 2 ≤ 2 ^ (Y + 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := Y + 2)).le
  rw [pow_add _ _ Y, pow_mul]
  gcongr

theorem poly_coeff_iff_of_mvpoly_lem {L τ : Type} [Field L] [CharZero L] {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d : ℕ} (w : τ → L)
    {s : L} (hd : q.natDegree = d) (lc : q.coeff d = C N) (aux_sym_3759 : N ≠ 0) (s0 : (Polynomial.C s).coeff d = 0) :
    ∃ p : Polynomial L, p.Monic ∧ p.natDegree = d ∧
      (∀ k, p.coeff k = (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L)) ∧
      ∀ t, p.eval t = 0 ↔ (q.map (aux_sym_1037 w)).eval t = s := by
  have n0 : (N : L) ≠ 0 := Int.cast_ne_zero.2 aux_sym_3759
  have co : ∀ k, ((q.map (aux_sym_1037 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).coeff k =
      (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L) := fun k => by
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_map, aeval_eq_of_mvpoly_lem_140, Rat.cast_inv, Rat.cast_intCast]
  have le : ((q.map (aux_sym_1037 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).natDegree ≤ d := by
    refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le
  have c1 := co d
  rw [s0, lc] at c1
  replace c1 := c1.trans (show _ = (1 : L) by simp [n0])
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one d le c1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero le (c1 ▸ one_ne_zero), co, fun t => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (inv_ne_zero n0)

theorem aux_eq_lem_16560 {σ L F : Type} [Field L] [CharZero L] [Field F] [CharZero F] {T : σ → L} (φ : aux_sym_4464 T →+* F) (q : ℚ) :
    val φ (q : L) = q := by
  have d0 : (q.den : F) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q : L) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  have := aux_lem_585 φ (aux_mem_lem_207 T q) (natCast_mem _ q.den)
  rw [e, aux_eq_lem_60, aux_eq_lem_4] at this
  rw [Rat.cast_def (K := F), this]; field_simp

theorem aux_lem_15288 (R : Type) [Field R] (m : ℕ) : ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (_ : IsAlgClosed L)
    (T : Fin m → L), IsTranscendenceBasis R T := by
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin m) R)) (nonZeroDivisors (MvPolynomial (Fin m) R))
  exact ⟨_, _, _, inferInstance, _, ((IsTranscendenceBasis.mvPolynomial (Fin m) R).algebraMap_comp
    (A := FractionRing (MvPolynomial (Fin m) R))).algebraMap_comp
    (A := AlgebraicClosure (FractionRing (MvPolynomial (Fin m) R)))⟩

theorem aux_sym_7162 (h0 : auxDef_6) {m : ℕ} {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) {X Z : ℕ}
    (hX : 2 ≤ X) (h : Indep S Z) : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L)
      (ev : aux_sym_4464 T →+* F), AuxNs400 S X Z T T ev 1 := by
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := aux_lem_15288 ℚ m
    exact ⟨L, _, algebraRat.charZero L, i, T, by convert h; exact Subsingleton.elim _ _⟩
  obtain ⟨ev, aux_sym_398⟩ := (h0 _ L T hT F).1 S
  refine ⟨L, _, _, inferInstance, T, ev, hT, one_pos, Nat.one_le_two_pow, fun i => ?_, aux_sym_398,
    fun j => ⟨MvPolynomial.X j, aux_sym_2248 (aux_sym_10128 j) (by omega), by simp⟩, (aux_sym_8621 _ ?_).2, by simpa only [aux_sym_398] using h⟩
  · simpa using (aux_sym_4240.aux_sym_353 (T := T) i).mono (by omega : 1 ≤ X) (aux_le_lem_8195 X)
  · refine ⟨Unit, inferInstance, fun _ => 1, by simp; omega, fun x hx => ⟨fun _ => x, fun _ => ?_, by simp⟩⟩
    rw [aux_sym_2659]
    exact aux_lem_3985 (E := (AuxNs187 T).toSubfield) (fun a => a.2) (Set.range_subset_iff.2 (aux_sym_2301 T)) hx

theorem aux_lem_21423 {f : ℕ → ℕ} (h : aux_sym_5800 f) : aux_sym_5800 fun X => aux_sym_638 (f X) :=
  ((((((aux_sym_5800.const 2).mul h).mul h).add h).add (aux_sym_5800.const 1)).add (h.mul ((h.mul h).add h))).add h

theorem aux_le_lem_7480 {ν n Y : ℕ} (h : ν ≤ 2 ^ Y) (h' : n ≤ 2 ^ Y) : ν ^ Y * n ≤ 2 ^ (Y * Y + Y) := by
  rw [pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left h Y) h'
theorem aux_le_lem_10267 {a b Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : b ≤ 2 ^ Y') : a * b ≤ 2 ^ (Y + Y') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
theorem aux_lem_19769 {a Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : Y ≤ Y') : a ≤ 2 ^ Y' := h.trans (Nat.pow_le_pow_right two_pos h')

theorem aux_sym_302 (h1 : aux_sym_918) (hS : mvpolyPolyCoeffDef_3) (h0 : auxDef_6) (h4 : aux_sym_9345) : ∃ e : ℕ, ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → AuxNs30 f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (aux_sym_444 : Fin m → L)
      (ev : aux_sym_4464 T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → AuxNs400 S' X Z T aux_sym_444 ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), AuxNs400 S (X ^ e) Z T ξ ev N' := by
  have p2 := aux_sym_5800.aux_decl_6.add aux_sym_5800.aux_decl_6
  obtain ⟨e, he⟩ := ((aux_lem_21423 p2).add (p2.mul p2)).add ((aux_sym_5800.const 8).mul aux_sym_5800.aux_decl_6)
  refine ⟨e, fun m F _ _ _ S f Y aux_sym_1305 hf hS0 => ?_⟩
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

theorem aux_sym_4688 (h1 : aux_sym_918) (hS : mvpolyPolyCoeffDef_3) (h0 : auxDef_6) (h4 : aux_sym_9345) : ringHomDef_124 := by
  obtain ⟨e, st⟩ := aux_sym_302 h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, fun F _ _ _ S P aux_sym_3199 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := aux_sym_7162 h0 S (Z := P ^ C) aux_sym_3199 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', ih⟩ := ih (e * C)
    have aux_sym_10198 : aux_sym_5800 fun P => P ^ C := ⟨C, fun _ _ => le_rfl⟩
    obtain ⟨a, ha⟩ := (((aux_sym_10198.add (aux_sym_5800.const 2)).mul aux_sym_10198).add aux_sym_10198).add aux_sym_5800.aux_decl_6
    refine ⟨a * C' * e + 1, fun F _ _ _ S P aux_sym_3199 => ?_⟩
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
end aux_sym_9078.aux_sym_3096.aux_sym_787
