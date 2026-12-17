import Proofs.MvPolynomial.MvpolyPolyMatrix192
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.General.AuxLeLemmas198
import Proofs.MvPolynomial.MvpolyMatrixDet

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_4729.AuxNs475
open MvPolynomial Finset
open scoped Classical
variable {s : ℕ} {ζ : V s} {κ τ ι : Type} {d d' L L' R R' j k : ℕ} {Q Q' : MvPolynomial κ ℂ} {F : ℕ → ℕ}

theorem AuxNs4220.aux_le_lem_12 (h : AuxNs4220 ζ F) (R : ℕ) : R ≤ F R := (AuxNs4961.aux_sym_151 le_rfl).trans (h.aux_sym_8744.le R)
theorem AuxNs4220.le (h : AuxNs4220 ζ F) (k R : ℕ) : R ≤ F^[k] R := Function.id_le_iterate_of_id_le h.aux_le_lem_12 k R
theorem AuxNs4220.mono (h : AuxNs4220 ζ F) (R : ℕ) (l : j ≤ k) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le h.aux_le_lem_12 l R
theorem AuxNs4220.aux_sym_7269 (h : AuxNs4220 ζ F) (b : aux_sym_6058 R) (k : ℕ) : aux_sym_6058 (F^[k] R) := le_trans b (h.le k R)
theorem AuxNs4220.aux_sym_333 (h : AuxNs4220 ζ F) (l : R ≤ R') (k : ℕ) : F^[k] R ≤ F^[k] R' := h.aux_sym_8744.mono.iterate k l
theorem aux_lem_29368 (F : ℕ → ℕ) (j k R : ℕ) : F^[j] (F^[k] R) = F^[j + k] R := (Function.iterate_add_apply ..).symm
theorem AuxNs4220.aux_sym_4136 (h : AuxNs4220 ζ F) {x : ℕ} (p : x ≤ A j (F^[k] R)) (l : j ≤ 9 := by decide) : x ≤ F^[k + 1] R :=
  (AuxNs4961.up p l).trans ((h.aux_sym_8744.le _).trans_eq (Function.iterate_succ_apply' F k R).symm)
theorem AuxNs4220.aux_sym_2354 (h : AuxNs4220 ζ F) (b : aux_sym_6058 R) {x : ℕ} (p : x ≤ AuxNs924.aux_sym_9569^[j] (F^[k] R)) (l : j ≤ 16384 := by decide) : x ≤ F^[k + 1] R :=
  h.aux_sym_4136 (j := 1) (p.trans (AuxNs924.aux_le_lem_5047 (h.aux_sym_7269 b k) l))
theorem AuxNs4220.aux_sym_1305 (h : AuxNs4220 ζ F) (k R : ℕ) : F 0 ≤ F^[k + 1] R := (h.aux_sym_8744.mono R.zero_le).trans (h.mono R (j := 1) (by omega))
theorem AuxNs4220.aux_sym_842 (h : AuxNs4220 ζ F) (k R : ℕ) : s ≤ F^[k + 1] R := h.up.1.trans (h.aux_sym_1305 k R)

abbrev aux_sym_92 (w : κ →₀ ℕ) : ℕ := w.sum fun _ e => e
variable (ζ) in
abbrev aux_sym_3994 : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ := aeval (Sum.elim (fun i => C (ζ i)) X)
variable (ζ d L Q) in
def aux_sym_5249 : Prop := ∃ P, aux_sym_3620.aux_sym_7322.aux_sym_1601 d L P ∧ Q = aux_sym_3994 ζ P
theorem aeval_eq_lem_141 (u : Fin s →₀ ℕ) (w : κ →₀ ℕ) (c : ℤ) : aux_sym_3994 ζ (monomial (u.sumElim w) c) = monomial w (aeval ζ (monomial u c)) := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_sumElim, monomial_eq, map_mul, map_finsuppProd, mul_assoc]
  simp [Function.comp_def]
theorem aux_eq_lem_8299 (u : τ →₀ ℕ) (w : κ →₀ ℕ) : aux_sym_92 (u.sumElim w) = aux_sym_92 u + aux_sym_92 w := Finsupp.sum_sumElim _ _ _
theorem aux_eq_lem_5644 (m : τ ⊕ κ →₀ ℕ) : ∃ (u : τ →₀ ℕ) (w : κ →₀ ℕ), m = u.sumElim w :=
  ⟨_, _, (Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply m).symm⟩
theorem aux_iff_lem_1358 {u u' : τ →₀ ℕ} {w w' : κ →₀ ℕ} : u.sumElim w = u'.sumElim w' ↔ u = u' ∧ w = w' :=
  ⟨fun h => ⟨Finsupp.ext fun i => DFunLike.congr_fun h (.inl i), Finsupp.ext fun i => DFunLike.congr_fun h (.inr i)⟩, fun h => by rw [h.1, h.2]⟩
theorem aux_lem_27832 {P : MvPolynomial κ ℤ} (h : aux_sym_3620.aux_sym_7322.aux_sym_1601 d L P) (a : d ≤ R) (b : L ≤ R) : aux_sym_1601 R P := ⟨h.1.trans a, fun m => by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  by_cases c : m ∈ P.support
  exacts [(single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) c).trans (h.2.trans b), by simp [notMem_support_iff.1 c]]⟩
theorem aux_sym_5249.aux_decl_54 (h : aux_sym_5249 ζ d L Q) (a : d ≤ R) (b : L ≤ R) : aux_sym_4942 ζ R Q := h.imp fun _ h => ⟨aux_lem_27832 h.1 a b, h.2⟩
theorem aux_sym_4942.mono (h : aux_sym_4942 ζ R Q) (l : R ≤ R') : aux_sym_4942 ζ R' Q :=
  h.imp fun _ h => ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Nat.cast_le.2 l)⟩, h.2⟩
theorem aux_sym_4942.aux_sym_10578 [Fintype κ] (h : aux_sym_4942 ζ R Q) (l : R ≤ R') (n : s + Fintype.card κ ≤ R') : aux_sym_5249 ζ R (AuxNs924.aux_sym_9569^[2] R') Q := h.imp fun P h =>
  ⟨⟨h.1.1, (sum_le_card_nsmul _ _ R fun m _ => by have := h.1.2 m; rwa [← Int.natCast_natAbs, Nat.cast_le] at this).trans
    (AuxNs924.aux_sym_351 (AuxNs924.card_le_of_mvpoly_lem_16 (by simpa using n) (h.1.1.trans l)) (l.trans (AuxNs924.aux_le_lem_10351 _)))⟩, h.2⟩
theorem aux_sym_4942.aux_sym_8412 [Fintype κ] (h : aux_sym_4942 ζ R Q) (o : AuxNs4220 ζ F) (l : R ≤ F^[k + 1] R') (n : Fintype.card κ ≤ F^[k + 1] R') :
    aux_sym_5249 ζ R (AuxNs924.aux_sym_9569^[3] (F^[k + 1] R')) Q :=
  h.aux_sym_10578 (R' := AuxNs924.aux_sym_9569 (F^[k + 1] R')) (l.trans (AuxNs924.aux_le_lem_10351 _)) (by nlinarith [AuxNs924.aux_le_lem_4 (F^[k + 1] R'), o.aux_sym_842 k R'])
namespace aux_sym_5249
theorem mono (h : aux_sym_5249 ζ d L Q) (a : d ≤ d') (b : L ≤ L') : aux_sym_5249 ζ d' L' Q := h.imp fun _ h => ⟨h.1.mono a b, h.2⟩
theorem aux_sym_256 : aux_sym_5249 ζ d L (0 : MvPolynomial κ ℂ) := ⟨0, .aux_sym_256 _ _, (map_zero _).symm⟩
theorem aux_sym_62 : aux_sym_5249 ζ 0 1 (1 : MvPolynomial κ ℂ) := ⟨1, .aux_sym_62, (map_one _).symm⟩
theorem X (i : κ) : aux_sym_5249 ζ 1 1 (X i) := ⟨MvPolynomial.X (.inr i), .X _, by simp⟩
theorem add (h : aux_sym_5249 ζ d L Q) (h' : aux_sym_5249 ζ d L' Q') : aux_sym_5249 ζ d (L + L') (Q + Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.add h', (map_add _ _ _).symm⟩
theorem aux_sym_60 (h : aux_sym_5249 ζ d L Q) (h' : aux_sym_5249 ζ d L' Q') : aux_sym_5249 ζ d (L + L') (Q - Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.aux_sym_60 h', (map_sub _ _ _).symm⟩
theorem mul (h : aux_sym_5249 ζ d L Q) (h' : aux_sym_5249 ζ d' L' Q') : aux_sym_5249 ζ (d + d') (L * L') (Q * Q') := by
  obtain ⟨P, h, rfl⟩ := h; obtain ⟨P', h', rfl⟩ := h'; exact ⟨_, h.mul h', (map_mul _ _ _).symm⟩
theorem aux_sym_191 (h : aux_sym_5249 ζ d L Q) : aux_sym_5249 ζ d L (-Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.aux_sym_191, (map_neg _ _).symm⟩
theorem pow (h : aux_sym_5249 ζ d L Q) (n : ℕ) : aux_sym_5249 ζ (n * d) (L ^ n) (Q ^ n) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.pow n, (map_pow _ _ _).symm⟩
theorem smul (h : aux_sym_5249 ζ d L Q) (c : ℤ) : aux_sym_5249 ζ d (c.natAbs * L) (c • Q) := by obtain ⟨P, h, rfl⟩ := h; exact ⟨_, h.smul c, (map_zsmul _ _ _).symm⟩
theorem int (c : ℤ) : aux_sym_5249 ζ 0 c.natAbs (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using (aux_sym_62 (ζ := ζ) (κ := κ)).smul c
theorem aux_sym_121 (c : ℕ) : aux_sym_5249 ζ 0 c (C (c : ℂ) : MvPolynomial κ ℂ) := by simpa using int (ζ := ζ) (κ := κ) c
theorem aux_sym_39 {L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, aux_sym_5249 ζ d (L i) (p i)) : aux_sym_5249 ζ d (∑ i ∈ S, L i) (∑ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .aux_sym_39 S h, by rw [map_sum]; exact sum_congr rfl e⟩
theorem aux_decl_100 {d L : ι → ℕ} {p : ι → MvPolynomial κ ℂ} (S : Finset ι) (h : ∀ i ∈ S, aux_sym_5249 ζ (d i) (L i) (p i)) :
    aux_sym_5249 ζ (∑ i ∈ S, d i) (∏ i ∈ S, L i) (∏ i ∈ S, p i) := by
  choose! P h e using h; exact ⟨_, .aux_decl_100 S h, by rw [map_prod]; exact prod_congr rfl e⟩
theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial κ ℂ)} (h : ∀ i j, aux_sym_5249 ζ d L (M i j)) :
    aux_sym_5249 ζ (Fintype.card ι * d) ((Fintype.card ι).factorial * L ^ Fintype.card ι) M.det := by
  choose P h e using h
  exact ⟨_, .det (A := .of P) h, by rw [AlgHom.map_det]; congr 1; ext1 i j; exact e i j⟩
theorem aux_sym_176 (w : κ →₀ ℕ) : aux_sym_5249 ζ (aux_sym_92 w) 1 (monomial w 1) :=
  ⟨_, (aux_sym_3620.aux_sym_7322.aux_sym_1601.aux_decl_206 (Finsupp.sumElim 0 w)).mono (by rw [← aux_sym_92, aux_eq_lem_8299]; simp) le_rfl, by rw [aeval_eq_lem_141]; simp⟩
theorem aux_sym_378 (h : aux_sym_5249 ζ d L Q) (ψ : MvPolynomial κ ℂ →ₗ[ℂ] MvPolynomial τ ℂ)
    (g : ∀ w k, k + aux_sym_92 w ≤ d → ∃ e, k + e ≤ d' ∧ aux_sym_5249 ζ e L' (ψ (monomial w 1))) : aux_sym_5249 ζ d' (L * L') (ψ Q) := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (aux_sym_39 (L := fun m => (P.coeff m).natAbs * L') _ fun m q => ?_).mono le_rfl (by rw [← sum_mul]; exact Nat.mul_le_mul_right _ h.2)
  obtain ⟨u, w, rfl⟩ := aux_eq_lem_5644 m
  obtain ⟨e, l, z⟩ := g w (aux_sym_92 u) ((aux_eq_lem_8299 u w).ge.trans ((le_totalDegree q).trans h.1))
  have c : aux_sym_5249 ζ (aux_sym_92 u) 1 (C (aeval ζ (monomial u (1 : ℤ))) : MvPolynomial τ ℂ) :=
    ⟨_, (aux_sym_3620.aux_sym_7322.aux_sym_1601.aux_decl_206 (u.sumElim 0)).mono (by rw [← aux_sym_92, aux_eq_lem_8299]; simp) le_rfl, by rw [aeval_eq_lem_141]; rfl⟩
  convert ((c.mul z).mono l (one_mul _).le).smul (P.coeff (u.sumElim w)) using 1
  rw [aeval_eq_lem_141, ← smul_eq_C_mul, ← map_smul, ← map_zsmul, smul_monomial, smul_monomial, smul_eq_mul, mul_one, ← map_zsmul, smul_monomial,
    smul_eq_mul, mul_one]
theorem aeval (h : aux_sym_5249 ζ d L Q) {g : κ → MvPolynomial τ ℂ} (a : 1 ≤ d') (b : 1 ≤ L') (z : ∀ i, aux_sym_5249 ζ d' L' (g i)) :
    aux_sym_5249 ζ (d * d') (L * L' ^ d) (MvPolynomial.aeval g Q) := h.aux_sym_378 (MvPolynomial.aeval g).toLinearMap fun w k l => ⟨aux_sym_92 w * d', by nlinarith, by
  have := aux_decl_100 w.support fun i _ => (z i).pow (w i)
  rw [prod_pow_eq_pow_sum, ← sum_mul] at this
  show aux_sym_5249 ζ _ _ (MvPolynomial.aeval g (monomial w 1))
  rw [aeval_monomial, map_one, one_mul]
  exact this.mono le_rfl (Nat.pow_le_pow_right b (le_add_self.trans l))⟩
theorem rename (h : aux_sym_5249 ζ d L Q) (e : κ → τ) : aux_sym_5249 ζ d L (rename e Q) := by
  simpa [rename_eq_aeval, Function.comp_def] using h.aeval (g := fun i => MvPolynomial.X (e i)) le_rfl le_rfl fun i => X _
theorem aux_decl_121 (h : aux_sym_5249 ζ d L Q) (i : κ) : aux_sym_5249 ζ d (L * d) (pderiv i Q) := h.aux_sym_378 (MvPolynomial.pderiv i).toLinearMap fun w k l => ⟨aux_sym_92 w, l, by
  have := ((aux_sym_121 (w i)).mul (aux_sym_176 (ζ := ζ) (w - .single i 1))).mono (d' := aux_sym_92 w) (L' := d) (by
    rw [zero_add]; exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) fun _ _ => rfl)
    (by rw [mul_one]; exact (Finsupp.le_degree i w).trans (le_add_self.trans l))
  show aux_sym_5249 ζ _ _ (MvPolynomial.pderiv i (monomial w 1))
  rwa [pderiv_monomial, one_mul, ← mul_one (w i : ℂ), ← C_mul_monomial]⟩
theorem aux_decl_138 {Q : MvPolynomial (Option κ) ℂ} (h : aux_sym_5249 ζ d L Q) (i : ℕ) : aux_sym_5249 ζ d L ((optionEquivLeft ℂ κ Q).coeff i) := by
  have := h.aux_sym_378 (d' := d) (L' := 1) ((Polynomial.lcoeff _ i).restrictScalars ℂ ∘ₗ (optionEquivLeft ℂ κ).toLinearMap) fun w k l => ⟨aux_sym_92 w, l, by
    show aux_sym_5249 ζ _ _ ((optionEquivLeft ℂ κ (monomial w 1)).coeff i)
    rw [optionEquivLeft_monomial, Polynomial.coeff_monomial]
    split_ifs
    exacts [(aux_sym_176 _).mono (by rw [aux_sym_92, aux_sym_92, Finsupp.sum_option_index _ _ (by simp) (by simp)]; exact le_add_self) le_rfl, aux_sym_256]⟩
  rwa [mul_one] at this
theorem aux_sym_2687 (h : aux_sym_5249 ζ d L Q) {B : ℝ} (b : 1 ≤ B) (z : ∀ i, ‖ζ i‖ ≤ B) {x : κ → ℂ} (y : ∀ i, ‖x i‖ ≤ B) : ‖eval x Q‖ ≤ L * B ^ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum, map_sum]
  refine (norm_sum_le_of_le _ (n := fun m => ((P.coeff m).natAbs : ℝ) * B ^ d) fun m q => ?_).trans (by
    rw [← sum_mul, ← Nat.cast_sum]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity))
  rw [aeval_monomial, map_mul, norm_mul, Finsupp.prod, map_prod, norm_prod]
  refine mul_le_mul (by simp) ((prod_le_prod₀ (g := fun i => B ^ m i) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_) (by positivity) (by positivity)
  · rw [map_pow, norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ _; cases i <;> simp [z, y]
  · rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ b ((le_totalDegree q).trans h.1)
end aux_sym_5249

theorem aux_sym_4942.aux_decl_4 (h : aux_sym_4942 ζ R Q) (w : κ →₀ ℕ) : (w ∈ Q.support → aux_sym_92 w ≤ R) ∧ ∃ P : MvPolynomial (Fin s) ℤ, aux_sym_1601 R P ∧ aeval ζ P = Q.coeff w := by
  obtain ⟨P, h, rfl⟩ := h
  choose u v e using @aux_eq_lem_5644 κ (Fin s)
  have q : (aux_sym_3994 ζ P).coeff w = ∑ m ∈ P.support with v m = w, aeval ζ (monomial (u m) (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
    rw [sum_filter]; exact sum_congr rfl fun m _ => by conv_lhs => rw [congrArg monomial (e m), aeval_eq_lem_141, coeff_monomial]
  have l : ∀ m ∈ P.support, aux_sym_92 (u m) + aux_sym_92 (v m) ≤ R := fun m q => by rw [← aux_eq_lem_8299, ← e]; exact (le_totalDegree q).trans h.1
  refine ⟨fun c => ?_, ∑ m ∈ P.support with v m = w, monomial (u m) (P.coeff m), ⟨totalDegree_finsetSum_le fun m c =>
    (totalDegree_monomial_le _ _).trans (le_self_add.trans (l m (mem_filter.1 c).1)), fun t => ?_⟩, by rw [map_sum]; exact q.symm⟩
  · obtain ⟨m, c, -⟩ := exists_ne_zero_of_sum_ne_zero (q ▸ mem_support_iff.1 c)
    exact (mem_filter.1 c).2 ▸ le_add_self.trans (l m (mem_filter.1 c).1)
  rw [coeff_sum, sum_eq_single (t.sumElim w) (fun m c n => by
    rw [coeff_monomial, if_neg fun c' => n (by rw [e m, c', (mem_filter.1 c).2])]) fun c => by
      rw [notMem_support_iff.1 fun c' => c (mem_filter.2 ⟨c', (aux_iff_lem_1358.1 (e _)).2.symm⟩)]; simp, coeff_monomial]
  split_ifs
  exacts [h.2 _, by simp]
theorem aux_sym_4942.aux_sym_377 (h : aux_sym_4942 ζ R Q) : Q.totalDegree ≤ R := Finset.sup_le fun w c => (h.aux_decl_4 w).1 c
theorem aux_sym_5249.aux_sym_377 (h : aux_sym_5249 ζ d L Q) : Q.totalDegree ≤ d := by
  obtain ⟨P, h, rfl⟩ := h
  rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m c => ?_
  obtain ⟨u, w, rfl⟩ := aux_eq_lem_5644 m
  rw [aeval_eq_lem_141]; exact (totalDegree_monomial_le _ _).trans (le_add_self.trans ((aux_eq_lem_8299 u w).ge.trans ((le_totalDegree c).trans h.1)))
theorem aux_sym_4942.lo (h : aux_sym_4942 ζ R Q) (o : AuxNs4220 ζ F) {w : κ →₀ ℕ} (z : Q.coeff w ≠ 0) : 1 ≤ F R * ‖Q.coeff w‖ := by
  obtain ⟨P, a, e⟩ := (h.aux_decl_4 w).2; rw [← e] at z ⊢; exact o.lo R P a z
theorem aux_sym_4942.of_mvpoly_coeff_lem_8 (a : Q.totalDegree ≤ d) (h : ∀ w ∈ Q.support, ∃ P : MvPolynomial (Fin s) ℤ, aux_sym_1601 R P ∧ aeval ζ P = Q.coeff w) : aux_sym_4942 ζ (R + d) Q := by
  choose! P h e using h
  refine ⟨∑ w ∈ Q.support, ∑ u ∈ (P w).support, monomial (u.sumElim w) ((P w).coeff u), ⟨totalDegree_finsetSum_le fun w c =>
    totalDegree_finsetSum_le fun u c' => (totalDegree_monomial_le _ _).trans ((aux_eq_lem_8299 u w).trans_le
      (add_le_add ((le_totalDegree c').trans (h w c).1) ((le_totalDegree c).trans a))), fun m => ?_⟩, ?_⟩
  · obtain ⟨u, w, rfl⟩ := aux_eq_lem_5644 m
    simp only [coeff_sum, coeff_monomial, aux_iff_lem_1358, ite_and, sum_ite_eq']
    by_cases c : w ∈ Q.support
    · rw [sum_eq_single w (fun _ _ n => by simp [n]) fun n => (n c).elim]
      split_ifs
      exacts [((h w c).2 u).trans (by omega), by simp; positivity, by simp; positivity]
    · rw [sum_eq_zero fun v q => by simp [show v ≠ w from fun e => c (e ▸ q)]]; simp; positivity
  · conv_lhs => rw [Q.as_sum]
    rw [map_sum]; refine sum_congr rfl fun w c => ?_
    rw [map_sum, ← e w c]
    conv_lhs => rw [(P w).as_sum, map_sum, map_sum]
    exact sum_congr rfl fun u _ => (aeval_eq_lem_141 _ _ _).symm
theorem aux_sym_4942.of_mvpoly_complex_lem_49 (h : aux_sym_4942 ζ R Q) {Q' : MvPolynomial τ ℂ} (a : Q'.totalDegree ≤ d) (g : ∀ w ∈ Q'.support, ∃ v, Q'.coeff w = Q.coeff v) :
    aux_sym_4942 ζ (R + d) Q' := .of_mvpoly_coeff_lem_8 a fun w c => by obtain ⟨v, e⟩ := g w c; exact e ▸ (h.aux_decl_4 v).2
open AuxNs4961 in
theorem aux_sym_4293 {σ : Type} [Fintype σ] (b : aux_sym_6058 R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, aux_sym_1601 R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (aux_sym_2745 b (a := 1) (by norm_num))
  exact AuxNs4961.aux_sym_9569 b (.trans (by omega) (ad b o (aux_sym_151 le_rfl))) (AuxNs4961.aux_sym_9569 b o (aux_sym_151 n))
theorem mvpoly_complex_iff_lem_12 [Fintype κ] (b : aux_sym_6058 R') (l : R ≤ R') (n : s + Fintype.card κ ≤ R') :
    ∃ S : Finset (MvPolynomial κ ℂ), S.card ≤ A 3 R' ∧ ∀ Q, Q ∈ S ↔ aux_sym_4942 ζ R Q := by
  obtain ⟨f, c⟩ := aux_sym_4293 b (σ := Fin s ⊕ κ) (by simpa using n) (S := {P | aux_sym_1601 R P}) fun P h => ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
  have := Fintype.ofFinite {P : MvPolynomial (Fin s ⊕ κ) ℤ | aux_sym_1601 R P}
  refine ⟨univ.image fun P : {P : MvPolynomial (Fin s ⊕ κ) ℤ | aux_sym_1601 R P} => aux_sym_3994 ζ P.1, card_image_le.trans (by rwa [card_univ, ← Nat.card_eq_fintype_card]), fun Q => ?_⟩
  simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨P, e⟩ => ⟨P.1, P.2, e.symm⟩, fun ⟨P, h, e⟩ => ⟨⟨P, h⟩, e.symm⟩⟩

variable {r : ℕ} (T : MvPolynomial (Option (Fin r)) ℂ) (p : V r)
theorem aux_lem_30961 : aux_sym_347 T p = (optionEquivLeft ℂ _ T).map (eval p) := by
  unfold aux_sym_347
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.map_mul, a] <;> simp
theorem complex_coeff_eq_lem_6 (i : ℕ) : (aux_sym_347 T p).coeff i = eval p ((optionEquivLeft ℂ _ T).coeff i) := by rw [aux_lem_30961, Polynomial.coeff_map]
theorem mvpoly_poly_le_lem_54 : (aux_sym_347 T p).natDegree ≤ T.totalDegree := by
  rw [aux_lem_30961]; exact Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _))
theorem eval_eq_of_complex_lem_16 (y : ℂ) : (aux_sym_347 T p).eval y = eval (fun o => o.elim y p) T := by
  unfold aux_sym_347
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, Polynomial.eval_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, Polynomial.eval_mul, a] <;> simp
theorem mvpoly_eq_lem_125 : (aux_sym_347 T p).derivative = aux_sym_347 (pderiv none T) p := by
  unfold aux_sym_347
  induction T using MvPolynomial.induction_on with
  | C c => simp
  | add P Q a b => simp only [map_add, a, b]
  | mul_X P i a => cases i <;> simp only [map_mul, map_add, Polynomial.derivative_mul, pderiv_mul, a] <;> simp

end aux_sym_4729.AuxNs475
