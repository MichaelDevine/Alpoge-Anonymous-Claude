module
public import Proofs.Matrix.MatrixDetRingHomEq18
public import Proofs.Finset.ExpLogFinsetLe13

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace AuxNs3512.D
open H
variable {Y B B' E : aux_sym_10380} {x x' z z' s t : ℍ} {σ : ℂ ≃+* ℂ} {l p : ℕ}

def aux_sym_8668 (x s : ℍ) : Prop := ∃ σ : ℂ ≃+* ℂ, σ (aux_sym_10519 x) = aux_sym_10519 s
def AuxNs6552 (x : ℍ) (n : ℤ) : Prop := ∃ y Y, aux_sym_8668 x y ∧ AuxNs369 Y ∧ aux_sym_9908 Y x y ∧ Y.det = n
def aux_sym_8606 (l : ℕ) (x : ℍ) (B : aux_sym_10380) : Prop :=
  ∀ y Y, aux_sym_8668 x y → AuxNs369 Y → aux_sym_9908 Y x y → (l : ℤ) ∣ Y.det → aux_sym_27 l B * (aux_sym_27 l Y).adjugate = 0

theorem aux_sym_8668.symm (h : aux_sym_8668 s t) : aux_sym_8668 t s := let ⟨σ, e⟩ := h; ⟨σ.symm, σ.symm_apply_eq.2 e.symm⟩
theorem aux_sym_8668.trans (h : aux_sym_8668 x s) (h' : aux_sym_8668 s t) : aux_sym_8668 x t :=
  let ⟨σ, e⟩ := h; let ⟨σ', e'⟩ := h'; ⟨σ.trans σ', by simp [e, e']⟩
theorem aux_sym_1139 (σ : ℂ ≃+* ℂ) (s : ℍ) : ∃ t, σ (aux_sym_10519 s) = aux_sym_10519 t := (aux_lem_7194.1 _).imp fun _ => Eq.symm

theorem aux_eq_lem_8762 {a b c k : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (h : a * b = k ^ 2 * c) :
    c * a.gcd b ^ 2 = a * b := by
  have aux_sym_5270 : k ≠ 0 := fun z => mul_ne_zero ha.ne_zero hb.ne_zero (by simp [h, z])
  rw [h, mul_comm, Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha.ne_zero) aux_sym_5270 fun q => ?_]
  have := congrArg (·.factorization q) h
  simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_mul (pow_ne_zero 2 aux_sym_5270) hc.ne_zero,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  have := ha.natFactorization_le_one q
  have := hb.natFactorization_le_one q
  have := hc.natFactorization_le_one q
  rw [Nat.factorization_gcd ha.ne_zero hb.ne_zero, Finsupp.inf_apply]
  omega

theorem aux_lem_3637 (h : auxDef_1821 p x) {n : ℤ} (d : AuxNs6552 x n) : Squarefree (ordCompl[p] n.natAbs) := by
  obtain ⟨y, Y, a, b, c, rfl⟩ := d
  exact (h ![x, y, y] Y 1 Y (fun k => by
    fin_cases k
    exacts [⟨.refl _, rfl⟩, a, a]) b (aux_sym_2612 (by simp)) b c (aux_sym_2244 _) c).1

theorem det_eq_zero_of_prime_lem [Fact l.Prime] (c : auxDef_3070 x) (g : aux_sym_8606 l x B) (g' : aux_sym_8606 l x' B') (j : aux_sym_8668 x x') (b : aux_sym_9908 B x z)
    (b' : aux_sym_9908 B' x' z') (d : B.det = l) (d' : B'.det = l) (pr : AuxNs369 E) (e : aux_sym_9908 E x x') {n : ℤ}
    (w : AuxNs6552 x n) (w' : (l : ℤ) ∣ n) : ∃ W, aux_sym_9908 W z z' ∧ W.det = E.det ∧ ((l : ℤ) ^ 2 ∣ E.det → aux_sym_27 l W = 0) := by
  have aux_sym_7933 := (aux_sym_17 l).ne_zero
  by_cases u : (l : ℤ) ∣ E.det
  · obtain ⟨Z, a, f, h⟩ := aux_decl_310 (l := l) (e.aux_sym_158 (aux_sym_7197 b)) (by
      simpa [aux_sym_6601, matrix_eq_lem_332, adjugate_mul_distrib, aux_lem_10580] using congrArg adjugate (g _ _ j pr e u))
    obtain rfl : E = Z * B := smul_right_injective _ aux_sym_7933 (by
      simp only [← Matrix.smul_mul, ← f, Matrix.mul_assoc, adjugate_mul, d, Matrix.mul_smul, Matrix.mul_one])
    refine ⟨_, b'.aux_sym_158 a, by rw [det_mul, det_mul, d, d', mul_comm], fun v => ?_⟩
    rw [det_mul, d, sq, mul_dvd_mul_iff_right aux_sym_7933, ← matrix_det_eq_lem_23] at v
    have := g' _ _ j.symm (aux_sym_8849 pr) (aux_sym_7197 e) (by rwa [matrix_det_eq_lem_23])
    rw [matrix_eq_lem_332, aux_lem_10580] at this
    have k := matrix_eq_zero_of_det_lem_2 v
    rw [matrix_eq_lem_332, aux_lem_10580] at k
    rw [aux_sym_6601, ← aux_lem_10580 (aux_sym_27 l Z)]
    exact aux_sym_1626 (aux_ne_zero_lem_928 pr) this (by rw [aux_sym_6601, ← Matrix.mul_assoc, k, Matrix.zero_mul])
  · obtain ⟨y, Y, a, aux_sym_9633, aux_sym_2906, rfl⟩ := w
    obtain ⟨Y', h_step_25553, h_step_41310⟩ := aux_exists_lem_453 (aux_sym_2906.aux_sym_158 (aux_sym_7197 e))
    obtain ⟨k, f, h⟩ := det_eq_lem_5 c aux_sym_9633 aux_sym_2906 (h_step_41310.aux_sym_158 e)
    have := aux_sym_1626 (V := aux_sym_27 l B * (aux_sym_27 l E).adjugate) (matrix_eq_lem_332 l Y' ▸ aux_ne_zero_lem_928 (aux_sym_8849 h_step_25553)) (g' _ _ (j.symm.trans a)
      h_step_25553 h_step_41310 (((aux_sym_17 l).dvd_or_dvd (by rw [← det_mul, h]; exact w'.mul_left _)).resolve_right u)) (by
        rw [Matrix.mul_assoc, ← adjugate_mul_distrib, ← aux_sym_6601, f, aux_sym_925, adjugate_smul, Matrix.mul_smul,
          g _ _ a aux_sym_9633 aux_sym_2906 w', smul_zero])
    obtain ⟨W, a, -, h⟩ := aux_decl_310 (l := l) (b'.aux_sym_158 (e.aux_sym_158 (aux_sym_7197 b))) (by
      rwa [aux_sym_6601, aux_sym_6601, matrix_eq_lem_332, ← aux_lem_10580 (aux_sym_27 l E), ← adjugate_mul_distrib])
    rw [det_mul, det_mul, matrix_det_eq_lem_23, d, d'] at h
    exact ⟨W, a, mul_left_cancel₀ (pow_ne_zero 2 aux_sym_7933) (by rw [← h]; ring),
      fun v => absurd ((dvd_pow_self _ two_ne_zero).trans v) u⟩

variable (hC : AuxNs39) (hI : detRingHomComplexDef_2)
include hC hI

theorem aux_lem_21070 (c : auxDef_3070 x) (a : aux_sym_8668 x s) (b : aux_sym_8668 x t) (pr : AuxNs369 Y) (h : aux_sym_9908 Y s t) : AuxNs6552 x Y.det := by
  obtain ⟨σ, e⟩ := a.symm
  obtain ⟨y, f⟩ := aux_sym_1139 σ t
  obtain ⟨Z, u, v, w⟩ := move hI (aux_sym_5766 hC c a.choose_spec) h e f
  exact ⟨y, Z, b.trans ⟨σ, f⟩, w pr, u, v⟩

theorem aux_lem_10003 (c : auxDef_3070 x) (h : ∀ n, AuxNs6552 x n → Squarefree (ordCompl[p] n.natAbs)) : auxDef_1821 p x :=
  fun t X Y Z j aux_sym_861 aux_sym_9633 h_step_48014 aux_sym_8599 aux_sym_2906 aux_sym_6010 => by
    have a := h _ (aux_lem_21070 hC hI c (j 0) (j 1) aux_sym_861 aux_sym_8599)
    obtain ⟨k, -, e⟩ := det_eq_lem_5 (aux_sym_5766 hC c (j 0).choose_spec) h_step_48014 aux_sym_6010 (aux_sym_2906.aux_sym_158 aux_sym_8599)
    refine ⟨a, aux_eq_lem_8762 (k := ordCompl[p] k.natAbs) a (h _ (aux_lem_21070 hC hI c (j 1) (j 2) aux_sym_9633 aux_sym_2906))
      (h _ (aux_lem_21070 hC hI c (j 0) (j 2) h_step_48014 aux_sym_6010)) ?_⟩
    simp only [aux_sym_92, sq, ← Nat.ordCompl_mul, ← Int.natAbs_mul]
    rw [← sq, ← e, det_mul, mul_comm]

theorem aux_sym_3478 [Fact l.Prime] (c : auxDef_3070 x) {N : ℕ} (aux_sym_3759 : N ≠ 0) (hN : ∀ n, AuxNs6552 x n → n ∣ N) {n : ℤ} (w : AuxNs6552 x n)
    (w' : (l : ℤ) ∣ n) : ∃ B : aux_sym_10380, B.det = l ∧ aux_sym_8606 l x B := by
  obtain ⟨a, ⟨_, ⟨y, Y, j, pr, aux_sym_2906, rfl⟩, u⟩, v⟩ : ∃ a, (∃ n, AuxNs6552 x n ∧ (l : ℤ) ^ (a + 1) ∣ n) ∧
      ¬∃ n, AuxNs6552 x n ∧ (l : ℤ) ^ (a + 1 + 1) ∣ n := by
    by_contra! k
    obtain ⟨m, a, b⟩ : ∃ n, AuxNs6552 x n ∧ (l : ℤ) ^ (N + 1) ∣ n := N.rec ⟨n, w, by simpa⟩ k
    have := Nat.le_of_dvd aux_sym_3759.bot_lt (by exact_mod_cast b.trans (hN m a) : l ^ (N + 1) ∣ N)
    have := Nat.lt_pow_self (n := N + 1) (Fact.out : l.Prime).one_lt
    omega
  obtain ⟨B, d, -, e⟩ := aux_sym_302 (A := (aux_sym_27 l Y).adjugate) (by
    rw [← matrix_eq_lem_332, aux_sym_615, matrix_det_eq_lem_23, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (dvd_pow_self _ a.succ_ne_zero).trans u)
  refine ⟨B, d, fun y' Y' j' aux_sym_7211 h_step_41310 u' => aux_sym_1626 (matrix_eq_lem_332 l Y ▸ aux_ne_zero_lem_928 (aux_sym_8849 pr)) e (by_contra fun f => v ?_)⟩
  have h := h_step_41310.aux_sym_158 (aux_sym_7197 aux_sym_2906)
  obtain ⟨R, aux_sym_4631, aux_sym_2847⟩ := aux_exists_lem_453 h
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := det_eq_lem_5 (aux_sym_7545 c aux_sym_2906) aux_sym_4631 aux_sym_2847 h
  refine ⟨_, aux_lem_21070 hC hI c j j' aux_sym_4631 aux_sym_2847, (aux_sym_17 l).pow_dvd_of_dvd_mul_left _ (a := k ^ 2) (fun z => f ?_) ?_⟩
  · rw [← matrix_eq_lem_332, ← aux_sym_6601, aux_sym_5336, aux_sym_925, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 ((aux_sym_17 l).dvd_of_dvd_pow z),
      zero_smul]
  · rw [← aux_sym_5555, det_mul, matrix_det_eq_lem_23, pow_succ']
    exact mul_dvd_mul u' u

theorem det_eq_of_prime_lem [Fact l.Prime] (c : auxDef_3070 x) (g : aux_sym_8606 l x B) (b : aux_sym_9908 B x z) (d : B.det = l)
    (e : σ (aux_sym_10519 x) = aux_sym_10519 x') (f : σ (aux_sym_10519 z) = aux_sym_10519 z') : ∃ B', aux_sym_9908 B' x' z' ∧ B'.det = l ∧ aux_sym_8606 l x' B' := by
  obtain ⟨B', b', d', -⟩ := move hI c b e f
  rw [d] at d'
  refine ⟨B', b', d', fun y' Y' j pr h_step_41310 u => ?_⟩
  obtain ⟨y, h⟩ := aux_sym_1139 σ.symm y'
  have c' := aux_sym_5766 hC c e
  obtain ⟨Y, aux_sym_2906, aux_sym_5730, aux_sym_9633⟩ := move hI c' h_step_41310 (σ.symm_apply_eq.2 e.symm) h
  obtain ⟨W, aux_sym_3954, -, aux_sym_4404⟩ := aux_decl_310 (l := l) (b.aux_sym_158 (aux_sym_7197 aux_sym_2906)) (by
    rw [aux_sym_6601, matrix_eq_lem_332, g y Y ((aux_sym_8668.trans ⟨σ, e⟩ j).trans ⟨_, h⟩) (aux_sym_9633 pr) aux_sym_2906 (aux_sym_5730 ▸ u)])
  obtain ⟨W', h_step_10565, h_step_52201, -⟩ := move hI (aux_sym_7545 c aux_sym_2906) aux_sym_3954 (σ.symm_apply_eq.1 h).symm f
  rw [det_mul, matrix_det_eq_lem_23, d, sq, mul_assoc, mul_right_inj' (aux_sym_17 l).ne_zero] at aux_sym_4404
  have k : aux_sym_27 l (B' * (B'.adjugate * W')) = 0 :=
    aux_sym_2057.2 ⟨W', by rw [← Matrix.mul_assoc, mul_adjugate, d', smul_one_mul]⟩
  rw [← matrix_eq_lem_332, ← aux_sym_6601]
  rcases aux_sym_194 (aux_sym_7545 c' h_step_41310) (aux_sym_8849 pr) (aux_sym_7197 h_step_41310) ((aux_sym_7197 b').aux_sym_158 h_step_10565) (by
    rw [det_mul, matrix_det_eq_lem_23, matrix_det_eq_lem_23, d', h_step_52201, ← aux_sym_4404, aux_sym_5730]) with r | r
  · rwa [← r]
  · rwa [r, Matrix.mul_neg, ← neg_one_smul ℤ, aux_sym_925, smul_eq_zero_iff_right (by simp)] at k

variable [Fact p.Prime] {K : Type} [Field K] {ι : K →+* ℂ} {φ : matrixZmodDef_42 p}

theorem det_eq_lem_83 (N : ℕ) (aux_sym_3759 : N ≠ 0) (hN : ∀ n, AuxNs6552 x n → n ∣ N) (S : AuxNs3011 ι x φ) :
    ∃ (τ' : ℍ) (φ' : matrixZmodDef_42 p), AuxNs3011 ι τ' φ' ∧ φ'.det = φ.det ∧ auxDef_1821 p τ' := by
  induction N using Nat.strong_induction_on generalizing x φ with | _ N ih => ?_
  by_cases q : ∀ n, AuxNs6552 x n → Squarefree (ordCompl[p] n.natAbs)
  · exact ⟨x, φ, S, rfl, aux_lem_10003 hC hI S.cm q⟩
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at q
  obtain ⟨n, w, l, hl, q⟩ := q
  have := Fact.mk hl
  have aux_sym_2416 : (l : ℤ) * l ∣ n := by exact_mod_cast Int.natCast_dvd.2 (q.trans (Nat.ordCompl_dvd _ _))
  have aux_sym_3055 := dvd_of_mul_left_dvd aux_sym_2416
  have h_step_28287 := aux_sym_2416.trans (hN n w)
  have aux_sym_9127 : (l : ZMod p) ≠ 0 := fun z => Nat.not_dvd_ordCompl Fact.out
    (Int.natAbs_ne_zero.2 (ne_zero_of_dvd_ne_zero (by simpa) (hN n w)))
    (((ZMod.natCast_eq_zero_iff _ _).1 z).trans (dvd_of_mul_left_dvd q))
  obtain ⟨B, d, g⟩ := aux_sym_3478 hC hI S.cm aux_sym_3759 hN w aux_sym_3055
  obtain ⟨z, b⟩ := aux_sym_4418 (X := B) x (by rw [d]; exact_mod_cast hl.pos)
  obtain ⟨N, rfl⟩ : l ∣ N := by exact_mod_cast dvd_of_mul_left_dvd h_step_28287
  rw [Nat.cast_mul, mul_dvd_mul_iff_left (aux_sym_17 l).ne_zero] at h_step_28287
  have u : IsUnit (aux_sym_27 p B).det := by rw [aux_sym_615, d]; simpa
  have aux_sym_10678 := right_ne_zero_of_mul aux_sym_3759
  have aux_sym_7755 := aux_sym_7545 S.cm b
  have U := (isUnit_iff_isUnit_det _).2 u
  rw [← det_conj U φ]
  refine ih N (lt_mul_of_one_lt_left aux_sym_10678.bot_lt hl.one_lt) (x := z) aux_sym_10678 ?_ ⟨aux_sym_7755, fun e => S.ne ?_, ?_, fun σ h => ?_⟩
  · rintro _ ⟨z', R, ⟨σ, f⟩, aux_sym_4631, aux_sym_2847, rfl⟩
    obtain ⟨x', e⟩ := aux_sym_1139 σ x
    obtain ⟨B', b', d', g'⟩ := det_eq_of_prime_lem hC hI S.cm g b d e f
    obtain ⟨E, pE, aux_sym_9789⟩ := aux_exists_lem_453 ((aux_sym_7197 b').aux_sym_158 (aux_sym_2847.aux_sym_158 b))
    obtain ⟨W, aux_sym_3954, aux_sym_4404, k⟩ := det_eq_zero_of_prime_lem S.cm g g' ⟨σ, e⟩ b b' d d' pE aux_sym_9789 w aux_sym_3055
    have h := hN _ ⟨x', E, ⟨σ, e⟩, pE, aux_sym_9789, rfl⟩
    rw [Nat.cast_mul] at h
    by_cases v : (l : ℤ) ^ 2 ∣ E.det
    · obtain ⟨V, aux_sym_3048, -, aux_sym_3480⟩ := aux_decl_310 aux_sym_3954 (k v)
      rw [← aux_sym_4404, aux_sym_3480, sq, mul_assoc, mul_dvd_mul_iff_left (aux_sym_17 l).ne_zero] at h
      exact (det_lem_2 aux_sym_7755 aux_sym_4631 aux_sym_2847 aux_sym_3048).trans (dvd_of_mul_left_dvd h)
    refine (det_lem_2 aux_sym_7755 aux_sym_4631 aux_sym_2847 aux_sym_3954).trans (aux_sym_4404 ▸ ?_)
    by_cases v' : (l : ℤ) ∣ E.det
    · obtain ⟨m, hm⟩ := v'
      rw [hm, sq, mul_dvd_mul_iff_left (aux_sym_17 l).ne_zero] at v
      rw [hm, mul_dvd_mul_iff_left (aux_sym_17 l).ne_zero] at h
      exact hm ▸ ((aux_sym_17 l).coprime_iff_not_dvd.2 v).mul_dvd h_step_28287 h
    · exact ((aux_sym_17 l).coprime_iff_not_dvd.2 v').symm.dvd_of_dvd_mul_left h
  · rw [← U.mul_right_eq_zero, ← nonsing_inv_mul_cancel_right _ (aux_sym_27 p B * φ) u, e, Matrix.zero_mul]
  · rw [trace_mul_cycle, nonsing_inv_mul _ u, Matrix.one_mul, S.tr]
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    have e := a ▸ aux_sym_1468 r
    obtain ⟨z', f⟩ := aux_sym_1139 σ z
    obtain ⟨B', b', d', g'⟩ := det_eq_of_prime_lem hC hI S.cm g b d e f
    obtain ⟨W, aux_sym_3954, aux_sym_4404, -⟩ := det_eq_zero_of_prime_lem S.cm g g' ⟨σ, e⟩ b b' d d' (aux_sym_2612 (by simp)) (aux_sym_2244 _) w aux_sym_3055
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := zmod_eq_lem_148 hC hI S.cm b (aux_sym_2612 (d ▸ (aux_sym_17 l).squarefree)) a r
      (f.trans (aux_eq_lem_175 aux_sym_3954 (by simp [aux_sym_4404])).symm)
    refine ⟨Q, Q', M', c, a1, a2, r', U.mul_right_cancel ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one, o, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u]
    rw [← Matrix.mul_assoc, o, Matrix.smul_mul, Matrix.mul_assoc, k, Matrix.mul_smul, smul_comm]

omit [Fact p.Prime] in
theorem aux_decl_415 (hE : Ext) : AuxNs4442 := fun p _ K _ _ ι x φ _ S => by
  obtain ⟨j, hj⟩ := (hE K ι).2 (aux_sym_10519 x) fun σ h => by
    obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
    rw [aux_sym_1468 r, a]
  have f : {n | AuxNs6552 x n}.Finite := (Set.finite_iUnion (f := fun ι' : K →+* ℂ =>
    {n | ∃ y Y, ι' j = aux_sym_10519 y ∧ AuxNs369 Y ∧ aux_sym_9908 Y x y ∧ Y.det = n}) fun ι' => Set.Subsingleton.finite (by
      rintro _ ⟨y, Y, a, b, c, rfl⟩ _ ⟨y', Y', a', b', c', rfl⟩
      obtain ⟨Z, u, v, w⟩ := move (σ := .refl _) hI S.cm c rfl (a.symm.trans a')
      exact v ▸ Int.dvd_antisymm u.1.le c'.1.le (det_lem_2 S.cm (w b) u c') (det_lem_2 S.cm b' c' u))).subset
    fun n ⟨y, Y, ⟨σ, a⟩, b⟩ => Set.mem_iUnion.2 ⟨σ.toRingHom.comp ι, y, Y, by simp [hj, a], b⟩
  refine det_eq_lem_83 hC hI (∏ n ∈ f.toFinset, n).natAbs (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun n h => ?_))
    (fun n h => Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 h))) S
  obtain ⟨_, _, _, _, c, rfl⟩ := f.mem_toFinset.1 h
  exact c.1.ne'

omit [Fact p.Prime] in
theorem aux_decl_343 : Dual := fun p hp K _ _ ι x φ _ S d0 ce => by
  obtain ⟨B, d, aux_sym_3389, aux_sym_5270⟩ := aux_sym_302 d0
  obtain ⟨z, b⟩ := aux_sym_4418 (X := B) x (by rw [d]; exact_mod_cast hp.out.pos)
  have aux_sym_7755 := aux_sym_7545 S.cm b
  have pB := aux_sym_2612 (d ▸ (aux_sym_17 p).squarefree)
  refine ⟨z, !![0, 0; 1, 0], B, ⟨aux_sym_7755, fun e => by simpa using congrFun (congrFun e 1) 0, by simp, fun σ h => ?_⟩,
    by simp, aux_lem_10003 hC hI aux_sym_7755 ?_, b, d⟩
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    obtain ⟨z', f⟩ := aux_sym_1139 σ z
    obtain ⟨-, -, M', Y, m, -, -, -, y, aux_sym_5730, m0, o⟩ := zmod_aux hC hI S.cm b r f
    have U := (isUnit_iff_isUnit_det _).2 r.2.2.1
    obtain ⟨W, aux_sym_3954, -, aux_sym_4404⟩ := aux_decl_310 (l := p) (y.aux_sym_158 (a ▸ aux_sym_7197 b)) (by
      rw [aux_sym_6601, matrix_eq_lem_332]
      refine aux_sym_1626 (mt U.mul_right_eq_zero.1 S.ne) ?_ ?_
      · rw [← smul_eq_zero_iff_right m0, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← o, Matrix.mul_assoc, aux_sym_5270,
          Matrix.mul_zero]
      · rw [k, Matrix.mul_smul, ← Matrix.mul_assoc, aux_sym_5270, Matrix.zero_mul, smul_zero])
    rw [det_mul, matrix_det_eq_lem_23, aux_sym_5730, d, ← sq, left_eq_mul₀ (pow_ne_zero 2 (aux_sym_17 p).ne_zero)] at aux_sym_4404
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := zmod_eq_lem_148 hC hI S.cm b pB a r (f.trans (aux_eq_lem_175 aux_sym_3954 aux_sym_4404).symm)
    have e : M' 0 1 = 0 := by_contra fun e => aux_ne_zero_lem_928 (l := p) pB (ext fun i j => by
      have := congrFun (congrFun o 0) j
      simp only [mul_apply, Matrix.smul_apply, Fin.sum_univ_two, aux_sym_3389, Pi.zero_apply, mul_zero, zero_mul, zero_add, smul_zero,
        mul_eq_zero_iff_left e] at this
      fin_cases i
      exacts [congrFun aux_sym_3389 j, this])
    have n : M' 0 0 ≠ 0 := fun n => r'.2.2.1.ne_zero (by simp [det_fin_two, e, n])
    refine ⟨Q, Q', M', M' 1 1 / M' 0 0, a1, a2, r', ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [mul_apply, vecMul, dotProduct, e, n]
  · rintro _ ⟨z', R, ⟨σ, f⟩, aux_sym_4631, aux_sym_2847, rfl⟩
    obtain ⟨x', e⟩ := aux_sym_1139 σ x
    obtain ⟨B', b', d', -⟩ := move hI S.cm b e f
    obtain ⟨E, pE, aux_sym_9789⟩ := aux_exists_lem_453 ((aux_sym_7197 b').aux_sym_158 (aux_sym_2847.aux_sym_158 b))
    refine (aux_lem_3637 ce ⟨x', E, ⟨σ, e⟩, pE, aux_sym_9789, rfl⟩).squarefree_of_dvd ((Nat.ordCompl_dvd_ordCompl_of_dvd
      (Int.natAbs_dvd_natAbs.2 (det_lem_2 aux_sym_7755 aux_sym_4631 aux_sym_2847 (b'.aux_sym_158 (aux_sym_9789.aux_sym_158 (aux_sym_7197 b))))) p).trans (dvd_of_eq ?_))
    rw [det_mul, det_mul, matrix_det_eq_lem_23, d', d, Int.natAbs_mul, Int.natAbs_mul, Nat.ordCompl_mul, Nat.ordCompl_mul]
    simp [hp.out.factorization_self, Nat.div_self hp.out.pos]

end AuxNs3512.D
