import Proofs.IntermediateField.IntermediateFieldPolyMatrix39
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.MvPolynomial.MvpolyPolyMatrix202
import Proofs.Matrix.MatrixDetFinrank20
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7303
open Matrix
structure aux_sym_1830 (B : ℝ) (d : ℂ) : Prop where
  int : IsIntegral ℤ d
  le : ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
  deg : d = 0 ∨ aux_sym_235 (Real.exp B - 1) d
def AuxNs173 {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, aux_sym_1830 B (s * x i)
def finrankSubmoduleComplexDef_6 : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, aux_sym_1830 B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, aux_sym_1830 (ρ * (B + ρ)) (v j)}
theorem ext : auxDef_10730 := aux_lem_14575 fun L c => (aux_sym_9078.F.aux_lem_3728 L c).1
variable {B B' : ℝ} {x y : ℂ} {n : ℕ}
theorem aux_sym_1830.aux_sym_6542 (h : aux_sym_1830 B x) : W.aux_sym_1830 B x := ⟨h.1, h.2⟩
theorem aux_sym_8114 (B : ℝ) : B ≤ Real.exp B - 1 := by linarith [Real.add_one_le_exp B]
theorem aux_sym_8751 (b : 0 ≤ B) (b' : 0 ≤ B') : Real.exp B - 1 + (Real.exp B' - 1) ≤ Real.exp (B + B') - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_nonneg (b.trans (aux_sym_8114 B)) (b'.trans (aux_sym_8114 B'))]
theorem aux_sym_1440 (b : 0 ≤ B) (b' : 0 ≤ B') (l : n ≤ Real.exp B') : n * (Real.exp B - 1) ≤ Real.exp (B' + B) - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right l (b.trans (aux_sym_8114 B)), aux_sym_8114 B']
theorem aux_sym_1830.aux_sym_6 (h : aux_sym_1830 B x) (x0 : x ≠ 0) : 0 ≤ B := (h.3.resolve_left x0).elim fun _ a => Real.one_le_exp_iff.1 (sub_nonneg.1 a.1.aux_sym_6)
theorem aux_sym_1830.aux_sym_92 (h : aux_sym_1830 B x) (b : 0 ≤ B) : aux_sym_235 (Real.exp B - 1) x :=
  h.3.elim (fun e => ⟨⊥, aux_lem_8385.mono (b.trans (aux_sym_8114 B)), e ▸ zero_mem _⟩) id
theorem aux_sym_1830.aux_decl_157 {K} {t : ℝ} (h : W.aux_sym_1830 B x) (k : aux_sym_789 t K) (m : x ∈ K) (l : t ≤ Real.exp B - 1) : aux_sym_1830 B x := ⟨h.1, h.2, .inr ⟨K, k.mono l, m⟩⟩
theorem exp_mem_of_complex_finset_lem {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, aux_sym_1830 B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (l : s.card ≤ Real.exp B') :
    ∃ K, aux_sym_789 (Real.exp (B' + B) - 1) K ∧ ∀ i ∈ s, f i ∈ K :=
  (card_mem_of_complex_finset_lem s fun i m => (h i m).aux_sym_92 b).imp fun _ a => ⟨a.1.mono (aux_sym_1440 b b' l), a.2⟩
namespace P
theorem mono (h : aux_sym_1830 B x) (hB : B ≤ B') : aux_sym_1830 B' x :=
  ⟨h.1, (W.aux_sym_3091.mono h.aux_sym_6542 hB).2, h.3.imp_right (·.mono (sub_le_sub_right (Real.exp_le_exp.2 hB) 1))⟩
theorem aux_sym_256 : aux_sym_1830 B 0 := ⟨isIntegral_zero, W.aux_sym_3091.aux_sym_256.2, .inl rfl⟩
theorem aux_sym_62 : aux_sym_1830 0 1 := .aux_decl_157 W.aux_sym_3091.aux_sym_62 aux_lem_8385 (one_mem _) (aux_sym_8114 0)
theorem mul (h : aux_sym_1830 B x) (h' : aux_sym_1830 B' y) : aux_sym_1830 (B + B') (x * y) := ⟨h.1.mul h'.1, (W.aux_sym_3091.mul h.aux_sym_6542 h'.aux_sym_6542).2, or_iff_not_imp_left.2 fun z =>
  have a := h.aux_sym_6 (left_ne_zero_of_mul z)
  have b := h'.aux_sym_6 (right_ne_zero_of_mul z)
  ((h.aux_sym_92 a).aux_sym_105 (h'.aux_sym_92 b) fun _ => mul_mem).mono (aux_sym_8751 a b)⟩
theorem pow (h : aux_sym_1830 B x) (n : ℕ) : aux_sym_1830 (n * B) (x ^ n) := by
  induction n with
  | zero => simpa using aux_sym_62
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact mul ih h
theorem int (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : aux_sym_1830 B n := by
  obtain rfl | z := eq_or_ne n 0
  · simpa using aux_sym_256
  exact .aux_decl_157 ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩ aux_lem_8385 (intCast_mem _ n)
    (sub_nonneg.2 (le_trans (by exact_mod_cast Int.one_le_abs z) h))
theorem aux_sym_6061 (h : aux_sym_1830 B x) (q : ℕ) : aux_sym_1830 B ((-1) ^ q * x) := by
  simpa using mul (int (B := 0) ((-1) ^ q) (by simp)) h
theorem aux_decl_100 {ι : Type} (s : Finset ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ i ∈ s, aux_sym_1830 (b i) (f i)) :
    aux_sym_1830 (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_62
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem aux_sym_378 {ι : Type} (s : Finset ι) (c : ι → ℤ) (f : ι → ℂ) (h : ∀ i ∈ s, aux_sym_1830 B (f i))
    (hc : ∑ i ∈ s, |(c i : ℝ)| ≤ Real.exp B') : aux_sym_1830 (B' + B) (∑ i ∈ s, c i * f i) := by
  classical
  by_cases z : ∑ i ∈ s, c i * f i = 0
  · rw [z]; exact aux_sym_256
  obtain ⟨i, m, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have l : ((s.filter (c · ≠ 0)).card : ℝ) ≤ Real.exp B' := le_trans (by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with e
    exacts [by exact_mod_cast Int.one_le_abs e, by simp]) hc
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ := exp_mem_of_complex_finset_lem _ (fun j m => h j (Finset.mem_filter.1 m).1) ((h i m).aux_sym_6 (right_ne_zero_of_mul a))
    (Real.one_le_exp_iff.1 (le_trans (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2
      ⟨m, Int.cast_ne_zero.1 (left_ne_zero_of_mul a)⟩⟩)) l)) l
  refine .aux_decl_157 (W.aux_sym_3091.aux_sym_378 s c f (fun i m => (h i m).aux_sym_6542) hc) aux_sym_5336 (sum_mem fun j m => ?_) le_rfl
  by_cases e : c j = 0
  · rw [e, Int.cast_zero, zero_mul]; exact zero_mem _
  · exact mul_mem (intCast_mem _ _) (aux_sym_5555 j (Finset.mem_filter.2 ⟨m, e⟩))
theorem det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, aux_sym_1830 B (M i j)) : aux_sym_1830 (r * (B + r)) M.det := by
  rw [det_apply']
  refine mono (aux_sym_378 (B' := r * r) Finset.univ (fun σ : Equiv.Perm (Fin r) => (Equiv.Perm.sign σ : ℤ)) _
    (fun σ _ => aux_decl_100 Finset.univ _ (fun _ => B) fun i _ => h _ _) ?_) (by simp; linarith)
  have e : ∀ σ : Equiv.Perm (Fin r), |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Real.exp_nat_mul]
  refine le_trans (by exact_mod_cast Nat.factorial_le_pow r) (pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ r)
  linarith [Real.add_one_le_exp (r : ℝ)]
theorem aux_sym_6646 : finrankSubmoduleComplexDef_6 := by
  intro ι κ _ a B ρ hB ha hρ x hx
  obtain ⟨r, I, hr, h⟩ := W.aux_sym_3091.aux_decl_801 a
  refine Submodule.span_mono ?_ (h x hx)
  rintro v ⟨h1, h2⟩
  refine ⟨h1, fun j => ?_⟩
  rcases h2 j with e | ⟨J, q, e⟩ <;> rw [e]
  · exact aux_sym_256
  · have : (r : ℝ) ≤ ρ := by exact_mod_cast hr.trans hρ
    exact mono (aux_sym_6061 (det _ fun p q => ha _ _) q) (by gcongr)
theorem star (h : aux_sym_1830 B x) : aux_sym_1830 B (star x) := ⟨h.1.map (starRingEnd ℂ).toIntAlgHom, fun σ => h.2 ((starRingAut (R := ℂ)).trans σ),
  h.3.imp (fun e => by simp [e]) (·.map starRingAut)⟩
theorem aux_lem_363 (hn : 0 < n) (hB : 0 ≤ B) (h : aux_sym_1830 B (x ^ n)) : aux_sym_1830 (B + n) x := ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact (le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))).trans
      (Real.exp_le_exp.2 (le_add_of_nonneg_right n.cast_nonneg)),
  .inr (((h.aux_sym_92 hB).aux_lem_363 hn (y := Real.exp n - 1) (by linarith [aux_sym_8114 n, aux_sym_8114 (Real.exp n - 1)])).mono (aux_sym_8751 hB n.cast_nonneg))⟩
theorem aux_sym_6651 (hn : 0 < n) (h : x ^ n = 1) : aux_sym_1830 n x := by simpa using aux_lem_363 hn le_rfl (h ▸ aux_sym_62)
theorem aux_sym_377 {K : IntermediateField ℚ ℂ} [i : FiniteDimensional ℚ K] (h : W.aux_sym_1830 B x) (m : x ∈ K) (l : Module.finrank ℚ K ≤ Real.exp B) :
    aux_sym_1830 B x := .aux_decl_157 h ⟨i, l⟩ m (aux_sym_8114 B)
theorem aux_sym_1032 {ι : Type} [Fintype ι] {f : ι → ℂ} {t : ℝ} (h : W.aux_sym_1830 (t + B + B') x) (a : ∀ i, aux_sym_1830 B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (t0 : 0 ≤ t)
    (l : Fintype.card ι ≤ Real.exp t) (T : Finset ℂ) (c : T.card ≤ Real.exp B') (o : ∀ σ : ℂ ≃+* ℂ, (∀ i, σ (f i) = f i) → σ x ∈ T) :
    aux_sym_1830 (t + B + B') x := by
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ := exp_mem_of_complex_finset_lem Finset.univ (fun i _ => a i) b t0 l
  obtain ⟨L, l1, -, aux_sym_1247⟩ := aux_sym_5336.aux_sym_1032 ext h.1.tower_top T c fun σ e => o σ fun i => e _ (aux_sym_5555 i (Finset.mem_univ i))
  exact .aux_decl_157 h l1 aux_sym_1247 (le_trans (add_le_add le_rfl (aux_sym_8114 _)) (aux_sym_8751 (add_nonneg t0 b) b'))
theorem aux_decl_274 (h : aux_sym_1830 B x) (l : B ≤ n) : aux_sym_4729.aux_sym_1701 (aux_sym_4729.A 1 n) x := by
  have e : ∀ k : ℕ, Real.exp k ≤ 2 ^ (2 * k) := fun k => by
    rw [← Real.exp_one_pow, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) k
  obtain ⟨P, p0, p1, p2, aux_sym_838⟩ := ((mono h l).aux_sym_92 n.cast_nonneg).aux_decl_80 ext h.1 (b := 2 * n) (n := 2 ^ (2 * 2 ^ (2 * n)))
    (fun σ => ((mono h l).2 σ).trans (e n)) (le_trans (Real.exp_le_exp.2 (show _ ≤ ((2 ^ (2 * n) : ℕ) : ℝ) by
      push_cast; linarith [e n])) (by exact_mod_cast e (2 ^ (2 * n))))
  have m := ack_mono_right 3
  have k := aux_sym_4729.K.AuxStruct196.aux_sym_1197 0
  have t : ∀ y, 2 ^ (2 * y) ≤ ack 3 (ack 3 y) := fun y => (k _).1.trans (m ((Nat.le_add_right _ 3).trans (k y).2))
  have a : 2 ^ (2 * 2 ^ (2 * n)) ≤ (ack 3)^[4] n := (t _).trans (m (m (t n)))
  have b : 2 * n ≤ 2 ^ (2 * 2 ^ (2 * n)) := Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans Nat.lt_two_pow_self.le)
  have c : 2 ^ ((2 * n + 1) * 2 ^ (2 * 2 ^ (2 * n))) ≤ aux_sym_4729.A 1 n := ((k _).1.trans (m (le_trans (by
    have := Nat.mul_le_mul (Nat.add_le_add_right (b.trans a) 1) a
    omega) (aux_sym_4729.K.AuxStruct196.aux_le_lem_2758 0 ((ack 3)^[4] n))))).trans ((aux_sym_4729.K.AuxStruct196.aux_sym_333 3 7 n).trans ((ack_mono_right 4 (le_trans (le_trans
      (by omega) (k (n + 1 + 1)).2) ((ack_succ_right_le_ack_succ_left 3 (n + 1)).trans (ack_succ_right_le_ack_succ_left 4 n)))).trans
        ((ack_succ_succ 4 n).ge.trans (ack_succ_right_le_ack_succ_left 5 n))))
  exact ⟨P, p0, p1.trans (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans Nat.lt_two_pow_self.le).trans c),
    fun j => (p2 j).trans (by exact_mod_cast c), aux_sym_838⟩
end P

end aux_sym_6671.aux_sym_7303
