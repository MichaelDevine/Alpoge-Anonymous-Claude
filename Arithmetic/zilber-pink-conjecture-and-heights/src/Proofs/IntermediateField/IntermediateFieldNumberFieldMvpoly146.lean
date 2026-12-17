import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe33
import Proofs.General.AuxDefs65
import Proofs.Polynomial.Poly12
import Proofs.MvPolynomial.MvpolyPolyMatrix182
set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718.AuxNs4730
def aux_sym_2926 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def aux_sym_3268 {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
open aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_5162 aux_sym_6671.aux_sym_5162.AuxNs5620 aux_sym_6671.aux_sym_5162.AuxNs4800 aux_sym_6671.aux_sym_2639.aux_sym_1633 AuxNs924 Finset Matrix
open Module (finrank)

open NumberField Height IntermediateField in
theorem aux_lem_23906 (r : ℕ) : aux_sym_2926 (fun h : aux_sym_2639.intermediateFieldFinrankRingHomDef => h r) (r + 2) := fun k x B f aux_sym_9577 h => by
  have : NumberField k := { to_finiteDimensional := f }
  have a : ∀ i, mulHeight₁ (⟨x i, (h i).1⟩ : k) ≤ Real.exp (finrank ℚ k * B) := fun i => by
    obtain ⟨d, d0, c⟩ := (h i).2
    have := IntermediateField.adjoin.finiteDimensional (K := k) (c d (.inl rfl)).1.tower_top
    have := NumberField.of_module_finite k k⟮d⟯
    rw [Real.exp_nat_mul]
    exact aux_sym_2116 (algebraMap k⟮d⟯ ℂ) (d := IntermediateField.AdjoinSimple.gen k d) (fun w => d0 (congrArg Subtype.val w)) c
  choose s s0 s1 s2 using fun i => exists_nat_le_mulHeight₁ (⟨x i, (h i).1⟩ : k)
  have aux_sym_1531 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have b : ∀ t : ℕ, t ≤ 2 ^ r → t * (finrank ℚ k * B) ≤ (finrank ℚ k + B + 2) ^ (r + 2) := fun t c => by
    rw [pow_add]
    exact mul_le_mul ((show (t : ℝ) ≤ 2 ^ r by exact_mod_cast c).trans (pow_le_pow_left₀ zero_le_two (by linarith) r))
      (by nlinarith [mul_nonneg aux_sym_1531 aux_sym_9577]) (by positivity) (by positivity)
  refine ⟨∏ i, s i, prod_pos fun i _ => Nat.pos_of_ne_zero (s0 i), ?_, fun i => ⟨?_, fun σ => ?_⟩⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (s0 i)]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero (s0 i)))).2
      ((s1 i).trans (a i))).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact b r Nat.lt_two_pow_self.le
  · have := map_isIntegral_int (algebraMap k ℂ) (s2 i)
    rw [map_mul, map_natCast] at this
    rw [← prod_erase_mul _ _ (mem_univ i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul this
  · exact (norm_le_lem_301 (σ.toRingHom.comp (algebraMap k ℂ)) ⟨x i, (h i).1⟩).trans ((a i).trans (Real.exp_le_exp.2
      (by simpa only [Nat.cast_one, one_mul] using b 1 Nat.one_le_two_pow)))

theorem aux_lem_24779 (n : ℕ) : aux_sym_2926 (fun h : intermediateFieldNumberFieldFinrankDef_30 => h n) (n * n + n + 4 + (2 * (n + 2) + 3)) := fun k X b fd hX hb => by
  obtain ⟨s, s0, s1, s2⟩ := aux_lem_23906 n k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, aux_sym_1319, aux_sym_6612, r1, r2, aux_sym_1252⟩ := AuxNs2621.aux_lem_18527 (fun L _ _ => ring_hom_complex_eq_lem_27) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, aux_sym_1319, aux_sym_6612, r1, r2, fun p v => aux_sym_1252 p v.ν v.σ v.aux_sym_2268 v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩

theorem aux_lem_24263 (d J : ℕ) : aux_sym_2926 (fun h : auxDef_12685 => h d J) ((2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1)) := fun X τ φ P a b e g i j => by
  let m : MonomialOrder (Fin d) := .degLex
  have dg : ∀ {μ ν}, m.toSyn μ < m.toSyn ν → μ.degree ≤ ν.degree := fun k => Finsupp.DegLex.monotone_degree (MonomialOrder.degLex_lt_iff.1 k).le
  have f : ∀ ν, {μ | m.toSyn μ < m.toSyn ν}.Finite := fun ν => (Finsupp.finite_of_degree_le ν.degree).subset fun μ => dg
  have c : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → (f ν).toFinset.card ≤ (J + 1) ^ d := fun ν l => (card_le_card_of_injOn
    (t := Fintype.piFinset fun _ => range (J + 1)) (fun μ i => μ i) (fun μ k => mem_coe.2 (Fintype.mem_piFinset.2 fun i => mem_range_succ_iff.2
      ((Finsupp.le_degree i μ).trans ((dg ((f ν).mem_toFinset.1 k)).trans l)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  have u : ∀ {x : ℂ} {k l : ℕ}, k ≤ l → aux_sym_6222 (X ^ k).exp x → aux_sym_6222 (X ^ l).exp x := fun l h =>
    h.mono (Real.exp_le_exp.2 (pow_le_pow_right₀ (by linarith) l))
  have lt : ∀ μ ν, m.toSyn μ < m.toSyn ν → (f μ).toFinset.card + 1 ≤ (f ν).toFinset.card := fun μ ν k => card_lt_card
    (Set.Finite.toFinset_ssubset_toFinset.2 ⟨fun _ z => lt_trans z k, fun z => lt_irrefl (m.toSyn μ) (z k)⟩)
  generalize (J + 1) ^ d = M at c ⊢
  have all : ∀ ν : Fin d →₀ ℕ, ν.degree ≤ J → aux_sym_6222 (X ^ ((2 * d + 2 * M + 6) * ((f ν).toFinset.card + 1))).exp (φ.coeff ν) := fun ν => by
    induction ν using (InvImage.wf m.toSyn wellFounded_lt).induction with
    | _ ν ih =>
      intro l
      obtain ⟨F, aux_sym_849, aux_sym_5369, aux_sym_4354⟩ := aux_sym_302 (B := (X ^ ((2 * d + 2 * M + 6) * (f ν).toFinset.card + 1)).exp) m ν _ (fun _ => (f ν).mem_toFinset) b g
        (fun l => u (k := 1) (Nat.le_add_left 1 _) (by rw [pow_one]; exact i l)) (fun μ k => have k := (f ν).mem_toFinset.1 k
          u (Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (lt μ ν k))) (ih μ k ((dg k).trans l))) j
      refine u ?_ ((AuxNs5620.lead _ F _ aux_sym_849 aux_sym_5369 aux_sym_4354).mono (aux_sym_373 a e (card_le_of_mvpoly_lem_16 le_rfl)))
      have := c ν l
      rw [Fintype.card_option, Fintype.card_fin, mul_add_one]
      omega
  exact fun ν l => u (Nat.mul_le_mul_left _ (Nat.succ_le_succ (c ν l))) (all ν l)

section
variable {σ : Type} [Fintype σ] {R n a : ℕ} {P Q : MvPolynomial σ ℚ} (b : aux_sym_6058 R) (c : Fintype.card σ ≤ R)
include b
omit [Fintype σ] in
theorem aux_lem_18243 (h : AuxNs30 (aux_sym_9569^[a] R) P) (k : AuxNs30 (aux_sym_9569^[a] R) Q) : AuxNs30 (aux_sym_9569^[4 + a] R) (P + Q) := by
  have := sum_of_card_lem_2 (s := univ) (f := ![P, Q]) ((K.P.aux_sym_105 b (k := 2)).trans (aux_sym_2349 a R)) fun i _ => by fin_cases i; exacts [h, k]
  rwa [Fin.sum_univ_two, ← Function.iterate_add_apply] at this
include c
theorem aux_lem_2302 (h : AuxNs30 (aux_sym_9569^[a] R) P) (k : AuxNs30 (aux_sym_9569^[a] R) Q) : AuxNs30 (aux_sym_9569^[8 + a] R) (P * Q) := by
  rw [Function.iterate_add_apply]; exact aux_lem_8308 (c.trans (aux_sym_2349 a R)) h k ((K.P.aux_sym_105 b).trans (aux_sym_2349 a R))
theorem sum_of_mvpoly_card_lem {ι : Type} [Fintype ι] (l : Fintype.card ι ≤ R) {f g : ι → MvPolynomial σ ℚ} (h : ∀ i, AuxNs30 (aux_sym_9569^[a] R) (f i))
    (k : ∀ i, AuxNs30 (aux_sym_9569^[a] R) (g i)) : AuxNs30 (aux_sym_9569^[4 + (8 + a)] R) (∑ i, f i * g i) := by
  rw [Function.iterate_add_apply]; exact sum_of_card_lem_2 (l.trans (aux_sym_2349 _ R)) fun i _ => aux_lem_2302 b c (h i) (k i)
theorem mvpoly_of_list_lem_2 {l r : ℕ} (H : aux_sym_7836.AuxNs4060 n l) (s : aux_sym_270 H.L R) (z : Fin r → σ) (w : List (Fin n × Fin r)) (i j : Fin n) :
    AuxNs30 (aux_sym_9569^[12 * w.length + 28] R) (aux_sym_197 H w (fun r => MvPolynomial.X (R := ℚ) (z r)) i j) := by
  have o := K.P.aux_sym_105 b (k := 1)
  have n1 := (Fintype.card_fin n).trans_le s.1
  have u : ∀ {P : MvPolynomial σ ℚ} (k) {l}, AuxNs30 (aux_sym_9569^[k] R) P → k ≤ l → AuxNs30 (aux_sym_9569^[l] R) P := fun _ _ h l => aux_sym_2248 h (aux_lem_25700 l R)
  have e : ∀ i j, AuxNs30 R ((1 : aux_sym_5046 n (MvPolynomial σ ℚ)) i j) := fun i j => by
    rw [one_apply]
    split_ifs
    exacts [mvpoly_lem_295 (aux_lem_17504 (c := 1) (by simpa using o) o), by simpa using mvpoly_lem_295 (σ := σ) (aux_sym_738 (K := ℚ) o)]
  induction w generalizing i j with
  | nil => exact u 0 (e i j) (by omega)
  | cons p w ih =>
    have E : ∀ i j, AuxNs30 R (ad H.L (MvPolynomial σ ℚ) (Pi.single p.1 1) i j) := fun i j => by
      simpa [aux_sym_6424.sum_eq_lem_148, Pi.single_apply] using mvpoly_lem_295 (σ := σ) (aux_lem_17504 (K := ℚ) (s.2 p.1 i j) o)
    have t : Ring.inverse (2 : MvPolynomial σ ℚ) = MvPolynomial.C (((2 : ℤ) : ℚ)⁻¹) := Ring.inverse_unit
      (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero))
    refine u _ (sum_of_mvpoly_card_lem (a := 12 * w.length + 28) b c n1 (fun j => u 28 ?_ (by omega)) fun i => ih i j) (by rw [List.length_cons]; omega)
    have x := aux_sym_10128 (K := ℚ) o (z p.2)
    show AuxNs30 _ (aux_sym_6671.aux_sym_5566.x H p.1 (MvPolynomial.X (z p.2)) i j)
    rw [aux_sym_6671.aux_sym_5566.x, t, sq, sq]
    exact aux_lem_18243 (a := 24) b (u _ (aux_lem_18243 (a := 8) b (u 0 (e i j) (by omega)) (aux_lem_2302 (a := 0) b c x (E i j))) (by omega)) (aux_lem_2302 (a := 16) b c
      (aux_lem_2302 (a := 8) b c (u 0 (mvpoly_lem_295 (aux_lem_4805 (aux_lem_17504 (by simpa using K.P.aux_sym_105 b (k := 2)) o))) (by omega)) (aux_lem_2302 (a := 0) b c x x))
      (u _ (sum_of_mvpoly_card_lem (a := 0) b c n1 (E i) fun i => E i j) (by omega)))
end

open MvPolynomial in
theorem matrix_complex_lem_42 (sl : finrankDef_27) (ι n : Type) [Fintype ι] [Fintype n] {R : ℕ} (b : aux_sym_6058 R) (c : Fintype.card ((ι × n × n) ⊕ n) ≤ R)
    (k : IntermediateField ℚ ℂ) (E : ℝ) (L : ι → Matrix n n ℂ) [FiniteDimensional ℚ k] (e : 2 ≤ E) (h : ∀ l i j, aux_sym_6222 E.exp (L l i j))
    (g : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) :
    ∃ M : Matrix n n ℂ, (∀ i j, M i j ∈ k ∧ aux_sym_6222 (E ^ A 3 (A 1 R)).exp (M i j)) ∧ (∀ l, L l * M = 0) ∧ ∀ z, (∀ l, L l *ᵥ z = 0) → M *ᵥ z = z := by
  classical
  have o := K.P.aux_sym_105 b (k := 1)
  have c' := (Fintype.card_sum).ge.trans c
  have l := aux_le_lem_2368 1 R
  have hc := fun (I : Set n) (j : n) => sl (ι × n × n) n (A 1 R)
    (Set.range (fun q : ι × n => ∑ r, X (.inl (q.1, q.2, r)) * X (.inr r)) ∪ (fun i => X (.inr i) - if i = j then 1 else 0) '' I) (aux_lem_9243 b 1)
    (by omega) (by omega) (by
      rintro _ (⟨q, rfl⟩ | ⟨i, -, rfl⟩)
      · exact aux_sym_2248 (sum_of_mvpoly_card_lem (a := 0) b c (by omega) (fun _ => aux_sym_10128 o _) fun _ => aux_sym_10128 o _) (aux_le_lem_5047 (k := 4 + (8 + 0)) b)
      beta_reduce
      split_ifs
      · rw [sub_eq_add_neg, show (-1 : MvPolynomial ((ι × n × n) ⊕ n) ℚ) = C ((-1 : ℤ) : ℚ) by simp]
        exact aux_sym_2248 (aux_lem_18243 (a := 0) b (aux_sym_10128 o _) (mvpoly_lem_295 (aux_lem_17504 (by simpa using o) o))) (aux_le_lem_5047 (k := 4 + 0) b)
      · rw [sub_zero]; exact aux_sym_10128 (o.trans l) _)
  obtain ⟨I, aux_sym_8671, aux_sym_10340⟩ := aux_lem_30067 (⨅ l, LinearMap.ker (L l).mulVecLin)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at aux_sym_8671 aux_sym_10340
  have u : ∀ v v', (∀ l, L l *ᵥ v = 0) → (∀ l, L l *ᵥ v' = 0) → (∀ i ∈ I, v i = v' i) → v = v' := fun v v' a b d =>
    sub_eq_zero.1 (aux_sym_8671 _ (fun l => by rw [mulVec_sub, a, b, sub_zero]) fun i m => sub_eq_zero.2 (d i m))
  have : ∀ j, ∃ v : n → ℂ, (∀ i, aux_sym_6222 (E ^ A 3 (A 1 R)).exp (v i)) ∧ (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun j => by
    have q : ∀ v : n → ℂ, (∀ f ∈ Set.range (fun q : ι × n => ∑ r, X (R := ℚ) (.inl (q.1, q.2, r)) * X (.inr r)) ∪
        (fun i => X (.inr i) - if i = j then 1 else 0) '' I, aeval (Sum.elim (fun q : ι × n × n => L q.1 q.2.1 q.2.2) v) f = 0) ↔
          (∀ l, L l *ᵥ v = 0) ∧ ∀ i ∈ I, v i = if i = j then 1 else 0 := fun v => by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Set.forall_mem_image]
      simp [funext_iff, mulVec, dotProduct, sub_eq_zero, apply_ite (aeval _)]
    obtain ⟨z, _, -, -, -, aux_sym_7014, aux_sym_619⟩ := hc I j (fun q => L q.1 q.2.1 q.2.2) (.adjoin ℚ (Set.range _)) E
      (IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨q, rfl⟩; exact (h q.1 q.2.1 q.2.2).aux_sym_299)) e
      (fun q => ⟨IntermediateField.subset_adjoin ℚ _ ⟨q, rfl⟩, h _ _ _⟩) ((aux_sym_10340 _).imp fun v => (q v).2)
    exact ⟨z, fun i => (aux_sym_7014 i).2, (q z).1 aux_sym_619⟩
  choose v v1 v2 v3 using this
  have m : ∀ l, L l * of (fun i j => v j i) = 0 := fun l => Matrix.ext fun i j => congrFun (v2 j l) i
  refine ⟨of fun i j => v j i, fun i j => ⟨aux_lem_2095 (fun L _ _ => ring_hom_complex_eq_lem_27) k (v1 j i).aux_sym_299 fun σ s => congrFun (u _ _ (g σ s _ (v2 j)) (v2 j) fun i m => ?_) i,
    v1 j i⟩, m, fun z a =>
      u _ _ (fun l => by rw [mulVec_mulVec, m, zero_mulVec]) a fun i m => by simp [mulVec, dotProduct, v3 _ i m]⟩
  simp [v3 j i m, apply_ite σ]

theorem aux_le_lem_277 (sl : finrankDef_27) (s : AuxStruct242) {R₀ : ℕ} (b₀ : aux_sym_6058 R₀) (aux_sym_10448 : aux_sym_270 s.H.L R₀) : ∃ c ≤ A 15 R₀, ∃ r ≤ A 9 R₀, aux_sym_3268 (fun h : complexDef_83 => h s) c r := by
  classical
  obtain ⟨c₀, c0, -, aux_sym_5892⟩ := (aux_sym_5566.aux_decl_435 ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩).aux_sym_6037 _ _ s.H s.hH.1 R₀ b₀ aux_sym_10448
  obtain ⟨c₁, -, aux_sym_1168⟩ := aux_sym_6671.aux_sym_5566.AuxNs1677 _ _ s.H s.hH.1
  have ok : ∀ c, aux_sym_6671.aux_sym_5566.AuxNs149 c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (aux_sym_1168 ⊤ ℂ ⊤ (ok _)).2
  have aux_sym_1136 := aux_lem_9243 b₀ 9
  have aux_sym_1120 := aux_lem_9243 aux_sym_1136 1
  have h_step_11793 := aux_sym_10448.1.trans (aux_le_lem_2368 9 R₀)
  have tb : A 9 R₀ * A 9 R₀ * (A 9 R₀ * A 9 R₀) ≤ A 1 (A 9 R₀) := (aux_sym_351 (aux_sym_351 le_rfl le_rfl) (aux_sym_351 le_rfl le_rfl)).trans (aux_le_lem_5047 (k := 2) aux_sym_1136)
  have aux_sym_8008 : aux_sym_270 s.H.L (A 1 (A 9 R₀)) := ⟨h_step_11793.trans (aux_le_lem_2368 _ _), fun i j k => (aux_sym_10448.2 i j k).trans (Nat.cast_le.2 ((aux_le_lem_2368 9 _).trans (aux_le_lem_2368 1 _)))⟩
  have a1 : A 3 (A 1 (A 1 (A 9 R₀))) * A 3 (A 1 (A 1 (A 9 R₀))) ≤ A 15 R₀ :=
    ((aux_sym_351 le_rfl le_rfl).trans (aux_le_lem_5047 (k := 1) (aux_lem_9243 (aux_lem_9243 aux_sym_1120 1) 3))).trans_eq (by simp only [aux_eq_lem_6854])
  refine ⟨_, a1, c₀, c0, fun k X L Λ q m fd hX hL g f e => ?_⟩
  clear a1
  change c₀ ≤ A 9 R₀ at c0
  generalize A 9 R₀ = S at *
  have t1 : 4 * (S * S) ≤ A 1 S ∧ 99 * S ≤ S * S ∧ s.s.N * s.s.N ≤ S * S ∧ 99 ≤ S := by
    unfold aux_sym_6058 at aux_sym_1136
    exact ⟨le_trans (Nat.mul_le_mul_right _ (by nlinarith)) tb, Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul h_step_11793 h_step_11793, by omega⟩
  clear tb
  generalize A 1 S = T' at *
  have h_step_48776 := aux_le_lem_2368 1 T'
  have a0 : 0 < A 3 (A 1 T') := K.P.aux_sym_105 (aux_lem_9243 (aux_lem_9243 aux_sym_1120 1) 3)
  have cd : Fintype.card ((Fin s.s.N × Fin s.s.N) ⊕ Fin c₀) ≤ T' := by simp; omega
  have hc := fun (w : List (Fin s.s.N × Fin c₀)) J (l : w.length ≤ c₀) => sl _ _ _ (aux_sym_3505 s.H s.μ w J) (aux_lem_9243 aux_sym_1120 1) (by simp; omega) (by simp; omega) (by
    rintro _ ⟨i, j, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact aux_sym_2248 (mvpoly_of_list_lem_2 aux_sym_1120 cd s.H aux_sym_8008 Sum.inr w i j) (aux_le_lem_3538 (by omega))
    · exact aux_sym_2248 (sum_of_mvpoly_card_lem aux_sym_1120 cd (by simp; omega) (mvpoly_of_list_lem_2 aux_sym_1120 cd s.H aux_sym_8008 Sum.inr w i) fun i => aux_sym_10128 ((K.P.aux_sym_105 aux_sym_1120).trans (aux_sym_2349 _ _)) _) (aux_le_lem_3538 (by omega)))
  obtain ⟨M, m1, aux_sym_1112, aux_sym_9946⟩ := matrix_complex_lem_42 sl (Fin 2) (Fin s.s.N) aux_sym_1120 (by simp; omega) k X L hX hL g
  obtain ⟨u, u1, aux_sym_8753, t, aux_sym_10939, u4⟩ := aux_sym_5892 ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [aux_sym_6671.aux_sym_5566.aux_lem_29525, aux_sym_6671.aux_sym_5566.aux_lem_29525, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) aux_sym_10939
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (aux_sym_8753 p k).1
  obtain ⟨w, z, rfl⟩ := aux_sym_204 u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have aux_sym_6643 : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have aux_sym_8265 : ∀ a, a ∈ aux_sym_8722 s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := hc w {i | s.H.wt i ∉ Λ} (v1.trans_le u1) (fun q => M q.1 q.2) k _ fd
    (hX.trans (le_self_pow₀ (by linarith) a0.ne')) (fun q => m1 _ _) ⟨z, (aux_iff_lem_1993 _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * aux_sym_197 s.H w z = q from u4.symm]
          exact (aux_sym_8265 _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (aux_sym_1112 l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [aux_iff_lem_1993] at aux_sym_4183
  have aux_sym_6869 : ∀ v, (∀ l, L l *ᵥ v = 0) → aux_sym_197 s.H w b *ᵥ v ∈ aux_sym_8722 s Λ := fun v h => (aux_sym_8265 _).2 fun i a => by
    rw [← aux_sym_9946 v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (aux_sym_4183.2 i a j) (v j))
  refine ⟨k', b, aux_sym_5336, aux_sym_5555, aux_sym_3657.trans (Nat.mul_le_mul_right _ (Nat.le_mul_self _)),
    fun i => ⟨(aux_sym_9236 i).1, aux_sym_6222.mono (aux_sym_9236 i).2 (Real.exp_le_exp.2 (by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _)) _))⟩,
    _, aux_mem_lem_1569 _ w aux_sym_6643 _ b fun i => Subring.subset_closure ⟨i, rfl⟩, aux_sym_4183.1, fun v => ⟨fun h => (e v).1 ((aux_sym_8265 _).2 (mem_of_matrix_submodule_lem_17 (R.1 q m).1.1
      (R.1 _ (aux_mem_lem_1569 _ w aux_sym_6643 ⊤ b fun _ => trivial)).1.1 _ (fun v a => (aux_sym_8265 _).1 (aux_sym_6869 v ((e v).1 ((aux_sym_8265 _).2 a)))) v ((aux_sym_8265 _).1 h))), aux_sym_6869 v⟩⟩
end aux_sym_4729.AuxNs5718.AuxNs4730
