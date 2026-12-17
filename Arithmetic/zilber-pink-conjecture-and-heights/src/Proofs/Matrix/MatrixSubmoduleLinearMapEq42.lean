import Proofs.IntermediateField.IntermediateFieldMatrixTraceIff
import Proofs.Polynomial.PolyMatrixSubmodule22

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5183
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : aux_sym_8101 r} {s : Finset (aux_sym_8101 r)} {col I : Finset (Fin r)}

theorem aux_eq_lem_6130 {π : ℤ} : #(aux_sym_10408 s I π) = #{m ∈ s | Even (aux_sym_9748 I m + π)} := by
  rw [card_filter, aux_sym_10408, card_filter]
  exact sum_coe_sort s fun m => if Even (aux_sym_9748 I m + π) then 1 else 0
section
variable {R : Type} [Ring R] {K K' S T Z : R} (i : K * K' = 1) (a : S * K = K' * S ∧ S * K' = K * S) (b : T * K = K' * T ∧ T * K' = K * T)
  (c : S * T = T * S)
include i a b c
theorem aux_decl_324 [IsDedekindFiniteMonoid R] (s : S * S = 1) (t : T * T = 1) (d : S * Z = -(Z * S))
    (e : T * (K' * Z * K) = -(K' * Z * K * T)) : K ^ 4 * Z = Z * K ^ 4 := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z * T = -(K' * K' * Z * K * K) := by
    linear_combination (norm := noncomm_ring) K' * e * T * K - K' * b.2 * Z * K * T * K - j * T * Z * K * T * K -
      T * Z * K * b.1 - T * Z * i * T - K' * K' * Z * K * t * K
  have g : S * (K' * K' * Z * K * K) = -(K * K * Z * K' * K' * S) := by
    linear_combination (norm := noncomm_ring) a.2 * K' * Z * K * K + K * a.2 * Z * K * K + K * K * d * K * K -
      K * K * Z * a.1 * K - K * K * Z * K' * a.1
  have h : K * K * Z * K' * K' = K' * K' * Z * K * K := by
    linear_combination (norm := noncomm_ring) g * S - S * f * S + c * Z * T * S + T * d * T * S - T * Z * c * S -
      T * Z * T * s - f - K * K * Z * K' * K' * s
  linear_combination (norm := noncomm_ring) K * K * h * K * K - K ^ 4 * Z * K' * j * K - K ^ 4 * Z * j +
    K * i * K' * Z * K ^ 4 + i * Z * K ^ 4
theorem aux_sym_10913 [IsDedekindFiniteMonoid R] (d : S * Z = -Z) (e : T * (K' * Z) = K' * Z) : K ^ 4 * Z = Z := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z = K' * K' * Z := by linear_combination (norm := noncomm_ring) K' * e - K' * b.2 * Z - j * T * Z
  have h : K * K * Z = K' * K' * Z := by
    linear_combination (norm := noncomm_ring) S * f + a.2 * K' * Z + K * a.2 * Z + K * K * d - c * Z - T * d + f
  linear_combination (norm := noncomm_ring) K * K * h + K * i * K' * Z + i * Z
end

theorem sum_prod_eq_of_finset_lem {ι : Type} (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [prod_insert m, sum_insert m, ih, zpow_add₀ (by norm_num)]
set_option maxHeartbeats 1000000 in
theorem aux_sym_7321 : auxDef_11884 := by
  intro r A ϖ s col E η μ w hη aux_sym_2926 I I' β π t
  classical
  have aux_sym_5940 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : aux_sym_8101 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => aux_sym_3073 A ϖ s col b - (c b : ℂ) • (aux_sym_3073 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [sum_prod_eq_of_finset_lem, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.aux_sym_7321 b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.aux_eq_zero_lem_1554 (t.aux_sym_7321 b m).1
  have aux_sym_9368 : ∀ b ∈ β, aux_sym_3073 A ϖ s col b * ((aux_sym_3073 A ϖ s col b)ᵀ * aux_sym_3073 A ϖ s col b) = aux_sym_3073 A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, aux_decl_188, aux_decl_278 (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.aux_sym_7321 b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have aux_sym_9616 : ∀ b ∈ β, (aux_sym_3073 A ϖ s col b)ᵀ * (aux_sym_3073 A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • aux_sym_92 fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, aux_sym_9616 b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, aux_decl_188, aux_decl_188, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.aux_sym_7321 b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have h_step_28263 : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (aux_sym_9368 b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, aux_sym_9368 b m, aux_sym_9616 b m, d, ← mul_assoc (aux_sym_3073 A ϖ s col b) (aux_sym_3073 A ϖ s col b),
      ← mul_assoc (aux_sym_3073 A ϖ s col b)ᵀ (aux_sym_3073 A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have aux_sym_3429 : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, aux_sym_9152 A I u → aux_sym_9152 A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (aux_sym_3073 A ϖ s col u) (aux_sym_3073 A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.aux_sym_1028 a a' (by omega)).trans (by simp [e]))
    have e := (t.aux_sym_7321 b m).2.2.2 b' m' n
    have a := (t.aux_sym_7321 b m).1
    have a' := (t.aux_sym_7321 b' m').1
    simp only [Y, w.aux_sym_1042]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.aux_sym_191 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.aux_sym_191 a' (by simp [e])).sub_right (((k _ _ a.aux_sym_191 a'.aux_sym_191 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have aux_sym_6829 : ∀ {M N : aux_sym_9930 s}, matrixDef_318 E M → matrixDef_318 E N → matrixDef_318 E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have h_step_43641 : matrixDef_318 E (1 : aux_sym_9930 s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  obtain ⟨K, K', ⟨aux_sym_5270, aux_sym_5336⟩, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ : ∃ K K' : aux_sym_9930 s, (K * K' = 1 ∧ matrixDef_318 E K ∧ matrixDef_318 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → AuxStruct196 (aux_decl_370 A ϖ s col I₁) K K' ∧ AuxStruct196 (aux_decl_370 A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : aux_sym_9930 s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have aux_sym_638 := fun b m => (t.aux_sym_7321 b m).1
    clear y2
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨by simp, h_step_43641, h_step_43641, by simp⟩, by simp [AuxStruct196], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 aux_sym_9368 aux_sym_9616 h_step_28263 aux_sym_638 ⊢
      obtain ⟨G, G', ⟨aux_sym_6713, g1, g2, aux_sym_8244⟩, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421⟩ := ih c0.2 aux_sym_9368.2 aux_sym_9616.2 h_step_28263.2
        (fun a m a' m' => aux_sym_3429 a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) aux_sym_638.2 x1.2
      have cg : Commute (Y b) G := (aux_sym_1654 _).1 fun a m => aux_sym_3429 b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u1, aux_sym_8753⟩ := gen c0.1 h_step_28263.1 aux_sym_6713 cg
      have i := eq_of_complex_lem_613 c0.1 h_step_28263.1 u
      have aux_sym_9789 : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have aux_sym_1326 : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have aux_sym_549 : ∀ Y : aux_sym_9930 s, matrixDef_318 E Y → matrixDef_318 E (aux_sym_2730 (c b) u Y) := fun Y a p q => add_mem (h_step_43641 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) aux_sym_1326) (add_mem (one_mem _) (mul_mem aux_sym_9789 (pow_mem aux_sym_1326 2)))) (add_mem (a p q) (mul_mem aux_sym_1326 (aux_sym_6829 a a p q))))
      have aux_sym_4653 : matrixDef_318 E (Y b) := fun p q => sub_mem (of_intermediate_field_complex_lem_16 E p q) (mul_mem aux_sym_9789 (of_intermediate_field_complex_lem_16 E q p))
      have c1 : Commute G (aux_sym_2730 (c b) u (Y b)) := aux_eq_lem_15766 u cg.symm
      have c2 : G' * aux_sym_2730 (c b) u (-Y b) = aux_sym_2730 (c b) u (-Y b) * G' := aux_eq_lem_15766 u (by
        rw [← mul_one (G' * _), ← aux_sym_6713, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 aux_sym_6713, one_mul])
      refine ⟨G * aux_sym_2730 (c b) u (Y b), aux_sym_2730 (c b) u (-Y b) * G', ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, aux_sym_6713], aux_sym_6829 g1 (aux_sym_549 _ aux_sym_4653),
        aux_sym_6829 (aux_sym_549 _ fun p q => neg_mem (aux_sym_4653 p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := prod_of_complex_lem_11 (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) aux_sym_5940
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (aux_sym_5940 i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, aux_sym_8244, ← mul_assoc,
          show (aux_sym_2730 (c b) u (Y b))ᴴ = aux_sym_2730 (c b) u (Y b)ᴴ by simp [aux_sym_2730], ← aux_eq_lem_15766 (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, aux_eq_lem_12537, show (aux_sym_3073 A ϖ s col b)ᵀᴴ = aux_sym_3073 A ϖ s col b by rw [← aux_eq_lem_12537, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := complex_lem_147 c0.1 (w.aux_decl_27 _ (aux_mem_lem_1690 (aux_sym_638.1.mono l))) (w.aux_decl_27 _ (w.aux_mem_lem_2144 (aux_sym_638.1.mono l))) x1.1 aux_sym_9616.1 aux_sym_9368.1 u
        exact ⟨(aux_sym_10718 I₁ l).1.mul a.1, a.2.mul (aux_sym_10718 I₁ l).2⟩
      · rw [← mul_assoc, (aux_sym_1654 T).1 a.2, mul_assoc, aux_eq_lem_15766 u a.1, mul_assoc]
      · rw [← mul_assoc, (aux_sym_1654 T).2 a.2, mul_assoc, aux_eq_lem_15766 u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, aux_sym_4651 Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (aux_eq_lem_15766 u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : aux_sym_2730 (c b) u (Y b) * Z = Z := by simp [aux_sym_2730, add_mul, mul_assoc, aux_sym_8753 Z e]
        have := aux_sym_421 Z (by simpa only [c1.mul_pow, pow_succ (aux_sym_2730 (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], aux_sym_8753 Z e, this.2⟩
  have h_step_45392 := mul_eq_one_comm.1 aux_sym_5270
  have aux_sym_4982 : ∀ i π, aux_sym_5955 (aux_sym_10408 s (I' i) π) * K = K' * aux_sym_5955 (aux_sym_10408 s (I' i) π) ∧ aux_sym_5955 (aux_sym_10408 s (I' i) π) * K' = K * aux_sym_5955 (aux_sym_10408 s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((aux_sym_3657 _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← aux_sym_5270, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, aux_sym_5270, mul_one]
    · have a := (t.aux_sym_7321 b m).2.2.1 i
      have a' : Odd (aux_sym_9748 (I' i) (-b)) := by simpa [aux_sym_9748] using a
      simp only [Y, w.aux_sym_1042, mul_sub, mul_smul_comm, complex_eq_lem_466, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, aux_sym_5955 U * aux_sym_5955 V = aux_sym_5955 V * aux_sym_5955 U := fun _ _ => aux_sym_4684 _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun I₁ l => ⟨⟨aux_sym_5270, aux_sym_5336⟩, fun σ => ((aux_sym_3657 _).1 fun b m => ?_).symm, fun X m => ⟨(aux_sym_5555 I₁ l).1 X m, (aux_sym_5555 I₁ l).2 X m⟩⟩,
    fun C h => (aux_sym_3657 C).1 fun b m => h _ (sub_mem (aux_mem_lem_1690 (t.aux_sym_7321 b m).1) (Submodule.smul_mem _ _ (w.aux_mem_lem_2144 (t.aux_sym_7321 b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : aux_sym_8101 r, b ⬝ᵥ μ σ = 0 → Commute (aux_sym_3073 A ϖ s col b) (aux_sym_92 fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((aux_lem_23092 _).trans (by rw [e, zero_smul]))
    have e := (t.aux_sym_7321 b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.aux_sym_1042]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := aux_sym_9236 Z (aux_decl_324 aux_sym_5270 (aux_sym_4982 0 _) (aux_sym_4982 1 _) (tt _ _) (aux_eq_lem_6080 _) (aux_eq_lem_6080 _) a0 a1)
    rw [mul_assoc K', (aux_sym_3657 Z).1 fun b m => (e b m).symm, ← mul_assoc K', h_step_45392, one_mul] at a1
    obtain ⟨r1, -, aux_sym_1252⟩ := aux_ne_zero_lem_1089 m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ aux_sym_1252 r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (aux_eq_lem_16405 (smul_right_injective _ (sq b k) c1) n)
      have z := (t.aux_sym_7321 b k).2.1 _ ⟨σ, rfl⟩
      have aux_sym_10146 := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have aux_sym_10046 := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.aux_sym_273, aux_sym_1252.1, (t.aux_sym_7321 b k).1.1] at aux_sym_10146
      rw [w.aux_sym_273, aux_sym_1252.1, (t.aux_sym_7321 b k).1.aux_sym_191.1, mulVec_neg, dotProduct_neg] at aux_sym_10046
      rw [w.aux_sym_7769, ← w.aux_sym_197] at aux_sym_10146 aux_sym_10046 ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => aux_sym_5955 (aux_sym_10408 s (I' i) (π i)) * Z = -(Z * aux_sym_5955 (aux_sym_10408 s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [aux_sym_5955, diagonal_mul, Matrix.neg_apply, mul_diagonal, aux_lem_25174] at this
    rw [← sub_add_cancel q.1 p.1, aux_eq_lem_4078] at this
    simp only [add_assoc, Int.even_add (m := aux_sym_9748 (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [aux_eq_lem_6130] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = aux_sym_10408 s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = aux_sym_10408 s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, aux_lem_25174]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨aux_sym_1305, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, aux_lem_25174] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (aux_sym_10408 s (I' 0) (π 0))ᶜ ∧ #W = #(aux_sym_10408 s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← aux_eq_lem_6130, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (aux_sym_10408 s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← aux_sym_1305, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (aux_sym_332 _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [aux_decl_188, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have aux_sym_1305 : ∀ p ∉ V 0, (aux_decl_188 (V 0) *ᵥ x) p = 0 := fun p h => by simp [aux_decl_188, mulVec_diagonal, h]
  generalize aux_decl_188 (V 0) *ᵥ x = x at a b n aux_sym_1305
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, aux_decl_188, mulVec_diagonal, h] using congrFun a p
  obtain ⟨aux_sym_6713, g1⟩ := aux_sym_4183 (of fun p _ => x p) (aux_sym_10913 aux_sym_5270 (aux_sym_4982 0 (π' 0)) (aux_sym_4982 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, aux_sym_5955, h, aux_sym_1305]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, aux_sym_5955, h, f1]))
  rw [← aux_sym_6713, ← mul_assoc, h_step_45392, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (aux_sym_1305 p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, aux_sym_92, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

end aux_sym_6671.aux_sym_5183
