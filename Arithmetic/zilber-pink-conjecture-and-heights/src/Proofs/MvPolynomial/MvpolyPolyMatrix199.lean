import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix28
import Proofs.Polynomial.PolyMatrixLinearMapLe
import Proofs.MvPolynomial.MvpolyPolyMatrixEq82

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs2366
open aux_sym_6671 Matrix Finset AuxNs924 K K.P
open aux_sym_6671.aux_sym_5183 hiding aux_sym_10453 aux_sym_2857 AuxNs30 aux_sym_9152 AuxNs34

section
variable {S : K.Sc} {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {M N : aux_sym_9930 ι}
theorem of_finset_lem_305 {r : ℕ} {A : aux_sym_3535 r} {ϖ v : aux_sym_8101 r} {s : Finset (aux_sym_8101 r)} {col} : aux_sym_10453 (S.aux_sym_326 j) (aux_sym_3073 A ϖ s col v) := fun p q => by
  rw [aux_sym_3073, of_apply]
  split_ifs
  exacts [aux_lem_32291 (S.aux_sym_8675 j) 1 (by omega) (by rw [aux_sym_178, show ∀ z : ℂ, z ^ 4 = z * z * (z * z) from fun z => by ring, aux_sym_6544]; simp), aux_sym_543]
omit [Fintype ι] in
theorem aux_decl_399 : aux_sym_10453 (S.aux_sym_326 j) (1 : aux_sym_9930 ι) := fun p q => by rw [one_apply]; split_ifs; exacts [aux_sym_9003, aux_sym_543]
theorem of_card_lem_97 {σ : Type} [Fintype σ] (a : Fintype.card σ ≤ S.aux_sym_326 1) (b : Fintype.card ι ≤ S.aux_sym_326 1) (f : ι → ι → σ) {R : ℕ} (l : S.aux_sym_326 4 ≤ R) :
    aux_sym_1601 R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
  have : aux_sym_4729.AuxNs30 R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
    rw [det_apply']
    refine aux_sym_2248 (sum_of_card_lem_2 (R := S.aux_sym_326 3) ?_ fun e _ => aux_sym_2248 (aux_lem_8308 (R := S.aux_sym_326 2) (a.trans S.up) ?_ (aux_sym_2248 (prod_mem_lem_28 a b
      fun i _ => aux_sym_10128 (aux_sym_105 (S.aux_sym_8675 1)) _) (S.aux_sym_212 1 8)) (aux_sym_105 (S.aux_sym_8675 2))) (S.aux_sym_212 2 8)) ((S.aux_sym_212 3 4).trans l)
    · rw [card_univ, Fintype.card_perm]
      exact ((Nat.factorial_le b).trans (aux_lem_14268 _)).trans ((S.aux_sym_212 1 1).trans S.up)
    · rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)]
      exact mvpoly_lem_295 (aux_lem_17504 (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; exact Int.ofNat_le.2 (aux_sym_105 (S.aux_sym_8675 2))) (aux_sym_105 (S.aux_sym_8675 2)))
  exact ⟨this.1, fun m => by simpa using ((AuxNs6209.aux_sym_1298 R _ (aux_sym_2284 (Int.castRingHom ℂ) (this.2 m))).2.2.2.2.2.2 _ (Rat.cast_intCast _).symm).2⟩
variable (c : ∀ j, #(univ : Finset ι) ≤ S.aux_sym_326 j)
include c
omit [DecidableEq ι] in
theorem aux_sym_6464 (a : aux_sym_10453 (S.aux_sym_326 j) M) (b : aux_sym_10453 (S.aux_sym_326 j) N) : aux_sym_10453 (S.aux_sym_326 (j + 2)) (M * N) := fun p q => aux_sym_10448 (c _) fun k _ => aux_sym_255 (a p k) (b k q)
theorem of_complex_lem_549 {d : ℝ} {u : ℚ} (a : aux_sym_1701 (S.aux_sym_326 6) (d : ℂ)) (b : aux_sym_1701 (S.aux_sym_326 6) (u : ℂ)) (y : aux_sym_10453 (S.aux_sym_326 6) M) : aux_sym_10453 (S.aux_sym_326 12) (aux_sym_2730 d u M) := fun p q =>
  aux_sym_68 (j := 11) (aux_decl_399 p q) (aux_sym_255 (j := 10) (aux_sym_255 (j := 9) (up (aux_sym_255 (aux_sym_6 (c := 2) (aux_sym_105 (S.aux_sym_8675 _))) b)) (aux_lem_4805 (aux_sym_68 (j := 8) aux_sym_9003 (aux_sym_255 (j := 7) (up a)
    (aux_sym_9765 b (aux_sym_105 (S.aux_sym_8675 _))))))) (aux_sym_68 (j := 9) (up (y p q)) (aux_sym_255 (j := 8) (up b) (aux_sym_6464 c y y p q))))
end
variable {F G : Sc}
theorem aux_sym_2405 (hG : aux_sym_10637 F G) : auxDef_11346 G := by
  intro r A ϖ s col E η μ w hη _ R b l
  have aux_sym_5940 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c : #s ≤ G R := (card_le_card_of_injOn (t := Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (wt A ϖ) (fun m a =>
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (w.aux_sym_2926 m a i))) fun m _ m' _ e => sub_eq_zero.1 (by_contra fun d => by
      have := w.pos _ d
      rw [mulVec_sub, ← w.aux_sym_10539, ← w.aux_sym_10539, sub_right_injective e, sub_self, dotProduct_zero] at this
      exact this.false)).trans (le_trans (by simp) ((aux_sym_32 (a := 3) ((aux_sym_105 b).trans (Nat.le_add_right _ _))
        (l.trans (Nat.le_add_right _ _))).trans (((aux_sym_6872 hG.1 b).aux_sym_212 0 1).trans (fin hG b 1))))
  refine ⟨c, fun p a i => ?_, fun I I' β t i => ?_⟩
  · obtain ⟨u, v⟩ := w.aux_sym_294 (P := fun m => (∀ i, 0 ≤ m i) ∧ ∑ i, m i ≤ #{m' ∈ s | ∑ i, m' i < ∑ i, m i}) (by simp) (fun m a i _ k =>
      ⟨fun j => add_nonneg (k.1 j) (by rw [Pi.single_apply]; split_ifs <;> simp), by
        have e : ∑ j, (m + Pi.single i 1 : aux_sym_8101 r) j = ∑ j, m j + 1 := by simp [sum_add_distrib]
        rw [e]
        exact k.2.trans_lt (Int.ofNat_lt.2 (card_lt_card ⟨monotone_filter_right _ fun _ _ h => by omega,
          fun h => (mem_filter.1 (h (mem_filter.2 ⟨a, by omega⟩))).2.false⟩))⟩) p a
    rw [abs_of_nonneg (u i)]
    exact (single_le_sum (fun j _ => u j) (mem_univ i)).trans (v.trans (Int.ofNat_le.2 ((card_filter_le _ _).trans c)))
  clear c
  obtain ⟨-, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, -⟩ := t.nd i
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.aux_lem_3710 (g1 a)
  refine ⟨_, A.submatrix g g, fun a => aux_sym_3073 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a),
    fun a => of_finset_lem_305 (S := aux_sym_6872 hG.1 b) (j := 0), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.aux_ne_zero_lem_262 _, of_intermediate_field_complex_lem_16 E, ?_, fun τ => by rw [aux_lem_23092, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.aux_decl_27, fun a => w.aux_sym_218.1.2 _ (g1 a)⟩,
    fun W h => w.aux_sym_218.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [aux_eq_lem_12537, prod_of_complex_lem_11 aux_sym_5940, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [aux_sym_5940]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.aux_sym_1028 (re a) (re b).aux_sym_191 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.aux_sym_1042, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.aux_eq_lem_10340 (re b), w.aux_sym_7695, w.aux_decl_190, Int.cast_smul_eq_zsmul]
    simp

theorem aux_sym_7321 (hG : aux_sym_10637 F G) : auxDef_8355 G := by
  intro r A ϖ s col E η μ w hη aux_sym_2926 R I I' β π h_step_33566 _ aux_sym_10836 hR t
  classical
  have aux_sym_5940 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : aux_sym_8101 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => aux_sym_3073 A ϖ s col b - (c b : ℂ) • (aux_sym_3073 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [aux_sym_5183.sum_prod_eq_of_finset_lem, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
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
    have k : ∀ u v, aux_sym_5183.aux_sym_9152 A I u → aux_sym_5183.aux_sym_9152 A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (aux_sym_3073 A ϖ s col u) (aux_sym_3073 A ϖ s col v) := fun u v a a' e =>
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
  let S := aux_decl_436 0 h_step_33566
  have cs : ∀ j, #(univ : Finset s) ≤ S.aux_sym_326 j := fun j => (card_univ.trans (Fintype.card_coe s)).trans_le (aux_sym_10836.trans (S.up j.zero_le))
  have : Nonempty s := ⟨⟨0, w.z.1⟩⟩
  choose! pp qq aux_sym_9366 using fun b (m : b ∈ β) => w.aux_sym_192 (t.aux_sym_7321 b m).1
  have aux_sym_6553 : S.aux_sym_326 (12 + 2 * #β) ≤ G R := by
    have a : #β ≤ #((univ : Finset s) ×ˢ (univ : Finset s)) := card_le_card_of_injOn (fun b => (pp b, qq b)) (fun _ _ => by simp)
      fun b m b' m' e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact add_left_cancel ((aux_sym_9366 b m).symm.trans (by rw [e1, e2, aux_sym_9366 b' m']))
    rw [card_product] at a
    have a' := a.trans (aux_sym_351 (x := R) (cs 0) (cs 0))
    have aux_sym_8407 : 65536 ≤ aux_sym_9569 R := h_step_33566.trans (aux_le_lem_10351 R)
    have aux_sym_6691 := aux_le_lem_10351 R
    exact (aux_le_lem_3177 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : R + (12 + 2 * #β) ≤ 4 * aux_sym_9569 R) ((aux_sym_351 (a := 4) (by omega) le_rfl).trans
      ((aux_sym_6872 hG.1 h_step_33566).aux_sym_212 0 2)))).trans ((aux_decl_362 hG.1 _).trans (((aux_sym_6872 hG.1 h_step_33566).aux_decl_289 1).ge.trans (fin hG h_step_33566 2))))
  have sY : ∀ b ∈ β, ∀ u : ℚ, (∃ k ≤ 80 * (Fintype.card s * Fintype.card s), (u : ℂ) = k) →
      aux_sym_10453 (S.aux_sym_326 12) (aux_sym_2730 (c b) u (Y b)) ∧ aux_sym_10453 (S.aux_sym_326 12) (aux_sym_2730 (c b) u (-Y b)) := fun b m u ⟨k, aux_sym_5336, aux_sym_5555⟩ => by
    have e : (c b : ℂ) = (∏ i, (η i : ℂ) ^ (pp b).1 i) * (∏ i, (η i : ℂ) ^ (qq b).1 i)⁻¹ := by
      simp only [c, aux_sym_9366 b m, Pi.add_apply, zpow_add₀ (aux_sym_5940 _), prod_mul_distrib, mul_inv,
        mul_inv_cancel_left₀ (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero ((pp b).1 i) (aux_sym_5940 i))]
      push_cast; rfl
    have c1 : aux_sym_1701 (S.aux_sym_326 1) (c b : ℂ) := by rw [e]; exact aux_sym_255 (j := 0) (hR (pp b)) (aux_lem_4805 (hR (qq b)))
    have u1 : aux_sym_1701 (S.aux_sym_326 1) (u : ℂ) := aux_sym_5555 ▸ aux_sym_6 (aux_sym_5336.trans ((aux_sym_351 ((aux_sym_105 h_step_33566).trans (aux_le_lem_10351 R)) (aux_sym_351 (cs 0) (cs 0))).trans (S.aux_sym_212 0 2)))
    have aux_sym_2778 : aux_sym_10453 (S.aux_sym_326 4) (Y b) := fun p q => aux_sym_6682 (of_finset_lem_305 p q) (aux_sym_255 c1 (of_finset_lem_305 q p))
    exact ⟨of_complex_lem_549 cs (up c1) (up u1) fun p q => up (aux_sym_2778 p q), of_complex_lem_549 cs (up c1) (up u1) fun p q => (congrArg _ (zero_sub _)).mp (aux_sym_6682 aux_sym_543 (aux_sym_2778 p q))⟩
  clear aux_sym_9366
  obtain ⟨K, K', aux_sym_1211, ⟨aux_sym_5270, aux_sym_5336⟩, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ : ∃ K K' : aux_sym_9930 s, (aux_sym_10453 (S.aux_sym_326 (12 + 2 * #β)) K ∧ aux_sym_10453 (S.aux_sym_326 (12 + 2 * #β)) K') ∧ (K * K' = 1 ∧ matrixDef_318 E K ∧ matrixDef_318 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → aux_sym_5183.AuxStruct196 (aux_decl_370 A ϖ s col I₁) K K' ∧ aux_sym_5183.AuxStruct196 (aux_decl_370 A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : aux_sym_9930 s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have aux_sym_638 := fun b m => (t.aux_sym_7321 b m).1
    clear y2 aux_sym_6553
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨aux_decl_399, aux_decl_399⟩, ⟨by simp, h_step_43641, h_step_43641, by simp⟩, by simp [aux_sym_5183.AuxStruct196], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 aux_sym_9368 aux_sym_9616 h_step_28263 aux_sym_638 sY ⊢
      obtain ⟨G, G', aux_sym_7356, ⟨aux_sym_6713, g1, g2, aux_sym_8244⟩, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421⟩ := ih c0.2 aux_sym_9368.2 aux_sym_9616.2 h_step_28263.2
        (fun a m a' m' => aux_sym_3429 a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) sY.2 aux_sym_638.2 x1.2
      have cg : Commute (Y b) G := (aux_sym_1654 _).1 fun a m => aux_sym_3429 b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u0, u1, aux_sym_8753⟩ := aux_lem_25563 c0.1 h_step_28263.1 aux_sym_6713 cg
      have i := eq_of_complex_lem_613 c0.1 h_step_28263.1 u
      have aux_sym_9789 : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have aux_sym_1326 : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have aux_sym_549 : ∀ Y : aux_sym_9930 s, matrixDef_318 E Y → matrixDef_318 E (aux_sym_2730 (c b) u Y) := fun Y a p q => add_mem (h_step_43641 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) aux_sym_1326) (add_mem (one_mem _) (mul_mem aux_sym_9789 (pow_mem aux_sym_1326 2)))) (add_mem (a p q) (mul_mem aux_sym_1326 (aux_sym_6829 a a p q))))
      have aux_sym_4653 : matrixDef_318 E (Y b) := fun p q => sub_mem (of_intermediate_field_complex_lem_16 E p q) (mul_mem aux_sym_9789 (of_intermediate_field_complex_lem_16 E q p))
      have c1 : Commute G (aux_sym_2730 (c b) u (Y b)) := aux_eq_lem_15766 u cg.symm
      have c2 : G' * aux_sym_2730 (c b) u (-Y b) = aux_sym_2730 (c b) u (-Y b) * G' := aux_eq_lem_15766 u (by
        rw [← mul_one (G' * _), ← aux_sym_6713, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 aux_sym_6713, one_mul])
      refine ⟨G * aux_sym_2730 (c b) u (Y b), aux_sym_2730 (c b) u (-Y b) * G', by
        rw [card_insert_of_notMem n]
        exact ⟨aux_sym_6464 cs aux_sym_7356.1 fun p q => up ((sY.1 u u0).1 p q) le_self_add, aux_sym_6464 cs (fun p q => up ((sY.1 u u0).2 p q) le_self_add) aux_sym_7356.2⟩,
        ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, aux_sym_6713], aux_sym_6829 g1 (aux_sym_549 _ aux_sym_4653),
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
  refine ⟨K, K', fun p q => aux_sym_8505 (aux_sym_1211.1 p q) aux_sym_6553, fun p q => aux_sym_8505 (aux_sym_1211.2 p q) aux_sym_6553, fun I₁ l => ⟨⟨aux_sym_5270, aux_sym_5336⟩, fun σ => ((aux_sym_3657 _).1 fun b m => ?_).symm, fun X m => ⟨(aux_sym_5555 I₁ l).1 X m, (aux_sym_5555 I₁ l).2 X m⟩⟩,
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

theorem aux_sym_18 (hG : aux_sym_10637 F G) : auxDef_8735 G := by
  intro r A ϖ s col E η μ w hη _ R I' π n g h_step_33566 aux_sym_10836 nR ⟨⟨c, _, h_step_857⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have aux_sym_5940 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : aux_sym_78 A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (aux_mem_lem_685 w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, aux_sym_9748 I' (m + (aux_sym_6987 g b - aux_sym_6987 g a)) = aux_sym_9748 I' m := fun m a b => aux_eq_lem_4078.trans (add_eq_left.2 (sum_eq_zero
    fun j u => aux_eq_zero_lem_1717 j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => h_step_857 i) j v)))
  have o' : ∀ m k, aux_sym_9748 I' (m + aux_sym_6987 g k) = aux_sym_9748 I' m := fun m k => by simpa [aux_eq_zero_lem_2065] using o m 0 k
  let U' : Finset s := {p | Even (aux_sym_9748 I' p.1 + π) ∧ #(aux_sym_78 A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (aux_sym_9748 I' p.1 + π) ∧ #(aux_sym_78 A ϖ g p) = 1 := by simp [U']
  have aux_sym_7769 : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (aux_sym_9748 I' m + π) ∧ aux_sym_78 A ϖ g m = {0}) ∧ aux_sym_78 A ϖ g p = {k} ∧ p.1 = m + aux_sym_6987 g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (aux_eq_lem_5606 w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (aux_eq_lem_5606 w c p.2 e 0).2⟩, e, by simp [aux_eq_zero_lem_2065]⟩
  have pB : ∀ m ∈ s, Even (aux_sym_9748 I' m + π) → aux_sym_78 A ϖ g m = {0} → aux_decl_188 U' * aux_sym_1872 s g m = aux_sym_1872 s g m := fun m a b e => Matrix.ext fun p k => by
    rw [aux_decl_188, diagonal_mul, aux_sym_1872, of_apply]
    by_cases q : p.1 = m + aux_sym_6987 g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (aux_sym_151 w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have aux_sym_4323 : ∀ C, aux_sym_1951 (aux_decl_370 A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → aux_sym_78 A ϖ g p = aux_sym_78 A ϖ g q := fun C k p q z =>
    aux_eq_lem_14216 fun i => (w.aux_eq_zero_lem_1647 (k _ (aux_mem_lem_2361 (w.aux_lem_3710 (mem_image_of_mem g (mem_univ i))).2)) z).1
  have h_step_24890 : aux_sym_1951 (aux_decl_370 A ϖ s col (univ.image g)) (aux_decl_188 U') := aux_lem_2951 w fun a b ne => (eq_of_complex_lem_952 fun p q e => by
    have := (aux_lem_30114 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, aux_lem_19389 w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (aux_sym_151 w c h₀ c₀ k).1⟩
  have aux_sym_3452 : ∀ x : aux_sym_9930 s, x.submatrix u u = (aux_sym_1872 s g m₀)ᵀ * x * aux_sym_1872 s g m₀ := fun x => Matrix.ext fun a b =>
    ((aux_sym_8287 w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (aux_sym_8287 w c h₀ c₀ _ _ a))).symm
  refine ⟨U', (and_iff_right_of_imp fun k₀ => ⟨⟨fun p a => aux_lem_25174.2 ((mU p).1 a).1, h_step_24890, fun C k => aux_lem_11769 fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    aux_lem_11769 fun p q z => ?_, k₀.imp fun _ => And.right⟩).2 ⟨aux_sym_5183.AuxNs30 A ϖ s g (of fun a b => .X (u a, u b)), fun p q => ?_, ?_⟩⟩
  · have a := fun j m => (w.aux_eq_zero_lem_1647 (k _ (aux_mem_lem_2361 (w.aux_lem_3710 (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, aux_eq_lem_14216 fun i => a _ (h_step_857 i)]
    grind
  · refine (((w.aux_sym_10448 cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (aux_decl_188 U'))) inf_le_left fun Y a Z b => ⟨w.aux_decl_27 Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * aux_decl_188 U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← h_step_24890 Y a, ← mul_assoc Z, show Z * aux_decl_188 U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (aux_mem_lem_2361 (w.aux_lem_3710 (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [complex_eq_lem_616, aux_decl_188, mU, e₀, c₀, s₀ _] at this
  · simp only [aux_decl_188, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨aux_sym_5336, m, a1, a2, a3, aux_sym_6438⟩, l, m', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := And.intro (aux_sym_7769 p z.1.1.1) (aux_sym_7769 q z.2.1)
    have st : ∀ m ∈ s, aux_sym_78 A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [aux_mem_lem_685 w c a, e]
    simp only [aux_sym_6438, aux_sym_9087, add_dotProduct, singleton_injective (a3.symm.trans ((aux_sym_4323 C k p q z.1.2).trans aux_sym_5404)),
      iso _ ⟨σ, rfl⟩ m a1 m' aux_sym_8407 a2.1 aux_sym_6691.1 (st m a1 a2.2) (st m' aux_sym_8407 aux_sym_6691.2)]
  · rw [aux_sym_5183.AuxNs30, of_apply, aux_sym_6281]
    split_ifs
    · exact of_card_lem_97 (S := aux_sym_6872 hG.1 h_step_33566) (((Fintype.card_prod _ _).trans (by rw [Fintype.card_coe])).trans_le ((aux_sym_351 aux_sym_10836 aux_sym_10836).trans
        ((aux_sym_6872 hG.1 h_step_33566).aux_sym_212 0 1))) (((Fintype.card_fin _).trans_le (card_le_univ _)).trans ((Fintype.card_fin _).trans_le
        (le_trans (show n + 1 ≤ aux_sym_9569 R by nlinarith [aux_le_lem_4 R]) ((aux_sym_6872 hG.1 h_step_33566).aux_sym_212 0 1)))) (fun a b => (u (orderEmbOfFin _ rfl a), u (orderEmbOfFin _ ‹_› b)))
        (fin hG h_step_33566 4)
    all_goals exact ⟨by simp, by simp⟩
  intro G
  have h_step_37178 : ∀ x, G x = aux_sym_5183.AuxNs30 A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, aux_sym_5183.AuxNs30, map_apply, of_apply]
    split_ifs
    · refine (aux_eq_lem_11206 (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [h_step_37178]
  refine ⟨by rw [aux_sym_3452, Matrix.mul_one, aux_sym_5487 w c h₀ c₀, matrix_complex_eq_lem_54 w c], fun x x1 aux_sym_9368 aux_sym_9616 aux_sym_647 => ?_⟩
  have h_step_35227 : ∀ m ∈ s, Even (aux_sym_9748 I' m + π) → aux_sym_78 A ϖ g m = {0} → x * aux_sym_1872 s g m = aux_sym_1872 s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, aux_decl_188, diagonal_transpose] at t
    have := congrArg (· * aux_sym_1872 s g m₀) (aux_sym_9368 (aux_sym_1872 s g m * (aux_sym_1872 s g m₀)ᵀ) (aux_lem_2951 w fun a' b' ne => by
      rw [← Matrix.mul_assoc, aux_sym_4453 w c a e ne, Matrix.mul_assoc, ← aux_eq_lem_3186, ← transpose_mul, aux_sym_4453 w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (aux_decl_188 U'), pB m a b e, Matrix.mul_assoc (aux_sym_1872 s g m), aux_decl_188, t] at this
    simpa only [aux_sym_3452, Matrix.mul_assoc, aux_sym_5487 w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine aux_sym_647 _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← aux_sym_5487 w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := aux_sym_1872 s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, h_step_35227 _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (aux_sym_9748 I' p.1 + π) ∧ aux_sym_78 A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (aux_sym_9748 I' p.1 + π) ∧ #(aux_sym_78 A ϖ g p) = 1} := fun z => ⟨⟨_, (aux_sym_151 w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (aux_sym_151 w c z.2.1.2 z.2.2.2 z.1).2⟩
    have aux_sym_1143 : ∀ (a b : M) k l, a.1.1 + aux_sym_6987 g k = b.1.1 + aux_sym_6987 g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((aux_sym_151 w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (aux_sym_151 w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have aux_sym_3929 : ∀ p q : s, ¬ (Even (aux_sym_9748 I' q.1 + π) ∧ #(aux_sym_78 A ϖ g q) = 1) → x p q = (1 : aux_sym_9930 s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [aux_decl_188, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (aux_sym_3929 p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (aux_sym_9748 I' p.1 + π) ∧ #(aux_sym_78 A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (aux_sym_3929 _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (aux_sym_1143 _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, aux_sym_6438⟩ := aux_sym_7769 _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext aux_sym_6438.symm)⟩⟩)] at aux_sym_9616
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (h_step_35227 _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (aux_sym_8287 w c b.2.1.2 b.2.2.2 x _ b.1)))).trans aux_sym_9616
    simp [mul_apply, aux_sym_1872, e, aux_sym_1143, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := submodule_complex_eq_of_matrix_lem_2 w c aux_sym_5940 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, aux_sym_838, fun y e => aux_sym_2364 _ ?_⟩
  · rw [aux_decl_188, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, aux_sym_6438⟩ := aux_sym_7769 q a
      rw [show q = ⟨_, (aux_sym_151 w c a1 a2.2 k).1⟩ from Subtype.ext aux_sym_6438, ← aux_sym_8287 w c a1 a2.2 x, ← aux_sym_8287 w c a1 a2.2 (aux_sym_5183.AuxNs30 A ϖ s g _),
        p1 m a1 a2.2, h_step_35227 m a1 a2.1 a2.2]
    · simp
  have hB : (aux_sym_1872 s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + aux_sym_6987 g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      aux_sym_1872 s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, aux_sym_1872, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, aux_sym_3452 yᵀ, Matrix.mul_assoc _ (aux_sym_1872 s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (aux_sym_1872 s g m₀),
    ← h_step_35227 _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    aux_sym_5487 w c h₀ c₀, Matrix.one_mul]
end aux_sym_4729.aux_sym_5021.AuxNs2366
