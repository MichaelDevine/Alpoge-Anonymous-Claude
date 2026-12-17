import Proofs.NumberField.NumberFieldMvpolyMatrix20

namespace AuxNs2741

open Finset Height MvPolynomial IntermediateFieldNumberFieldNs11 Module NumberField Matrix

theorem aux_mem_lem_2047 {B : ℕ} {x : ℚ} {p q : ℤ} (z : q ≠ 0) (e : q * x = p) (a : |p| ≤ B) (b : |q| ≤ B) : x ∈ finsetDef_325 B := by
  wlog s : 0 < q generalizing p q
  · exact this (p := -p) (neg_ne_zero.2 z) (by simp [e]) (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega)
  rw [abs_le] at a b
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, p = u - B := ⟨(p + B).toNat, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, q = w + 1 := ⟨(q - 1).toNat, by omega⟩
  refine mem_image.2 ⟨(u, w), mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, ?_⟩
  push_cast at e
  rw [← e, mul_div_cancel_left₀ _ (by positivity)]

variable {K : Type} [Field K] [NumberField K]

theorem norm_le_lem_301 (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq]
  refine le_trans ?_ (le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity)
    (one_le_finprod fun _ => le_max_right _ _))
  classical
  rw [← mul_prod_erase _ _ (mem_univ (InfinitePlace.mk σ))]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (prod_induction _ (1 ≤ ·)
    (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)))
  exact (le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')

variable {n : ℕ} {b : Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (h : ∀ i j, b i * b j = ∑ k, T i k j • b k)
include h

theorem sum_eq_lem_187 (v : Fin n → ℚ) : aux_decl_68 T v = Algebra.leftMulMatrix b (∑ i, v i • b i) := by
  rw [aux_decl_68, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  ext k j
  simp [Algebra.leftMulMatrix_eq_repr_mul, h, -zsmul_eq_mul, Finsupp.single_apply, ← Int.cast_smul_eq_zsmul ℚ]

theorem aux_lem_14649 (i) : IsIntegral ℤ (b i) := by
  have e := sum_eq_lem_187 h (Pi.single i 1)
  simp only [aux_decl_68, Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true] at e
  refine (isIntegral_algHom_iff (Algebra.leftMulMatrix b).toRingHom.toIntAlgHom
    (Algebra.leftMulMatrix_injective b)).1 ?_
  change IsIntegral ℤ (Algebra.leftMulMatrix b (b i))
  rw [← e]
  convert map_isIntegral_int ((Int.castRingHom ℚ).mapMatrix (m := Fin n)) (by
    convert (T i).isIntegral
    exact Subsingleton.elim _ _)
  all_goals rfl

theorem norm_le_of_ring_hom_complex_lem_14 {M : ℕ} (hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M) (σ : K →+* ℂ) (i) : ‖σ (b i)‖ ≤ M := by
  obtain ⟨j, -, m⟩ := exists_max_image univ (fun j => ‖σ (b j)‖) ⟨i, mem_univ i⟩
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 ((map_ne_zero σ).2 (b.ne_zero j)))
  rw [← norm_mul, ← map_mul, h, map_sum]
  refine (norm_sum_le_of_le _ (n := fun k => (T i k j).natAbs * ‖σ (b j)‖) fun k _ => ?_).trans ?_
  · rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (m k (mem_univ k)) (abs_nonneg _)
  rw [← sum_mul, ← Nat.cast_sum, ← hM]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((sum_le_sum fun k _ => single_le_sum
    (f := fun j => (T i k j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (single_le_sum
    (f := fun i => ∑ j, ∑ k, (T i j k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)))) (norm_nonneg _)

theorem aux_lem_582 {B : ℕ} {v : Fin n → ℚ} (l : mulHeight₁ (∑ i, v i • b i) ≤ B) : v ∈ box T B := by
  obtain ⟨x, rfl⟩ := b.equivFun.surjective v
  rw [← b.equivFun_symm_apply, LinearEquiv.symm_apply_apply] at l
  unfold box
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  have ib := aux_lem_14649 h
  have aux_sym_6682 := norm_le_of_ring_hom_complex_lem_14 h hM
  have tr (y : K) (i : IsIntegral ℤ y) (s : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ M + B ^ 2) (j) :
      ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K (y * b j) ∧ |t| ≤ n * (M + B ^ 2) ^ 2 := by
    obtain ⟨t, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (i.mul (ib j)))
    refine ⟨t, e, ?_⟩
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (y * b j)) (n := fun _ => (M + B ^ 2 : ℝ) ^ 2)
      fun σ _ => by
        rw [map_mul, norm_mul, sq (_ + _)]
        exact mul_le_mul (s σ) ((aux_sym_6682 σ j).trans (le_add_of_nonneg_right (by positivity))) (norm_nonneg _)
          (by positivity)
    rw [← trace_eq_sum_embeddings, ← e, sum_const, card_univ, AlgHom.card, finrank_eq_card_basis b] at this
    simp only [eq_intCast, map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  obtain ⟨d, d0, d1, d2⟩ := exists_nat_le_mulHeight₁ x
  have h_step_10505 : d ≤ B := Nat.cast_le.1 (d1.trans l)
  choose A A₁ A₂ using fun i => tr _ (ib i) fun σ => (aux_sym_6682 σ i).trans (le_add_of_nonneg_right (by positivity))
  choose t t₁ t₂ using tr _ d2 fun σ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, sq]
    exact (mul_le_mul (d1.trans l) ((norm_le_lem_301 σ x).trans l) (norm_nonneg _) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  have e : (Int.castRingHom ℚ).mapMatrix (of A) = Algebra.traceMatrix ℚ b := Matrix.ext A₁
  have D : ((of A).det : ℚ) = (Algebra.traceMatrix ℚ b).det := e ▸ (Int.castRingHom ℚ).map_det _
  have aux_sym_1531 : (of A).det ≠ 0 := Int.cast_ne_zero.1 (D.trans_ne (Algebra.discr_not_zero_of_basis ℚ b))
  have aux_sym_2926 (N : Matrix (Fin n) (Fin n) ℤ) (s : ∀ i j, |N i j| ≤ n * (M + B ^ 2) ^ 2) {c : ℕ} (l : c ≤ B) :
      |N.det * c| ≤ (n.factorial * (n * (M + B ^ 2) ^ 2) ^ n * B : ℕ) := by
    have := det_le (abv := AbsoluteValue.abs) s
    rw [abs_mul, Nat.abs_cast]
    push_cast
    exact mul_le_mul (by simpa using this) (Nat.cast_le.2 l) (by positivity) (by positivity)
  refine Fintype.mem_piFinset.2 fun i => aux_mem_lem_2047 (mul_ne_zero aux_sym_1531 (Nat.cast_ne_zero.2 d0)) ?_
    (aux_sym_2926 ((of A).updateCol i t) (fun j k => ?_) (d0.bot_lt.trans_le h_step_10505)) (aux_sym_2926 _ A₂ h_step_10505)
  · have c := congrFun (cramer_eq_adjugate_mulVec (Algebra.traceMatrix ℚ b) fun j => t j) i
    rw [cramer_apply, funext t₁, ← Algebra.traceMatrix_of_basis_mulVec, mulVec_mulVec, adjugate_mul,
      Algebra.traceMatrix_of_basis_mulVec, ← funext t₁, smul_mulVec, one_mulVec, ← nsmul_eq_mul, map_nsmul] at c
    have u := (Int.castRingHom ℚ).map_det ((of A).updateCol i t)
    rw [RingHom.mapMatrix_apply, map_updateCol, ← RingHom.mapMatrix_apply, e] at u
    simpa [D, mul_assoc] using (u.trans c).symm
  · rw [updateCol_apply]
    split_ifs
    exacts [t₂ j, A₂ j k]

omit h in
theorem exact : AuxNs124 := by
  refine ⟨fun B g h x y => ?_, fun K _ _ n b T h B g G e l u v => ?_, fun K _ _ => ?_⟩
  · have r {x : ℚ} (l : mulHeight₁ x ≤ B) : x ∈ finsetDef_325 B := by
      rw [Rat.mulHeight₁_eq_max, Nat.cast_le, max_le_iff] at l
      exact aux_mem_lem_2047 (p := x.num) (q := x.den) (by simp) (by simp) (by rw [abs_le]; omega) (by simpa using l.2)
    rw [finsetListDef_5, mem_filter, mem_product, show ev Int.cast g x y = aeval ![x, y] (aux_sym_10417 g) by simp [ev, aux_sym_10417]]
    exact and_iff_right_of_imp fun z => (h x y z).imp r r
  · rw [aux_decl_252, mem_filter, mem_product, show ev (aux_decl_68 T) g (aux_decl_68 T u) (aux_decl_68 T v) = Algebra.leftMulMatrix b
      (eval ![∑ i, u i • b i, ∑ i, v i • b i] G) from ?_, map_eq_zero_iff _ (Algebra.leftMulMatrix_injective b)]
    · exact and_iff_right_of_imp fun z => (l _ _ z).imp (aux_lem_582 h) (aux_lem_582 h)
    simp only [ev, sum_eq_lem_187 h, e, aux_sym_10417]
    generalize ∑ i, u i • b i = x, ∑ i, v i • b i = y
    generalize hf : (fun v : Fin n → ℚ => ∑ i, v i • b i) = f
    have aux_sym_1305 : f 0 = 0 := by simp [← hf]
    simp only [show ∀ v : Fin n → ℚ, ∑ i, v i • b i = f v from congrFun hf, map_sum, map_mul, map_pow, eval_C, eval_X,
      List.length_map]
    refine sum_congr rfl fun j _ => ?_
    rw [show (g.map fun r => r.map f).getD j [] = (g.getD j []).map f from List.getD_map (f := fun r => r.map f) g [],
      List.length_map]
    exact sum_congr rfl fun i _ => by rw [← aux_sym_1305, List.getD_map]; rfl
  · let c := (RingOfIntegers.basis K).reindex (Fintype.equivFin _)
    refine ⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i => of fun k j => c.repr (c i * c j) k,
      fun i j => ?_⟩
    simpa [c, -zsmul_eq_mul, -Basis.sum_repr] using congrArg (algebraMap _ K) (c.sum_repr (c i * c j)).symm

end AuxNs2741
