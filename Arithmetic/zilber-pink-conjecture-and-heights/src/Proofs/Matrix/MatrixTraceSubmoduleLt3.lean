import Proofs.Matrix.MatrixLinearMapRingHomNonempty
import Proofs.Matrix.MatrixSubmoduleLinearMapIff13
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.M
open Matrix Complex aux_sym_6671.Lie aux_sym_6671.L aux_sym_6671.Top aux_sym_6671.Top.U
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n r : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} {E : aux_sym_6424} {ι : Type} [Fintype ι] [DecidableEq ι] {x y : aux_sym_3583 n ℂ}

theorem aux_sym_8424 {Q A B : aux_sym_5046 n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := aux_lem_15494 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)
theorem aux_lem_12873 (c : ad L ℝ J ^ 3 = -ad L ℝ J) (β : LinearMap.BilinForm ℝ (aux_sym_3583 n ℝ)) (s : ∀ u v, β u v = β v u)
    (i : ∀ x u v, β (ad L ℝ x *ᵥ u) v = -β u (ad L ℝ x *ᵥ v)) (p : ∀ u ≠ 0, 0 < -β u (aux_sym_2332 L J *ᵥ u))
    (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ aux_sym_8060 L := by
  obtain ⟨B, rfl⟩ := toBilin'.surjective β
  simp only [toBilin'_apply'] at s i p
  have a : ∀ x, (ad L ℝ x)ᵀ * B = -(B * ad L ℝ x) := fun x => aux_lem_10768 fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, i, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  have k : ∀ B : aux_sym_5046 n ℝ, Bᵀ = B → (ad L ℝ J)ᵀ * B = -(B * ad L ℝ J) → (-(B * aux_sym_2332 L J)).IsHermitian := fun B s a => by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, s, aux_sym_2332, two_smul, pow_two]
    simp only [transpose_add, transpose_mul, transpose_one]
    linear_combination (norm := noncomm_ring) a * ad L ℝ J + a * ad L ℝ J - (ad L ℝ J)ᵀ * a - (ad L ℝ J)ᵀ * a
  have q : (-(B * aux_sym_2332 L J)).PosDef := .of_dotProduct_mulVec_pos (k B (aux_lem_10768 fun u v => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, s]) (a J)) fun u d => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]; exact p u d
  refine ⟨c, .of_dotProduct_mulVec_pos (k _ aux_eq_lem_13520 (aux_eq_lem_351 J)) fun u d => ?_⟩
  rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, trace_eq_lem_82, neg_pos]
  refine aux_sym_8424 (B := ad L ℝ (aux_sym_2332 L J *ᵥ u)) q ?_ (mt (z u) d)
  rw [mul_neg, ← mul_assoc, a, neg_mul, neg_mul, mul_assoc, mul_assoc, aux_lem_19859 c, mulVec_mulVec, aux_eq_lem_5418 c, one_mulVec]

namespace aux_sym_96
variable (R : aux_sym_96 L J E ι) (σ : ℂ ≃+* ℂ)
def aux_sym_68 : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ := Fintype.linearCombination ℂ fun k => (R.ρ (Pi.single k 1)).map σ
theorem aux_eq_lem_9843 (x) : R.aux_sym_68 σ x = (R.ρ (σ.symm ∘ x)).map σ := by
  simp only [aux_lem_14912 R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]; rfl
theorem complex_eq_lem_227 (x y) : R.aux_sym_68 σ (ad L ℂ x *ᵥ y) = R.aux_sym_68 σ x * R.aux_sym_68 σ y - R.aux_sym_68 σ y * R.aux_sym_68 σ x := by
  simp only [aux_eq_lem_9843, complex_eq_lem_65, R.lie, Matrix.map_sub _ (map_sub σ), Matrix.map_mul]
theorem aux_eq_zero_lem_1701 (K : AuxStruct41 E) (z : ∀ t, R.aux_sym_68 (K.s t) x = 0) : x = 0 := R.inj x fun σ => Matrix.ext fun p q => by
  obtain ⟨t, a⟩ := K.aux_sym_5928 σ.symm
  have : R.aux_sym_68 σ.symm = R.aux_sym_68 (K.s t) := by
    rw [aux_sym_68, aux_sym_68]; congr; ext k p q; exact a _ (R.aux_sym_6188 k p q)
  exact σ.symm.map_eq_zero_iff.1 (congrFun₂ ((R.aux_eq_lem_9843 σ.symm x).symm.trans ((LinearMap.congr_fun this x).trans (z t))) p q)
theorem aux_decl_436 (x p q) : R.h p * R.ρ (star x) p q = -star (R.ρ x q p) * R.h q := by
  have := congrFun₂ (R.aux_sym_3752 x) p q
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, Matrix.zero_apply] at this
  linear_combination this
theorem aux_eq_lem_13601 (cm : aux_sym_3590 E) (u : aux_sym_3583 n ℝ) (p q) : σ (R.h p) * R.aux_sym_68 σ (aux_sym_135 u) p q = -star (R.aux_sym_68 σ (aux_sym_135 u) q p) * σ (R.h q) := by
  have a := fun k => congrArg σ (R.aux_decl_436 (Pi.single k 1) p q)
  simp only [Pi.star_single, star_one, map_mul, map_neg, (cm.2.2 σ _ (R.aux_sym_6188 _ _ _)).2] at a
  simp only [aux_sym_68, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, star_sum, star_mul',
    Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, show ∀ k, star (aux_sym_135 u k) = aux_sym_135 u k from congrFun (aux_eq_lem_8564 u)]
  exact Finset.sum_congr rfl fun k _ => by linear_combination aux_sym_135 u k * a k
variable {σ} in
theorem aux_lem_313 {d : ι → ℂ} (a : (2 : ℂ) • (R.ρ (σ.symm ∘ aux_sym_135 J)).map σ = diagonal d) : R.aux_sym_68 σ (aux_sym_135 J) = diagonal (fun p => d p / 2) ∧
    R.ρ (σ.symm ∘ aux_sym_135 J) = diagonal fun p => σ.symm (d p / 2) := by
  have : (R.ρ (σ.symm ∘ aux_sym_135 J)).map σ = diagonal fun p => d p / 2 := by
    rw [← inv_smul_smul₀ (two_ne_zero' ℂ) (Matrix.map _ _), a, ← diagonal_smul]
    exact congrArg _ (funext fun p => (div_eq_inv_mul _ _).symm)
  exact ⟨(R.aux_eq_lem_9843 σ _).trans this, by
    rw [← diagonal_map (map_zero σ.symm), ← this]; exact Matrix.ext fun p q => (σ.symm_apply_apply _).symm⟩
theorem aux_sym_284 (p) : R.h p ≠ 0 := fun z => by
  obtain ⟨_, _, _, -, a, -⟩ := R.aux_sym_4448 (RingEquiv.refl ℂ)
  simpa [z] using (a p).2
include R in
theorem aux_sym_283 (cm : aux_sym_3590 E) (z : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ aux_sym_8060 L := by
  have := cm.1
  obtain ⟨K⟩ := aux_nonempty_lem_69 E
  choose a η ε _ b c using fun t => R.aux_sym_4448 (K.s t)
  obtain ⟨T, hT⟩ : ∃ T : Fin K.d → aux_sym_3583 n ℝ →ₗ[ℝ] Matrix ι ι ℂ, ∀ t u, T t u = R.aux_sym_68 (K.s t) (aux_sym_135 u) :=
    ⟨fun t => (R.aux_sym_68 (K.s t)).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _, fun _ _ => rfl⟩
  have l : ∀ t u v, T t (ad L ℝ u *ᵥ v) = T t u * T t v - T t v * T t u := fun t u v => by
    rw [hT, hT, hT, eq_of_matrix_lem_759, ← complex_eq_lem_106, complex_eq_lem_227]
  have j : ∀ t u p q, T t (ad L ℝ J *ᵥ u) p q = I * (ε t p - ε t q) / 2 * T t u p q := fun t u p q => by
    rw [l, hT t J, (R.aux_lem_313 (c t)).1, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring
  have i : ∀ u, (∀ t, T t u = 0) → u = 0 := fun u k => funext fun l =>
    ofReal_eq_zero.1 (congrFun (R.aux_eq_zero_lem_1701 K fun t => (hT t u).symm.trans (k t)) l)
  have s : ∀ t p, (ε t p : ℂ) ^ 2 = 1 := fun t p => by rcases (b t p).1 with q | q <;> simp [q]
  refine aux_lem_12873 (ext_iff_mulVec.2 fun u => sub_eq_zero.1 (i _ fun t => Matrix.ext fun p q => ?_))
    (∑ t, ((LinearMap.mul ℝ _).compl₁₂ (T t) (T t)).compr₂ (reLm ∘ₗ traceLinearMap ι ℝ ℂ)) ?_ ?_ (fun u d => ?_) z
  · simp only [pow_three, ← mulVec_mulVec, neg_mulVec, sub_neg_eq_add, map_add, Matrix.add_apply, j, Matrix.zero_apply]
    linear_combination T t u p q * I * ((ε t p - ε t q : ℂ) ^ 3 * I_mul_I - (ε t p - 3 * ε t q : ℂ) * s t p +
      (ε t q - 3 * ε t p : ℂ) * s t q) / 8
  all_goals simp only [LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, traceLinearMap_apply, reLm_coe, ← Finset.sum_neg_distrib]
  · exact fun u v => Finset.sum_congr rfl fun t _ => by rw [trace_mul_comm]
  · exact fun w u v => Finset.sum_congr rfl fun t _ => by
      rw [l, l, ← neg_re, sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]
  have k := fun t => trace_ne_zero_of_matrix_complex_lem (X := T t u) (Y := T t (aux_sym_2332 L J *ᵥ u)) (fun p => (b t p).2) fun p q => by
    have w := R.aux_eq_lem_13601 (K.s t) cm u p q
    have v : ∀ p, ((K.s t (R.h p)).re : ℂ) = K.s t (R.h p) := fun p =>
      conj_eq_iff_re.1 ((cm.2.2 _ _ (R.hm p).1).2.symm.trans (congrArg _ (R.hm p).2))
    simp only [aux_sym_2332, two_smul, pow_two, add_mulVec, one_mulVec, ← mulVec_mulVec, map_add, Matrix.add_apply, j, ofReal_mul, v]
    rw [← hT] at w
    linear_combination η t * ε t q * w + η t * K.s t (R.h p) * T t u p q * (ε t p * (ε t p - ε t q : ℂ) ^ 2 * I_mul_I -
      (ε t p - 2 * ε t q : ℂ) * s t p - ε t p * s t q) / 2
  obtain ⟨t, m⟩ := not_forall.1 (mt (i u) d)
  exact Finset.sum_pos' (fun t _ => (k t).1) ⟨t, Finset.mem_univ t, (k t).2 m⟩

def aux_sym_7508 : Submodule ℂ (aux_sym_3583 n ℂ) where
  carrier := {x | ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ E, star a = a → σ a = a) ∨ R.ρ (σ ∘ x) = 0}
  add_mem' {x y} a b σ := (a σ).elim .inl fun u => (b σ).imp_right fun v => by
    rw [show σ ∘ (x + y) = σ ∘ x + σ ∘ y from funext fun _ => map_add σ _ _, map_add, u, v, add_zero]
  zero_mem' σ := .inr (by rw [aux_decl_149, map_zero])
  smul_mem' c x a σ := (a σ).imp_right fun u => by rw [aux_sym_3502, map_smul, u, smul_zero]
variable {R}
theorem aux_sym_5836 (a : x ∈ R.aux_sym_7508) (y) : ad L ℂ y *ᵥ x ∈ R.aux_sym_7508 := fun σ => (a σ).imp_right fun u => by
  rw [complex_eq_lem_65, R.lie, u, mul_zero, zero_mul, sub_zero]
theorem aux_mem_lem_968 (a : x ∈ R.aux_sym_7508) : star x ∈ R.aux_sym_7508 := fun σ => (a (starRingAut.trans σ)).imp_left fun u b m s =>
  (congrArg σ s).symm.trans (u b m s)
theorem aux_eq_lem_6575 (cm : aux_sym_3590 E) (a : x ∈ R.aux_sym_7508) (b : y ∈ R.aux_sym_7508) (e : R.ρ x = R.ρ y) : x = y := by
  have k : ∀ (σ : ℂ ≃+* ℂ) w, (∀ a ∈ E, σ a = a) → R.ρ w = 0 → R.ρ (σ ∘ w) = 0 := fun σ w f z => by
    rw [← Matrix.map_zero σ (map_zero σ), ← z, aux_lem_14912, sum_eq_lem_186]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (Matrix.ext fun p q => (f _ (R.aux_sym_6188 k p q)).symm)
  have s := fun a m => (cm.2.2 starRingAut a m).1
  rw [← sub_eq_zero, ← map_sub] at e
  refine sub_eq_zero.1 (R.inj _ fun σ => (sub_mem a b σ).elim (fun f => (aux_sym_8619 s f).elim (fun f => k σ _ f e) fun f => ?_) id)
  refine (congrArg R.ρ (funext fun _ => congrArg σ (star_star _).symm)).trans (k (starRingAut.trans σ) (star (x - y))
    (fun a m => (f _ (s a m)).trans (star_star a)) (Matrix.ext fun p q => mul_left_cancel₀ (R.aux_sym_284 p) ?_))
  rw [R.aux_decl_436, e]; simp
theorem aux_sym_4177 (cm : aux_sym_3590 E) (a : x ∈ R.aux_sym_7508) (m : ∀ k, x k ∈ E) : σ ∘ x = x ∨ σ ∘ x = star x ∨ R.ρ (σ ∘ x) = 0 :=
  or_assoc.1 ((a σ).imp_left fun f => (aux_sym_8619 (fun a m => (cm.2.2 starRingAut a m).1) f).imp (fun f => funext fun k => f _ (m k))
    fun f => funext fun k => f _ (m k))
end aux_sym_96
open aux_sym_6671.LT.M.aux_sym_96

theorem aux_sym_7905 (a : ∀ k, x k ∈ E) (b : ∀ k, y k ∈ E) (i) : (ad L ℂ x *ᵥ y) i ∈ E :=
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun l _ => mul_mem (by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (a k) (intCast_mem E _)) (b l)
theorem aux_lem_4781 : aux_sym_7490 (CartanMatrix.A r) := ⟨fun i => by simp [CartanMatrix.A], fun i j d => by
  simp only [CartanMatrix.A, of_apply, if_neg d]; split_ifs <;> omega, ⟨1, fun _ => one_pos, by simpa using aux_sym_8143⟩, aux_eq_lem_1913⟩
theorem aux_sym_96.aux_sym_6069 (R : aux_sym_96 L J E (Fin (r + 1))) (cm : aux_sym_3590 E) (aux_sym_6612 : 0 < r)
    (aux_sym_625 : ∀ p q, p ≠ q → ∃ x : aux_sym_3583 n ℂ, (∀ k, x k ∈ E) ∧ R.ρ x = single p q 1 ∧ x ∈ R.aux_sym_7508)
    (aux_sym_4680 : ∀ W : Submodule ℂ (aux_sym_3583 n ℂ), (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ R.aux_sym_7508, σ ∘ x ∈ W) → ∀ x, x ∈ W) :
    ∃ P : AuxNs2409 L J E (CartanMatrix.A r) ⊤, P.aux_sym_142 ∧ ∀ i, R.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R.aux_sym_7508 := by
  choose e e1 e2 aux_sym_7858 using fun i : Fin r => aux_sym_625 _ _ i.castSucc_lt_succ.ne
  choose f f1 f2 aux_sym_2616 using fun i : Fin r => aux_sym_625 _ _ i.castSucc_lt_succ.ne'
  choose a η ε _ b c using R.aux_sym_4448
  have : ∀ σ (i : Fin r), ∃ m : ℤ, (ε σ i.castSucc - ε σ i.succ : ℂ) = 2 * m := fun σ i => by
    rcases (b σ i.castSucc).1 with u | u <;> rcases (b σ i.succ).1 with v | v <;> rw [u, v]
    exacts [⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩]
  choose μ hμ using this
  have h : ∀ i, R.ρ (ad L ℂ (e i) *ᵥ f i) = _ := fun i => by rw [R.lie, e2, f2, complex_eq_lem_512]
  have s : ∀ i, star (e i) = (-R.h i.castSucc / R.h i.succ) • f i := fun i => aux_eq_lem_6575 cm (aux_mem_lem_968 (aux_sym_7858 i)) (R.aux_sym_7508.smul_mem _ (aux_sym_2616 i))
    (Matrix.ext fun p q => mul_left_cancel₀ (R.aux_sym_284 p) (by
      rw [R.aux_decl_436, map_smul, e2, f2, Matrix.smul_apply, single_apply, single_apply, if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, smul_eq_mul, mul_one, mul_div_cancel₀ _ (R.aux_sym_284 _), star_one, neg_one_mul]
      · simp))
  have z : ∀ {w y}, R.ρ w = 0 → y ∈ R.aux_sym_7508 → ad L ℂ w *ᵥ y = 0 := fun u v =>
    aux_eq_lem_6575 cm (aux_sym_5836 v _) (zero_mem _) (by rw [R.lie, u, mul_zero, zero_mul, sub_zero, map_zero])
  refine ⟨⟨e, f, _, μ, ⟨aux_lem_4781, aux_sym_6612⟩, fun i => ⟨fun q => ?_, fun k => ⟨e1 i k, f1 i k⟩, s i⟩, fun i j => ⟨aux_eq_lem_6575 cm (aux_sym_5836 (aux_sym_7858 i) _)
    (zsmul_mem (aux_sym_7858 i) _) ?_, fun d => aux_eq_lem_6575 cm (aux_sym_5836 (aux_sym_2616 j) _) (zero_mem _) ?_⟩, fun σ i => ?_, fun σ i j =>
    aux_eq_lem_6575 cm (aux_sym_5836 (aux_sym_5836 (aux_sym_2616 j) _) _) (zero_mem _) ?_, ⟨⟨fun _ _ _ _ => aux_sym_4674.2 fun _ => trivial, fun _ _ =>
    aux_sym_4674.2 fun _ => trivial⟩, fun W ⟨w, w'⟩ x _ => aux_sym_4680 W (fun σ x m => ?_) x⟩, fun W w w' σ i j => ?_⟩, fun σ =>
    or_iff_not_imp_left.2 fun q i j => ⟨z ((aux_sym_7858 i σ).resolve_left q) (aux_sym_7858 j), z ((aux_sym_7858 i σ).resolve_left q) (aux_sym_2616 j)⟩,
    fun i => ⟨e2 i, aux_sym_7858 i⟩⟩
  · simpa [q] using congrFun₂ (e2 i) i.castSucc i.succ
  · rw [aux_sym_1028, aux_sym_1028, R.lie, h, map_zsmul, e2, complex_eq_lem_605, ← Int.cast_sub, aux_eq_lem_11699, Int.cast_smul_eq_zsmul]
  · rw [aux_sym_1028, R.lie, e2, f2, single_mul_single_of_ne _ _ _ _ ((Fin.succ_injective _).ne d),
      single_mul_single_of_ne _ _ _ _ ((Fin.castSucc_injective _).ne d.symm), sub_zero, map_zero]
  · have := aux_eq_lem_6575 cm (aux_sym_5836 (aux_sym_7858 i) (σ.symm ∘ aux_sym_135 J)) (R.aux_sym_7508.smul_mem (σ.symm (I * μ σ i)) (aux_sym_7858 i)) (by
      rw [R.lie, (R.aux_lem_313 (c σ)).2, map_smul, e2, complex_eq_lem_605, ← map_sub]
      congr 2; linear_combination I / 2 * hμ σ i)
    simpa only [complex_eq_lem_65, aux_eq_lem_7625, aux_sym_3502, RingEquiv.apply_symm_apply, aux_sym_1028] using congrArg (σ ∘ ·) this
  · rw [aux_sym_1028, aux_sym_1028, aux_sym_1028, R.lie, h, map_zero]
    ext p q
    rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_comm, ← sub_mul, Matrix.zero_apply]
    refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun d => ?_)
    replace d : p ≠ q := fun u => d (by rw [u, sub_self])
    rcases aux_sym_4177 σ cm (aux_sym_5836 (aux_sym_2616 i) (e i)) (aux_sym_7905 (e1 i) (f1 i)) with u | u | u
    · rw [u, h, diagonal_apply_ne _ d]
    · exact mul_left_cancel₀ (R.aux_sym_284 p) (by rw [u, R.aux_decl_436, h, diagonal_apply_ne _ d.symm, star_zero, neg_zero, zero_mul, mul_zero])
    · rw [u, Matrix.zero_apply]
  · let V : Submodule ℂ (aux_sym_3583 n ℂ) := ⟨⟨⟨{x | σ ∘ x ∈ W}, fun u v => (congrArg (· ∈ W) (funext fun _ => map_add σ _ _)).mpr
      (add_mem u v)⟩, (congrArg (· ∈ W) (aux_decl_149 σ)).mpr (zero_mem W)⟩, fun c x u => (congrArg (· ∈ W) (aux_sym_3502 σ x c)).mpr (W.smul_mem _ u)⟩
    obtain ⟨y, u, v⟩ := mem_of_matrix_trace_lem ((V ⊓ R.aux_sym_7508).map R.ρ) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, ⟨(congrArg (· ∈ W) (complex_eq_lem_65 σ x y)).mpr (w _ u.1 _ v.1), aux_sym_5836 v.2 x⟩, R.lie x y⟩) (fun i => ⟨⟨_, ⟨w' σ i, aux_sym_7858 i⟩, e2 i⟩,
      _, ⟨(V.smul_mem_iff (div_ne_zero (neg_ne_zero.2 (R.aux_sym_284 _)) (R.aux_sym_284 _))).1 ((congrArg (· ∈ V) (s i)).mp
        (w' (starRingAut.trans σ) i)), aux_sym_2616 i⟩, f2 i⟩) (R.tr x)
    exact aux_eq_lem_6575 cm u.2 m v ▸ u.1
  · rcases aux_sym_4177 σ cm (aux_sym_7858 i) (e1 i) with u | u | u
    exacts [u.symm ▸ w _ (w' i).1 _ (w' j).1, (u.trans (s i)).symm ▸ w _ (W.smul_mem _ (w' i).2) _ (w' j).1,
      (congrArg (· ∈ W) (z u (aux_sym_7858 j))).mpr (zero_mem W)]

theorem aux_sym_96.aux_decl_2 (R : aux_sym_96 L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : Nonempty (aux_sym_96 L J E τ) := by
  obtain ⟨Φ, a, b, c⟩ := aux_sym_5050 (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.aux_sym_6188 k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩⟩
  · have := congrArg Φ (R.aux_sym_3752 x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.aux_sym_4448 σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem aux_sym_96.aux_sym_6786 {D : AuxStruct54} (R : aux_sym_96 D.L D.y₀ E (Fin (r + 1))) (cm : aux_sym_3590 E) (aux_sym_6612 : 0 < r) (z : D.y₀ ≠ 0) :
    ∃ (D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), aux_sym_10258 D D' α 0 ∧ D'.y₀ = aux_sym_4062 α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
      ∃ P : AuxNs2409 D'.L D'.y₀ E (CartanMatrix.A r) ⊤, (P.aux_sym_142 ∧ ∃ σ, P.μ σ ≠ 0) ∧ ∃ R' : aux_sym_96 D'.L D'.y₀ E (Fin (r + 1)),
        R'.h = R.h ∧ (∀ x, R'.ρ (aux_sym_3042 ℂ α *ᵥ x) = R.ρ x) ∧ (∀ N ∈ M.aux_sym_6786 E R.h, ∃ x, R'.ρ (aux_sym_10744 ℂ x) = N) ∧
          ∀ i, R'.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R'.aux_sym_7508 := by
  have := cm.1
  obtain ⟨K⟩ := aux_nonempty_lem_69 E
  obtain ⟨n, L, e, he⟩ := aux_sym_5846 (M.aux_sym_6786 E R.h)
  have v1 : ∀ {n} (k : Fin n), aux_sym_10744 ℂ (Pi.single k 1) = Pi.single k 1 := fun k => funext fun j => by
    simp [aux_sym_10744, Pi.single_apply, apply_ite]
  let g : aux_sym_3583 D.n ℚ →ₗ[ℚ] M.aux_sym_6786 E R.h := (R.ρ.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft _).codRestrict
    (M.aux_sym_6786 E R.h).toSubmodule fun x => show R.ρ (aux_sym_10744 ℂ x) ∈ M.aux_sym_6786 E R.h from ⟨fun p q => by
      rw [sum_eq_lem_186, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (R.aux_sym_6188 k p q), R.tr _,
      (congrArg (fun w => _ + _ * R.ρ w) (funext fun k => (star_ratCast (x k)).symm)).trans (R.aux_sym_3752 (aux_sym_10744 ℂ x))⟩
  have g1 : ∀ x, (g x).1 = R.ρ (aux_sym_10744 ℂ x) := fun _ => rfl
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin n) (Fin D.n) ℚ, ∀ x, α *ᵥ x = e (g x) :=
    ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ g), LinearMap.toMatrix'_mulVec _⟩
  have aux_sym_2211 : aux_sym_10518 D.L L α := fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a, a, a, ← he]
    refine congrArg e (Subtype.ext ?_)
    rw [LieSubalgebra.coe_bracket, g1, g1, g1, ← aux_sym_2247, ← aux_eq_lem_13835, R.lie, Ring.lie_def]
  have k : ∀ x, aux_sym_10836 e (aux_sym_3042 ℂ α *ᵥ x) = R.ρ x := fun x => by
    rw [sum_eq_lem_186 R.ρ]
    refine (sum_eq_lem_186 (aux_sym_10836 e ∘ₗ (aux_sym_3042 ℂ α).mulVecLin) x).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [← v1, LinearMap.comp_apply, mulVecLin_apply, aux_sym_2247, a]
    exact (aux_eq_lem_3076 e _).trans (congrArg _ (e.symm_apply_apply _))
  have j : aux_sym_135 (aux_sym_4062 α *ᵥ D.y₀) = aux_sym_3042 ℂ α *ᵥ aux_sym_135 D.y₀ := (eq_of_matrix_lem_759 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ofReal_ratCast _))
  let R' : aux_sym_96 L (aux_sym_4062 α *ᵥ D.y₀) E (Fin (r + 1)) := ⟨aux_sym_10836 e, R.h, aux_sym_4242 _ fun i j => by
      have := aux_eq_lem_3076 e (e ⁅e.symm (Pi.single i 1), e.symm (Pi.single j 1)⁆)
      rw [e.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply] at this
      exact this.symm.trans ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => by
        rw [Function.comp, aux_eq_lem_8107, Rat.cast_intCast])),
    fun x => (trace_eq_zero_of_complex_lem_2 e x).1, fun l p q => by
      rw [aux_sym_10836, Fintype.linearCombination_apply_single, one_smul]; exact (e.symm _).2.1 p q, R.hm, fun x => (trace_eq_zero_of_complex_lem_2 e x).2,
    eq_zero_of_ring_hom_complex_lem_10 e K, fun σ => by rw [j, aux_sym_178, k]; exact R.aux_sym_4448 σ⟩
  have s := fun M => ring_hom_complex_eq_zero_of_matrix_lem e K cm.2.1 (fun a m => (cm.2.2 starRingAut a m).1) R.hm R.aux_sym_284 (M := M)
  have aux_sym_625 : ∀ p q, p ≠ q → ∃ x : aux_sym_3583 n ℂ, (∀ k, x k ∈ E) ∧ R'.ρ x = single p q 1 ∧ x ∈ R'.aux_sym_7508 := fun p q d =>
    (s _ (fun a b => by rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (trace_single_eq_of_ne _ _ _ d)).imp
      fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have pt := R'.aux_sym_283 cm fun x u => funext fun l => ofReal_eq_zero.1 (congrFun (R'.inj (aux_sym_135 x) fun σ => aux_sym_5205 (R'.tr _) fun p q d => by
    obtain ⟨w, -, b, -⟩ := aux_sym_625 p q d
    rw [← b, ← R'.lie, ← aux_eq_lem_7625 σ w, ← complex_eq_lem_65, complex_eq_lem_106, u, Matrix.map_zero _ ofReal_zero, zero_mulVec, aux_decl_149, map_zero]) l)
  obtain ⟨P, hP⟩ := R'.aux_sym_6069 cm aux_sym_6612 aux_sym_625 fun W w x => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun l _ => W.smul_mem _ ((W.smul_mem_iff (two_ne_zero' ℂ)).1 ?_)
    obtain ⟨y, -, -, b, c⟩ := s _ (e.symm (Pi.single l 1)).2.1 (e.symm (Pi.single l 1)).2.2.1
    have := c (e.symm _).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at this
    exact (congrArg (· ∈ W) (this.trans (congrArg _ (v1 l)))).mp (sum_mem fun t _ => w _ _ b)
  have i : Function.Injective α.mulVec := (injective_iff_map_eq_zero α.mulVecLin).2 fun x u =>
    R.eq_zero_of_complex_lem_115 ((g1 x).symm.trans (congrArg _ (e.map_eq_zero_iff.1 ((a x).symm.trans u))))
  refine ⟨⟨n, L, _, pt⟩, α, of_matrix_lem_348 aux_lem_25823 aux_sym_2211 i (mem_connectedComponentIn D.mem) pt (mem_connectedComponentIn pt), rfl, i, P,
    ⟨hP.1, aux_ne_zero_lem_798 P pt fun u => z (funext fun l => ofReal_eq_zero.1 (congrFun (R.inj (aux_sym_135 D.y₀) fun σ => ?_) l))⟩, R', rfl, k,
    fun M m => ⟨e ⟨M, m⟩, (aux_eq_lem_3076 e _).trans (congrArg _ (e.symm_apply_apply _))⟩, hP.2⟩
  rw [← k, ← aux_sym_178, ← j, u, show aux_sym_135 (0 : aux_sym_3583 n ℝ) = 0 from funext fun _ => ofReal_zero, aux_decl_149, map_zero]

def matrixDef_205 : Prop := ∀ (D : AuxStruct54) E r A (P : AuxNs2409 D.L D.y₀ E (r := r) A ⊤), aux_sym_3590 E → D.y₀ ≠ 0 → Ab A (Set.range P.μ) →
  ∃ (D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ), aux_sym_10258 D D' α 0 ∧ D'.y₀ = aux_sym_4062 α *ᵥ D.y₀ ∧ Function.Injective α.mulVec ∧
    ∃ r', 2 ≤ r' ∧ ∃ P' : AuxNs2409 D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.aux_sym_142 ∧ ∃ σ, P'.μ σ ≠ 0
theorem aux_sym_2539 : matrixDef_205 := fun D E _ _ P cm z aux_sym_1303 => by
  obtain ⟨s, a, ⟨R⟩⟩ := rep P D.mem cm aux_sym_1303
  have := a.card_pos
  obtain ⟨R⟩ := R.aux_decl_2 (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, b, c, d, P', e, -⟩ := R.aux_sym_6786 cm (by omega) z
  exact ⟨D', α, b, c, d, _, by omega, P', e⟩
theorem aux_lem_8381 : aux_sym_10523 := fun D E r A P cm _ z aux_sym_1303 => by
  obtain ⟨D', α, a, -, -, r', b, P', c, d⟩ := aux_sym_2539 D E r A P cm z aux_sym_1303
  exact ⟨D', α, 0, a, ⟨⟨1, fun _ => r', fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨c, aux_sym_8143.1, b, d⟩⟩⟩⟩
end aux_sym_6671.LT.M
