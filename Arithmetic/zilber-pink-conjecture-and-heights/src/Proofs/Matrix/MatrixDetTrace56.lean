import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule20
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs3
import Proofs.IntermediateField.IntermediateFieldPolyMatrixIff3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs5395
open Matrix
open L (aux_eq_lem_10312 det_ne_zero_lem_7 aux_lem_10768 aux_sym_5219)
open LT (aux_sym_5937 aux_lem_16760 aux_sym_10566 complex_eq_lem_688 aux_eq_lem_16489 aux_lem_14509)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892 aux_mem_lem_1184 aux_eq_lem_11030 aux_decl_76)
open aux_sym_2639 (aux_sym_251 AuxNs21 aux_sym_1505 aux_sym_10136)
open aux_sym_2639.R (aux_sym_6941 aux_sym_5784 aux_sym_1028 aux_decl_12 iff_of_complex_lem_116 aux_lem_19479 complex_iff_lem_41 aux_sym_2810 aux_le_lem_5559 aux_mem_lem_880 aux_lem_4604 aux_lem_7480 aux_mem_lem_556 aux_lem_15541 eq_of_matrix_lem_336 aux_eq_lem_12904 eq_of_matrix_lem_406 aux_mem_lem_1145 of_complex_lem_519)
open aux_sym_10278 (aux_sym_9701)
section
variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {S : Submodule ℂ (aux_sym_3583 n ℂ)} {e : aux_sym_5046 n ℂ} {e' : aux_sym_5046 n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
theorem aux_lem_5333 (h : aux_sym_6941 L S e) (s : aux_sym_5784 L S) : aux_sym_10453 L e := by
  refine ⟨h.id, complex_iff_lem_41.2 h.aux_sym_6198, fun a u => ext_iff_mulVec.2 fun x => ?_, by_contra fun z => ?_,
    fun V l i => or_iff_not_imp_left.2 fun d => le_antisymm l ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (h.aux_lem_290 s (s.sub a (u ▸ h.le a)) x).symm
  · obtain ⟨x, x1, aux_sym_9368⟩ := h.ex
    refine aux_sym_9368 (h.aux_eq_zero_lem_871 s x1 fun b u => ?_)
    rw [aux_sym_1028, ← u, ← x1, mulVec_mulVec x, not_not.1 (not_exists.1 z b), zero_mulVec]
  · obtain ⟨x, m, x0⟩ := (Submodule.ne_bot_iff _).1 d
    obtain ⟨y, rfl⟩ := l m
    rintro _ ⟨b, rfl⟩
    exact h.min V (fun a u b v w => by rw [h.aux_sym_47 s (s.sub a u) w]; exact i a b v) _ m (h.aux_sym_2758 y) x0 b
theorem aux_sym_9551 (p : ψ * e = ψ) {a b : aux_sym_3583 n ℂ} (h : e *ᵥ a = e *ᵥ b) : ψ *ᵥ a = ψ *ᵥ b := by
  rw [← p, ← mulVec_mulVec, ← mulVec_mulVec, h]
theorem inj (p : AuxNs30 L L' e e' ψ) (a : aux_sym_3583 n ℂ) (h : ψ *ᵥ a = 0) : e *ᵥ a = 0 := by
  obtain ⟨⟨i, -, c, -, m⟩, ⟨-, -, -, ⟨x, d⟩, -⟩, p, r, k⟩ := p
  refine (m (_ ⊓ LinearMap.ker ψ.mulVecLin) inf_le_left ?_).elim (fun z => z.le ⟨⟨a, rfl⟩, show ψ *ᵥ e *ᵥ a = 0 by
    rw [mulVec_mulVec, p, h]⟩) fun z => (d (ext_iff_mulVec.2 fun y => ?_)).elim
  · rintro b _ ⟨⟨y, rfl⟩, u⟩
    refine ⟨⟨ad L ℂ (e *ᵥ b) *ᵥ y, show e *ᵥ ad L ℂ (e *ᵥ b) *ᵥ y = ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y from ?_⟩,
      show ψ *ᵥ ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y = 0 from ?_⟩
    · rw [mulVec_mulVec, mulVec_mulVec, c _ (by rw [mulVec_mulVec, i])]
    · rw [mulVec_mulVec, k, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ y = 0 from u, mulVec_zero]
  · obtain ⟨b, q⟩ := r.ge ⟨y, rfl⟩
    rw [← mulVec_mulVec, ← show ψ *ᵥ b = e' *ᵥ y from q, ← p, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ b = 0 from (z.ge ⟨b, rfl⟩).2,
      mulVec_zero, zero_mulVec]
theorem aux_lem_4615 (h : aux_sym_10453 L e) : AuxNs30 L L e e e := ⟨h, h, h.1, rfl, fun a => (h.2.2.1 _ (by rw [mulVec_mulVec, h.1])).symm⟩
theorem complex_eq_lem_203 (a b : aux_sym_3583 n ℚ) : aux_decl_12 L (aux_sym_5937 n a) (aux_sym_5937 n b) = ((a ⬝ᵥ aux_sym_9261 L ℚ *ᵥ b : ℚ) : ℂ) := by
  simp [aux_sym_9261, mulVec, dotProduct, aux_sym_5937]
theorem aux_eq_lem_1623 (j : Fin n) : aux_sym_5937 n (aux_sym_7755 (Pi.single j 1)) = Pi.single j 1 := funext fun k => by
  show ((((Pi.single j 1 : aux_sym_3583 n ℤ) k : ℤ) : ℚ) : ℂ) = _
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp
end
theorem of_matrix_det_lem_13 {n : ℕ} {L : MatrixSumStruct n} {D : AuxStruct54} {W : aux_sym_5898 D.n} {e : aux_sym_5046 n ℂ} {e' : aux_sym_5046 D.n ℂ} {ψ : Matrix (Fin D.n) (Fin n) ℂ} {N q q' c : ℕ}
    (p : AuxNs30 L D.L e e' ψ) (f : aux_sym_6941 D.L (aux_sym_13 W) e') (s : aux_sym_5784 D.L (aux_sym_13 W)) (d : D.AuxNs313 W N) (k : ∀ a b, (q : ℂ) * (ψ *ᵥ a) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ ψ *ᵥ b =
      q' * (ad L ℂ (e *ᵥ a) * ad L ℂ (e *ᵥ b) * e).trace) (v : q * (aux_sym_9261 D.L ℤ).det.natAbs ∣ c) : AuxNs5577 (c * N ^ 2) e' := by
  choose π h_step_31248 h_step_20213 using d.2
  have h1 : ∀ a, e' *ᵥ aux_sym_5937 D.n (aux_sym_7755 (π a)) = (N : ℂ) • e' *ᵥ aux_sym_5937 D.n (aux_sym_7755 a) := fun a => by
    rw [eq_comm, ← mulVec_smul, ← sub_eq_zero, ← mulVec_sub, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_sub,
      ← Nat.cast_smul_eq_nsmul ℚ]
    refine s.aux_sym_115 fun b => (f.aux_sym_6198 _ _).trans ((toBilin'_apply' _ _ _).symm.trans ((aux_lem_4604 (S := LinearMap.ker (toBilin' (aux_sym_9261 D.L ℂ) _))).2
      (fun x m => (toBilin'_apply' _ _ _).trans ((complex_eq_lem_203 _ _).trans ?_)) (f.le b)))
    rw [h_step_20213 a x m, Rat.cast_zero]
  have h2 : ∀ a, aux_sym_7755 a ∈ W → ∃ a₀, ψ *ᵥ a₀ = e' *ᵥ aux_sym_5937 D.n (aux_sym_7755 a) ∧
      ψ * ad L ℂ (e *ᵥ a₀) = (ad D.L ℤ a).map (algebraMap ℤ ℂ) * ψ := fun a m => by
    obtain ⟨a₀, w⟩ := p.2.2.2.1.ge ⟨aux_sym_5937 D.n (aux_sym_7755 a), rfl⟩
    refine ⟨a₀, w, (p.2.2.2.2 a₀).trans (ext_iff_mulVec.2 fun x => ?_)⟩
    obtain ⟨y, u⟩ := p.2.2.2.1.le ⟨x, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, show ψ *ᵥ a₀ = e' *ᵥ aux_sym_5937 D.n (aux_sym_7755 a) from w, ← show e' *ᵥ y = ψ *ᵥ x from u]
    refine (f.aux_sym_47 s (s.sub _ (aux_lem_15541 m)) (f.aux_sym_2758 y)).symm.trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ?_))
    simp [ad, Matrix.sum_apply, aux_sym_5937, aux_sym_7755, -zsmul_eq_mul]
  have h3 : ∀ a b, IsIntegral ℤ (((q * N ^ 2 : ℕ) : ℂ) * aux_decl_12 D.L (aux_sym_5937 D.n (aux_sym_7755 a)) (e' *ᵥ aux_sym_5937 D.n (aux_sym_7755 b))) := fun a b => by
    obtain ⟨a₀, a1, a2⟩ := h2 _ (h_step_31248 a)
    obtain ⟨b₀, aux_sym_8407, aux_sym_6691⟩ := h2 _ (h_step_31248 b)
    have := (aux_sym_7502 q').mul (aux_lem_7705 (aux_lem_4247 (X := ad L ℂ (e *ᵥ a₀) * ad L ℂ (e *ᵥ b₀) * e)
      (alg_hom_lem_82 (ad D.L ℤ (π a) * ad D.L ℤ (π b))) (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.mul_assoc _ ψ, aux_sym_6691, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, p.2.2.1]) fun x z => by rw [← mulVec_mulVec, inj p x z, mulVec_zero]))
    rw [Int.cast_natCast, ← k, a1, aux_sym_8407, h1, h1, mulVec_smul, smul_dotProduct, dotProduct_smul,
      show _ ⬝ᵥ _ = _ from f.aux_sym_6198 _ (e' *ᵥ aux_sym_5937 D.n (aux_sym_7755 b)), f.aux_sym_2758] at this
    convert this using 1
    simp only [smul_eq_mul]
    push_cast
    ring
  intro i j
  obtain ⟨m, hm⟩ : (q : ℤ) * (aux_sym_9261 D.L ℤ).det ∣ c := Int.natAbs_dvd_natAbs.1 (by rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast])
  have aux_sym_2730 : (aux_sym_9261 D.L ℤ).map (Int.cast : ℤ → ℂ) = aux_sym_9261 D.L ℂ := Matrix.ext fun i j => by simp [aux_sym_9261]
  have := complex_of_matrix_lem_64 (aux_sym_9261 D.L ℤ).adjugate (x := (aux_sym_9261 D.L ℤ).map (Int.cast : ℤ → ℂ) *ᵥ (((q * N ^ 2 : ℕ) : ℂ) • e' *ᵥ Pi.single j 1))
    (fun t => by
      have := h3 (Pi.single t 1) (Pi.single j 1)
      rwa [aux_eq_lem_1623, aux_eq_lem_1623, aux_decl_12, single_one_dotProduct, ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← aux_sym_2730] at this) i
  rw [← aux_decl_76] at this
  convert (aux_sym_7502 m).mul this using 1
  have hc : (c : ℂ) = q * ((aux_sym_9261 D.L ℤ).det : ℤ) * m := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hm
  show ((c * N ^ 2 : ℕ) : ℂ) * e' i j = (m : ℂ) * (((aux_sym_9261 D.L ℤ).det : ℤ) * (((q * N ^ 2 : ℕ) : ℂ) * (e' *ᵥ Pi.single j 1) i))
  rw [mulVec_single_one, col_apply, Nat.cast_mul, Nat.cast_mul, hc]
  ring
variable {D D' : AuxStruct54} {U : aux_sym_5898 D.n} {U' : aux_sym_5898 D'.n} {β : aux_sym_2639.aux_sym_3340 D D'} {e : aux_sym_5046 D.n ℂ} {e' : aux_sym_5046 D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
theorem aux_sym_1139 {g : aux_sym_5046 D.n ℂ} (h : ∀ ω ∈ aux_decl_138 D.L ℚ, ∃ z : ℂ, g * aux_sym_9701 ω = z • g) : ∀ b ∈ aux_sym_13 (aux_sym_251 D U), ∃ a ∈ aux_sym_13 U, g *ᵥ a = g *ᵥ b :=
  aux_lem_7480 (V := (aux_sym_13 U).map g.mulVecLin) ((aux_sym_2810 (V := ((((aux_sym_13 U).map g.mulVecLin).comap g.mulVecLin).restrictScalars
    ℚ).comap (aux_sym_5937 D.n))).2 fun ω u a v => (h ω u).elim fun z w => ⟨z • aux_sym_5937 D.n a, Submodule.smul_mem _ _ (aux_lem_15541 v),
      show g *ᵥ _ = g *ᵥ _ by rw [← eq_of_matrix_lem_336, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩)
theorem aux_lem_29 {ω : aux_sym_5046 D.n ℚ} (u : ω ∈ aux_decl_138 D.L ℚ) {z : ℂ} (m : z ∈ spectrum ℂ (aux_sym_9701 ω)) : star z = z := by
  have c : ω.map (Rat.cast : ℚ → ℝ) ∈ aux_decl_138 D.L ℝ := aux_mem_lem_1184 u
  refine eq_of_matrix_complex_lem_275 (aux_sym_5219 D.mem.2) ?_ m
  generalize ω.map (Rat.cast : ℚ → ℝ) = r at c
  have k : rᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * r := aux_lem_10768 fun a b => by
    rw [← mulVec_mulVec, dotProduct_mulVec a rᵀ, vecMul_transpose, aux_eq_lem_11030 c, mulVec_mulVec]
  rw [mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, ((Commute.one_right r).add_right
    (((show Commute r (ad D.L ℝ D.y₀) from aux_sym_3892.1 c _).pow_right 2).smul_right (2 : ℝ))).eq, mul_assoc]
variable (t : AuxNs21 ψ U U' β e e')
include t
theorem aux_mem_lem_2105 : ∀ a ∈ aux_sym_13 U, aux_sym_9701 β *ᵥ a ∈ aux_sym_13 U' := aux_lem_7480 fun a u => eq_of_matrix_lem_336 β a ▸ aux_lem_15541 (t.iso.1.le ⟨a, u, rfl⟩)
theorem aux_eq_lem_16257 : ∀ b ∈ aux_sym_13 U', ∃ a ∈ aux_sym_13 U, aux_sym_9701 β *ᵥ a = b := (aux_lem_4604 (S := (aux_sym_13 U).map (aux_sym_9701 β).mulVecLin)).2 fun b v => by
  obtain ⟨a, u, rfl⟩ := t.iso.1.ge v
  exact ⟨aux_sym_5937 D.n a, aux_lem_15541 u, eq_of_matrix_lem_336 β a⟩
theorem complex_eq_lem_662 : ∀ b ∈ aux_sym_13 U, ∀ a ∈ aux_sym_13 U, aux_sym_9701 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (aux_sym_9701 β *ᵥ b) *ᵥ aux_sym_9701 β *ᵥ a := by
  have k : ∀ b, (∀ a ∈ U, aux_sym_9701 β *ᵥ ad D.L ℂ b *ᵥ aux_sym_5937 D.n a = ad D'.L ℂ (aux_sym_9701 β *ᵥ b) *ᵥ aux_sym_9701 β *ᵥ aux_sym_5937 D.n a) →
      ∀ a ∈ aux_sym_13 U, aux_sym_9701 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (aux_sym_9701 β *ᵥ b) *ᵥ aux_sym_9701 β *ᵥ a := fun b =>
    (aux_lem_4604 (S := ((aux_sym_9701 β).mulVecLin ∘ₗ (ad D.L ℂ b).mulVecLin).eqLocus ((ad D'.L ℂ (aux_sym_9701 β *ᵥ b)).mulVecLin ∘ₗ (aux_sym_9701 β).mulVecLin))).2
  refine fun b v => k b fun a u => ?_
  rw [aux_eq_lem_10312 b, mulVec_neg, k _ (fun b v => by rw [← complex_eq_lem_688, eq_of_matrix_lem_336, eq_of_matrix_lem_336, eq_of_matrix_lem_336, ← complex_eq_lem_688, (t.iso.2 a u).2 b v]) b v, ← aux_eq_lem_10312]
theorem aux_lem_23168 (hU : D.Sub U) (s : aux_sym_5784 D.L (aux_sym_13 (aux_sym_251 D U))) (s' : aux_sym_5784 D'.L (aux_sym_13 (aux_sym_251 D' U'))) : AuxNs30 D.L D'.L e e' ψ := by
  have f := iff_of_complex_lem_116.1 t.fac.1
  have f' := iff_of_complex_lem_116.1 t.fac.2
  have l : ∀ {D : AuxStruct54} {U : aux_sym_5898 D.n} {a}, a ∈ aux_sym_13 U → a ∈ aux_sym_13 (aux_sym_251 D U) := fun m => aux_lem_4604.2 (fun a u => aux_lem_15541 (aux_le_lem_5559 u)) m
  refine ⟨aux_lem_5333 f s, aux_lem_5333 f' s', t.psi.1, le_antisymm ?_ ?_, fun a => ext_iff_mulVec.2 fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, m, k⟩ := f.aux_sym_1139 s x
    exact ⟨aux_sym_9701 β *ᵥ a, (t.psi.2 a m).symm.trans (aux_sym_9551 t.psi.1 k)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨b, m, k⟩ := f'.aux_sym_1139 s' x
    obtain ⟨a, u, rfl⟩ := aux_eq_lem_16257 t b m
    exact ⟨a, (t.psi.2 a u).trans k⟩
  · obtain ⟨a₀, m, k⟩ := f.aux_sym_1139 s a
    obtain ⟨x₀, m', k'⟩ := f.aux_sym_1139 s x
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← aux_sym_9551 t.psi.1 k, ← aux_sym_9551 t.psi.1 k', t.psi.2 _ m, t.psi.2 _ m',
      aux_sym_9551 t.psi.1 (b := aux_sym_1028 D.L a₀ x₀) ((f.hom s (s.sub _ (f.le a)) x).trans (by rw [f.hom s (s.sub _ (l m)), f.aux_sym_2758, k, k'])),
      t.psi.2 _ (aux_mem_lem_556 hU _ m _ m'), aux_sym_1028, complex_eq_lem_662 t _ m _ m']
    exact f'.hom s' (s'.sub _ (l (aux_mem_lem_2105 t _ m))) _
theorem aux_sym_7594 (hU : D.Sub U) (s : aux_sym_5784 D.L (aux_sym_13 (aux_sym_251 D U))) (s' : aux_sym_5784 D'.L (aux_sym_13 (aux_sym_251 D' U'))) (σ : ℂ ≃+* ℂ) (a : e.map σ = e) {T : Set (aux_sym_5046 D'.n ℚ)}
    (hT : Submodule.span ℚ T = Subalgebra.toSubmodule (aux_decl_138 D'.L ℚ)) (o : ∀ ω ∈ T, ∀ z ∈ spectrum ℂ (aux_sym_9701 ω), σ z = z) : ψ.map σ = ψ := by
  have f := iff_of_complex_lem_116.1 t.fac.1
  have f' := iff_of_complex_lem_116.1 t.fac.2
  have g' := f'.map σ fun τ _ => aux_mem_lem_1145 τ
  have t' : AuxNs21 (ψ.map σ) U U' β e (e'.map σ) := ⟨⟨t.fac.1, iff_of_complex_lem_116.2 g'⟩, t.iso, by rw [← a, ← Matrix.map_mul, t.psi.1],
    of_complex_lem_519 σ fun a m => by rw [← eq_of_matrix_lem_406 σ, ← aux_eq_lem_12904, ← aux_eq_lem_12904, ← aux_eq_lem_12904, t.psi.2 a (aux_lem_16760 σ.symm a ▸ aux_mem_lem_1145 σ.symm m)]⟩
  have q : e'.map σ = e' := by_contra fun d => by
    obtain ⟨x, x1, aux_sym_9368⟩ := f'.ex
    have aux_sym_9003 := g'.aux_sym_8686 s' f' d
    have aux_sym_9616 : e'.map σ *ᵥ x = 0 := by rw [← x1, mulVec_mulVec, aux_sym_9003, zero_mulVec]
    refine (aux_sym_1139 (U := U') (g := e' + e'.map σ) (fun ω u => ?_) x (x1 ▸ f'.le x)).elim fun b ⟨m, k⟩ => ?_
    swap
    · obtain ⟨b, u, rfl⟩ := aux_eq_lem_16257 t b m
      have k' := congrArg (e'.map σ *ᵥ ·) k
      simp only [add_mulVec, mulVec_add, x1, aux_sym_9616, g'.aux_sym_2758, mulVec_mulVec _ (e'.map σ) e', aux_sym_9003, zero_mulVec, mulVec_zero, zero_add] at k'
      have z := aux_sym_9551 t.psi.1 ((inj (aux_lem_23168 t' hU s s') b ((t'.psi.2 b u).trans k')).trans (mulVec_zero e).symm)
      rw [add_mulVec, add_mulVec, k', aux_sym_9616, x1, ← t.psi.2 b u, z, mulVec_zero, add_zero, add_zero] at k
      exact aux_sym_9368 k.symm
    · replace u : ω ∈ Submodule.span ℚ T := hT.ge u
      induction u using Submodule.span_induction with
      | mem ω u =>
        have c : ω ∈ aux_decl_138 D'.L ℚ := hT.le (Submodule.subset_span u)
        obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := f'.aux_sym_5619 s' (ω := aux_sym_9701 ω) (aux_mem_lem_1184 c) (aux_mem_lem_880 c)
        have aux_sym_2634 := o ω u z (aux_lem_29810.2 ⟨x, aux_sym_9368, by rw [← x1, mulVec_mulVec, aux_sym_7014, smul_mulVec]⟩)
        refine ⟨z, ?_⟩
        rw [add_mul, smul_add, aux_sym_619, ← eq_of_matrix_lem_406 σ, ← Matrix.map_mul, aux_sym_619]
        exact congrArg _ (Matrix.ext fun i j => (map_mul σ _ _).trans (congrArg (· * _) aux_sym_2634))
      | zero => exact ⟨0, by rw [zero_smul, show aux_sym_9701 (0 : aux_sym_5046 D'.n ℚ) = 0 from Matrix.ext fun _ _ => Rat.cast_zero, mul_zero]⟩
      | add a b _ _ p q =>
        obtain ⟨z, p⟩ := p
        obtain ⟨w, q⟩ := q
        exact ⟨z + w, by rw [show aux_sym_9701 (a + b) = aux_sym_9701 a + aux_sym_9701 b from Matrix.ext fun _ _ => Rat.cast_add _ _, mul_add, p, q, add_smul]⟩
      | smul c a _ p =>
        obtain ⟨z, p⟩ := p
        exact ⟨c * z, by rw [show aux_sym_9701 (c • a) = (c : ℂ) • aux_sym_9701 a from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, p, smul_smul]⟩
  refine ext_iff_mulVec.2 fun b => ?_
  obtain ⟨a, m, k⟩ := f.aux_sym_1139 s b
  rw [← aux_sym_9551 t.psi.1 k, ← aux_sym_9551 t'.psi.1 k, t.psi.2 a m, t'.psi.2 a m, q]
omit t
theorem aux_sym_18 (aux_sym_8633 : aux_sym_4436) (aux_sym_5655 : F.AuxNs5713) : auxDef_8735 := fun D D' => by
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule (aux_decl_138 D'.L ℚ))
  obtain ⟨F₀, f1, f2, aux_sym_2616⟩ := aux_sym_4696 (⋃ ω ∈ T, spectrum ℂ (aux_sym_9701 ω)) (T.finite_toSet.biUnion fun ω _ => finite_spectrum _) fun z m => by
    obtain ⟨ω, u, m⟩ := Set.mem_iUnion₂.1 m
    refine ⟨aux_lem_6541 (alg_hom_lem_82 ω) m, aux_lem_29 (hT.le (Submodule.subset_span u)) m, fun σ => Set.mem_iUnion₂.2 ⟨ω, u, ?_⟩⟩
    obtain ⟨x, d, e⟩ := aux_lem_29810.1 m
    exact aux_lem_29810.2 ⟨σ ∘ x, aux_lem_14509 σ d, by rw [← eq_of_matrix_lem_406 σ, ← aux_eq_lem_12904, e, aux_eq_lem_16489]⟩
  have aux_sym_9322 : ∀ D : AuxStruct54, 0 < (aux_sym_9261 D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => det_ne_zero_lem_7 (R := ℚ) D.mem (by
    rw [show aux_sym_9261 D.L ℚ = (aux_sym_9261 D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [aux_sym_9261], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((aux_sym_9261 D.L ℤ).det.natAbs * (aux_sym_9261 D'.L ℤ).det.natAbs), F₀, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := aux_lem_19479 aux_sym_5655 h
  have s' := aux_lem_19479 aux_sym_5655 h'
  have p := aux_lem_23168 t h.1.2.1 s s'
  refine ⟨p, fun σ a b => aux_sym_7594 t h.1.2.1 s s' σ b hT fun ω u z m => a z (aux_sym_2616 (Set.mem_iUnion₂.2 ⟨ω, u, m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (aux_sym_9322 D) (aux_sym_9322 D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, aux_sym_1323, -, -, k⟩, -⟩ := aux_sym_8633 _ _ _ _ ℂ T R e e e (det_ne_zero_lem_7 D.mem) (det_ne_zero_lem_7 D.mem) (aux_lem_4615 p.1) sl
    exact of_matrix_det_lem_13 (aux_lem_4615 p.1) (iff_of_complex_lem_116.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 aux_sym_1323) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, aux_sym_1323, -, -, k⟩, -⟩ := aux_sym_8633 _ _ _ _ ℂ T R e e' ψ (det_ne_zero_lem_7 D.mem) (det_ne_zero_lem_7 D'.mem) p sl
    exact of_matrix_det_lem_13 p (iff_of_complex_lem_116.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 aux_sym_1323) (dvd_mul_left _ _))
end aux_sym_6671.aux_sym_6929.AuxNs5395
