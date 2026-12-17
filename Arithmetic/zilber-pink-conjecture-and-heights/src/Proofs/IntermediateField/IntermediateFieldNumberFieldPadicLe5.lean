import Proofs.Matrix.MatrixTraceSubmoduleMem4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix27
import Proofs.IntermediateField.IntermediateFieldMatrixTrace3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_1065
open Matrix Module aux_sym_6671.L aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_3065.B Filter
open Algebra (adjoin)
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647)
open E (AuxStruct297 aux_sym_274 aux_sym_8136)
open aux_sym_2639 (aux_decl_579 aux_sym_8252 aux_sym_5717 mvpolyMatrixAevalDef Ext)
open aux_sym_6929 (aux_sym_8736 aux_sym_10744)
open aux_sym_3065 (AuxNs6127 aux_sym_2949 auxDef_1838 numberFieldFinrankDef_77 mvpolyMatrixRingHomDef_6 auxDef_146 primeDef_80 complexDef_482 submoduleComplexFinsetDef_5 auxDef_1862)
open aux_sym_10278 (aux_sym_9701)

theorem finrank_subgroup_le_lem (aux_sym_1457 : auxDef_1838) (h_step_21356 : numberFieldFinrankDef_77) : ∃ c : ℕ, ∀ (k : AuxStruct297) [FiniteDimensional ℚ k] (A : Subgroup (aux_sym_2949 k)) (τ : aux_sym_2949 k) (r p₀ : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → AuxNs231 A → aux_sym_3065.AuxNs4222 r (aux_sym_2949 k) → aux_sym_8272 r A → ∃ (p : ℕ) (v : AuxNs5604 p), ∃ g ∈ A, AuxNs2424.aux_sym_7783 v ∧ ¬ p ∣ r ∧ p ≠ p₀ ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 1 + 2) ^ c := aux_sym_1457.imp fun c h k _ A τ r p₀ n aux_sym_6612 ⟨k', _, o⟩ u u' => by
  have := aux_sym_1319 k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (aux_sym_2949 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, aux_le_lem_4969 le_sup_left m⟩, o _ (aux_le_lem_4969 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) aux_sym_6612
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (h_step_21356 k).1] using f⟩
section
variable {D : AuxStruct54} {C : D.AuxNs171} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} {R : AuxNs6127 C k y} {σ : aux_sym_2949 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ)
variable (R) in
def ev (σ : aux_sym_2949 k) : ℕ := aux_decl_579 ((R.ϱ l σ).map i)
theorem aux_sym_1023 (aux_sym_4826 : auxDef_146) (h : σ ∈ K R (l ^ 2)) {m : ℕ} (o : 0 < m) : ev R i (σ ^ m) = ev R i σ := by
  rw [ev, map_pow, Matrix.map_pow]
  have := aux_eq_lem_4211 (g := (R.ϱ l σ).map i) (mul_one 1) (.one_left _) ((aux_sym_5702 R l σ).1.1.map i.mapMatrix) ((aux_sym_4826 _).1 l i _ (norm_of_prime_lem_2 h)) o
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem aux_sym_4688 {W : aux_sym_5046 D.n ℚ_[l]} {δ : aux_sym_5046 D.n ℚ} {c e : ℕ} (p : W * aux_sym_274 δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    SemiconjBy (W.map i) (aux_sym_9701 δ ^ (e * j)) ((R.ϱ l (σ ^ (c * j))).map i) := by
  rw [← eq_of_ring_hom_prime_lem_2 i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact (SemiconjBy.pow_right p j).map i.mapMatrix
theorem aux_sym_5659 {W : aux_sym_5046 D.n ℚ_[l]} {δ : aux_sym_5046 D.n ℚ} {c e : ℕ} (u : aux_sym_5717 D.L W) (p : W * aux_sym_274 δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    ev R i (σ ^ (c * j)) = aux_decl_579 (aux_sym_9701 δ ^ (e * j)) := by
  have := eq_of_complex_lem_562 (W := W.map i) (u.1.1.map i.mapMatrix) (.one_left _) (aux_sym_4688 i p j).eq
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem aux_sym_1545 (j : ℕ) : ‖(l : ℚ_[l])‖ ^ j = ((l : ℝ) ^ j)⁻¹ := by rw [Padic.norm_p, inv_pow]
theorem aux_sym_9304 {u} (h : C.AuxNs1714 σ.1 y y u) : AuxNs6770 u (R.ϱ l σ) := fun j a b => by
  simpa [aux_sym_274, aux_sym_3395] using (R.lim σ u h l).2 (l ^ j) (pow_pos (Fact.out : l.Prime).pos j) a b
variable (aux_sym_6360 : auxDef_13449) (P : aux_sym_360 l)
include aux_sym_6360
theorem complex_le_lem_33 {m} (h : ∀ τ ∈ K R (l ^ 2), ev R P.j τ ≤ m) : ∀ b ∈ aux_sym_284 C k y P, aux_decl_579 (ad D.L ℂ b) ≤ m := fun b p => by
  refine (aux_sym_6360 l _ P.j).2.2 ((K R (l ^ 2)).toSubmonoid.map (R.ϱ l)) m (by rintro _ ⟨τ, q, rfl⟩; exact h τ q) (aux_sym_5248 D.L ℂ b)
    (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ p))
  rintro _ ⟨u, g, x, ⟨τ, t, mk⟩, a, b, rfl⟩
  obtain rfl : g = R.ϱ l ⟨τ, aux_iff_lem_440.2 t⟩ := Matrix.ext fun r s => eq_of_norm_sub_le_zero (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))) fun j => by
      rw [← sub_add_sub_cancel _ (u (l ^ j) r s : ℚ_[l]), aux_sym_1545]
      exact (Padic.nonarchimedean _ _).trans (max_le (a j r s) ((norm_sub_rev _ _).trans_le (aux_sym_9304 (σ := ⟨τ, _⟩) mk j r s))))
  refine Submodule.subset_span ⟨_, ⟨_, fun q _ => ?_, rfl⟩, _, b, (aux_sym_6929.AuxNs1318.aux_eq_lem_10227 P.j x).symm⟩
  rw [map_one]
  obtain rfl | o := eq_or_ne q l
  · rw [Nat.cast_pow, norm_pow, aux_sym_1545]; exact b.1
  · rw [Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out Fact.out).2 o).pow_right 2), sub_eq_add_neg]
    exact aux_sym_8736.add (v := aux_sym_10744 q) (aux_sym_5702 R q _).2.1 (aux_sym_6929.AuxNs1318.of_matrix_lem_243 aux_sym_6929.aux_lem_25994)
theorem complex_lt_of_log_lem (log : aux_sym_2639.auxDef_13449) (h : σ ∈ K R (l ^ 2)) : ∃ m, 0 < m ∧ ∃ a ∈ aux_sym_284 C k y P, ad D.L ℂ a ∈ adjoin ℂ {(R.ϱ l (σ ^ m)).map P.j} ∧
    (R.ϱ l (σ ^ m)).map P.j ∈ adjoin ℂ {ad D.L ℂ a} := by
  obtain ⟨a, m, o, t⟩ := (log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)).1
  obtain ⟨g1, g2, -⟩ := aux_sym_6360 l (Fin D.n) P.j
  obtain ⟨A, q⟩ := g1 _ (aux_sym_1545 (l := l) 2 ▸ norm_of_prime_lem_2 h)
  replace q := (g2 _ _ q).2.1 m
  simp only [pow_mul] at t
  rw [tendsto_nhds_unique (g2 _ _ q).2.2 t, ← map_pow] at q
  obtain ⟨u, mk⟩ := R.ex (σ ^ m)
  refine ⟨m, o, _, Submodule.subset_span ⟨u, _, a, ⟨_, aux_iff_lem_440.1 (σ ^ m).2, mk⟩, aux_sym_9304 mk, q, rfl⟩, ?_⟩
  rw [← aux_sym_6929.AuxNs1318.aux_eq_lem_10227]
  exact ⟨aux_mem_lem_1247 _ ((g2 _ _ q).1.ge (Algebra.self_mem_adjoin_singleton _ _)), aux_mem_lem_1247 _ ((g2 _ _ q).1.le (Algebra.self_mem_adjoin_singleton _ _))⟩
end
theorem small (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) {n p N N' j : ℕ} {θ : aux_sym_5046 n ℚ} {Q : aux_sym_5046 n ℝ} (hp : p.Prime) (q : Q.PosDef) (i : (aux_sym_4062 θ)ᵀ * Q * aux_sym_4062 θ = Q)
    (sep : (minpoly ℚ θ).Separable) (d : aux_sym_10647 (N * p ^ j) θ) (o : 0 < N') (z : IsIntegral ℤ ((N' : ℚ) • θ)) : ∃ (b : ℕ) (s : Set ℂ), 0 < b ∧
      (b : ℝ) ≤ (2 * (N * N')) ^ n ^ 2 ∧ (∀ a ∈ s, IsAlgebraic ℚ a ∧ AuxNs4222 b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : aux_sym_360 l) (W : aux_sym_5046 n ℚ_[l]), l ≠ p →
        IsUnit W → aux_sym_8252 1 W → aux_sym_8252 1 W⁻¹ → ∃ (T : aux_sym_5046 n ℂ) (e : Fin n → aux_sym_5046 n ℂ), aux_sym_235 T ∧ CompleteOrthogonalIdempotents e ∧ (∀ χ, matrixDef_318 P.O ((b : ℂ) • e χ)) ∧
          (∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)) ∧ (∀ M ∈ adjoin ℂ {T}, M ∈ Submodule.span ℂ (Set.range e)) ∧
          ∀ A ∈ adjoin ℂ {aux_sym_9701 θ}, ∀ B, SemiconjBy (W.map P.j) A B → B ∈ adjoin ℂ {T} := by
  have aux_sym_3759 : 0 < N * N' := mul_pos (Nat.pos_of_mul_pos_right d.1) o
  have c0 : ((N * N' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  obtain ⟨s, s1, s2, aux_sym_7098, aux_sym_9858⟩ := spec (A := ((N * N' : ℕ) : ℚ) • θ) (by rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]; exact z.nsmul N)
  have t0 : (((N * N' : ℕ) : ℚ) • θ).map (Rat.castHom ℂ) = ((N * N' : ℕ) : ℂ) • aux_sym_9701 θ := Matrix.ext fun _ _ => by simp [aux_sym_9701]
  rw [t0] at s2
  have dg : aux_sym_235 (((N * N' : ℕ) : ℂ) • aux_sym_9701 θ) := (aux_lem_7463 ((sep.map (f := Rat.castHom ℂ)).of_dvd (minpoly.dvd ℂ (aux_sym_9701 θ)
    ((aeval_eq_of_poly_lem_10 (Rat.castHom ℂ) θ _).symm.trans (by rw [minpoly.aeval]; simp))))).aux_decl_157 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _)
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_sym_8326 (Q := N * N') (fun _ => LT.A.eq_of_complex_lem_251 a2) aux_sym_7098 (by exact_mod_cast aux_sym_3759) (fun a m => ⟨aux_sym_9858 a m, by
    obtain ⟨v, o, e⟩ := aux_iff_lem_723.1 ((s2 a).1 m)
    have := aux_sym_369 q i (μ := ((N * N' : ℕ) : ℂ)⁻¹ * a) o (by
      rw [mul_smul, ← e, smul_mulVec, inv_smul_smul₀ c0]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    rw [norm_mul, norm_inv, inv_mul_eq_one₀ (norm_ne_zero_iff.2 c0)] at this
    simp [← this]⟩) s1
  refine ⟨b, s, aux_sym_3389, aux_sym_8407, fun a m => ⟨(aux_sym_9858 a m).tower_top.isAlgebraic, fun r O σ r1 r2 aux_sym_1252 aux_sym_8663 => (aux_sym_6691 a m).elim fun c h =>
    aux_sym_4978 aux_sym_9858 m (aux_sym_7098 σ a m) h.1 h.2 O r1 r2 aux_sym_1252 (aux_sym_8663 a (aux_lem_7563 O (aux_sym_9858 a m)) (aux_sym_9858 a m).tower_top.isAlgebraic)⟩, fun l _ P W lp u w w' => ?_⟩
  have sc : SemiconjBy (W.map P.j) (((N * N' : ℕ) : ℂ) • aux_sym_9701 θ) ((W * aux_sym_274 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹).map P.j) := by
    rw [← t0, SemiconjBy, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u), Matrix.map_mul, eq_of_ring_hom_prime_lem_2]
    rfl
  have aux_sym_8874 : aux_sym_8252 1 (W * aux_sym_274 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹) := by
    obtain ⟨A, -, e, -⟩ := d.2.2
    have p0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have : ((N * N' : ℕ) : ℚ) • θ = ((N' : ℚ) / p ^ j) • aux_sym_3395 A := by
      rw [e, smul_smul]; congr 1; push_cast; field_simp
    rw [this]
    exact aux_sym_6929.AuxNs1318.of_matrix_lem_337 ((aux_sym_8736.mul (v := aux_sym_10744 l) w (aux_sym_6929.AuxNs1318.of_matrix_lem_337 (aux_sym_6929.AuxNs1318.of_matrix_lem_320 (l := l) ((N' : ℚ) / p ^ j) A) (s := 1) (by
      push_cast
      rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 lp), one_pow, div_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _)) one_pos.le one_pos.le).mul w' (by positivity) one_pos.le) (by simp)
  generalize W * aux_sym_274 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹ = T at sc aux_sym_8874
  replace u : IsUnit (W.map P.j) := u.map P.j.mapMatrix
  have cr : ∀ f : Polynomial ℂ, (∀ a ∈ s, f.eval a = 0) → Polynomial.aeval (T.map P.j) f = 0 := fun f h => u.mul_left_eq_zero.1 (by
    rw [← (aeval_of_poly_lem_15 sc f).eq, dg.ext (M := Polynomial.aeval _ f) (N := 0) fun μ v e => ?_, mul_zero]
    obtain rfl | o := eq_or_ne v 0
    · rw [mulVec_zero, mulVec_zero]
    · exact (aux_sym_5461 _ f μ v e).trans (by simp [h μ ((s2 μ).2 (aux_iff_lem_723.2 ⟨v, o, e⟩))]))
  obtain ⟨e, e1, e2, aux_sym_7858⟩ := proj _ cr s1
  refine ⟨_, e, aux_lem_7463 (aux_lem_3282 (t := s) Function.injective_id (cr _ fun a m => by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero m (by simp))), e1, aux_sym_7858 P.O.toSubring b (fun a m => ⟨aux_lem_7563 _ (aux_sym_9858 a m),
      (aux_sym_6691 a m).imp fun _ h => ⟨aux_lem_7563 _ h.1, h.2⟩⟩) fun r t => (P.int _).2 (aux_sym_8874 r t), fun χ => one_smul ℂ (e χ) ▸ aux_sym_7858 (Subfield.closure _).toSubring 1
      (fun a m => ⟨Subfield.subset_closure (.inr m), _, Subfield.inv_mem _ (prod_mem fun x k => sub_mem (Subfield.subset_closure (.inr m))
        (Subfield.subset_closure (.inr (Finset.mem_of_mem_erase k)))), (inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun x k =>
          sub_ne_zero.2 (Finset.ne_of_mem_erase k).symm)).symm⟩) (fun r t => Subfield.subset_closure (.inl ⟨_, rfl⟩)) χ, e2, fun A m B h => ?_⟩
  replace m := aux_mem_lem_1535 (inv_smul_smul₀ c0 (aux_sym_9701 θ) ▸ Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ (((N * N' : ℕ) : ℂ) • aux_sym_9701 θ)) _) m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m ⊢
  obtain ⟨f, rfl⟩ := m
  exact ⟨f, u.mul_right_cancel ((aeval_of_poly_lem_15 sc f).eq.symm.trans h.eq)⟩
variable {S : aux_sym_10109} (aux_sym_3308 : mvpolyMatrixRingHomDef_6) (ne : mvpolyMatrixAevalDef) (aux_sym_4826 : auxDef_146)
include aux_sym_3308 ne aux_sym_4826
theorem aux_sym_6716 (D : AuxStruct54) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ, ∀ {C : D.AuxNs171} {k y} (R : AuxNs6127 C k y) (i : ℚ_[l] →+* ℂ) (G : Subgroup (aux_sym_2949 k)),
    G ≤ K R (l ^ 2) → G.index ≠ 0 → ∃ g₁ ∈ G, ∃ N ≤ G, ∃ j, (∀ x ∈ N, g₁ * x * g₁⁻¹ ∈ N) ∧ N.index ≤ c * G.index ∧ G ⊓ K R (l ^ j) ≤ N ∧
      ∀ g ∈ N, ∀ τ ∈ K R (l ^ 2), ev R i τ ≤ ev R i (g₁ * g) := by
  obtain ⟨d, q⟩ := mvpoly_complex_ne_zero_lem_13 (n := D.n) ne 1
  simp only [one_mul, sub_self, add_zero] at q
  refine (aux_sym_3308 (Fin D.n) l d 1).imp fun c h C k y R i G p aux_sym_9982 => ?_
  obtain ⟨τ, u, v⟩ := aux_le_lem_8318 (S := K R (l ^ 2)) (ev R i) (fun _ => aux_le_lem_3046 _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero aux_sym_9982 τ
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, aux_sym_6135, e0, aux_sym_1912, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => norm_of_prime_lem_2 (p g.2)) inferInstance
    (by simp) fun _ => ⟨aux_sym_1323, ⟨_, w⟩, aux_sym_1492⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, aux_sym_1912 _ trivial fun u v => (norm_of_prime_lem_2 b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ aux_sym_6135)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (aux_sym_1023 i aux_sym_4826 u o).ge).trans (aux_sym_4257 ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
variable (aux_sym_1457 : aux_sym_8136 → auxDef_1838) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_7536 : primeDef_80) (x : Ext S)
include aux_sym_1457 h_step_21356 aux_sym_7536 x
theorem le_of_ring_hom_prime_lem_5 {D U₀ y k η m} (s : Top.AuxNs3660 D U₀) (hy : y ∈ aux_sym_4713 U₀) (R : AuxNs6127 (S.C D) k y) (i : ℚ_[3] →+* ℂ) (hi : (S.C D).AuxStruct101 k y)
    (hh : (S.C D).AuxNs211 k y η) (top : ∀ τ ∈ K R (3 ^ 2), ev R i τ ≤ m) (l : ℕ) [Fact l.Prime] (κ : ℚ_[l] →+* ℂ) :
    ∀ τ ∈ K R (l ^ 2), ev R κ τ ≤ m := fun τ hτ => by
  obtain ⟨r₀, _, r2, aux_sym_7269⟩ := x.aux_sym_3262.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, aux_sym_3262⟩ := x.aux_sym_3262.2.1 D (aux_lem_30466 s) r₀ r2
  obtain ⟨_, aux_sym_1573⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, aux_sym_6612, -, aux_sym_1573⟩ := aux_sym_1573 y k η hi hh
  obtain ⟨_, st⟩ := aux_sym_6716 aux_sym_3308 ne aux_sym_4826 D l
  obtain ⟨_, pl⟩ := aux_sym_195 (aux_sym_1457 x.ar.2.1) h_step_21356
  have := hi.2.1
  have aux_sym_7933 := (Fact.out : l.Prime).pos
  have o : AuxNs231 (K R (l ^ 2 * (3 ^ 2 * r₀)) ⊓ (aux_sym_2949 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (aux_sym_2949 k)) := (aux_lem_21872 R (by positivity)).aux_decl_208
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, aux_sym_6438, aux_sym_6135⟩ := st R κ _ (inf_le_left.trans (aux_sym_8480 (dvd_mul_right _ _))) (o.aux_sym_204 h_step_21356)
  obtain ⟨k', _, o'⟩ := (o.aux_decl_208 (aux_lem_21872 R (pow_pos aux_sym_7933 j))).mono aux_sym_6438
  obtain ⟨r', r1, u⟩ := aux_lt_lem_148 h_step_21356 (k ⊔ k')
  replace u := of_subgroup_lem_13 u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := pl k N g₁ _ a3 (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => aux_le_lem_4969 le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (aux_le_lem_4969 le_sup_right (u q O σ a b c d))
  have aux_sym_838 := aux_lt_lem_149 w aux_sym_5404 ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, aux_sym_1112⟩ := mul_mem a1 (a2 aux_sym_8407)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, aux_sym_3262, -⟩ := aux_sym_3262 p w y γ aux_sym_6691 (aux_sym_7269 y hi.1 hy) ((aux_iff_lem_1104 (by omega) mk).1 (aux_sym_8480 ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (aux_sym_9087 ▸ aux_iff_lem_440.1 aux_sym_1112 _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (aux_sym_1573 p w (mt (fun d => (d.mul_right _).mul_left _) aux_sym_5404) (aux_sym_9087 ▸ aux_iff_lem_440.1 (g₁ * g).2)) (aux_sym_9087 ▸ mk)
  have t := aux_sym_7536 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk aux_sym_3262
  obtain ⟨W, -, aux_sym_3055, -, aux_sym_9490, -⟩ := t l (by omega)
  obtain ⟨W', -, aux_sym_4648, -, aux_sym_2875, -⟩ := t 3 (by omega)
  refine (aux_sym_6135 g aux_sym_8407 τ hτ).trans ?_
  rw [← aux_sym_1023 κ aux_sym_4826 (aux_sym_8480 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 aux_sym_3262.frob.1) one_pos), aux_sym_5659 _ aux_sym_3055 aux_sym_9490, ← aux_sym_5659 i aux_sym_4648 aux_sym_2875]
  exact top _ (pow_mem (aux_sym_8480 (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
omit aux_sym_3308 ne aux_sym_4826 aux_sym_1457 h_step_21356 aux_sym_7536 x in
theorem aux_le_lem_2576 (I K a b b' c c' n : ℕ) : ∃ e : ℕ, ∀ X J d s t t' u p N N' B : ℝ, 2 ≤ X → 0 ≤ J → 0 ≤ d → 0 ≤ s + (t + (t' + u)) → 0 ≤ p →
    0 ≤ N → 0 ≤ N' → 0 ≤ B → J ≤ I → d ≤ X ^ 1 → s ≤ X ^ a → t ≤ X ^ b → t' ≤ X ^ b' → u ≤ K → p ≤ (J * d + (s + (t + (t' + u))) + 1 + 2) ^ c →
    N ≤ p ^ c' → N' ≤ p ^ c' → B ≤ (2 * (N * N')) ^ n → p * B ≤ X ^ e :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (aux_le_lem_5854 (aux_sym_4811 x (aux_sym_4811 x (aux_sym_4811 x (aux_le_lem_4120 x (J.trans (aux_sym_7853 x I)) d) (aux_sym_4811 x s (aux_sym_4811 x t (aux_sym_4811 x t' (u.trans (aux_sym_7853 x K))))))
      (one_le_two.trans x')) x') c)
    aux_le_lem_4120 x p (B.trans (aux_le_lem_5854 (aux_le_lem_4120 x x' (aux_le_lem_4120 x (N.trans (aux_le_lem_5854 p c')) (N'.trans (aux_le_lem_5854 p c')))) n))⟩
theorem tor (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (log : aux_sym_2639.auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (aux_sym_3817 : complexDef_482) (mk : auxDef_1862) (aux_sym_6360 : auxDef_13449) (aux_sym_734 : auxDef_6416) (aux_sym_6786 : complexDef_162) (aux_sym_5907 : auxDef_1551 S)
    (gen : aux_sym_8992 S) : auxDef_11570 S := fun D U₀ s => by
  obtain ⟨r₀, _, r2, aux_sym_7269⟩ := x.aux_sym_3262.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, aux_sym_3262⟩ := x.aux_sym_3262.2.1 D (aux_lem_30466 s) r₀ r2
  obtain ⟨c₀, aux_sym_3⟩ := x.ar.2.2.1 D
  obtain ⟨c₁, aux_sym_1573⟩ := x.ar.2.2.2.1 D
  obtain ⟨_, id⟩ := aux_sym_3817 D
  obtain ⟨_, aux_sym_6786⟩ := aux_sym_6786 D
  obtain ⟨a, st⟩ := aux_sym_6716 aux_sym_3308 ne aux_sym_4826 D 3
  obtain ⟨b, aux_sym_5985⟩ := aux_sym_5212 x.aux_sym_3262.2.2.2.2.2 (aux_lem_30466 s)
  obtain ⟨cp, pl⟩ := finrank_subgroup_le_lem (aux_sym_1457 x.ar.2.1) h_step_21356
  obtain ⟨i⟩ := (aux_sym_734 3).1
  have aux_sym_7081 := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := aux_sym_1319 F
  obtain ⟨r', r1, u'⟩ := aux_lt_lem_148 h_step_21356 F
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  refine (aux_le_lem_2576 (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀ (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c'
    (D.n ^ 2)).imp fun e h y hy k η hi' hh' p₀ => ?_
  obtain ⟨k₀, _, aux_sym_2730, hi, hh, aux_sym_6987⟩ := aux_sym_3 y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have aux_sym_5940 := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) aux_sym_2730
  generalize hX : finrank ℚ k + η + 2 = X at aux_sym_6987 ⊢
  have aux_sym_9368 : 2 ≤ X := by linarith
  have aux_sym_9616 : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 aux_sym_5940]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := aux_sym_5985 R _ _ hi hh M0 aux_sym_9616 ((aux_sym_7853 aux_sym_9368 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, aux_sym_6612, aux_sym_1252, aux_sym_1573⟩ := aux_sym_1573 y k₀ _ hi hh
  have o : AuxNs231 (K R (3 ^ 2 * r₀) ⊓ (aux_sym_2949 F).subgroupOf (aux_sym_2949 k₀)) := (aux_lem_21872 R M0).aux_decl_208 ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := st R i.j _ (inf_le_left.trans (aux_sym_8480 (dvd_mul_right _ _))) (o.aux_sym_204 h_step_21356)
  have aux_sym_5270 := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_7089, aux_sym_9087, aux_sym_4226⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.aux_decl_208 (aux_lem_21872 R (pow_pos three_pos j))).mono aux_sym_6135) (of_subgroup_lem_13 (h_step_21356 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      aux_sym_6135 ⟨⟨aux_sym_8480 (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        aux_sym_8480 (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have aux_sym_838 := aux_lt_lem_149 w aux_sym_5404 ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, aux_sym_1112⟩ := mul_mem a1 (a2' aux_sym_8407)
  replace aux_sym_1912 := aux_sym_1912 g aux_sym_8407
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, aux_sym_3262, -, ce, -⟩ := aux_sym_3262 p w y γ aux_sym_6691 (aux_sym_7269 y hi.1 hy) ((aux_iff_lem_1104 (by omega) mk).1 (aux_sym_8480 (dvd_mul_left _ _) m1))
    (by omega) (aux_sym_9087 ▸ aux_iff_lem_440.1 aux_sym_1112 _ aux_sym_7081) (aux_sym_1573 p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) aux_sym_5404) (aux_sym_9087 ▸ aux_iff_lem_440.1 σ.2)) (aux_sym_9087 ▸ mk)
  obtain ⟨θ, e1, e2, aux_sym_7858, ⟨n, n1, j', aux_sym_6544⟩, n', aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := ce x.ar.1
  obtain ⟨aux_sym_1305, -, g1, g2, ⟨_, -, aux_sym_8244⟩, -⟩ := aux_sym_3262.frob
  have aux_sym_403 : aux_sym_4062 δ *ᵥ z = z := aux_lem_31391 (W := (aux_sym_4062 δ).mulVecLin.eqLocus .id).2 (fun a h => (eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (g2 a h))) aux_sym_3262.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (aux_sym_4062 θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aux_mem_lem_1247 (Rat.castHom ℝ) e1) ((aux_sym_6929.AuxNs1318.aux_lem_29620 (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) aux_sym_403)).symm
  obtain ⟨sep, -⟩ := id z aux_sym_3262.tor.1.1 θ n n' (p ^ j') aux_sym_7858.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_52353 D).1 𝔱 δ (Submodule.ext fun b =>
      aux_iff_lem_1823.trans (aux_sym_3262.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 aux_sym_8244.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) aux_sym_6544 aux_sym_9071 aux_sym_9878
  obtain ⟨β, 𝒮, h_step_31829, h_step_39726, h_step_6302, h_step_31205⟩ := small a2 w.hp.1 (aux_sym_10142 aux_sym_3262.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (aux_sym_4062 θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((aux_sym_6929.AuxNs1318.aux_lem_29620 (Rat.castHom ℝ) aux_sym_7858.1).aux_sym_9261 (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ aux_sym_6544.2.1.isUnit.map _)))) sep aux_sym_6544 aux_sym_9071 aux_sym_9878
  refine ⟨p, β, 𝒮, w.hp.1, aux_sym_7089, h_step_31829, ?_, h_step_6302, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at aux_sym_4226
    refine h X _ _ _ _ _ _ _ _ _ _ aux_sym_9368 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (aux_sym_1252.trans (aux_le_lem_5854 aux_sym_9616 c₁))
      (Real.log_le_self (by positivity)) aux_sym_4226 (by exact_mod_cast n1) (by exact_mod_cast aux_sym_1186) h_step_39726
    exact_mod_cast aux_sym_6438.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (aux_ne_zero_lem_1136 R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (h_step_21356 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := aux_sym_7536 D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk aux_sym_3262
  obtain ⟨W, -, aux_sym_3055, -, aux_sym_9490, -⟩ := t l lp
  obtain ⟨W', -, aux_sym_4648, -, aux_sym_2875, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, aux_sym_5719, aux_sym_3314, v6⟩ := h_step_31205 l P W lp aux_sym_3055.1.1 aux_sym_3055.2.1 aux_sym_3055.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (aux_ne_zero_lem_1136 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := complex_lt_of_log_lem aux_sym_6360 P log h
  rw [← pow_mul, ← pow_mul] at aux_sym_1492 aux_sym_4257
  replace aux_sym_1492 := aux_mem_lem_1535 (v6 _ (pow_mem (aux_mem_lem_1247 (Rat.castHom ℂ) e2) _) _ (aux_sym_4688 P.j aux_sym_9490 (m * m'))) aux_sym_1492
  have aux_sym_4537 := complex_le_lem_33 aux_sym_6360 P (le_of_ring_hom_prime_lem_5 aux_sym_3308 ne aux_sym_4826 aux_sym_1457 h_step_21356 aux_sym_7536 x s hy R i.j hi hh aux_sym_1912 l P.j)
  rw [← aux_sym_1023 i.j aux_sym_4826 (aux_sym_8480 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 aux_sym_1305) (mul_pos o o')), aux_sym_5659 _ aux_sym_4648 aux_sym_2875, ← aux_sym_5659 P.j aux_sym_3055 aux_sym_9490] at aux_sym_4537
  rw [← (aux_sym_5907 D y k₀ l P hi).2.2 k aux_sym_2730 inferInstance] at aux_sym_1323 aux_sym_4537
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := aux_sym_6786 y hi.1
  obtain ⟨hu, aux_sym_6682, -⟩ := aux_sym_5907 D y k l P hi'
  obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨h_step_6848, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := complex_le_of_submodule_lem hu aux_sym_6682 rfl aux_sym_5336 aux_sym_5555 s1 s2 aux_sym_1323 (v1.aux_decl_157 aux_sym_1492) fun b q => (aux_sym_4537 b q).trans (complex_le_of_matrix_lem_3 aux_sym_4257)
  exact ⟨ε, ⟨v2, v3, h_step_6848, aux_sym_7014, aux_sym_619, fun s q => aux_sym_3314 _ (aux_mem_lem_1535 aux_sym_1492 (aux_sym_2634 s q))⟩, aux_sym_5719⟩
theorem of_log_lem_10 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (log : aux_sym_2639.auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (aux_sym_3817 : complexDef_482) (mk : auxDef_1862) (w : auxDef_375) (r : traceSubmoduleLinearMapDef_2) (fx : auxDef_10044) (aux_sym_6360 : auxDef_13449) (pr : auxDef_12005)
    (lc : AuxNs488) (pl : auxDef_6416) (aux_sym_6786 : complexDef_162) (re : AuxNs2552) (sp : auxDef_5261) (aux_sym_5923 : auxDef_2904) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (aux_sym_4629 : finrankDef_51) (aux_sym_4002 : auxDef_5492) (t1 : auxDef_10135) (en : Top.auxDef_407)
    (s0 : aux_sym_2902.linearMapDef_113) (aux_sym_6612 : auxDef_1261 S) (rk : aux_sym_2639.primeDef_49 S) (aux_sym_4847 : E.auxDef_9023 S) (a : auxDef_12631 S) (b : auxDef_623 S) (g : auxDef_701 S) (f : auxDef_3620 S) (c : auxDef_3029 S)
    (l : auxDef_8232 S) (e : auxDef_12343 S) : Top.auxDef_6147 S :=
  have a := a w pr aux_sym_5923 aux_sym_8463
  have b := b aux_sym_6360 aux_sym_4629 aux_sym_4002 t1 aux_sym_8463 en aux_sym_6612
  have g := g w r fx aux_sym_6360 pl aux_sym_6786 re sp aux_sym_5923 s0 x.aux_sym_3262.2.2.2.1 rk a b
  have t := tor aux_sym_3308 ne aux_sym_4826 aux_sym_1457 h_step_21356 aux_sym_7536 x a2 log h_step_52353 aux_sym_3817 mk aux_sym_6360 pl aux_sym_6786 b g
  e aux_sym_6786 aux_sym_4847 (c pl aux_sym_6786 t) (l pl aux_sym_6786 re sp lc aux_sym_8463 aux_sym_4847 a g t (f w pl g t))

end aux_sym_6671.aux_sym_3199.aux_sym_1065
