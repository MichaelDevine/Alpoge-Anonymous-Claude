import Proofs.MvPolynomial.MvpolyPolyDet4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.F
open MvPolynomial W W.AuxNs3346 A V K
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)

variable {κ Λ : Type} [Fintype κ] {e : ℕ} {ω v : κ → ℂ} {j : Fin e → κ} {B B' : ℝ} {Q Q' : ℕ} {f g : MvPolynomial κ aux_sym_924}
theorem aux_sym_3395 : aux_sym_924 ≤ aux_sym_4014.toSubring := fun _ h => mem_algebraicClosure_iff.2 (IsIntegral.tower_top h).isAlgebraic
theorem aux_decl_322 (h : aux_sym_3994 ω f = 0) (m : v ∈ aux_sym_9593 ω) : aux_sym_3994 v f = 0 := by
  have a : ∀ v : κ → ℂ, aeval v (map (show aux_sym_924 →+* aux_sym_4014 from Subring.inclusion aux_sym_3395) f) = aux_sym_3994 v f := fun v => by
    rw [aeval_def, eval₂_map]; rfl
  exact (a v).symm.trans (mvpoly_complex_iff_lem.1 m _ ((a ω).trans h))
theorem aux_sym_10826 {R : Type} [CommRing R] (φ : MvPolynomial κ aux_sym_924 →+* R) (P : Polynomial (MvPolynomial (Fin e) aux_sym_924)) (o : κ) :
    φ (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (eval₂Hom (φ.comp C) fun i => φ (X (j i))) (φ (X o)) :=
  (Polynomial.hom_eval₂ _ _ _ _).trans (congrArg (P.eval₂ · _) (ringHom_ext (by simp) (by simp)))
theorem aux_decl_613 (P : Polynomial (MvPolynomial (Fin e) aux_sym_924)) (o : κ) :
    aux_sym_3994 v (P.eval₂ (rename j).toRingHom (X o)) = P.eval₂ (aux_sym_3994 (v ∘ j)) (v o) := by
  rw [aux_sym_10826, eval₂Hom_comp_C]; simp only [eval₂Hom_X']; rfl
abbrev aux_sym_364 : MvPolynomial κ aux_sym_924 →+* MvPolynomial κ ℂ := map aux_sym_924.subtype
theorem eval_eq_lem_39 : eval v (aux_sym_364 f) = aux_sym_3994 v f := eval_map _ _ _
theorem aux_sym_1139 (hi : AlgebraicIndependent aux_sym_4014 (ω ∘ j)) (h : ∀ o, aux_sym_9090 B Q (ω o) (ω ∘ j)) : ∀ x, ∃ v ∈ aux_sym_9593 ω, v ∘ j = x := aux_eq_lem_29 hi fun o =>
  let ⟨P, a, b, _⟩ := h o
  ⟨_, a.map aux_sym_364, fun v m => (Polynomial.eval₂_map _ _ _).trans ((congrArg (P.eval₂ · _) (RingHom.ext fun _ => eval_eq_lem_39)).trans
    ((aux_decl_613 P o).symm.trans (aux_decl_322 ((aux_decl_613 P o).trans b) m)))⟩

theorem aux_sym_1601.mono (h : aux_sym_1601 B Q f) (a : B ≤ B') (b : Q ≤ Q') : aux_sym_1601 B' Q' f := ⟨h.1.trans b, fun σ v => (h.2 σ v).trans (by
  gcongr; exact le_add_of_nonneg_right (norm_nonneg _))⟩
theorem aux_sym_1601.mul (h : aux_sym_1601 B Q f) (h' : aux_sym_1601 B' Q' g) : aux_sym_1601 (B + B') (Q + Q') (f * g) := ⟨(totalDegree_mul _ _).trans (add_le_add h.1 h'.1),
  fun σ v => by
    rw [map_mul, norm_mul, Real.exp_add, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h.2 σ v) (h'.2 σ v) (norm_nonneg _) (by positivity)⟩
theorem aux_sym_1601.aux_decl_100 {s : Finset Λ} {f : Λ → MvPolynomial κ aux_sym_924} (h : ∀ i, aux_sym_1601 B Q (f i)) : aux_sym_1601 (s.card * B) (s.card * Q) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s n ih => simpa only [Finset.prod_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_one_mul, add_comm] using aux_sym_1601.mul (h a) ih
instance : Algebra.IsIntegral ℤ aux_sym_924 := ⟨fun x => (isIntegral_algHom_iff aux_sym_924.subtype.toIntAlgHom Subtype.val_injective).1 x.2⟩
theorem aux_sym_6080 (h : ∀ o, aux_sym_9090 B Q (ω o) (ω ∘ j)) (aux_sym_9577 : 0 ≤ B) (m : v ∈ aux_sym_9593 ω) {n : Fin e → ℕ} {G : ℕ} (l : ∀ i, n i ≤ G)
    (a : v ∘ j = fun i => (n i : ℂ)) (s : aux_sym_1601 B' Q' f) : aux_sym_1830 (B' + Q' * (B + Q * G + 1)) (aux_sym_3994 v f) := by
  have z : ∀ {τ : Type} [Fintype τ] (u : τ → aux_sym_924), aux_sym_3994 (fun i => (u i : ℂ)) = aux_sym_924.subtype.comp (eval u) := fun u =>
    ringHom_ext (by simp) fun i => (eval₂Hom_X' _ _ i).trans (congrArg aux_sym_924.subtype (eval_X i)).symm
  have y : ∀ {τ : Type} [Fintype τ] (σ : ℂ ≃+* ℂ) (u : τ → ℂ), σ.toRingHom.comp (aux_sym_3994 u) = aux_sym_4847 σ (σ ∘ u) := fun σ u => comp_eval₂Hom _ _ _
  choose P p1 p2 aux_sym_838 using h
  replace p2 := fun o => (aux_decl_613 (P o) o).symm.trans (aux_decl_322 ((aux_decl_613 (P o) o).trans (p2 o)) m)
  rw [a] at p2
  have i : ∀ o, v o ∈ aux_sym_924 := fun o => isIntegral_trans (A := aux_sym_924) _ ⟨_, (p1 o).map (eval fun i => (n i : aux_sym_924)),
    (Polynomial.eval₂_map _ _ _).trans ((congrArg (Polynomial.eval₂ · _ _) (z _).symm).trans (p2 o))⟩
  refine ⟨(DFunLike.congr_fun (z fun o => ⟨_, i o⟩) f).symm ▸ (eval _ f).2, fun σ => (congrArg norm (DFunLike.congr_fun (y σ v) f)).trans_le
    ((s.2 σ _).trans ?_)⟩
  have : ‖σ ∘ v‖ ≤ Real.exp (B + Q * G) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => (aux_sym_838 o σ _ _ (by
    rw [← y]; exact (Polynomial.hom_eval₂ _ _ σ.toRingHom _).symm.trans (by rw [p2, map_zero]))).trans (by
      rw [Real.exp_add, Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp G, (pi_norm_le_iff_of_nonneg (x := σ ∘ fun i => (n i : ℂ)) G.cast_nonneg).2 fun i => by simpa using l i])
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_add _ 1]
  gcongr
  nlinarith [Real.add_one_le_exp 1, Real.one_le_exp (show 0 ≤ B + Q * G by positivity)]

abbrev aux_sym_6643 : Option κ → ℕ := fun o => o.elim 1 fun _ => 0
abbrev aux_decl_227 (v : κ → ℂ) : Option κ → ℂ := fun o => o.elim 1 v
def aux_decl_389 (k : ℕ) (f : MvPolynomial κ aux_sym_924) : MvPolynomial (Option κ) ℂ := X none ^ k * eval₂Hom (C.comp aux_sym_924.subtype) (X ∘ some) f
theorem of_mvpoly_lem_437 (k : ℕ) (f : MvPolynomial κ aux_sym_924) : IsWeightedHomogeneous aux_sym_6643 (aux_decl_389 k f) k := by
  have : IsWeightedHomogeneous aux_sym_6643 (eval₂Hom (C.comp aux_sym_924.subtype) (X ∘ some) f) 0 := by
    induction f using MvPolynomial.induction_on with
    | C a => rw [eval₂Hom_C]; exact isWeightedHomogeneous_C _ _
    | add p q a b => rw [map_add]; exact a.add b
    | mul_X p o a => rw [map_mul, eval₂Hom_X']; exact a.mul (isWeightedHomogeneous_X ℂ aux_sym_6643 (some o))
  simpa [aux_decl_389] using ((isWeightedHomogeneous_X ℂ aux_sym_6643 none).pow k).mul this
theorem eq_of_mvpoly_complex_lem_9 (χ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] ℂ) (k : ℕ) (f : MvPolynomial κ aux_sym_924) :
    χ (aux_decl_389 k f) = χ (X none) ^ k * aux_sym_3994 (fun o => χ (X (some o))) f := by
  rw [aux_decl_389, map_mul, map_pow]
  exact congrArg _ (DFunLike.congr_fun (ringHom_ext (f := χ.toRingHom.comp _) (by simp) (by simp)) f)
theorem eval_eq_of_mvpoly_lem_39 (k : ℕ) (f : MvPolynomial κ aux_sym_924) : eval (aux_decl_227 v) (aux_decl_389 k f) = aux_sym_3994 v f := by simpa using eq_of_mvpoly_complex_lem_9 (aeval (aux_decl_227 v)) k f
theorem aux_lem_16925 {k : ℕ} : aux_sym_3475 (aux_sym_9593 ω) aux_sym_6643 aux_decl_227 (aux_decl_389 k f) = 0 ↔ aux_sym_3994 ω f = 0 := by
  simp only [eval_iff_of_mvpoly_complex_lem_4 (of_mvpoly_lem_437 k f), eval_eq_of_mvpoly_lem_39]
  exact ⟨fun h => h _ (aux_sym_8657 ω), fun h _ => aux_decl_322 h⟩
theorem mvpoly_le_of_complex_lem_8 [Fintype Λ] {τ : Type} (M : τ → Λ → ℤ) {b : Λ → MvPolynomial κ ℂ} (h : ∀ i, (b i).totalDegree ≤ Q) (t : τ) :
    (aux_sym_4565 M b t).totalDegree ≤ Q := totalDegree_finsetSum_le fun i _ => zsmul_eq_mul (b i) _ ▸ (totalDegree_smul_le _ _).trans (h i)
theorem mvpoly_le_lem_266 (h : f.totalDegree ≤ Q) : (aux_sym_364 f).totalDegree ≤ Q := (Finset.sup_mono (support_map_subset _ _)).trans h

abbrev Φ (ω : κ → ℂ) := aux_sym_3475 (aux_sym_9593 ω) aux_sym_6643 aux_decl_227
theorem aux_decl_279 {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] {φ : MvPolynomial (Option κ) ℂ →ₐ[ℂ] 𝔄} (z : ∀ {k f}, φ (aux_decl_389 k f) = 0 ↔ aux_sym_3994 ω f = 0)
    (hd : ∀ o, aux_sym_9090 B Q (ω o) (ω ∘ j)) {b : Option Λ → MvPolynomial κ aux_sym_924} (aux_sym_3389 : aux_sym_3994 ω (b none) ≠ 0)
    (hx : ∀ i, ∃ l l', aux_sym_3994 ω (b l') ≠ 0 ∧ aux_sym_3994 ω ((b l' - b l) * X (j i) - b l') = 0) (T : Subalgebra ℂ 𝔄) (c : AuxNs3346.aux_sym_995 T)
    (t : ∀ x, ∀ y ∈ T, y ≠ 0 → y * x ∈ T → x ∈ T) (r : ∀ i, φ (aux_decl_389 1 (b i)) ∈ T) (o : Option κ) : φ (X o) ∈ T := by
  obtain ⟨ψ, l, c', x'⟩ : ∃ ψ : MvPolynomial κ aux_sym_924 →+* 𝔄, (∀ k f, φ (aux_decl_389 k f) = φ (X none) ^ k * ψ f) ∧
      (∀ a, ψ (C a) = algebraMap ℂ 𝔄 a) ∧ ∀ o, ψ (X o) = φ (X (some o)) := ⟨φ.toRingHom.comp (eval₂Hom (C.comp aux_sym_924.subtype) (X ∘ some)),
    fun k f => by rw [aux_decl_389, map_mul, map_pow]; rfl, fun a => (congrArg φ (eval₂Hom_C _ _ a)).trans (φ.commutes _),
    fun o => congrArg φ (eval₂Hom_X' _ _ o)⟩
  have x : ∀ i, ψ (X (j i)) ∈ T := fun i => by
    obtain ⟨l₁, l₂, n, q⟩ := hx i
    replace q : (φ (aux_decl_389 1 (b l₂)) - φ (aux_decl_389 1 (b l₁))) * ψ (X (j i)) = φ (aux_decl_389 1 (b l₂)) := by
      have := (z (k := 1)).2 q
      simp only [l, map_sub, map_mul] at this ⊢
      linear_combination this
    exact t _ _ (sub_mem (r _) (r _)) (left_ne_zero_of_mul (q.trans_ne (mt z.1 n))) (by rw [q]; exact r _)
  have y : ∀ o, ψ (X o) ∈ T := fun o => c _ (by
    obtain ⟨P, p1, p2, -⟩ := hd o
    refine ⟨_, p1.map (eval₂Hom ((algebraMap ℂ T).comp aux_sym_924.subtype) fun i => ⟨_, x i⟩), ?_⟩
    have := (z (k := 0)).2 ((aux_decl_613 P o).trans p2)
    rw [l, pow_zero, one_mul, aux_sym_10826, show ψ.comp C = (algebraMap ℂ _).comp aux_sym_924.subtype from RingHom.ext c'] at this
    rw [Polynomial.eval₂_map, comp_eval₂Hom]
    exact this)
  have w : ∀ f, ψ f ∈ T := fun f => f.induction_on (motive := (ψ · ∈ T)) (fun a => by rw [c']; exact T.algebraMap_mem _)
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) fun _ o a => by rw [map_mul]; exact mul_mem a (y o)
  cases o with
  | none =>
    have := r none
    rw [l, pow_one, mul_comm] at this
    exact t _ _ (w _) (right_ne_zero_of_mul ((l 1 _).symm.trans_ne (mt z.1 aux_sym_3389))) this
  | some o => exact x' o ▸ y o
variable (ω) in
def aux_sym_5668 (a p h : MvPolynomial κ aux_sym_924) (b : Option Λ → MvPolynomial κ aux_sym_924) (k k' : ℕ) : Prop := ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ aux_sym_9593 ω,
  aux_sym_3994 v (b none) ≠ 0 → aux_sym_3994 v p ≠ 0 → ∀ ρ : ℝ, (∀ l, ‖aux_sym_3994 v (b l) / aux_sym_3994 v (b none)‖ ≤ ρ) →
    ‖aux_sym_3994 v a / aux_sym_3994 v (b none) ^ k‖ ^ N * ‖aux_sym_3994 v p‖ ≤ K * ρ ^ (k * N + k') * ‖aux_sym_3994 v h‖
variable {a p h : MvPolynomial κ aux_sym_924} {b : Option Λ → MvPolynomial κ aux_sym_924} {Δ k k' : ℕ}
theorem aux_sym_6938 (H : aux_sym_5668 ω a p h b k k') (N₀ : ℕ) : ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0, ∀ χ : aux_sym_7723 (aux_sym_9593 ω) aux_sym_6643 aux_decl_227 →ₐ[ℂ] ℂ,
    χ (Φ ω (aux_decl_389 (k' + 1) (b none ^ k' * (b none * p)))) ≠ 0 → (∀ i, ‖χ (Φ ω (aux_decl_389 1 (b i)))‖ ≤ R) →
      ‖χ (Φ ω (aux_decl_389 k a))‖ ^ N * ‖χ (Φ ω (aux_decl_389 (k' + 1) (b none ^ k' * (b none * p))))‖ ≤ K * ‖χ (Φ ω (aux_decl_389 0 h))‖ := by
  obtain ⟨N, n, K, K0, H⟩ := H N₀
  refine ⟨N, n, fun R => ⟨K * |R| ^ (k * N + k' + 1), by positivity, fun χ => ?_⟩⟩
  have l : ∀ k f, χ (Φ ω (aux_decl_389 k f)) = _ := eq_of_mvpoly_complex_lem_9 (χ.comp (Φ ω))
  have m : (fun o => (χ.comp (Φ ω)) (X (some o))) ∈ aux_sym_9593 ω := fun P q => by
    have := congrArg χ ((aux_iff_lem_883 (P := rename some P)).2 (by
      rintro _ ⟨v, m, l, rfl⟩
      simpa [eval_rename, Function.comp_def] using aux_sym_7754.1 q v m))
    rwa [map_zero, ← AlgHom.comp_apply, aeval_unique (χ.comp _), aeval_rename] at this
  simp only [l]
  replace H := H _ m
  generalize (fun o => (χ.comp (Φ ω)) (X (some o))) = v at H ⊢
  generalize (χ.comp (Φ ω)) (X none) = u
  simp only [map_mul, map_pow, ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff k'.succ_ne_zero, pow_one, pow_zero, one_mul, norm_mul, norm_pow]
  rintro ⟨u0, -, n0, p0⟩ r
  have u1 := norm_pos_iff.2 u0
  have n1 := norm_pos_iff.2 n0
  have := H n0 p0 (|R| / (‖u‖ * ‖aux_sym_3994 v (b none)‖)) fun l => by
    rw [norm_div, ← mul_div_mul_left _ _ u1.ne']
    gcongr
    exact (r l).trans (le_abs_self R)
  rw [norm_div, norm_pow] at this
  calc _ = (‖aux_sym_3994 v a‖ / ‖aux_sym_3994 v (b none)‖ ^ k) ^ N * ‖aux_sym_3994 v p‖ * (‖u‖ * ‖aux_sym_3994 v (b none)‖) ^ (k * N + k') * (‖u‖ * ‖aux_sym_3994 v (b none)‖) := by
        simp only [div_pow, mul_pow, pow_add, pow_mul]; field_simp
    _ ≤ K * (|R| / (‖u‖ * ‖aux_sym_3994 v (b none)‖)) ^ (k * N + k') * ‖aux_sym_3994 v h‖ * (‖u‖ * ‖aux_sym_3994 v (b none)‖) ^ (k * N + k') * |R| := by
        gcongr; exact (r none).trans (le_abs_self R)
    _ = _ := by rw [div_pow, pow_succ]; field_simp
theorem complex_lem_104 (h : ∀ x, ∃ v ∈ aux_sym_9593 ω, v ∘ j = x) : AlgebraicIndependent ℂ fun t => Φ ω (aux_decl_389 1 ((Fin.cons 1 (X ∘ j) : Fin (e + 1) → _) t)) :=
  (aux_iff_lem_877 fun _ => of_mvpoly_lem_437 1 _).2 fun J P q r => (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) fun y => by
    by_cases aux_sym_3129 : y 0 = 0
    · simp [aux_sym_3129]
    obtain ⟨v, m, c⟩ := h fun i => y i.succ / y 0
    rw [map_mul, eval_eq_zero_of_mvpoly_complex_lem_24 q r fun P t => t y ⟨v, m, y 0, funext (Fin.cases (by simp [eval_eq_of_mvpoly_lem_39]) fun i => by
      simp [eval_eq_of_mvpoly_lem_39, show v (j i) = _ from congrFun c i, mul_div_cancel₀ _ aux_sym_3129])⟩, mul_zero, map_zero])).resolve_left (X_ne_zero 0)
theorem aux_lem_1645 [Fintype Λ] (hi : AlgebraicIndependent aux_sym_4014 (ω ∘ j)) (hd : ∀ o, aux_sym_9090 B Q (ω o) (ω ∘ j))
    (dg : AuxNs6552 (aux_sym_9593 ω) 1 (fun v i => aux_sym_3994 v (b i)) e Δ) (aux_sym_3389 : aux_sym_3994 ω (b none) ≠ 0) (p0 : aux_sym_3994 ω p ≠ 0)
    (hx : ∀ i, ∃ l l', aux_sym_3994 ω (b l') ≠ 0 ∧ aux_sym_3994 ω ((b l' - b l) * X (j i) - b l') = 0) (H : aux_sym_5668 ω a p h b k k') :
    ∃ M : Fin (e + 1) → Option Λ → ℤ, (∀ t, ∑ i, |M t i| ≤ (2 * (((e + 1) * (Δ * (e + 1) ^ e * 1) : ℕ) + 1)) ^ Fintype.card (Option Λ)) ∧
      AuxNs292 (aux_sym_9593 ω) (fun v => aux_sym_4565 M fun i => aux_sym_3994 v (b i)) ∧ Int (aux_sym_9593 ω) Set.univ k (aux_sym_3994 · a) fun v => aux_sym_4565 M fun i => aux_sym_3994 v (b i) := by
  have : IsDomain (aux_sym_7723 (aux_sym_9593 ω) aux_sym_6643 aux_decl_227) := aux_lem_17630 (by
    rw [show aux_decl_227 = fun v (o : Option κ) => eval v (o.elim 1 X) by funext v o; cases o <;> simp]
    exact aux_sym_4779 ω aux_sym_6643 _) ⟨_, aux_sym_8657 ω⟩
  have : Algebra.FiniteType ℂ (aux_sym_7723 (aux_sym_9593 ω) aux_sym_6643 aux_decl_227) := .of_surjective _ aux_surjective_lem_44
  obtain ⟨M, m1, aux_sym_1112⟩ := proj (τ := Fin (e + 1)) (fun i => Φ ω (aux_decl_389 1 (b i))) ((e + 1) * (Δ * (e + 1) ^ e * 1)) (fun M i => by
    obtain ⟨F, f1, f2, -, aux_sym_2616⟩ := aux_decl_297 dg 1 (fun o => o.elim (X i) (aux_sym_4565 M X)) fun o => by
      cases o
      exacts [isWeightedHomogeneous_X ℂ _ i, of_mvpoly_complex_lem_44 _ M _ (isWeightedHomogeneous_X ℂ _) _]
    rw [show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 by funext o; cases o <;> rfl] at f2
    refine ⟨F, f1, f2, ?_⟩
    simp only [← eval_eq_of_mvpoly_lem_39 1] at aux_sym_2616
    replace aux_sym_2616 := of_complex_lem_267.2 ((aeval_of_mvpoly_lem_42 _ aux_sym_6643 aux_decl_227 (fun i => of_mvpoly_lem_437 1 (b i)) _).trans aux_sym_2616)
    simpa only [AlgHom.comp_apply, aeval_X, aux_lem_29527] using option_aeval_eq_zero_of_mvpoly_lem ((Φ ω).comp (aeval fun i => aux_decl_389 1 (b i))) aux_sym_2616) Finset.univ
  have s := of_mvpoly_complex_lem_44 aux_sym_6643 M _ fun i => of_mvpoly_lem_437 1 (b i)
  obtain ⟨a1, G, a2, a3, aux_sym_6438⟩ := mvpoly_poly_eq_zero_of_alg_hom_lem _ _ (complex_lem_104 (aux_sym_1139 hi hd)) _ (fun T c t i => aux_sym_1112 T c t i (Finset.mem_univ i)) 
    (fun T c t r => gen T (aux_decl_279 aux_lem_16925 hd aux_sym_3389 hx T c t r)) _ _ _
    (mt aux_lem_16925.1 (by simp only [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ aux_sym_3389) (mul_ne_zero aux_sym_3389 p0))) (aux_sym_6938 H)
  refine ⟨M, m1, ?_, (of_complex_lem_463 a2 rfl a3).int fun v m => ?_⟩
  · have := (aux_iff_lem_877 s).1 ((funext (aux_lem_29527 (Φ ω) M fun i => aux_decl_389 1 (b i))).symm ▸ a1)
    simp only [aux_lem_29527, eval_eq_of_mvpoly_lem_39] at this
    exact this
  have : aux_decl_194 (aux_sym_9593 ω) aux_sym_6643 aux_decl_227 (aeval (fun o : Option _ => o.elim (aux_decl_389 k a) (aux_sym_4565 M fun i => aux_decl_389 1 (b i))) G) = 0 := of_complex_lem_267.1
    ((DFunLike.congr_fun (comp_aeval _ (Φ ω)) G).trans ((congrArg (aeval · G) (funext fun o => by
      cases o; exacts [rfl, aux_lem_29527 _ _ _ _])).trans aux_sym_6438))
  rw [aeval_of_mvpoly_lem_42 (w' := aux_sym_8840 k) _ _ _ fun o => by cases o; exacts [of_mvpoly_lem_437 k a, s _]] at this
  refine Eq.trans (congrArg (eval · _) ?_) ((aux_lem_10041 _ _ _ G ⟨v, m⟩ _).symm.trans (congrArg (Polynomial.coeff · _) (congrFun this _)))
  funext o; cases o <;> simp only [Option.elim, aux_lem_29527, eval_eq_of_mvpoly_lem_39]

section
variable {R : Type} [CommSemiring R] (e r c : ℕ) (Y : R)
def aux_decl_102 : R := Y ^ r * (Y * r * Y + 1) ^ e
def aux_sym_8407 : R := Y * (2 * ((e + 1) * (aux_decl_102 e r Y * (e + 1) ^ e * 1) + 1))
def aux_sym_8744 : R := (e + 1) * (aux_decl_102 e r Y * (e + 1) ^ e * (aux_decl_102 e r Y + Y + 2) ^ c)
def aux_sym_2926 : R := (aux_decl_102 e r Y + Y + (e + 1) + (aux_sym_8407 e r Y + (Y + Y * (Y + Y * aux_sym_8744 e r c Y + 1))) + 2) ^ c + Y * aux_sym_8407 e r Y
end
theorem aux_sym_216 (e : ℕ) : ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Y k k' : ℕ)
    (a p h : MvPolynomial κ aux_sym_924) (b : Option Λ → MvPolynomial κ aux_sym_924), Fintype.card (Option Λ) ≤ Y → 0 < k → k ≤ Y →
    AlgebraicIndependent aux_sym_4014 (ω ∘ j) → (∀ o, aux_sym_9152 Y (ω ∘ j) (ω o)) → (∀ o, aux_sym_9090 Y Y (ω o) (ω ∘ j)) → aux_sym_1601 Y Y a → (∀ o, aux_sym_1601 Y Y (b o)) →
    aux_sym_3994 ω (b none) ≠ 0 → aux_sym_3994 ω p ≠ 0 → (∀ i, ∃ l l', aux_sym_3994 ω (b l') ≠ 0 ∧ aux_sym_3994 ω ((b l' - b l) * X (j i) - b l') = 0) → aux_sym_5668 ω a p h b k k' →
    ∃ d, d ≠ 0 ∧ aux_sym_1830 (aux_sym_2926 e (Fintype.card κ) c Y : ℕ) d ∧ Le (aux_sym_2926 e (Fintype.card κ) c Y : ℕ) k (d * aux_sym_3994 ω a) fun o => aux_sym_3994 ω (b o) := by
  refine (rel e).imp fun c rel κ Λ _ _ ω j Y k k' a p h b l aux_sym_5270 kY hi hr hd aux_sym_6198 aux_sym_6682 aux_sym_3389 p0 hx H => ?_
  obtain ⟨M, m1, aux_sym_1112, aux_sym_9946⟩ := aux_lem_1645 (Δ := aux_decl_102 e (Fintype.card κ) Y) hi hd (by
    simpa only [eval_eq_lem_39, aux_decl_102, Nat.cast_id] using aux_sym_92 _ ω hr (wt := 1) (p := fun o => aux_sym_364 (b o)) fun o => mvpoly_le_lem_266 ((aux_sym_6682 o).1.trans (mul_one Y).ge)) aux_sym_3389 p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (aux_sym_8407 e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [aux_sym_8407]
    simp only [Nat.cast_id]
    generalize (e + 1) * (aux_decl_102 e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (aux_sym_364 a) (aux_sym_4565 M fun i => aux_sym_364 (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (aux_sym_3994 v a) (aux_sym_4565 M fun i => aux_sym_3994 v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, aux_lem_29527, eval_eq_lem_39]
  have aux_sym_7125 : ∀ o, (q o).totalDegree ≤ Y * aux_sym_8840 k o := fun o => by
    cases o
    exacts [mvpoly_le_lem_266 (aux_sym_6198.1.trans (Nat.le_mul_of_pos_right Y aux_sym_5270)), mvpoly_le_of_complex_lem_8 M (fun i => mvpoly_le_lem_266 ((aux_sym_6682 i).1.trans (mul_one Y).ge)) _]
  have aux_sym_7635 := aux_sym_4779 ω (aux_sym_8840 k) q
  have aux_sym_4725 := aux_sym_92 _ ω hr aux_sym_7125
  rw [hq] at aux_sym_7635 aux_sym_4725
  obtain ⟨d, d0, d1, aux_sym_5663⟩ := rel _ _ (aux_sym_9593 ω) (aux_sym_3994 · a) (fun v => aux_sym_4565 M fun i => aux_sym_3994 v (b i)) k (aux_decl_102 e (Fintype.card κ) Y)
    ((aux_sym_8407 e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (aux_sym_8744 e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨aux_sym_7635, aux_sym_4725, {v ∈ aux_sym_9593 ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ aux_sym_8744 e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, aux_sym_6544⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [aux_sym_3091.mono (aux_sym_6080 hd Y.cast_nonneg m n1 aux_sym_6544 aux_sym_6198) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          aux_sym_3091.aux_sym_378 _ _ _ (fun i _ => aux_sym_6080 hd Y.cast_nonneg m n1 aux_sym_6544 (aux_sym_6682 i)) (hM _)]⟩, fun J h_step_25173 P hP z => by
        simp only [← congrFun hq, ← aeval_eq_lem_122] at z ⊢
        exact aux_sym_4091 (aux_sym_1139 hi hd) (aux_sym_5270.trans_le kY) hr (mvpoly_aeval_le_lem_14 aux_sym_7125 hP) fun v m n n1 aux_sym_6544 => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h_step_25173.trans (by gcongr)))), aux_sym_6544⟩⟩ ⟨id, aux_sym_1112⟩ aux_sym_9946
  obtain ⟨d2, d3⟩ := of_complex_lem_918 aux_sym_5663 (aux_sym_8657 ω)
  clear aux_sym_5663 rel aux_sym_4725 m1
  rw [aux_sym_2926]
  generalize aux_sym_8407 e (Fintype.card κ) Y = aux_sym_10729 at *
  generalize aux_sym_8744 e (Fintype.card κ) c Y = G at *
  generalize aux_decl_102 e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, aux_sym_3091.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [aux_sym_4565, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ aux_sym_4565 M fun i => aux_sym_3994 ω (b i)‖ ≤ Real.exp aux_sym_10729 * ‖φ ∘ fun i => aux_sym_3994 ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, aux_lem_29527]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => aux_sym_3994 ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp aux_sym_10729.cast_nonneg
theorem aux_decl_44 [Fintype Λ] {β d : Option Λ → ℂ} {α t : ℂ} {k : ℕ} (t0 : t ≠ 0) (b : β none = 1) (h : ∀ o, aux_sym_1830 B (d o))
    (l : ∀ o, Le B (k + 1) (d o * (t ^ (k + 1) * (α * β o))) fun o => t * β o) : Le (Fintype.card (Option Λ) * B) k ((∏ o, d o) * α) β := by
  classical
  have z := fun o => aux_sym_3091.aux_decl_100 (Finset.univ.erase o) d _ fun i _ => h i
  refine ⟨fun O ρ r => ?_, fun φ => ?_⟩
  · obtain ⟨o, m⟩ := Finite.exists_max fun o => O.valuation (β o)
    have n : β o ≠ 0 := fun q => by simpa [q, b] using m none
    obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.tower_top (A := O) (z o).1)
    convert mul_mem (mul_mem y.2 (pow_mem (r o) k)) ((l o).1 O (t * β o)⁻¹ fun i => (O.valuation_le_one_iff _).1 (by
      rw [inv_mul_eq_div, mul_div_mul_left _ _ t0, map_div₀]; exact div_le_one_of_le₀ (m i) zero_le')) using 1
    rw [← Finset.mul_prod_erase _ d (Finset.mem_univ o), show y.1 = _ from e]
    simp only [mul_pow, inv_pow, pow_succ]; field_simp
  obtain ⟨o, m⟩ := Finite.exists_max fun o => ‖φ (β o)‖
  have n : 0 < ‖φ t‖ ^ (k + 1) * ‖φ (β o)‖ := mul_pos (pow_pos (by simpa) _) (one_pos.trans_le (by simpa [b] using m none))
  have a := (l o).2 φ
  rw [show (φ ∘ fun o => t * β o) = φ t • φ ∘ β from funext fun o => map_mul φ _ _, norm_smul] at a
  rw [show ‖φ ∘ β‖ = ‖φ (β o)‖ from le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 m) (norm_le_pi_norm (φ ∘ β) o)] at a ⊢
  rw [← Finset.prod_erase_mul _ d (Finset.mem_univ o), mul_assoc, map_mul, norm_mul, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ o), Real.exp_add, mul_assoc]
  refine mul_le_mul ((z o).2 φ) (le_of_mul_le_mul_left ?_ n) (norm_nonneg _) (by positivity)
  convert a using 1
  · simp only [map_mul, map_pow, norm_mul, norm_pow]; ring
  · ring
theorem Le.mono [Fintype Λ] {β : Λ → ℂ} {α : ℂ} {k : ℕ} (h : Le B k α β) (l : B ≤ B') : Le B' k α β := ⟨h.1, fun φ => (h.2 φ).trans (by gcongr)⟩
theorem aux_sym_4111 : mvpolyCardDef_18 := fun e n => by
  classical
  obtain ⟨c, core⟩ := aux_sym_216 e
  obtain ⟨c', hc⟩ := aux_sym_4795 (fun r => show aux_sym_360 fun x => x * aux_sym_2926 e r c (x * (x * x + x * x)) by
    simp only [aux_sym_2926, aux_sym_8744, aux_sym_8407, aux_decl_102]
    with_reducible_and_instances repeat' first | exact aux_sym_360.aux_decl_6 | exact aux_sym_360.const _ | apply aux_sym_360.add | apply aux_sym_360.mul | apply aux_sym_360.pow) n
  refine ⟨2 * c', fun κ Λ _ _ ω j Q k k' B a a' p h b b' ln h_step_4615 h_step_35739 _ aux_sym_9577 hi hr aux_sym_6198 sa' a0 p0 aux_sym_6682 hx H => ?_⟩
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le aux_sym_9577, Q.cast_nonneg (α := ℝ)]⟩
  have aux_sym_4378 : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ aux_sym_924 := fun o => o.elim a' b'
  let E (f : MvPolynomial κ aux_sym_924) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ aux_sym_924 := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => aux_sym_3994 v (b l) / aux_sym_3994 v (b' l)
  have aux_sym_4639 : ∀ f o, aux_sym_1601 B Q f → aux_sym_1601 (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => aux_sym_1601.mono (aux_sym_1601.aux_decl_100 (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (aux_sym_6682 _).2.1]) (by push_cast; gcongr; exact aux_sym_4378) (by gcongr; exacts [aux_sym_4378, by omega])
  have h_step_21638 : ∀ o, aux_sym_1601 B Q (ν o) := fun o => by cases o; exacts [sa', (aux_sym_6682 _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have aux_sym_801 : ∀ v f o, aux_sym_3994 v (m o) ≠ 0 → aux_sym_3994 v (E f o) = aux_sym_3994 v (E a' none) * (aux_sym_3994 v f / aux_sym_3994 v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, aux_sym_3994 v (E a' none * E a' none) ≠ 0 ↔ ∀ o, aux_sym_3994 v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have aux_sym_8738 : ∀ v, (∀ o, aux_sym_3994 v (m o) ≠ 0) → ∀ o, aux_sym_3994 v (E (ν o) o * E a' none) = aux_sym_3994 v (E a' none * E a' none) * β v o ∧
      aux_sym_3994 v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = aux_sym_3994 v (E a' none * E a' none) ^ (k + 1) * (aux_sym_3994 v a / aux_sym_3994 v a' * β v o) :=
    fun v q o => by
      have : aux_sym_3994 v (ν o) / aux_sym_3994 v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, aux_sym_801 v (ν o) o (q o), aux_sym_801 v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, aux_sym_3994 ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (aux_sym_6682 _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have aux_sym_7933 : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (aux_sym_4378.trans aux_sym_7933) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, aux_sym_1252, aux_sym_8663⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(aux_sym_1252 m).1.trans (by omega), (aux_sym_1252 m).2⟩, aux_sym_8663⟩)
    (fun o => let ⟨P, p1, p2, aux_sym_838⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (aux_sym_838 σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 aux_sym_7933), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (aux_sym_1601.mono (aux_sym_1601.mul (aux_sym_1601.mul (aux_sym_4639 _ _ aux_sym_6198) (aux_sym_4639 _ _ (h_step_21638 o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using aux_sym_1601.aux_decl_100 (s := .range k) fun _ => aux_sym_1601.mul (aux_sym_4639 _ none sa') (aux_sym_4639 _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => aux_sym_1601.mono (aux_sym_1601.mul (aux_sym_4639 _ _ (h_step_21638 o)) (aux_sym_4639 _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', aux_sym_1323, aux_sym_1492⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (aux_sym_8738 ω mω _).1, (aux_sym_8738 ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero aux_sym_1323 (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ aux_sym_1492⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : aux_sym_3994 v (E a' none * E a' none) ≠ 0 := q
      have aux_sym_1323 := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (aux_sym_8738 v aux_sym_1323 l).1 ▸ r l
      have := H v mv (aux_sym_1323 none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨aux_sym_1323 (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(aux_sym_8738 v aux_sym_1323 o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(aux_sym_8738 ω mω _).1, (aux_sym_8738 ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (aux_sym_2926 e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_4378) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [aux_sym_2926, aux_sym_8744, aux_sym_8407, aux_decl_102])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, aux_sym_3091.mono (aux_sym_3091.aux_decl_100 _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (aux_decl_44 ((nz ω).2 mω) rfl d1 d2) this⟩

end aux_sym_6671.aux_sym_7188.H.F
