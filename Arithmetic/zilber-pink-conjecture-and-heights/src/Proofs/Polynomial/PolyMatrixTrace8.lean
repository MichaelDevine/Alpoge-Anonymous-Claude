import Proofs.Matrix.MatrixDetSubmodule56
import Proofs.Polynomial.PolyMatrixDetMem8
import Proofs.Polynomial.PolyMatrixDet64
import Proofs.IntermediateField.IntermediateFieldPolyMatrix21

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs4451
open Matrix Polynomial AuxStruct26 aux_sym_10278.A Topology
open W (aux_sym_816 aux_sym_1372 aux_sym_11009 Pair)
open NormedSpace (exp)
variable {D : AuxStruct54} {m : ℕ} {ρ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ} {z A B : aux_sym_5046 m ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ}
  {g h : aux_sym_5046 D.n ℝ} {x y : aux_sym_3583 D.n ℝ}
def aux_sym_822 : aux_sym_5046 m ℝ →ₐ[ℝ] aux_sym_5046 m ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
theorem aux_lem_26493 : Function.Injective (aux_sym_822 (m := m)) := Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
theorem eq_of_ring_hom_complex_lem_35 (σ : ℂ →+* ℂ) (c : aux_sym_5046 m ℚ) : (aux_sym_822 (aux_sym_1372 c)).map σ = aux_sym_822 (aux_sym_1372 c) := Matrix.ext fun i j => map_ratCast σ (c i j)
theorem aux_lem_5212 (v : aux_sym_3583 m ℂ) : aux_sym_822 A *ᵥ star v = star (aux_sym_822 A *ᵥ v) := funext fun i => by simp [aux_sym_822, mulVec, dotProduct]
theorem complex_eq_lem_602 (v : aux_sym_3583 m ℝ) : aux_sym_822 A *ᵥ (fun i => (v i : ℂ)) = fun i => ((A *ᵥ v) i : ℂ) := funext fun i => by simp [aux_sym_822, mulVec, dotProduct]
theorem aux_eq_lem_11280 (c : aux_sym_5046 m ℚ) : (aux_sym_822 (aux_sym_1372 c)).rank = c.rank ∧ (aux_sym_1372 c).rank = c.rank :=
  ⟨LT.M.aux_eq_lem_2247 (algebraMap ℚ ℂ) c, LT.M.aux_eq_lem_2247 (algebraMap ℚ ℝ) c⟩
theorem aux_sym_332 {U : aux_sym_5046 m ℝ} (u : IsUnit U) (h : A * U = U * B) : A.rank = B.rank := by
  rw [← rank_mul_eq_left_of_isUnit_det U A ((isUnit_iff_isUnit_det U).1 u), h,
    rank_mul_eq_right_of_isUnit_det U B ((isUnit_iff_isUnit_det U).1 u)]
theorem mk {s : Finset ℂ} {P : ℂ → aux_sym_5046 m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, aux_sym_1158 (aux_sym_822 A) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0)
    {ε : ℂ → ℂ} (h : ∀ l ∈ s, ε l * ε l = -1) : ∃ u, (u ∈ Algebra.adjoin ℝ {A} ∧ u ^ 2 = -1) ∧
      ∀ l ∈ s, 0 < l.im → ∀ v, aux_sym_822 A *ᵥ v = l • v → aux_sym_822 u *ᵥ v = ε l • v := by
  obtain ⟨Q, k⟩ := rel (s := s) (ε := fun l => if 0 < l.im then ε l else starRingEnd ℂ (ε (starRingEnd ℂ l))) fun l a =>
    ⟨(hs l a).2.1, by rcases (hs l a).2.2.lt_or_gt with b | b <;> simp [b, b.not_gt]⟩
  have c : aux_sym_822 (aeval A Q) = aeval (aux_sym_822 A) (Q.map (algebraMap ℝ ℂ)) := by rw [aeval_map_algebraMap, aeval_algHom_apply]
  refine ⟨_, ⟨aeval_mem_adjoin_singleton ℝ A (p := Q), aux_lem_26493 ?_⟩, fun l a b v w => by rw [c, aux_lem_9391 w, k l a]; simp [b]⟩
  rw [map_pow, map_neg, map_one, c, ← map_pow, ← mul_one (aeval _ _), ← s1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l a => ?_
  rw [ev (hs l a).1.1, eval_pow, k l a, ← neg_one_smul ℂ, sq]
  congr 1
  split_ifs
  exacts [h l a, by rw [← map_mul, h _ (hs l a).2.1, map_neg, map_one]]
variable (ρ) in
def aux_sym_267 : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_5046 m ℂ := aux_sym_822.toLinearMap ∘ₗ aux_sym_3178 ρ
variable (ρ z y) in
def aux_sym_6650 : Set (aux_sym_5046 m ℂ) := {T ∈ Set.range (aux_sym_267 ρ) | Commute (aux_sym_822 (aux_sym_3313 ρ z y)) T}
variable (p : Pair D m ρ ψ a z t e)
include p
theorem aux_sym_10896 (i) : Commute (aux_sym_1372 (e i)) (aux_sym_1372 a) := Commute.map (p.inv i).2.2.2.2.2.1.symm aux_sym_8297
theorem aux_decl_215 (u : Lift ρ ψ a g A) : IsUnit A := .of_mul_eq_one _ (aux_lem_29857 p u).2.1
theorem aux_decl_76 (u : Lift ρ ψ a g A) {i} (h : B * A = A * aux_sym_1372 (e i)) : Bᵀ * aux_sym_1372 ψ = aux_sym_1372 ψ * B := by
  refine (aux_decl_215 p u).mul_right_cancel (((isUnit_transpose A).2 (aux_decl_215 p u)).mul_left_cancel ?_)
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, h, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc Aᵀ, u.1, mul_assoc, h,
    ← mul_assoc, ← mul_assoc, u.1]
  simpa only [map_mul, aux_eq_lem_8090, aux_eq_lem_6269] using congrArg aux_sym_8297 (p.inv i).2.2.2.2.1
theorem aux_decl_371 (i) (v : aux_sym_3583 D.n ℝ) : Commute (aux_sym_248 ρ (aux_sym_1372 (1 + t i) *ᵥ v)) (aux_sym_1372 (e i)) := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (aux_sym_1372 (e i)) ∘ₗ aux_sym_3178 ρ)
    (LinearMap.mulLeft ℝ (aux_sym_1372 (e i)) ∘ₗ aux_sym_3178 ρ))).2 (Set.forall_mem_range.2 fun k => ?_) ((range_mulVecLin (aux_sym_1372 (1 + t i))).le ⟨v, rfl⟩)
  have := Commute.map (((p.inv i).2.2.2.2.2.2 ((1 + t i).col k)).1 (funext fun j => congrFun₂
    (by rw [mul_add, mul_one, (p.inv i).2.1, add_comm] : t i * (1 + t i) = 1 + t i) j k)) aux_sym_8297
  rwa [← aux_eq_lem_6269, sum_eq_lem_835] at this
theorem aux_decl_456 (hy : y ∈ D.X) (aux_sym_5955 : ∀ v ∈ D.pp y, (∀ i, aux_sym_816 (t i) v = -v) → v = 0) (x : aux_sym_3583 D.n ℝ) : ∃ (w : Fin 2 → _) (k : _),
    x = w 0 + w 1 + k ∧ (∀ i, Commute (aux_sym_248 ρ (w i)) (aux_sym_1372 (e i))) ∧ Commute (aux_sym_248 ρ k) (aux_sym_3313 ρ z y) := by
  have top : LinearMap.range (aux_sym_1372 (1 + t 0)).mulVecLin ⊔ LinearMap.range (aux_sym_1372 (1 + t 1)).mulVecLin ⊔
      LinearMap.range (1 + ad D.L ℝ y ^ 2).mulVecLin = ⊤ := by
    by_contra n
    obtain ⟨φ, aux_sym_1305, f⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have d := L.det_ne_zero_lem_7 (R := ℝ) (L.aux_sym_10142 hy)
    obtain ⟨v, aux_sym_6589⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) fun i => φ (Pi.single i 1)
    have aux_sym_6865 : ∀ x, φ x = x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [aux_sym_6589, dotProduct]
    have k : ∀ M : aux_sym_5046 D.n ℝ, (∀ x, (M *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v = x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ M *ᵥ v) → (∀ x, φ ((1 + M) *ᵥ x) = 0) →
        M *ᵥ v = -v := fun M s h => eq_neg_of_add_eq_zero_right (eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero _ fun x => by
      rw [dotProduct_comm, mulVec_add, dotProduct_add, ← s, ← add_dotProduct, ← aux_sym_6865, ← h x, add_mulVec, one_mulVec]))
    simp only [sup_le_iff] at f
    refine aux_sym_1305 (LinearMap.ext fun x => ?_)
    rw [aux_sym_6865, aux_sym_5955 v ⟨-(ad D.L ℝ y *ᵥ v), ?_⟩ fun i => k (aux_sym_1372 (t i)) (fun x => ?_) fun x => ?_]
    · simp
    · rw [mulVecLin_apply, mulVec_neg, mulVec_mulVec, ← sq, k _ (fun x => by
        rw [sq, ← mulVec_mulVec, L.aux_eq_lem_8861, L.aux_eq_lem_8861, neg_neg, mulVec_mulVec v]) fun x => f.2 ⟨x, rfl⟩, neg_neg]
    · have s : aux_sym_1372 (t i) * aux_sym_1372 (t i) = 1 := by rw [aux_eq_lem_6269, ← map_mul, (p.inv i).2.1, map_one]
      have c : ∀ x, ad D.L ℝ (aux_sym_1372 (t i) *ᵥ x) = aux_sym_1372 (t i) * ad D.L ℝ x * aux_sym_1372 (t i) := fun x => by
        rw [show aux_sym_1372 (t i) * ad D.L ℝ x = ad D.L ℝ (aux_sym_1372 (t i) *ᵥ x) * aux_sym_1372 (t i) from L.aux_eq_lem_6556 (p.inv i).1.2.2 x, mul_assoc, s, mul_one]
      rw [L.trace_eq_lem_82, L.trace_eq_lem_82, c, c, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
    · rw [aux_eq_lem_6269, ← map_one aux_sym_8297, ← map_add]
      fin_cases i
      exacts [f.1.1 ⟨x, rfl⟩, f.1.2 ⟨x, rfl⟩]
  obtain ⟨_, h, _, ⟨k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := x)))
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨![_, _], _, rfl, Fin.forall_fin_two.2 ⟨aux_decl_371 p 0 u, aux_decl_371 p 1 v⟩, aux_lem_18619 p (aux_lem_7826 p _) (sub_eq_zero.1 ((aux_eq_lem_3010 p y _).symm.trans ?_)).symm⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_add, mul_one, ← pow_succ', (L.aux_sym_10142 hy).1, add_neg_cancel, zero_mulVec, aux_eq_lem_11820, map_zero]
theorem aux_sym_8231 (k : AuxNs11 ρ ψ z y) {c : ℝ} (c0 : c ≠ 0) {v : aux_sym_3583 m ℝ} (h : aux_sym_1372 a *ᵥ v = c • v) : v = 0 := by_contra fun n => by
  have := k.dotProduct_mulVec_pos n
  have s : (aux_sym_1372 a *ᵥ v) ⬝ᵥ (aux_sym_1372 ψ * aux_sym_10634 ρ z y) *ᵥ v = -(v ⬝ᵥ (aux_sym_1372 ψ * aux_sym_10634 ρ z y) *ᵥ aux_sym_1372 a *ᵥ v) := by
    rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, aux_eq_lem_3069 p, neg_mul, mul_assoc,
      (aux_lem_6290 p (.refl _) (aux_lem_7826 p y).symm).eq, mul_assoc, neg_mulVec, dotProduct_neg]
  rw [h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, self_eq_neg, mul_eq_zero] at s
  exact this.ne' (s.resolve_left c0)
theorem aux_sym_472 (hy : y ∈ D.X) (u : g ∈ aux_sym_11009 D) (v : g *ᵥ y = y) : ∃ B, Lift ρ ψ a g B ∧ aux_sym_822 B ∈ Submonoid.closure (exp '' aux_sym_6650 ρ z y) := by
  refine aux_lem_12049 (P := fun g => ∃ B, Lift ρ ψ a g B ∧ aux_sym_822 B ∈ Submonoid.closure (exp '' aux_sym_6650 ρ z y)) ((aux_decl_187 D).2.2.2.2 y hy).2.1
    (Set.sep_subset _ _) ⟨aux_mem_lem_1225, one_mulVec _⟩ (((aux_sym_3178 ρ).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually
    (aux_decl_367 (aux_sym_3313 ρ z y))) (fun g a x o b => ?_) ⟨1, aux_lem_411, by rw [map_one]; exact one_mem _⟩ g ⟨u, v⟩
  have c : Commute (aux_sym_3313 ρ z y) (aux_sym_248 ρ x) := o (by
    have := aux_eq_lem_1077 p (exp_lem_3 p x) y
    rw [show exp (ad D.L ℝ x) *ᵥ y = y by simpa only [← mulVec_mulVec, a.2] using b.2] at this; exact this.symm)
  have k : ∀ x, Commute (aux_sym_3313 ρ z y) (aux_sym_248 ρ x) → aux_sym_822 (exp (aux_sym_248 ρ x)) ∈ Submonoid.closure (exp '' aux_sym_6650 ρ z y) := fun x c => by
    open scoped Matrix.Norms.Operator in
    exact Submonoid.subset_closure ⟨_, ⟨⟨x, rfl⟩, c.map aux_sym_822⟩,
      (NormedSpace.map_exp aux_sym_822 aux_sym_822.toLinearMap.continuous_of_finiteDimensional _).symm⟩
  exact ⟨fun ⟨_, u, v⟩ => ⟨_, aux_lem_264 (exp_lem_3 p x) u, by rw [map_mul]; exact mul_mem (k x c) v⟩, fun ⟨_, u, v⟩ => ⟨_, by
    simpa only [← mul_assoc, L.aux_eq_lem_14178, mul_eq_one_comm.1 (L.exp_eq_lem_88 (ad D.L ℝ x)), one_mul] using aux_lem_264 (exp_lem_3 p (-x)) u, by
    rw [map_mul]; exact mul_mem (k _ (by rw [aux_eq_lem_11820, map_neg]; exact c.neg_right)) v⟩⟩
theorem aux_sym_110 (hy : y ∈ D.X) (ty : ∀ i, aux_sym_816 (t i) y = y) (aux_sym_5955 : ∀ v ∈ D.pp y, (∀ i, aux_sym_816 (t i) v = -v) → v = 0) {s : Finset ℂ}
    {P : ℂ → aux_sym_5046 m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, aux_sym_1158 (aux_sym_822 (aux_sym_1372 a)) l (P l) ∧ ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, σ l = l') {l₀ l : ℂ}
    (h₀ : l₀ ∈ s) (d : ∀ i, (aux_sym_822 (aux_sym_3313 ρ z y) * (P l₀ * aux_sym_822 (aux_sym_1372 (e i)))).trace ≠ (aux_sym_822 (aux_sym_3313 ρ z y) * (P l₀ * aux_sym_822 (aux_sym_1372 (e (i + 1))))).trace)
    (i) (h : l ∈ s) : ∃ ε : ℂ, ε * ε = -1 ∧ ∀ B ∈ Submonoid.closure (exp '' aux_sym_6650 ρ z y), Commute B (aux_sym_822 (aux_sym_1372 a)) → ∃ v, v ≠ 0 ∧
      aux_sym_822 (aux_sym_1372 a) *ᵥ v = l • v ∧ aux_sym_822 (aux_sym_1372 (e i)) *ᵥ v = v ∧ aux_sym_822 (aux_sym_3313 ρ z y) *ᵥ v = ε • v ∧ aux_sym_822 (aux_sym_1372 (e (i + 1))) *ᵥ B *ᵥ v = 0 := by
  have aux_sym_2758 : ∀ i, aux_sym_822 (aux_sym_1372 (e i)) * aux_sym_822 (aux_sym_1372 (e i)) = aux_sym_822 (aux_sym_1372 (e i)) := fun i => by rw [← map_mul, aux_eq_lem_6269, ← map_mul, (p.inv i).2.2.2.1]
  have aux_sym_9551 := fun l h i => (hs l h).1.aux_sym_1126 ((aux_sym_10896 p i).map aux_sym_822)
  have id : ∀ l ∈ s, ∀ i, P l * aux_sym_822 (aux_sym_1372 (e i)) * (P l * aux_sym_822 (aux_sym_1372 (e i))) = P l * aux_sym_822 (aux_sym_1372 (e i)) := fun l h i => by
    rw [(aux_sym_9551 l h i).mul_mul_mul_comm, aux_sym_2758, (hs l h).1.mul (hs l h).1]
  have mv : ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, ∀ i, (P l * aux_sym_822 (aux_sym_1372 (e i))).map σ = P l' * aux_sym_822 (aux_sym_1372 (e i)) := fun l' h' =>
    ((hs l h).2 l' h').imp fun σ k i => by
      subst k; rw [Matrix.map_mul, eq_of_ring_hom_complex_lem_35, ((hs l h).1.map σ (eq_of_ring_hom_complex_lem_35 σ a)).eq (hs _ h').1]
  have tr : ∀ i, (s.card : ℂ) * (P l * aux_sym_822 (aux_sym_1372 (e i))).trace = (e 0).rank := fun i => by
    rw [show (e 0).rank = (e i).rank by fin_cases i; exacts [rfl, p.cross.1], ← (aux_eq_lem_11280 _).1, ← aux_sym_10015 (aux_sym_2758 i), ← nsmul_eq_mul,
      ← Finset.sum_const]
    conv_rhs => rw [← one_mul (aux_sym_822 _), ← s1, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun l' h' => by
      obtain ⟨σ, k⟩ := mv l' h'
      rw [aux_sym_10015 (id l h i), aux_sym_10015 (id l' h' i), ← k, LT.M.aux_eq_lem_2247]
  have aux_sym_641 : ∀ i, Commute (aux_sym_3313 ρ z y) (aux_sym_1372 (e i)) := fun i => (aux_lem_18619 p (aux_sym_10896 p i) (by
    have := (aux_decl_371 p i ((2 : ℝ)⁻¹ • y)).symm
    rwa [aux_eq_lem_6269 (1 + _), map_add, map_one, mulVec_smul, add_mulVec, one_mulVec, show aux_sym_8297 (t i) *ᵥ y = y from ty i, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero] at this)).symm
  have cp : ∀ l ∈ s, ∀ i T, Commute T (aux_sym_1372 a) → Commute T (aux_sym_1372 (e i)) → Commute (aux_sym_822 T) (P l * aux_sym_822 (aux_sym_1372 (e i))) := fun l h i T u v =>
    ((hs l h).1.aux_sym_1126 (u.map aux_sym_822)).mul_right (v.map aux_sym_822)
  have ja := (aux_lem_18619 p (.refl _) (aux_lem_7826 p y).symm).symm
  obtain ⟨σ, k⟩ := mv l₀ h₀
  have V := aux_sym_7754 (aux_sym_267 ρ) (fun x y => ⟨_, (congrArg aux_sym_822 (aux_eq_lem_3010 p x y)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩) σ
    (fun k => by change (aux_sym_822 (aux_sym_248 ρ _)).map σ = aux_sym_822 (aux_sym_248 ρ _); rw [aux_eq_lem_2489, eq_of_ring_hom_complex_lem_35]) (id l h i) (id l h (i + 1))
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h)) ((tr i).trans (tr _).symm)) (j := aux_sym_822 (aux_sym_3313 ρ z y))
  simp only [k] at V
  obtain ⟨ε, e1, e2⟩ := aux_sym_6061 (S := aux_sym_6650 ρ z y) (fun _ ⟨⟨x, u⟩, v⟩ => ⟨v, fun t => ⟨⟨t • x, u ▸ map_smul _ t x⟩, v.smul_right t⟩⟩) (id l h i)
    (cp l h i _ ja (aux_sym_641 i)) (by
      rw [← (aux_sym_9551 l h i).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sq, show aux_sym_3313 ρ z y ^ 2 * _ = _ from (p.two i y hy (ty i)).1,
        map_neg, neg_mul]) (cp l h _ _ ja (aux_sym_641 _)) fun B b => V (cp l₀ h₀ _ _ ja (aux_sym_641 _)) (cp l₀ h₀ _ _ ja (aux_sym_641 _)) (d i) (fun x => by
      obtain ⟨w, c, rfl, u, v⟩ := aux_decl_456 p hy aux_sym_5955 x
      exact ⟨w (i + 1), c, w i, by fin_cases i <;> simp <;> abel, cp l₀ h₀ _ _ (aux_lem_7826 p _) (u _), v.map aux_sym_822,
        cp l₀ h₀ _ _ (aux_lem_7826 p _) (u _)⟩) B (Submonoid.closure_mono (Set.image_mono (Set.sep_subset _ _)) b)
  refine ⟨ε, e1, fun B b c => (e2 B b).imp fun v ⟨v0, v1, v2, v3⟩ => ⟨v0, ?_, ?_, v2, ?_⟩⟩
  · rw [← v1, mulVec_mulVec, ← mul_assoc, (hs l h).1.1, smul_mul_assoc, smul_mulVec]
  · rw [← v1, mulVec_mulVec, ← (aux_sym_9551 l h i).eq, ← mul_assoc, aux_sym_2758]
  · rwa [← (aux_sym_9551 l h _).eq, ← mulVec_mulVec, mulVec_mulVec v, ← ((hs l h).1.aux_sym_1126 c).eq, ← mulVec_mulVec, ← v1, mulVec_mulVec v,
      ← mul_assoc, (hs l h).1.mul (hs l h).1, v1] at v3
end aux_sym_6671.aux_sym_6529.AuxNs4451
