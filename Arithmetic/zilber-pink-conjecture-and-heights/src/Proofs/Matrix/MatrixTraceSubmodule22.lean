import Proofs.Matrix.MatrixDetLinearMapEq19
import Proofs.Matrix.MatrixTraceSubmodule6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.A
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467
open W (aux_sym_10481 auxDef_2239 aux_sym_1372 auxDef_194 aux_sym_8415)
variable {D₀ D : AuxStruct54} {e e' f ω : aux_sym_5046 D.n ℝ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}

variable (D) in
def AuxNs51 (e : aux_sym_5046 D.n ℝ) : Prop := aux_sym_9224 D e ∧ e * e = e ∧ e ≠ 0 ∧ ∀ ω, aux_sym_9224 D ω → ∃ c : ℝ, ω * e = c • e
lemma aux_sym_4537 {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℝ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := Matrix.ext fun i j => by
  simpa using congrFun (h (Pi.single j 1)) i
lemma aux_lem_19317 (a : aux_sym_9224 D e) (b : aux_sym_9224 D f) : aux_sym_9224 D (e * f) := fun x => by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
lemma aux_eq_lem_1658 (a : aux_sym_9224 D ω) : ωᵀ * aux_sym_9137 D.L D.y₀ = aux_sym_9137 D.L D.y₀ * ω := by
  have : Commute (aux_sym_2332 D.L D.y₀) ω := (Commute.one_left ω).add_left (((show Commute _ ω from a D.y₀).pow_left 2).smul_left _)
  rw [aux_sym_9137, mul_neg, neg_mul, ← mul_assoc, a.aux_sym_9261, mul_assoc, mul_assoc, this.eq]
lemma aux_sym_8584 (a : aux_sym_9224 D ω) : ω ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := Finset.univ.biUnion fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support
  rw [show ω = ∑ k ∈ s, b k • aux_sym_1372 (ω.map (b.coord k)) from Matrix.ext fun i j => by
    rw [Matrix.sum_apply, ← b.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp)]
    exact Finset.sum_congr rfl fun k _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun z => Matrix.ext fun i j => ?_, rfl⟩)
  have := congrArg (b.coord k) (congrFun (congrFun (a (aux_sym_8218 z)) i) j)
  simp only [aux_eq_lem_11692, mul_apply, aux_sym_4062, map_apply, mul_comm (ω _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm] using this.symm
lemma AuxNs51.aux_sym_4253 (a : AuxNs51 D e) (b : AuxNs51 D e') (n : e ≠ e') : e * e' = 0 := by
  obtain ⟨c, h⟩ := b.2.2.2 e a.1
  obtain ⟨c', h'⟩ := a.2.2.2 e' b.1
  have k : ∀ {e e' : aux_sym_5046 D.n ℝ} {c : ℝ}, e * e = e → e * e' = c • e' → e * e' ≠ 0 → e * e' = e' := fun {e e' c} p q z => by
    have : c • (e * e') = c • e' := by rw [← mul_smul_comm, ← q, ← mul_assoc, p]
    exact smul_right_injective _ (fun o => z (by rw [q, o, zero_smul])) this
  exact by_contra fun z => n ((k b.2.1 h' (a.1.aux_lem_290 b.1 ▸ z)).symm.trans ((b.1.aux_lem_290 a.1).trans (k a.2.1 h z)))
lemma AuxNs51.aux_sym_4293 {r : ℕ} {f : Fin r → aux_sym_5046 D.n ℝ} (a : ∀ i, AuxNs51 D (f i)) (b : AuxNs51 D e) :
    (∑ i, f i) * e = (Nat.card {i // f i = e} : ℝ) • e := by
  classical
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun i => if f i = e then e else 0) fun i _ => by
    split_ifs with c; exacts [c ▸ (a i).2.1, (a i).aux_sym_4253 b c], ← Finset.sum_filter, Finset.sum_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_smul_eq_nsmul]
lemma aux_decl_456 : ∀ k (f : aux_sym_5046 D.n ℝ), f.rank = k → aux_sym_9224 D f → f * f = f → f ∈ AddSubmonoid.closure {e | AuxNs51 D e} := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro f r a s
  by_cases z : f = 0
  · exact z ▸ zero_mem _
  by_cases p : ∀ ω, aux_sym_9224 D ω → ∃ c : ℝ, ω * f = c • f
  · exact AddSubmonoid.subset_closure ⟨a, s, z, p⟩
  push Not at p
  obtain ⟨ω, w, p⟩ := p
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 D.mem) (aux_eq_lem_1658 w)
  have m : ∀ t, aux_sym_9224 D (c.E t) := fun t x => (c.aux_sym_8248 c (φ := id) (fun t _ v h => by
    rw [mulVec_mulVec, ← w, ← mulVec_mulVec, h, mulVec_smul]; rfl) fun x => if x = t then 1 else 0).symm
  have q : ∀ t, c.E t * c.E t = c.E t := fun t => aux_sym_4537 fun v => by rw [← mulVec_mulVec, c.aux_eq_lem_14386 (c.aux_eq_lem_5794 t v)]
  rw [show f = ∑ t ∈ c.s, c.E t * f from aux_sym_4537 fun v => by simp only [sum_mulVec, ← mulVec_mulVec, c.sum_eq_lem_80]]
  refine sum_mem fun t _ => ih _ (r ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun h => p t (aux_sym_4537 fun v => ?_))) _ rfl
    (aux_lem_19317 (m t) a) (by rw [mul_assoc, ← mul_assoc f, a.aux_lem_290 (m t), mul_assoc, s, ← mul_assoc, q])
  · rw [(m t).aux_lem_290 a, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨u, h⟩ := h.ge ⟨v, rfl⟩
  rw [smul_mulVec, ← mulVec_mulVec, ← show (c.E t * f) *ᵥ u = f *ᵥ v from h, ← mulVec_mulVec, c.aux_eq_lem_5794]
lemma aux_lem_23334 (D : AuxStruct54) : ∃ (r : ℕ) (e : Fin r → aux_sym_5046 D.n ℝ), (∀ i, AuxNs51 D (e i)) ∧ ∑ i, e i = 1 ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  obtain ⟨l, p, s⟩ := AddSubmonoid.exists_list_of_mem_closure (aux_decl_456 (D := D) _ 1 rfl (fun x => by simp) (one_mul 1))
  have a : ∀ i, AuxNs51 D (l.get i) := fun i => p _ (l.get_mem i)
  have s' : ∑ i, l.get i = 1 := by rw [← s, ← List.sum_ofFn, List.ofFn_get]
  refine ⟨_, l.get, a, s', fun i j n => (a i).aux_sym_4253 (a j) fun h => n ?_⟩
  have := AuxNs51.aux_sym_4293 a (a j)
  rw [s', one_mul] at this
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 (Nat.cast_eq_one.1 (smul_left_injective ℝ (a j).2.2.1
    (this.symm.trans (one_smul ℝ _).symm)))).1.elim (⟨i, h⟩ : {i // l.get i = l.get j}) ⟨j, rfl⟩)
structure Sc (D₀ D : AuxStruct54) (π : Matrix (Fin D.n) (Fin D₀.n) ℝ) (e : aux_sym_5046 D.n ℝ) (s : Matrix (Fin D₀.n) (Fin D.n) ℝ) : Prop where
  aux_sym_6886 : π * s = e
  aux_sym_2 : e * π = π
  aux_sym_3644 : s * e = s
  ad : ∀ u, ad D.L ℝ (π *ᵥ u) = π * ad D₀.L ℝ u * s
  pm : AuxNs51 D₀ (s * π)
lemma aux_lem_245 {N X : ℕ} (b : aux_sym_8415 D₀ D ι N X) (a : AuxNs51 D e) (v : aux_sym_3583 D.n ℝ) : ∃ u, (e * aux_sym_4062 ι) *ᵥ u = e *ᵥ v :=
  (aux_lem_31391 (W := (LinearMap.range (e * aux_sym_4062 ι).mulVecLin).comap e.mulVecLin)).2
    (fun x hx => by
      induction b.2.2.2.2.2 hx using Submodule.span_induction with
      | mem x m =>
        obtain ⟨ω, x, w, rfl⟩ := m
        have w' : aux_sym_9224 D (aux_sym_4062 ω) := aux_sym_9224.map (fun z => (w z).symm) (Rat.castHom ℝ)
        obtain ⟨c, k⟩ := a.2.2.2 _ w'
        refine ⟨c • aux_sym_8218 x, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, ← eq_of_matrix_lem_481, ← eq_of_matrix_lem_481, mulVec_mulVec _ e, a.1.aux_lem_290 w', k, mulVec_smul, smul_mulVec, mulVec_mulVec]
      | zero => exact (show aux_sym_8218 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
      | add x y _ _ p q => exact aux_eq_lem_16176 x y ▸ add_mem (p trivial) (q trivial)
      | smul c x _ p => exact (show aux_sym_8218 (c • x) = (c : ℝ) • aux_sym_8218 x from funext fun _ => Rat.cast_mul _ _) ▸
          Submodule.smul_mem _ _ (p trivial)) aux_lem_29828
lemma exists_of_matrix_lem_3 {π κ : Matrix (Fin D.n) (Fin D₀.n) ℝ} (a : AuxNs51 D e) (aux_sym_6786 : ∀ v, ∃ u, π *ᵥ u = e *ᵥ v) (aux_sym_2 : e * π = π)
    (p1 : ∀ u, π * ad D₀.L ℝ u = ad D.L ℝ (κ *ᵥ u) * π) (p2 : ∀ u, ad D.L ℝ (π *ᵥ u) = e * ad D.L ℝ (κ *ᵥ u))
    (aux_sym_2778 : κ *ᵥ D₀.y₀ ∈ aux_sym_8060 D.L) (aux_sym_5344 : π * aux_sym_2332 D₀.L D₀.y₀ = aux_sym_2332 D.L (κ *ᵥ D₀.y₀) * π) : ∃ s, Sc D₀ D π e s := by
  have u0 := (det_ne_zero_lem_7 (R := ℝ) D₀.mem).isUnit
  have cn : ∀ {A B : Matrix (Fin D₀.n) (Fin D.n) ℝ}, aux_sym_9261 D₀.L ℝ * A = aux_sym_9261 D₀.L ℝ * B → A = B := fun k => by
    simpa only [nonsing_inv_mul_cancel_left _ _ u0] using congrArg ((aux_sym_9261 D₀.L ℝ)⁻¹ * ·) k
  obtain ⟨s, hs⟩ : ∃ s : Matrix (Fin D₀.n) (Fin D.n) ℝ, aux_sym_9261 D₀.L ℝ * s = πᵀ * aux_sym_9261 D.L ℝ := ⟨_, mul_nonsing_inv_cancel_left _ _ u0⟩
  have s1 : ∀ u, s * ad D.L ℝ (κ *ᵥ u) = ad D₀.L ℝ u * s := fun u => cn (neg_injective (by
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← Matrix.mul_neg, ← aux_eq_lem_351, ← Matrix.mul_assoc, ← transpose_mul, ← p1,
      transpose_mul, Matrix.mul_assoc, ← hs, ← Matrix.mul_assoc, aux_eq_lem_351, Matrix.neg_mul, Matrix.mul_assoc]))
  have s2 : s * e = s := cn (by rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← a.1.aux_sym_9261, ← Matrix.mul_assoc, ← transpose_mul, aux_sym_2])
  have ce : ∀ ω : aux_sym_5046 D₀.n ℝ, aux_sym_9224 D₀ ω → ∃ c : ℝ, π * (ω * s) = c • e := fun ω w => by
    obtain ⟨c, k⟩ := a.2.2.2 (π * (ω * s)) fun v => by
      obtain ⟨u, k⟩ := aux_sym_6786 v
      have aux_sym_5336 : e * ad D.L ℝ v = e * ad D.L ℝ (κ *ᵥ u) := by rw [← p2, k, a.1.ad]
      have aux_sym_5555 : ad D.L ℝ v * π = π * ad D₀.L ℝ u := by rw [p1, ← aux_sym_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a.1, a.1, aux_sym_5336]
      have aux_sym_3657 : s * ad D.L ℝ v = ad D₀.L ℝ u * s := by rw [← s1, ← s2, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_5336]
      rw [← Matrix.mul_assoc, aux_sym_5555, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_3657, ← Matrix.mul_assoc ω, ← w, Matrix.mul_assoc]
    exact ⟨c, by rw [← k, Matrix.mul_assoc, Matrix.mul_assoc, s2]⟩
  obtain ⟨c, hc⟩ := ce 1 fun x => by simp
  rw [Matrix.one_mul] at hc
  have c0 : c ≠ 0 := fun z => a.2.2.1 (aux_sym_4537 fun v => by
    have q : aux_sym_9137 D₀.L D₀.y₀ * s = πᵀ * aux_sym_9137 D.L (κ *ᵥ D₀.y₀) := by
      rw [aux_sym_9137, aux_sym_9137, ← aux_eq_lem_3989 D₀.mem, Matrix.neg_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul, ← aux_eq_lem_3989 aux_sym_2778,
        Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, aux_sym_5344]
    have k : ∀ u w, u ⬝ᵥ aux_sym_9137 D₀.L D₀.y₀ *ᵥ s *ᵥ w = (π *ᵥ u) ⬝ᵥ aux_sym_9137 D.L (κ *ᵥ D₀.y₀) *ᵥ w := fun u w => by
      rw [mulVec_mulVec, q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have aux_sym_7014 : ∀ w, s *ᵥ w = 0 := fun w => by_contra fun o => ((aux_lem_13689 D₀.mem).dotProduct_mulVec_pos o).ne' ((k _ w).trans (by
      rw [star_trivial, mulVec_mulVec, hc, z, zero_smul, zero_mulVec, zero_dotProduct]))
    obtain ⟨u, r⟩ := aux_sym_6786 v
    rw [← r, zero_mulVec]
    exact by_contra fun o => ((aux_lem_13689 aux_sym_2778).dotProduct_mulVec_pos o).ne' ((k u _).symm.trans (by rw [aux_sym_7014, mulVec_zero, dotProduct_zero])))
  have aux_sym_6886 : π * c⁻¹ • s = e := by rw [Matrix.mul_smul, hc, inv_smul_smul₀ c0]
  have c1 : aux_sym_9224 D₀ (c⁻¹ • s * π) := fun u => by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1]
  have c2 : c⁻¹ • s * π * (c⁻¹ • s * π) = c⁻¹ • s * π := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, aux_sym_6886, aux_sym_2]
  refine ⟨c⁻¹ • s, aux_sym_6886, aux_sym_2, by rw [Matrix.smul_mul, s2], fun u => by
    rw [p2, ← aux_sym_6886, Matrix.mul_assoc, Matrix.smul_mul, s1, Matrix.mul_assoc, Matrix.mul_smul (ad _ _ _)], c1, c2, fun z => a.2.2.1 ?_,
    fun ω w => (ce ω w).elim fun d k => ⟨c⁻¹ * d, ?_⟩⟩
  · rw [← a.2.1, ← aux_sym_6886, Matrix.mul_assoc, ← Matrix.mul_assoc _ π, z, Matrix.zero_mul, Matrix.mul_zero]
  · rw [← c2, ← mul_assoc, w.aux_lem_290 c1, c2, mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ω, ← Matrix.mul_assoc π,
      Matrix.mul_smul ω, Matrix.mul_smul π, k, smul_smul, Matrix.smul_mul _ e, aux_sym_2, Matrix.mul_smul]
lemma aux_sym_4787 {N X : ℕ} (b : aux_sym_8415 D₀ D ι N X) (a : AuxNs51 D e) : ∃ s, Sc D₀ D (e * aux_sym_4062 ι) e s := by
  have h := aux_eq_lem_6556 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have aux_sym_2 : e * (e * aux_sym_4062 ι) = e * aux_sym_4062 ι := by rw [← Matrix.mul_assoc, a.2.1]
  have p1 : ∀ u, e * aux_sym_4062 ι * ad D₀.L ℝ u = ad D.L ℝ (aux_sym_4062 ι *ᵥ u) * (e * aux_sym_4062 ι) := fun u => by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← a.1, Matrix.mul_assoc]
  have p2 : ∀ u, ad D.L ℝ ((e * aux_sym_4062 ι) *ᵥ u) = e * ad D.L ℝ (aux_sym_4062 ι *ᵥ u) := fun u => by rw [← mulVec_mulVec, a.1.ad]
  have aux_sym_2778 := aux_sym_10142 (b.2.2.2.1 _ aux_sym_10665.P.aux_sym_4150)
  have aux_sym_5344 : e * aux_sym_4062 ι * aux_sym_2332 D₀.L D₀.y₀ = aux_sym_2332 D.L (aux_sym_4062 ι *ᵥ D₀.y₀) * (e * aux_sym_4062 ι) := by
    simp only [aux_sym_2332, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, p1, Matrix.mul_assoc, p1, Matrix.mul_assoc (ad _ _ _)]
  exact exists_of_matrix_lem_3 a (aux_lem_245 b a) aux_sym_2 p1 p2 aux_sym_2778 aux_sym_5344
lemma aux_decl_200 {N X : ℕ} (s₀ : auxDef_194 D₀) (s₁ : auxDef_194 D) (b : aux_sym_8415 D₀ D ι N X) : ∃ (r : ℕ) (e : Fin r → aux_sym_5046 D.n ℝ)
    (s : Fin r → Matrix (Fin D₀.n) (Fin D.n) ℝ), (∀ i, AuxNs51 D (e i)) ∧ ∑ i, e i = 1 ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, Sc D₀ D (e i * aux_sym_4062 ι) (e i) (s i)) ∧ ∀ f, AuxNs51 D₀ f → Nat.card {i // s i * (e i * aux_sym_4062 ι) = f} * D₀.n = D.n := by
  obtain ⟨r, e, p, e1, o⟩ := aux_lem_23334 D
  choose s hs using fun i => aux_sym_4787 b (p i)
  refine ⟨r, e, s, p, e1, o, hs, fun f hf => ?_⟩
  have k : aux_sym_9261 D₀.L ℝ * ∑ i, s i * (e i * aux_sym_4062 ι) = (aux_sym_4062 ι)ᵀ * aux_sym_9261 D.L ℝ * aux_sym_4062 ι := aux_lem_10768 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, sum_mulVec,
      sum_eq_of_finset_lem_161, ← one_mul (ad D.L ℝ (aux_sym_4062 ι *ᵥ v)), ← e1, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hs i).pm.1.ad, ← (p i).1.ad, mulVec_mulVec, (hs i).ad, ← Matrix.mul_assoc (ad D.L ℝ _), trace_mul_comm _ (s i),
      ← Matrix.mul_assoc (ad D.L ℝ _), ← Matrix.mul_assoc (ad D.L ℝ _), (p i).1, Matrix.mul_assoc (e i),
      ← aux_eq_lem_6556 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩, ← mul_assoc, (hs i).pm.1]
    simp only [Matrix.mul_assoc]
  have aux_sym_5119 : ∀ D : AuxStruct54, aux_sym_4062 (aux_sym_9261 D.L ℚ) = aux_sym_9261 D.L ℝ := fun D => Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨w, hw⟩ : ∃ w : aux_sym_5046 D₀.n ℚ, aux_sym_4062 w = ∑ i, s i * (e i * aux_sym_4062 ι) := ⟨(aux_sym_9261 D₀.L ℚ)⁻¹ * (ιᵀ * aux_sym_9261 D.L ℚ * ι),
    ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 (R := ℝ) D₀.mem).isUnit).mul_left_cancel (by
      rw [k, ← aux_sym_5119, ← aux_eq_lem_15563, mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_7 D₀.mem).isUnit, aux_eq_lem_15563, aux_eq_lem_15563, aux_sym_5119]; rfl)⟩
  have c := AuxNs51.aux_sym_4293 (fun i => (hs i).pm) hf
  generalize Nat.card {i // s i * (e i * aux_sym_4062 ι) = f} = m at c
  have aux_sym_3055 : aux_sym_4062 (w - (m : ℚ) • 1) = ∑ i, s i * (e i * aux_sym_4062 ι) - (m : ℝ) • 1 := by
    rw [← hw]; ext i j; simp [aux_sym_4062, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have aux_sym_2416 : aux_sym_9224 D₀ (aux_sym_4062 (w - (m : ℚ) • 1)) := fun x => by
    simp only [aux_sym_3055, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, (hs _).pm.1 x, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have ci : ∀ {x : aux_sym_3583 D₀.n ℚ}, aux_sym_8218 x = 0 ↔ x = 0 := ⟨fun h => funext fun i => Rat.cast_eq_zero.1 (congrFun h i),
    fun h => h ▸ funext fun _ => Rat.cast_zero⟩
  rcases s₀.2 (LinearMap.ker (w - (m : ℚ) • 1).mulVecLin) fun x y h => ci.1 (by
    rw [mulVecLin_apply, ← eq_of_matrix_lem_481, ← aux_eq_lem_7051, mulVec_mulVec, ← aux_sym_2416, ← mulVec_mulVec, eq_of_matrix_lem_481, ← mulVecLin_apply _ y, ci.2 h, mulVec_zero]) with z | z
  · have u := (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 z)).map (Rat.castHom ℝ).mapMatrix
    exact (hf.2.2.1 (u.mul_right_eq_zero.1 ((congrArg (· * f) aux_sym_3055).trans (by rw [sub_mul, c, smul_mul_assoc, one_mul, sub_self])))).elim
  rw [show w - (m : ℚ) • 1 = 0 from toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z)] at aux_sym_3055
  have t := congrArg trace (sub_eq_zero.1 (aux_sym_3055.symm.trans (Matrix.map_zero _ Rat.cast_zero)))
  rw [trace_sum, Finset.sum_congr rfl fun i _ => (trace_mul_comm _ _).trans (congrArg trace (hs i).aux_sym_6886), ← trace_sum, e1, trace_smul,
    trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at t
  exact_mod_cast t.symm

theorem aux_sym_2025 : auxDef_8510 := by
  rintro D₀ ⟨n, L, a, m⟩ ι ⟨n', L', a', m'⟩ ι' N X N' X' s₀ s₁ s₂ b b' (rfl : n = n')
  obtain ⟨r, e, s, p, e1, o, h, c⟩ := aux_decl_200 s₀ s₁ b
  obtain ⟨r', e', s', p', h_step_44587, o', h', c'⟩ := aux_decl_200 s₀ s₂ b'
  have n0 : 0 < D₀.n := Nat.pos_of_ne_zero fun z => s₀.1 (funext fun i => (Fin.cast z i).elim0)
  let τ : Fin r ≃ Fin r' := Equiv.ofFiberEquiv (f := fun i => s i * (e i * aux_sym_4062 ι)) (g := fun i => s' i * (e' i * aux_sym_4062 ι')) fun f =>
    (Finite.card_eq.1 (by
      by_cases q : AuxNs51 D₀ f
      · exact Nat.eq_of_mul_eq_mul_right n0 ((c f q).trans (c' f q).symm)
      · exact Eq.trans (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h i.1).pm)⟩))
          (Eq.symm (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h' i.1).pm)⟩))))).some
  have t : ∀ i, s' (τ i) * (e' (τ i) * aux_sym_4062 ι') = s i * (e i * aux_sym_4062 ι) :=
    Equiv.ofFiberEquiv_map (f := fun i => s i * (e i * aux_sym_4062 ι)) (g := fun i => s' i * (e' i * aux_sym_4062 ι')) _
  obtain ⟨g, hg⟩ : ∃ g : aux_sym_5046 n ℝ, g = ∑ i, e' (τ i) * aux_sym_4062 ι' * s i := ⟨_, rfl⟩
  have g1 : ∀ i, g * e i = e' (τ i) * aux_sym_4062 ι' * s i := fun i => by
    rw [hg, Finset.sum_mul, Finset.sum_eq_single i (fun j _ d => by
      rw [← (h j).aux_sym_3644, Matrix.mul_assoc, Matrix.mul_assoc (s j), o j i d, Matrix.mul_zero, Matrix.mul_zero]) (by simp),
      Matrix.mul_assoc, (h i).aux_sym_3644]
  have g2 : ∀ i, e' (τ i) * g = e' (τ i) * aux_sym_4062 ι' * s i := fun i => by
    rw [hg, Finset.mul_sum, Finset.sum_eq_single i (fun j _ d => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, o' _ _ (τ.injective.ne d.symm), Matrix.zero_mul, Matrix.zero_mul]) (by simp),
      ← Matrix.mul_assoc, (h' _).aux_sym_2]
  have aux_sym_8244 : ∀ i, g * (e i * aux_sym_4062 ι) = e' (τ i) * aux_sym_4062 ι' := fun i => by
    rw [← (h i).aux_sym_2, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, (h' _).aux_sym_6886, (h' _).aux_sym_2]
  have aux_sym_10718 : ∀ i, s' (τ i) * g = s i := fun i => by
    rw [← (h' _).aux_sym_3644, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, t, Matrix.mul_assoc, (h i).aux_sym_6886, (h i).aux_sym_3644]
  have gi : g * aux_sym_4062 ι = aux_sym_4062 ι' := by
    rw [← Matrix.one_mul (aux_sym_4062 ι), ← Matrix.one_mul (aux_sym_4062 ι'), ← h_step_44587, ← τ.sum_comp, τ.sum_comp, h_step_44587.trans e1.symm, Matrix.sum_mul,
      Matrix.mul_sum, e1.trans h_step_44587.symm, ← τ.sum_comp, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => aux_sym_8244 i
  have i : Is L L' g (∑ i, e i * aux_sym_4062 ι * s' (τ i)) := ⟨by
    rw [Finset.mul_sum, ← h_step_44587, ← τ.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, aux_sym_8244, (h' _).aux_sym_6886], fun x => by
    rw [show x = ∑ i, (e i * aux_sym_4062 ι) *ᵥ s i *ᵥ x by simp only [mulVec_mulVec, (h _).aux_sym_6886, ← sum_mulVec, e1, one_mulVec], mulVec_sum, sum_eq_of_finset_lem_161,
      sum_eq_of_finset_lem_161, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec _ g, aux_sym_8244, (h i).ad, (h' _).ad, Matrix.mul_assoc _ (s' _), aux_sym_10718, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_8244]⟩
  have aux_sym_2778 := b.2.2.2.1 _ aux_sym_10665.P.aux_sym_4150
  refine ⟨g, ⟨(rank_of_isUnit _ ⟨⟨_, _, i.e, i.e'⟩, rfl⟩).trans (Fintype.card_fin _), rfl, i.h, i.aux_sym_94 (a := aux_sym_4062 ι *ᵥ D₀.y₀) (by
    rw [mulVec_mulVec, gi]; exact b'.2.2.2.1 _ aux_sym_10665.P.aux_sym_4150) (aux_sym_10142 aux_sym_2778) ((aux_eq_lem_12938 aux_sym_2778).ge aux_sym_10665.P.aux_sym_4150)⟩, gi, fun ω w => ?_⟩
  have w' : aux_sym_9224 ⟨n, L, a, m⟩ (aux_sym_1372 ω) := aux_sym_9224.map (fun z => (w z).symm) (Rat.castHom ℝ)
  generalize ∑ i, e i * aux_sym_4062 ι * s' (τ i) = g' at i
  refine ⟨g * aux_sym_1372 ω * g', aux_sym_8584 fun x => ?_, by rw [mul_assoc, i.e', mul_one]⟩
  have aux_sym_5336 := i.h (g' *ᵥ x)
  have aux_sym_5555 : ad L ℝ (g' *ᵥ x) * aux_sym_1372 ω = aux_sym_1372 ω * ad L ℝ (g' *ᵥ x) := w' _
  rw [i.symm.aux_sym_73] at aux_sym_5336
  change ad L' ℝ x * _ = _ * ad L' ℝ x
  rw [← mul_assoc, ← mul_assoc, ← aux_sym_5336, mul_assoc g, aux_sym_5555, mul_assoc (g * aux_sym_1372 ω), i.symm.h]
  simp only [mul_assoc]

end aux_sym_6671.aux_sym_10278.A
