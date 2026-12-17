import Proofs.Derivation.DerivationMatrixSubmoduleEqZero
import Proofs.Matrix.MatrixTraceLinearMapEq3
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76)
open AuxNs6498 (aux_decl_38)
open aux_sym_4702 (aux_sym_4014)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n : ℕ} (c : AuxNs165 μ n) {y : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M}

theorem aux_eq_lem_15646 (α : aux_sym_5046 D.n ℚ) : (aux_sym_4062 α).map ofReal = aux_decl_38 α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem aux_sym_5026 (h : D.AuxNs199 D α) : aux_sym_10665.aux_sym_4497 D (aux_sym_4062 α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (matrix_subset_lem h).1.1), aux_eq_lem_6556 h.2.2⟩, h.2.2.2⟩
theorem aux_lem_1693 (h : D.AuxNs199 D α) : N.AuxNs120 D (aux_decl_38 α) := aux_eq_lem_15646 α ▸ aux_sym_2902.Ab.aux_lem_19037 (aux_sym_5026 h).1
def derivationAlgHomComplexDef_4 (π : μ.M ≃ₐ[ℂ] μ.M) (d : Derivation ℂ μ.M μ.M) : Derivation ℂ μ.M μ.M :=
  .mk' (π.toLinearMap ∘ₗ d.toLinearMap ∘ₗ π.symm.toLinearMap) fun a b => by simp
theorem eq_of_derivation_complex_lem_20 (d : Derivation ℂ μ.M μ.M) (a : μ.M) : derivationAlgHomComplexDef_4 π d (π a) = π (d a) := congrArg (fun z => π (d z)) (π.symm_apply_apply a)
def pull (u : IsUnit (aux_decl_38 α).det) (p : μ.AuxNs1905 α π) : AuxNs165 μ n where
  t b := π (c.t b)
  δ b := derivationAlgHomComplexDef_4 π (c.δ b)
  dt i j := by rw [eq_of_derivation_complex_lem_20, c.dt]; split_ifs <;> simp
  ch x := π.surjective.forall.2 fun a => by simp only [(p _).1, eq_of_derivation_complex_lem_20, c.ch _ a, map_sum, map_mul]
  sp b := by
    have e : ∀ a, derivationAlgHomComplexDef_4 π (c.δ b) a = ∑ q, π (c.δ b (μ.v q)) * μ.ξ ((aux_decl_38 α)⁻¹ *ᵥ K.Bᵀ q) a := π.surjective.forall.2 fun a => by
      simp only [eq_of_derivation_complex_lem_20, (p _).1, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, c.sp b a, map_sum, map_mul]
    intro a
    simp only [e, fun q => μ.ch ((aux_decl_38 α)⁻¹ *ᵥ K.Bᵀ q) a, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
theorem alg_hom_complex_eq_of_det_lem (u : IsUnit (aux_decl_38 α).det) (p : μ.AuxNs1905 α π) (w : List (Fin n)) (b : Fin n) :
    (pull c u p).row w b = (π ∘ c.row w b) ᵥ* (aux_decl_38 α).map (algebraMap ℂ μ.M) := funext fun k => by
  have e : ∀ a, w.foldr ((pull c u p).δ · ·) (π a) = π (w.foldr (c.δ · ·) a) := fun a => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih]; exact eq_of_derivation_complex_lem_20 _ _
  refine (congrArg (w.foldr ((pull c u p).δ · ·)) ((p _).1 _)).trans ((e _).trans ?_)
  rw [← aux_eq_lem_12431, mulVec_single_one, dotProduct, map_sum]
  exact sum_congr rfl fun i _ => by simp
theorem of_det_lem_24 (u : IsUnit (aux_decl_38 α).det) (p : μ.AuxNs1905 α π) (hy : y ∈ D.X) (r : c.aux_sym_8954 (aux_sym_4062 α *ᵥ y)) : (pull c u p).aux_sym_8954 y :=
  ⟨hy, fun b => ⟨((p _).2 y hy).1.2 (r.2 b).1, π.surjective.forall.2 fun a m =>
    (congrArg (· ∈ _) (eq_of_derivation_complex_lem_20 _ a)).mpr (((p _).2 y hy).1.2 ((r.2 b).2 a (((p _).2 y hy).1.1 m)))⟩⟩
theorem det_lem_55 {F : Type} [CommRing F] (B : Subring F) {J : aux_sym_5046 n F} (h : ∀ i j, J i j ∈ B) : J.det ∈ B := by
  rw [det_apply']
  exact B.sum_mem fun σ _ => B.mul_mem (intCast_mem B _) (B.prod_mem fun i _ => h _ _)
theorem inv_mem' {F : Type} [Field F] (B : Subring F) {J S : aux_sym_5046 n F} (e : J * S = 1) (h : ∀ i j, J i j ∈ B) (d : J.det⁻¹ ∈ B)
    (i j : Fin n) : S i j ∈ B := by
  rw [← inv_eq_right_inv e, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine B.mul_mem d (det_lem_55 B fun p q => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [B.one_mem, B.zero_mem, h p q]
theorem aux_eq_lem_7682 (c' : AuxNs165 μ n) : (of fun b u => c.δ u (c'.t b)) * (of fun u j => c'.δ j (c.t u)) = 1 := Matrix.ext fun b j => by
  rw [one_apply, mul_apply, ← ite_cond_congr (propext eq_comm), ← c'.dt, sum_eq_lem_272 c c']
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem aux_lem_29281 : ∃ l : ℂ →+ ℂ, (∀ z, l z = 0 ↔ IsAlgebraic ℚ z) ∧ ∀ a z, IsAlgebraic ℚ a → l (a * z) = a * l z := by
  obtain ⟨q, h⟩ := (LinearMap.range (Algebra.linearMap aux_sym_4014 ℂ)).exists_isCompl
  exact ⟨q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm, fun z => (Submodule.coe_eq_zero.trans
    (Submodule.linearProjOfIsCompl_apply_eq_zero_iff h.symm)).trans ⟨by rintro ⟨a, rfl⟩; exact mem_algebraicClosure_iff.1 a.2,
      fun a => ⟨⟨z, mem_algebraicClosure_iff.2 a⟩, rfl⟩⟩, fun a z m =>
    map_smul (q.subtype ∘ₗ q.linearProjOfIsCompl _ h.symm) (⟨a, mem_algebraicClosure_iff.2 m⟩ : aux_sym_4014) z⟩
variable {c} in
theorem aux_sym_1139 (r : c.aux_sym_8954 y) : (of fun b => μ.val y ∘ c.row [] b) * (K.B * of fun p a => μ.val y (c.δ a (μ.v p))) = 1 := by
  ext b a
  have := (aux_sym_9184.aux_sym_39 r.1 (fun p => aux_sym_9184.mul r.1 ⟨(r.2 a).2 _ ((μ.hom y r.1).2.1 p).1, rfl⟩ (of_complex_list_lem r [] b (K.Bᵀ p))) univ).2
  simp only [List.foldr_nil, ← c.sp, c.dt] at this
  rw [← Matrix.mul_assoc, mul_apply, one_apply]
  refine ((sum_congr rfl fun p _ => mul_comm _ _).trans this.symm).trans ?_
  rcases eq_or_ne a b with rfl | e
  · simp [(aux_sym_9184.aux_sym_62 r.1).2]
  · simp [e, e.symm, (aux_sym_9184.aux_sym_256 r.1).2]

theorem aux_lem_5519 (cn : auxDef_1838) (aux_sym_7230 : auxDef_1437) (el : aux_sym_2962.nhdsNormExpDef) : matrixSubringComplexDef := fun D K μ n c y B cm r hB hπ => by
  obtain ⟨l, aux_sym_7933, l1⟩ := aux_lem_29281
  have hy := r.1
  have on := aux_sym_1139 r
  generalize K.B * (of fun p a => μ.val y (c.δ a (μ.v p))) = X₀ at on
  obtain ⟨R, hR⟩ : ∃ R : List (Fin n) → Matrix (Fin n) (Fin D.n) ℂ, R = fun w => of fun b => μ.val y ∘ c.row w b := ⟨_, rfl⟩
  have aux_sym_5270 : ∀ x, R [] *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := fun x => Iff.trans ⟨fun e w b p => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 p)]; exact congrFun (hR ▸ e :) b, fun e => hR ▸ funext fun b => e [] b le_rfl⟩
    (((aux_sym_7230 D K μ n c).2 y r).1 x).1
  have e0 : R [] * (D.pm y * X₀) = 1 := by
    rw [← Matrix.mul_assoc, show R [] * D.pm y = R [] from ext_iff_mulVec.2 fun x => by
      rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_sub, aux_sym_5270, mulVec_sub, aux_sym_2902.Ab.aux_eq_lem_4174 hy, sub_self], hR, on]
  have e1 : D.pm y * X₀ * R [] = D.pm y := ext_iff_mulVec.2 fun x => by
    rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub, ← aux_sym_5270, mulVec_sub, mulVec_mulVec, hR, on, one_mulVec, sub_self]
  have e2 : D.aux_sym_905 y * (D.pm y * X₀) = -I • (D.pm y * X₀) := ext_iff_mulVec.2 fun x => by
    simp only [smul_mulVec, ← mulVec_mulVec, aux_sym_298.aux_sym_9507.eq_of_complex_lem_819 (aux_sym_298.aux_sym_9507.aux_mem_lem_2691 hy)]
  generalize D.pm y * X₀ = Ξ at e0 e1 e2
  suffices ∀ k (w : Fin k → Fin n), (R (List.ofFn w) * Ξ).map l = 0 from ⟨Ξ, _, e1, fun w b a => (aux_sym_7933 _).1 (by
    have := congrFun (congrFun (this _ w.get) b) a
    rwa [List.ofFn_get, hR] at this)⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | aux_sym_5270
  · exact fun w => by rw [List.ofFn_zero, e0]; ext b a; exact (aux_sym_7933 _).2 (by rw [one_apply]; split_ifs; exacts [isAlgebraic_one, isAlgebraic_zero])
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : (Fin k → Fin n) → aux_sym_5046 n ℂ, Z = fun w => (R (List.ofFn w) * Ξ).map l := ⟨_, rfl⟩
  let T := fun g : aux_sym_5046 D.n ℝ => R [] * (g.map ofReal * Ξ)
  let S := fun g : aux_sym_5046 D.n ℝ => R [] * ((aux_sym_9261 D.L ℂ)⁻¹ * ((g.map ofReal)ᵀ * aux_sym_9261 D.L ℂ) * Ξ)
  have cr : Continuous fun g : aux_sym_5046 D.n ℝ => g.map ofReal := continuous_id.matrix_map continuous_ofReal
  have aux_sym_10075 : Continuous T := continuous_const.matrix_mul (cr.matrix_mul continuous_const)
  have cS : Continuous S := continuous_const.matrix_mul ((continuous_const.matrix_mul (cr.matrix_transpose.matrix_mul
    continuous_const)).matrix_mul continuous_const)
  intro w
  obtain ⟨g1, g2⟩ := closure_minimal (t := {g | S g * T g = 1} ∩ {g | Z w * T g = ∑ u, (∏ j, S g (u j) (w j)) • (T g * Z u)})
    (by
      rintro _ ⟨α, ⟨-, -, ⟨a, -⟩, f, -⟩, rfl⟩
      obtain ⟨π, p, m⟩ := hπ α a f
      have u := aux_lem_1693 a
      have t : aux_decl_38 α * Ξ = Ξ * T (aux_sym_4062 α) := by
        rw [← Matrix.mul_assoc Ξ, e1, ← Matrix.mul_assoc, ← f, ← aux_sym_2902.Ab.aux_eq_lem_10161 (aux_sym_5026 a).1, ← e1, aux_eq_lem_15646, Matrix.mul_assoc,
          Matrix.mul_assoc, e0, Matrix.mul_one]
      have st : S (aux_sym_4062 α) * T (aux_sym_4062 α) = 1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc _ (aux_decl_38 α), aux_eq_lem_15646, mul_assoc,
          aux_sym_10576.aux_sym_9261 u.2 (mul_nonsing_inv _ u.1), nonsing_inv_mul _ aux_sym_10665.P.aux_sym_5271, Matrix.one_mul, e0]
      have r' := of_det_lem_24 c u.1 p hy (f.symm ▸ r)
      have v : ∀ w b, (μ.val y ∘ (pull c u.1 p).row w b) ᵥ* Ξ = (R w * Ξ * T (aux_sym_4062 α)) b := fun w b => by
        rw [Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, alg_hom_complex_eq_of_det_lem, hR]
        refine congrArg (· ᵥ* Ξ) (funext fun k => (aux_sym_9184.aux_sym_39 hy (fun i => aux_sym_9184.mul hy (a := π (c.row w b i))
          (z := μ.val y (c.row w b i)) ?_ (aux_sym_9184.const hy (aux_decl_38 α i k))) univ).2)
        have := ((p _).2 y hy).1.2 (f.symm ▸ aux_sym_7001 r w b i)
        exact ⟨this, (((p _).2 y hy).2 this).trans (congrArg (μ.val · _) f)⟩
      replace m : ∀ b, (pull c u.1 p).t b ∈ B := m
      generalize pull c u.1 p = c' at r' v m
      have j := aux_eq_lem_7682 c c'
      have aux_sym_7167 := fun b u => (hB _ (m b)).2.2.2 u
      have d := det_lem_55 B (J := of fun b u => c.δ u (c'.t b)) aux_sym_7167
      have aux_sym_4350 := inv_mem' B j aux_sym_7167 ((hB _ d).2.2.1 (left_ne_zero_of_mul_eq_one ((aux_sym_9184.mul hy ⟨(hB _ d).1, rfl⟩ ⟨det_lem_55 (μ.O y).toSubring
        (J := of fun u j => c'.δ j (c.t u)) fun u j => (r'.2 j).2 _ (r.2 u).1, rfl⟩).2.symm.trans (by
          rw [← det_mul, j, det_one]; exact (aux_sym_9184.aux_sym_62 hy).2))))
      have dot : ∀ {s : aux_sym_3583 D.n μ.M} (a), (∀ i, s i ∈ μ.O y) → aux_sym_9184 μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) (((μ.val y ∘ s) ᵥ* Ξ) a) :=
        fun a h => aux_sym_9184.aux_sym_39 hy (fun i => aux_sym_9184.mul hy ⟨h i, rfl⟩ (aux_sym_9184.const hy _)) univ
      have aux_sym_8154 : ∀ u e a, aux_sym_9184 μ y (c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) ((R u * Ξ) e a) := fun u e a => hR ▸ dot a (aux_sym_7001 r u e)
      have h_step_29664 : ∀ b a, aux_sym_9184 μ y (c.δ a (c'.t b)) (T (aux_sym_4062 α) b a) := fun b a => ⟨(hB _ (aux_sym_7167 b a)).1, by
        have := (aux_sym_9184.aux_sym_39 hy (fun e => (aux_sym_8154 [] e a).mul hy ⟨(hB _ (aux_sym_7167 b e)).1, rfl⟩) univ).2
        simp only [aux_eq_lem_12431, List.foldr_nil, ← c.ch, e0, one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at this
        rw [← this, ← Matrix.one_mul (T _), ← e0, ← v, ← (dot a (aux_sym_7001 r' [] b)).2, aux_eq_lem_12431, List.foldr_nil]⟩
      have vS : S (aux_sym_4062 α) = of fun u j => μ.val y (c'.δ j (c.t u)) := left_inv_eq_right_inv st (Matrix.ext fun b a => by
        refine (aux_sym_9184.aux_sym_39 hy (fun u => (h_step_29664 b u).mul hy ⟨(hB _ (aux_sym_4350 u a)).1, rfl⟩) univ).2.symm.trans
          ((congrArg _ (congrFun (congrFun j b) a)).trans ?_)
        rw [one_apply, one_apply]; split_ifs; exacts [(aux_sym_9184.aux_sym_62 hy).2, (aux_sym_9184.aux_sym_256 hy).2])
      refine ⟨st, Matrix.ext fun b a => ?_⟩
      have sp : ∀ s ∈ Submodule.span B {s | ∃ u e, u.length < k ∧ s = c.row u e},
          ∃ z, aux_sym_9184 μ y (s ⬝ᵥ (algebraMap ℂ μ.M ∘ Ξᵀ a)) z ∧ l z = 0 := fun s h => by
        induction h using Submodule.span_induction with
        | mem s h =>
          obtain ⟨u, e, h, rfl⟩ := h
          exact ⟨_, aux_sym_8154 u e a, by simpa using congrFun (congrFun (ih _ h u.get) e) a⟩
        | zero => exact ⟨0, (congrArg (aux_sym_9184 μ y · _) (zero_dotProduct _)).mpr (aux_sym_9184.aux_sym_256 hy), map_zero l⟩
        | add s s' _ _ h h' =>
          obtain ⟨z, h1, h2⟩ := h; obtain ⟨z', h3, h4⟩ := h'
          exact ⟨_, (congrArg (aux_sym_9184 μ y · _) (add_dotProduct s s' _)).mpr (h1.add hy h3), by rw [map_add, h2, h4, add_zero]⟩
        | smul x s _ h =>
          obtain ⟨z, h1, h2⟩ := h
          exact ⟨_, (congrArg (aux_sym_9184 μ y · _) (smul_dotProduct x.1 s _)).mpr (aux_sym_9184.mul hy ⟨(hB _ x.2).1, rfl⟩ h1),
            by rw [l1 _ _ (hB _ x.2).2.1, h2, mul_zero]⟩
      obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := sp _ ((cn D K μ n c).2 n c' B (fun i => ⟨fun x h => (hB x h).2.2.2 i, fun j => ⟨aux_sym_7167 j i, aux_sym_4350 i j⟩⟩) k w b)
      have pm := fun u : Fin k → Fin n => B.prod_mem (t := univ) fun j _ => aux_sym_4350 (u j) (w j)
      have aux_sym_2634 := (aux_sym_7014.add hy (aux_sym_9184.aux_sym_39 hy (fun u : Fin k → Fin n => aux_sym_9184.aux_sym_39 hy (fun e => ((aux_sym_9184.aux_decl_100 hy (fun j =>
        ⟨(hB _ (aux_sym_4350 (u j) (w j))).1, rfl⟩) univ).mul hy (h_step_29664 b e)).mul hy (aux_sym_8154 (List.ofFn u) e a)) univ) univ)).2
      simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, of_apply, sub_add_cancel,
        (dot a (aux_sym_7001 r' _ b)).2, v] at aux_sym_2634
      have aux_sym_6784 := fun b a => (h_step_29664 b a).2 ▸ (hB _ (aux_sym_7167 b a)).2.1
      have aux_sym_7430 := fun u : Fin k → Fin n => (aux_sym_9184.aux_decl_100 hy (fun j => ⟨(hB _ (aux_sym_4350 (u j) (w j))).1, rfl⟩) univ).2 ▸ (hB _ (pm u)).2.1
      have := congrArg l aux_sym_2634
      simp only [of_apply] at aux_sym_7430
      rw [mul_apply] at this
      simp only [map_add, aux_sym_619, zero_add, map_sum, mul_comm _ (T (aux_sym_4062 α) _ a), mul_assoc, l1 _ _ (aux_sym_6784 _ _), l1 _ _ (aux_sym_7430 _)] at this
      simp only [aux_sym_5944, vS, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_apply (N := T _), mul_apply (M := T _), map_apply,
        of_apply, mul_sum, mul_comm _ (T (aux_sym_4062 α) _ a)]
      exact this)
    ((isClosed_eq (cS.matrix_mul aux_sym_10075) continuous_const).inter (isClosed_eq (continuous_const.matrix_mul aux_sym_10075)
      (continuous_finset_sum _ fun u _ => (continuous_finset_prod _ fun j _ => cS.matrix_elem _ _).smul
        (aux_sym_10075.matrix_mul continuous_const)))) (((el D).1 y cm).2.2 (Real.pi / k))
  have t : T (NormedSpace.exp (ad D.L ℝ ((Real.pi / k) • y))) = exp (-(Real.pi / k * I)) • 1 := by
    rw [← e0, ← Matrix.mul_smul]
    refine congrArg (R [] * ·) (ext_iff_mulVec.2 fun x : Fin n → ℂ => ?_)
    rw [← mulVec_mulVec, smul_mulVec]
    refine aux_sym_2962.AuxNs5446.aux_lem_30853 _ ?_
    rw [← complex_eq_lem_106, show aux_sym_135 ((Real.pi / k) • y) = (Real.pi / k : ℂ) • aux_sym_135 y from funext fun i => by simp [aux_sym_135], aux_sym_8511, smul_mulVec,
      mulVec_mulVec, show ad D.L ℂ (aux_sym_135 y) * Ξ = _ from e2, smul_mulVec, smul_smul, mul_neg]
  simp only [Set.mem_setOf_eq, t, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at g1 g2
  rw [(eq_inv_smul_iff₀ (exp_ne_zero _)).2 g1, sum_eq_single w (fun u _ e => by
    obtain ⟨j, e⟩ := Function.ne_iff.1 e
    rw [prod_eq_zero (mem_univ j) (by simp [e]), zero_smul]) (by simp), smul_comm] at g2
  have := smul_right_injective _ (exp_ne_zero _) g2
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_fin, ← exp_neg, neg_neg,
    ← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 aux_sym_5270.ne' : (k : ℂ) ≠ 0), exp_pi_mul_I, neg_smul, one_smul] at this
  exact Matrix.ext fun b a => CharZero.eq_neg_self_iff.1 (congrFun (congrFun (aux_sym_5944 ▸ this :) b) a)

theorem aux_lem_12350 (h : D.AuxNs199 D α) : ∃ d, AuxNs6498.aux_sym_10430 D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => (aux_sym_5026 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _)))
  have i := mul_nonsing_inv α u
  have aux_sym_9054 : ∀ (A : aux_sym_5046 D.n ℚ) (m : ℕ) i j, (((m * A.den : ℕ) : ℚ) * A i j).den = 1 := fun A m i j => by
    rw [← A.num_div_den i j, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 A.den_ne_zero)]
    exact_mod_cast Rat.den_intCast (m * A.num i j)
  refine ⟨α⁻¹.den * α.den, Nat.pos_of_ne_zero (mul_ne_zero α⁻¹.den_ne_zero α.den_ne_zero), h.2.2, α⁻¹, ⟨aux_sym_10576.aux_decl_130 h.2.2.1 i,
    fun y hy => ?_⟩, nonsing_inv_mul α u, i, fun p q => ⟨aux_sym_9054 _ _ _ _, mul_comm α.den _ ▸ aux_sym_9054 _ _ _ _⟩⟩
  obtain ⟨x, m, rfl⟩ := (matrix_subset_lem h).2 hy
  change aux_sym_4062 α⁻¹ *ᵥ aux_sym_4062 α *ᵥ x ∈ _
  rwa [mulVec_mulVec, ← aux_eq_lem_15563, nonsing_inv_mul α u, aux_eq_lem_4667, one_mulVec]
theorem aux_lem_360 {T : aux_sym_4702.aux_sym_6157} {A : Subgroup T.G} {x : T.X} {a : T.F} {z : ℂ} : Val A x a z → Val ⊥ x a z :=
  fun ⟨j, f, _, g, _, h⟩ => ⟨j, f, by rintro _ rfl; simp, g, by rintro _ rfl; simp, h⟩
variable {c} in
theorem eventually_nhds_lem_2 (r : c.aux_sym_8954 y) : ∀ᶠ x in 𝓝[D.X] y, c.aux_sym_8954 x := by
  have e := fun a h => ((μ.hom y r.1).2.2.2 a h).2.2.1
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun b => e _ (r.2 b).1,
    eventually_all.2 fun b => eventually_all.2 fun p => e _ ((r.2 b).2 _ ((μ.hom y r.1).2.1 p).1)] with x m h h'
  exact ⟨m, fun b => ⟨h b, fun a o => c.sp b a ▸ sum_mem fun p _ => mul_mem (h' b p) (mem_of_complex_lem_68 m o _)⟩⟩

theorem aux_sym_138 (va : auxDef_663) (aux_sym_7230 : auxDef_1437) (aux_sym_10368 : matrixSubringComplexDef) (pl : algHomComplexEventuallyDef_2) : auxDef_4220 := fun T D o m K μ ψ n a c x L aux_sym_3262 hc aux_sym_5923 aux_sym_3354 hL ι κ _ _ z f w b li e i => by
  have r := aux_sym_5923 x aux_sym_3354
  have aux_sym_6762 := fun i j => let ⟨_, h⟩ := (hL _).1 (f i j).2; ((aux_sym_3262.val _ _ _).1 (aux_lem_360 h)).1
  have ev : ∀ y, c.aux_sym_8954 y → (∀ i j, ψ (f i j) ∈ μ.O y) → ∀ i k, aux_sym_9184 μ y ((∑ j, ψ (f i j) • c.row (w j) (b j)) k)
      (∑ j, μ.val y (ψ (f i j)) * μ.val y (c.row (w j) (b j) k)) := fun y r h i k => by
    rw [Finset.sum_apply]; exact aux_sym_9184.aux_sym_39 r.1 (fun j => aux_sym_9184.mul r.1 ⟨h i j, rfl⟩ ⟨aux_sym_7001 r _ _ k, rfl⟩) univ
  refine pl D K μ _ (fun v h => by simp [sum_dotProduct, (aux_sym_7230 D K μ n c).1 v h]) _ r.1 (fun k => (ev _ r aux_sym_6762 i k).1) ?_
  filter_upwards [eventually_nhds_lem_2 r, eventually_all.2 fun i => eventually_all.2 fun j => ((μ.hom _ r.1).2.2.2 _ (aux_sym_6762 i j)).2.2.1]
    with y r h cm
  obtain ⟨x, rfl⟩ := o.im.1.ge r.1
  have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => aux_sym_3262.cm x cm g _ ((aux_sym_3262.val _ _ _).2 ⟨p, rfl⟩)
  obtain ⟨Ξ, G, g1, g2⟩ := aux_sym_10368 D K μ n c _ (ψ.range ⊓ (μ.O (o.pr x)).toSubring) cm r (by
    rintro _ ⟨⟨g, rfl⟩, p⟩
    exact ⟨p, al g p, fun s => ⟨⟨g⁻¹, map_inv₀ _ _⟩, ((μ.hom _ r.1).2.2.2 _ p).1 s⟩, fun i => ⟨⟨_, (hc i).2 g⟩, (r.2 i).2 _ p⟩⟩)
    fun α h s => by
      obtain ⟨g, rfl⟩ := (o.inj.2 α).2 (aux_lem_12350 h)
      obtain ⟨π, p, -⟩ := (va T).2.1 g
      obtain ⟨π', p1, p2⟩ := aux_sym_3262.pull g π p
      exact ⟨π', p1, fun b => ⟨⟨_, (p2 _).trans (congrArg π' (hc b).1)⟩, ((p1 _).2 _ r.1).1.2 (s.symm ▸ (r.2 b).1)⟩⟩
  have q : ∀ i s, ((μ.val (o.pr x) ∘ ∑ j, ψ (f i j) • c.row (w j) (b j)) ᵥ* Ξ) s =
      ∑ j, μ.val (o.pr x) (ψ (f i j)) * ((μ.val (o.pr x) ∘ c.row (w j) (b j)) ᵥ* Ξ) s := fun i s => by
    simp only [vecMul, dotProduct, Function.comp_apply, (ev _ r h i _).2, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [← g1, ← vecMul_vecMul, show _ ᵥ* Ξ = 0 from funext fun s => congrArg Subtype.val (Fintype.linearIndependent_iff.1 li
    (fun i => ⟨_, (congrArg (· ∈ aux_sym_4014) (q i s)).mpr (sum_mem fun j _ => mul_mem (mem_algebraicClosure_iff.2 (al _ (h i j)))
      (mem_algebraicClosure_iff.2 (g2 _ _ s)))⟩) ?_ i), zero_vecMul]
  have t : ∀ k, ∑ i, z i * μ.val (o.pr x) ((∑ j, ψ (f i j) • c.row (w j) (b j)) k) = 0 := fun k =>
    (aux_sym_9184.aux_sym_39 r.1 (fun i => aux_sym_9184.smul r.1 (z i) ⟨(ev _ r h i k).1, rfl⟩) univ).2.symm.trans
      ((congrArg _ ((Finset.sum_apply _ _ _).symm.trans (congrFun e k))).trans (aux_sym_9184.aux_sym_256 r.1).2)
  refine (sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_sum _ _ _)).trans (sum_comm.trans (sum_eq_zero fun k _ => ?_))
  simp only [← mul_assoc, ← sum_mul, Function.comp_apply, t, zero_mul]

end aux_sym_6671.aux_sym_7961.P
