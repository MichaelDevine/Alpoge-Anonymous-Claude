import Proofs.Convex.ConvexMatrixDet2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_10759
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def ev (T : aux_sym_3628 G) : AuxNs196 G ℂ →ₗ[ℂ] aux_sym_3628 G where
  toFun A := aux_sym_9036 T * A * aux_sym_1179 T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem aux_eq_lem_5767 (𝔩 : Lie G) (T : aux_sym_3628 G) : aux_sym_5617 𝔩 T = (aux_sym_13 𝔩).map (ev T) := by
  rw [aux_sym_13, Submodule.map_span, Set.image_image]; rfl

theorem aux_lem_3956 {𝔩 : Lie G} {A : AuxNs196 G ℚ} (h : A ∈ 𝔩) : toC A ∈ aux_sym_13 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem mem_of_submodule_complex_lem_7 {𝔩 : Lie G} {U : Submodule ℂ (AuxNs196 G ℂ)} {X : AuxNs196 G ℂ} (h : ∀ A ∈ 𝔩, X * toC A - toC A * X ∈ U)
    {Y : AuxNs196 G ℂ} (hY : Y ∈ aux_sym_13 𝔩) : X * Y - Y * X ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X))).2
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) hY

theorem mem_of_complex_lem_106 {𝔩 : Lie G} {A : AuxNs196 G ℚ} (hA : A ∈ 𝔩) {Y : AuxNs196 G ℂ} (hY : Y ∈ aux_sym_13 𝔩) :
    toC A * Y - Y * toC A ∈ aux_sym_13 𝔩 := mem_of_submodule_complex_lem_7 (fun B hB => by
  have e : toC (A * B - B * A) = toC A * toC B - toC B * toC A := by ext i j; simp [toC, mul_apply]
  exact e ▸ aux_lem_3956 (𝔩.lie_mem hA hB)) hY

theorem aux_mem_lem_2725 {𝔩 : Lie G} {A : AuxNs196 G ℚ} (h : toC A ∈ aux_sym_13 𝔩) : A ∈ 𝔩 := by
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have e : ∀ (z : ℂ) (B : AuxNs196 G ℚ), (z • toC B).map f = f z • B := fun z B => by
    ext i j
    show f (z * (B i j : ℂ)) = f z * B i j
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ Y ∈ aux_sym_13 𝔩, ∀ z : ℂ, (z • Y).map f ∈ 𝔩 := fun Y hY => by
    induction hY using Submodule.span_induction with
    | mem _ h => obtain ⟨B, hB, rfl⟩ := h; exact fun z => e z B ▸ 𝔩.smul_mem _ hB
    | zero => exact fun z => by rw [smul_zero, Matrix.map_zero _ (map_zero f)]; exact zero_mem _
    | add _ _ _ _ h1 h2 => exact fun z => by rw [smul_add, Matrix.map_add _ (map_add f)]; exact add_mem (h1 z) (h2 z)
    | smul a _ _ h1 => exact fun z => by rw [smul_smul]; exact h1 _
  have := key _ h 1
  rwa [e, show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, one_smul] at this

def aux_sym_297 (X A : AuxNs196 G ℂ) : AuxNs196 G ℂ :=
  I • (X * A - A * X) - (2 : ℂ)⁻¹ • (X * (X * A - A * X) - (X * A - A * X) * X)

theorem aux_mem_lem_2020 {𝔩 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (h : aux_sym_5787 𝔩 T) {Y : AuxNs196 (g + r) ℂ} (hY : Y ∈ aux_sym_13 𝔩) :
    aux_sym_297 (aux_sym_8744 T) Y ∈ aux_sym_13 𝔩 :=
  sub_mem (Submodule.smul_mem _ _ (mem_of_submodule_complex_lem_7 h.2.2 hY)) (Submodule.smul_mem _ _ (mem_of_submodule_complex_lem_7 h.2.2 (mem_of_submodule_complex_lem_7 h.2.2 hY)))

theorem aux_sym_288 {T : aux_sym_3628 G} {Q : Matrix (aux_sym_6975 G) (Fin G) ℂ} (h : (fromCols (aux_sym_1179 T) Q).det ≠ 0) {X : AuxNs196 G ℂ}
    (hX : X = fromCols (aux_sym_1179 T) Q * fromBlocks (I • 1) 0 0 (-I • 1) * (fromCols (aux_sym_1179 T) Q)⁻¹) :
    ∃ (U : Matrix (aux_sym_6975 G) (Fin G) ℂ) (V : Matrix (Fin G) (aux_sym_6975 G) ℂ), aux_sym_9036 T * U = 1 ∧ V * aux_sym_1179 T = 1 ∧
      ∀ A, aux_sym_297 X A = (4 : ℂ) • (U * ev T A * V) := by
  have h1 := mul_nonsing_inv _ h.isUnit
  have h2 := nonsing_inv_mul _ h.isUnit
  rw [← fromRows_toRows (fromCols (aux_sym_1179 T) Q)⁻¹] at h1 h2 hX
  generalize (fromCols (aux_sym_1179 T) Q)⁻¹.toRows₁ = V, (fromCols (aux_sym_1179 T) Q)⁻¹.toRows₂ = W at h1 h2 hX
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at h2
  rw [fromCols_mul_fromBlocks] at hX
  rw [fromCols_mul_fromRows] at h1 hX
  have h0 : aux_sym_9036 T * aux_sym_1179 T = 0 := by simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows]
  have h3 : aux_sym_9036 T * Q * W = aux_sym_9036 T := by
    simpa [Matrix.mul_add, ← Matrix.mul_assoc, h0] using congrArg (aux_sym_9036 T * ·) h1
  obtain ⟨Z, h4⟩ : ∃ Z : aux_sym_3628 G, aux_sym_9036 T * Q * Z = 1 := ⟨W * fromRows (1 : aux_sym_3628 G) (0 : aux_sym_3628 G), by
    rw [← Matrix.mul_assoc, h3]; simp [aux_sym_9036, fromCols_mul_fromRows]⟩
  have h5 : Z * aux_sym_9036 T = W := by
    rw [← h3, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul]
  refine ⟨Q * Z, V, by rw [← Matrix.mul_assoc, h4], h2.1, fun A => ?_⟩
  have aux_sym_10106 : Q * Z * ev T A * V = Q * W * A * (aux_sym_1179 T * V) := by
    rw [← h5]
    show _ * (aux_sym_9036 T * A * aux_sym_1179 T) * _ = _
    simp only [Matrix.mul_assoc]
  have h7 : aux_sym_1179 T * V * (aux_sym_1179 T * V) = aux_sym_1179 T * V := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h2.1, Matrix.one_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at hX
  rw [aux_sym_10106]
  rw [eq_sub_of_add_eq' h1] at hX ⊢
  generalize aux_sym_1179 T * V = P at hX h7 ⊢
  have h_step_21241 : ∀ B, P * (P * B) = P * B := fun B => by rw [← mul_assoc, h7]
  simp only [aux_sym_297, hX, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, h7, h_step_21241]
  match_scalars <;> (ring_nf; try simp only [I_sq]; try ring)

theorem aux_sym_10532 (R : Type) [Field R] (S : AuxNs4330 r R) : aux_sym_241 0 0 (0 : aux_sym_8656 g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [aux_sym_241, aux_sym_7739, aux_sym_7858]

theorem eq_of_complex_lem_934 (c : ℂ) (a : AuxNs196 g ℂ) (v : aux_sym_8656 g r ℂ) (s S : AuxNs4330 r ℂ) :
    aux_sym_241 c a v s * aux_sym_241 0 0 0 S = -c • aux_sym_241 0 0 0 S ∧ aux_sym_241 0 0 0 S * aux_sym_241 c a v s = c • aux_sym_241 0 0 0 S := by
  simp only [aux_sym_241, aux_sym_7739, reindex_apply, submatrix_mul_equiv]
  constructor <;> ext i j <;> obtain ⟨i | i | i, rfl⟩ := (aux_sym_7858 g r).surjective i <;>
    obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
    simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows]

theorem continuous_lem_85 {T : aux_sym_3628 (g + r)} (h : (aux_sym_7649 T).det ≠ 0) : ContinuousAt aux_sym_8744 T := by
  have h0 : ∀ a b, Continuous fun T : aux_sym_3628 (g + r) => aux_sym_1179 T a b := by
    rintro (a | a) b
    exacts [continuous_id.matrix_elem a b, continuous_const]
  have h1 : Continuous (aux_sym_7649 : aux_sym_3628 (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact h0 a b
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) b <;> simp only [aux_sym_7649, fromCols_apply_inr, of_apply,
        Fin.addCases_left, Fin.addCases_right]
      exacts [(h0 _ _).star, continuous_const]
  exact (h1.continuousAt.mul continuousAt_const).mul ((continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)).comp h1.continuousAt)

theorem aux_lem_17709 (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_9427 : auxDef_12317) : auxDef_2417 := by
  intro g r 𝔩 T h
  obtain ⟨D, Φ, Ξ, C⟩ := aux_sym_9427 g r 𝔩 T h
  obtain ⟨U, V, hU, hV, hp⟩ := aux_sym_288 (aux_sym_3185 g r T h.1).1 (X := aux_sym_8744 T) rfl
  refine ⟨⟨h.1, by simp⟩, fun T' h' => ⟨⟨h'.1, h.2.1, fun A hA => ?_⟩, Set.ext fun T'' => and_congr_right fun _ =>
    ⟨fun e => by simpa using add_mem e h'.2, fun e => by simpa using sub_mem e h'.2⟩, ?_⟩,
    fun T' h1 h2 => ⟨h1, ?_⟩, fun 𝔨 hk => ?_, fun S hS => aux_mem_lem_2725 ?_⟩
  · convert sub_mem (h.2.2 A hA) (mem_of_complex_lem_106 hA h'.2) using 1
    noncomm_ring
  · obtain ⟨w, hw, rfl⟩ := C.op.2.2.2.2.superset h'
    let f : (Fin (aux_sym_5355 𝔩 T) → ℂ) →ₗ[ℂ] aux_sym_3628 (g + r) := (fderiv ℂ (fun w i j => Φ w i j) w).toLinearMap
    have e : aux_sym_5617 𝔩 (Φ w) = LinearMap.range f :=
      Submodule.ext fun Δ => ((C.tan w hw).2 Δ).trans (exists_congr fun _ => eq_comm)
    show Module.finrank ℂ (aux_sym_5617 𝔩 (Φ w)) = _
    rw [e, LinearMap.finrank_range_of_inj (f := f) (C.tan w hw).1, Module.finrank_fin_fun]
  · exact (aux_sym_13 𝔩).closed_of_finiteDimensional.closure_subset
      (((continuous_lem_85 (aux_sym_3185 g r T' h1).1).sub continuousAt_const).continuousWithinAt.mem_closure h2 fun _ e => e.2)
  · have e1 : aux_sym_13 (𝔩 ⊓ 𝔨) = aux_sym_13 𝔩 ⊓ aux_sym_13 𝔨 := by rw [← sInf_pair, (aux_sym_8362 g r).1, iInf_pair]
    have e2 : aux_sym_5617 (𝔩 ⊓ 𝔨) T = aux_sym_5617 𝔩 T ⊓ aux_sym_5617 𝔨    T := by
      simp only [aux_eq_lem_5767, e1]
      refine le_antisymm (Submodule.map_inf_le               _) ?_
      rintro _ ⟨⟨a, ha, rfl⟩, b, hb, e⟩
      refine ⟨(4 : ℂ)⁻¹ • aux_sym_297 (aux_sym_8744 T) a, Submodule.smul_mem _ _ ⟨aux_mem_lem_2020 h ha, by rw [hp, ← e, ← hp]; exact aux_mem_lem_2020 hk hb⟩, ?_⟩
      rw [hp, inv_smul_smul₀ (by norm_num : (4               : ℂ) ≠ 0)]
      show aux_sym_9036 T * (_ : AuxNs196 (g + r) ℂ) * aux_sym_1179 T   = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,            hU, Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_one]
    refine ⟨⟨h.1, fun A hA => h.2.1 A hA.1, fun              A hA => e1.ge ⟨h.2.2 A hA.1, hk.2.2 A hA.2⟩⟩,
      Set.ext fun T' => ⟨fun a => ⟨⟨a.1, (e1.le              a.2).1⟩, a.1, (e1.le a.2).2⟩, fun a => ⟨a.1.1, e1.ge ⟨a.1.2, a.2.2⟩⟩⟩,
      e2, ?_, fun hn => ?_⟩
    · obtain ⟨W, a1, a2, -⟩ := C.sub 𝔨 hk
      rw [← a1, ← C.op.2.2.2.2]
      refine ⟨fun a => ?_, fun a => ?_⟩
      · rw [W.eq_top_of_nonempty_interior' ⟨0,               mem_interior.2 ⟨D, fun w hw => (a2 w hw).1 (a ⟨w, hw, rfl⟩), C.op.1,
          C.op.2.2.1⟩⟩, finrank_top, Module.finrank_fin_fun]
      · rintro _ ⟨w, hw, rfl⟩
        rw [a2 w hw, Submodule.eq_top_of_finrank_eq          (W.finrank_le.antisymm ((Module.finrank_fin_fun ℂ).trans_le a))]
        trivial
    · let 𝔪 : Lie (g + r) := { 𝔩.toSubmodule ⊔               𝔨.toSubmodule with
        lie_mem' := fun {x y} hx hy => by
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1  hx
          obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1  hy
          refine Submodule.mem_sup.2 ⟨_, add_mem             (add_mem (𝔩.lie_mem ha hc) ((𝔩.mem_normalizer_iff' d).1 (hn hd) a ha))
            ((𝔩.mem_normalizer_iff b).1 (hn hb)              c hc), _, 𝔨.lie_mem hb hd, ?_⟩
          rw [add_lie, lie_add, lie_add, add_assoc]          }
      have aux_sym_7858 : aux_sym_13 (𝔩 ⊔ 𝔨) = aux_sym_13 𝔩 ⊔ aux_sym_13 𝔨 := by
        refine le_antisymm (Submodule.span_le.2              ?_) (sup_le (Submodule.span_mono (Set.image_mono
          (le_sup_left : 𝔩 ≤ 𝔩 ⊔ 𝔨))) (Submodule.span_mono   (Set.image_mono (le_sup_right : 𝔨 ≤ 𝔩 ⊔ 𝔨))))
        rintro _ ⟨A, hA, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1    ((sup_le (fun _ => Submodule.mem_sup_left)
          (fun _ => Submodule.mem_sup_right) :               𝔩 ⊔ 𝔨 ≤ 𝔪) hA)
        exact Submodule.mem_sup.2 ⟨_, aux_lem_3956 ha,            _, aux_lem_3956 hb, by ext i j; simp [toC]⟩
      obtain ⟨𝔭, hP, -⟩ := (aux_sym_8362 g r).2.1
      refine ⟨⟨h.1, fun A hA => (hP A).1 ((sup_le            (fun B hB => (hP B).2 (h.2.1 B hB))
        (fun B hB => (hP B).2 (hk.2.1 B hB)) :               𝔩 ⊔ 𝔨 ≤ 𝔭) hA), fun A hA => ?_⟩, ?_⟩
      · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1      (aux_sym_7858.le (aux_lem_3956 hA))
        exact aux_sym_7858.ge (Submodule.mem_sup.2 ⟨_, mem_of_submodule_complex_lem_7    h.2.2 ha, _, mem_of_submodule_complex_lem_7 hk.2.2 hb, by rw [← e]; noncomm_ring⟩)
      · show Module.finrank ℂ (aux_sym_5617 _ T) + Module.finrank ℂ (aux_sym_5617 _ T) = _
        rw [e2, aux_eq_lem_5767, aux_sym_7858, Submodule.map_sup,         ← aux_eq_lem_5767, ← aux_eq_lem_5767]
        exact Submodule.finrank_sup_add_finrank_inf_eq       _ _
  · obtain ⟨a, ha, e⟩ := (aux_eq_lem_5767 𝔩 T).le hS
    have e1 : toC (aux_sym_241 0 0 (0 : aux_sym_8656 g r ℚ) S) = aux_sym_241 0 0 0 (aux_sym_267 (aux_sym_4062 S)) := by
      rw [aux_sym_10532, aux_sym_10532]
      ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [toC, aux_sym_267, aux_sym_4062]
    have e2 : ev T (aux_sym_241 0 0 0 (aux_sym_267 (aux_sym_4062 S))) = aux_sym_161 g (aux_sym_267 (aux_sym_4062 S)) := by
      show aux_sym_9036 T * (_ : AuxNs196 (g + r) ℂ) * aux_sym_1179 T = _
      simp [aux_sym_10532, aux_sym_9036, aux_sym_1179, aux_sym_161, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    have aux_sym_7858 := Submodule.smul_mem _ (4 : ℂ)⁻¹ (aux_mem_lem_2020 h ha)
    rw [hp, e, ← e2, ← hp, (aux_sym_3185 g r T h.1).2.2.1] at aux_sym_7858
    simp only [aux_sym_297, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, eq_of_complex_lem_934] at aux_sym_7858
    convert aux_sym_7858 using 1
    rw [e1]
    match_scalars
    ring_nf
    simp only [I_sq]
    ring

end aux_sym_2832.aux_sym_10759
