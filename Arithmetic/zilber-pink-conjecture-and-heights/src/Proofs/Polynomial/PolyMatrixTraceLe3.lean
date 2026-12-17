import Proofs.Polynomial.PolyMatrixTraceEq4
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs1657
open Matrix Filter Topology aux_sym_6671.L Polynomial
variable {D : AuxStruct54} {K : Type} [CommRing K] {g h p r r' η : aux_sym_5046 D.n K}

theorem nhds_list_le_lem_2 {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M] (m : ℕ) : ∀ O₁ ∈ 𝓝 (1 : M), ∃ O ∈ 𝓝 (1 : M),
    ∀ w : List M, (∀ x ∈ w, x ∈ O) → w.length ≤ m → w.prod ∈ O₁ := by
  induction m with
  | zero => exact fun O h => ⟨O, h, fun w _ l => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 l)]; exact mem_of_mem_nhds h⟩
  | succ m ih =>
    intro O₁ h
    obtain ⟨V, v1, v2⟩ := exists_nhds_one_split h
    obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := ih V v1
    refine ⟨V ∩ O, inter_mem v1 aux_sym_9003, fun w a l => ?_⟩
    cases w with
    | nil => exact mem_of_mem_nhds h
    | cons x w => exact v2 _ (a x List.mem_cons_self).1 _ (aux_sym_6212 w (fun y hy => (a y (List.mem_cons_of_mem _ hy)).2) (Nat.le_of_succ_le_succ l))
theorem aux_sym_4070 (a : aux_sym_5046 D.n ℝ) : Tendsto (fun b => a * b) (𝓝 1) (𝓝 a) := (continuous_const.mul continuous_id).tendsto' 1 _ (mul_one _)
theorem aux_lem_14198 (a : N.AuxNs120 D g) : IsUnit g := (isUnit_iff_isUnit_det _).2 a.1
theorem aux_lem_16729 (a : N.AuxNs120 D g) (b : N.AuxNs120 D h) : N.AuxNs120 D (g * h) := ⟨by rw [det_mul]; exact a.1.mul b.1, aux_sym_10576.mul a.2 b.2⟩
theorem aux_lem_19507 (a : N.AuxNs120 D g) : N.AuxNs120 D g⁻¹ := ⟨isUnit_nonsing_inv_det _ a.1, fun x => (aux_lem_14198 a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, a.2, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec,
    mul_nonsing_inv_cancel_right _ _ a.1])⟩
theorem aux_lem_13236 (a : N.AuxNs120 D g) (e : g * p = p * g) : g⁻¹ * p = p * g⁻¹ := (aux_lem_14198 a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, e, mul_nonsing_inv_cancel_right _ _ a.1])
theorem aux_lem_20448 {S : Type} [CommRing S] (f : K →+* S) (a : N.AuxNs120 D g) : N.AuxNs120 D (f.mapMatrix g) :=
  ⟨(isUnit_iff_isUnit_det _).1 ((aux_lem_14198 a).map _), top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ aux_sym_5248 D.L S)
    (LinearMap.mulRight S _ ∘ₗ aux_sym_5248 D.L S ∘ₗ mulVecLin _)) f fun x => by
      show f.mapMatrix g * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix g *ᵥ (f ∘ x)) * f.mapMatrix g
      rw [aux_eq_lem_2050, ← aux_eq_lem_10227, ← aux_eq_lem_10227, ← map_mul, a.2, map_mul]⟩
theorem aux_lem_7079 (el : nhdsNormExpDef) {g : aux_sym_5046 D.n ℚ} (a : aux_sym_9710 D g) : N.AuxNs120 D g := ⟨Ne.isUnit fun z => ((el D).2.1 g a).2.1.1.1.ne_zero
  (((Rat.castHom ℝ).map_det g).symm.trans (by rw [z, map_zero])), a.1.2.2.1⟩
variable [Algebra ℚ K] {α : aux_sym_5046 D.n ℚ} {x : aux_sym_3583 D.n ℚ} {x' : aux_sym_3583 D.n K}
theorem aeval_eq_of_poly_lem_39 (h0 : η * p = p * η) (pp : p * p = p) (c : p * r = r * p) (c' : p * r' = r' * p) (h : η * (p * r) = p * r' * η) (P : ℚ[X]) :
    η * (p * aeval r P) = p * aeval r' P * η := aux_sym_5331 (LinearMap.mulLeft K η) (LinearMap.mulRight K η) (fun m => by
  have k : ∀ {r : aux_sym_5046 D.n K} d, p * r = r * p → p * (r * d) = p * r * (p * d) := fun d c => by
    rw [← mul_assoc (p * _), mul_assoc p _ p, ← c, ← mul_assoc p p, pp, mul_assoc]
  show η * _ = _ * η
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, h0]
  | succ m ih => rw [pow_succ', pow_succ', k _ c, k _ c', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc]) P
def aux_sym_995 (p : aux_sym_5046 D.n K) (α : aux_sym_5046 D.n ℚ) (x : aux_sym_3583 D.n ℚ) (r : aux_sym_5046 D.n K) (x' : aux_sym_3583 D.n K) : Prop := ∀ P : ℚ[X],
  (α = aeval (ad D.L ℚ x) P → r = p * aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = aeval α P → p * ad D.L K x' = p * aeval r P)
theorem aux_sym_995.conj (ce : aux_sym_9224 p) (a : N.AuxNs120 D η) (h0 : η * p = p * η) (c : p * r = r * p) (c' : p * r' = r' * p) (e : r' * η = η * r)
    (h : aux_sym_995 p α x r x') : aux_sym_995 p α x r' (η *ᵥ x') := fun P =>
  have k : η * (p * ad D.L K x') = p * ad D.L K (η *ᵥ x') * η := by rw [← mul_assoc, h0, mul_assoc, a.2, mul_assoc]
  ⟨fun q => (aux_lem_14198 a).mul_right_cancel (by
    rw [e, (h P).1 q, aeval_eq_of_poly_lem_39 h0 ce.id (ce.aux_sym_1126 (aux_sym_7747 _)) (ce.aux_sym_1126 (aux_sym_7747 _)) k]), fun q => (aux_lem_14198 a).mul_right_cancel (by
    rw [← k, (h P).2 q, aeval_eq_of_poly_lem_39 h0 ce.id c c' (by rw [← mul_assoc, h0, mul_assoc, ← e, mul_assoc])])⟩
theorem aux_sym_995.self (ce : aux_sym_9224 p) (c : p * aux_sym_3042 K α = aux_sym_3042 K α * p) : aux_sym_995 p α x (p * aux_sym_3042 K α) (algebraMap ℚ K ∘ x) := fun P =>
  ⟨fun q => by rw [← aux_sym_4224, aeval_algHom_apply, ← q], fun q => by
    have := aeval_eq_of_poly_lem_39 (η := 1) (r' := p * aux_sym_3042 K α) (by simp) ce.id c (by rw [mul_assoc, ← c]) (by
      rw [one_mul, mul_one, ← mul_assoc, ce.id]) P
    rwa [one_mul, mul_one, aeval_algHom_apply, ← q, aux_sym_4224] at this⟩

theorem aux_sym_6162 (el : nhdsNormExpDef) (aux_sym_8248 : algHomDef_153) (fx : auxDef_10392) {F : Type} [Field F] [Algebra ℚ F] [Algebra F K] {π : aux_sym_5046 D.n F} {V c U}
    (t : D.AuxNs458 V D.y₀) (s : D.aux_sym_179 V D.y₀ = D.X) (ce : aux_sym_9224 π)
    (aux_sym_5923 : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (V : Set (aux_sym_3583 D.n ℚ)))) (cm : D.aux_sym_3590 c) (hU : U ∈ 𝓝[D.X] c)
    (hp : p = π.map (algebraMap F K)) (gp : ∀ g, aux_sym_9710 D g → aux_sym_3042 K g * p = p * aux_sym_3042 K g) (ℰ : Set (aux_sym_5046 D.n F))
    (nd : ∀ b ∈ Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x)), (∀ ε ∈ ℰ, ∀ b' ∈ Algebra.adjoin F
      (Set.range fun x => ad D.L F (π *ᵥ x)), (ε * π * b' * b).trace = 0) → π * b = 0) (ρ : aux_sym_5046 D.n ℚ → aux_sym_5046 D.n K)
    (h : ∀ g, aux_sym_9710 D g → aux_sym_4062 g *ᵥ c ∈ U → N.AuxNs120 D (ρ g) ∧ ρ g * p = p * ρ g ∧
      (∀ g', aux_sym_9710 D g' → aux_sym_4062 g' *ᵥ c ∈ U → aux_sym_4062 (g * g') *ᵥ c ∈ U → ρ (g * g') * p = ρ g * ρ g' * p) ∧ ∀ q ∈ U, aux_sym_4062 g *ᵥ q = q →
        (∀ ε ∈ ℰ, (ε.map (algebraMap F K) * (ρ g * p)).trace = algebraMap F K (ε * π * aux_sym_3042 F g).trace) ∧
        ∀ x, aux_sym_10005 D g q x → ∃ x', aux_sym_995 p g x (p * ρ g) x') :
    ∃ u, N.AuxNs120 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, aux_sym_9710 D g → U ∈ 𝓝[D.X] (aux_sym_4062 g *ᵥ c) → ρ g * u * p = u * aux_sym_3042 K g * p := by
  subst hp
  have T := aux_sym_8248 D V F K π t s ce.id (fun x => ⟨ce.l x, ce.r x, aux_sym_5923 x⟩) c cm.1
  have aux_sym_1123 := ce.map (algebraMap F K)
  set p := π.map (algebraMap F K)
  have pp : p * p = p := aux_sym_1123.id
  have aux_sym_5026 : ∀ g, aux_sym_9710 D g → aux_sym_10665.aux_sym_4497 D (aux_sym_4062 g) := fun g a => ((el D).2.1 g a).2.1
  have aux_sym_7426 : ∀ {g g'}, aux_sym_9710 D g → aux_sym_9710 D g' → aux_sym_9710 D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have g1 : aux_sym_9710 D 1 := by
    have := (el D).2.2.1 1 (one_mem _)
    rwa [show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from aux_eq_lem_9070] at this
  have nb : ∀ a : aux_sym_5046 D.n ℝ, U ∈ 𝓝[D.X] (a *ᵥ c) → ∀ᶠ b in 𝓝 a, b *ᵥ c ∈ D.X → b *ᵥ c ∈ U := fun a m =>
    ((continuous_id.matrix_mulVec continuous_const).tendsto a).eventually (eventually_nhdsWithin_iff.1 m)
  obtain ⟨_, -, f⟩ := fx D c cm.1 1 fun e => by
    have := congrArg Complex.im e
    rw [Complex.exp_ofReal_mul_I_im] at this
    exact (_root_.Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' this
  obtain ⟨_, d1, δ, ⟨x₀, m₀, d2, d3, aux_sym_5663⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 c cm).2.2 1) _ (f U hU).eventually_nhds
  obtain ⟨O, aux_sym_9003, aux_sym_6212⟩ := nhds_list_le_lem_2 (3 * D.n ^ 2 + 1) _ (((aux_sym_4070 (aux_sym_4062 δ)).eventually
    (d1.and (nb _ (d3.symm ▸ hU)))).and (nb 1 ((one_mulVec c).symm ▸ hU)))
  have h_step_24890 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have W : ∀ w : List (aux_sym_5046 D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, aux_sym_10005 D α y x) ∧ aux_sym_4062 α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 → aux_sym_9710 D w.prod ∧
      aux_sym_4062 w.prod *ᵥ c ∈ U ∧ aux_sym_4062 (δ * w.prod) *ᵥ c ∈ U ∧ ∃ q ∈ U, aux_sym_4062 (δ * w.prod) *ᵥ q = q := fun w a l => by
    have b : aux_sym_9710 D w.prod := List.prod_induction (aux_sym_9710 D) (fun _ _ => aux_sym_7426) g1 fun α m => (a α m).1.elim fun _ k => k.2.elim fun _ k => k.1
    have := aux_sym_6212 (w.map aux_sym_4062) (List.forall_mem_map.2 fun α m => (a α m).2) (by rwa [List.length_map])
    rw [show (w.map aux_sym_4062).prod = aux_sym_4062 w.prod from (map_list_prod (Rat.castHom ℝ).mapMatrix w).symm, Set.mem_setOf_eq, ← aux_eq_lem_15563] at this
    exact ⟨b, this.2 ((aux_sym_5026 _ b).2 c cm.1), this.1.2 ((aux_sym_5026 _ (aux_sym_7426 d2 b)).2 c cm.1),
      (this.1.1 (aux_sym_5026 _ (aux_sym_7426 d2 b)).1).imp fun _ k => ⟨k.1, k.2.1⟩⟩
  have aux_sym_4170 : ∀ α, (∃ y ∈ U, ∃ x, aux_sym_10005 D α y x) ∧ aux_sym_4062 α ∈ O → aux_sym_9710 D α ∧ aux_sym_4062 α *ᵥ c ∈ U := fun α a => by
    have := W [α] (by simpa using a) (Nat.le_add_left _ _)
    rw [List.prod_singleton] at this
    exact ⟨this.1, this.2.1⟩
  have aux_sym_10278 : ∀ w : List (aux_sym_5046 D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, aux_sym_10005 D α y x) ∧ aux_sym_4062 α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 →
      p * (w.map fun α => p * ρ α).prod = ρ w.prod * p := fun w => by
    induction w with
    | nil =>
      intro a l
      have k := (W [] a l).2.1
      have := (h 1 g1 k).2.2.1 1 g1 k ((mul_one (1 : aux_sym_5046 D.n ℚ)).symm ▸ k)
      rw [mul_one, mul_assoc] at this
      exact (mul_one p).trans ((aux_lem_14198 (h 1 g1 k).1).mul_left_cancel this)
    | cons α w ih =>
      intro a l
      have a' := fun y hy => a y (List.mem_cons_of_mem _ hy)
      have l' := Nat.le_of_succ_le l
      obtain ⟨b, b'⟩ := aux_sym_4170 α (a α List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, List.prod_cons, (h α b b').2.2.1 _ (W w a' l').1 (W w a' l').2.1 (W _ a l).2.1,
        ← mul_assoc, ← mul_assoc, pp, ← (h α b b').2.1, mul_assoc, ih a' l', mul_assoc]
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4⟩ := (T U hU O aux_sym_9003).2 ℰ δ (ρ δ) (fun α => p * ρ α) (aux_lem_14198 (aux_lem_7079 el d2))
    (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (((el D).2.2.2.2 V t s c cm.1).1 m₀))) aux_sym_5663) nd
    (fun α a y hy x e => ((h α (aux_sym_4170 α a).1 (aux_sym_4170 α a).2).2.2.2 y hy e.2.2.1).2 x e) fun ε m w a l => by
      obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, q, aux_sym_9087, aux_sym_7089⟩ := W w a (l.trans (Nat.le_succ _))
      rw [mul_assoc, aux_sym_10278 w a (l.trans (Nat.le_succ _)), mul_assoc, ← mul_assoc (ρ δ), ← (h δ d2 (d3.symm ▸ h_step_24890)).2.2.1 _ aux_sym_8407 aux_sym_6691 aux_sym_5404]
      exact ((h _ (aux_sym_7426 d2 aux_sym_8407) aux_sym_5404).2.2.2 q aux_sym_9087 aux_sym_7089).1 ε m
  refine ⟨u, u1, aux_sym_8753, aux_sym_10939, fun g a m => ?_⟩
  have h_step_22266 := mem_of_mem_nhdsWithin ((aux_sym_5026 g a).2 c cm.1) m
  obtain ⟨r1, r2, aux_sym_1252, -⟩ := h g a h_step_22266
  have aux_sym_4870 := aux_lem_7079 el a
  have v := aux_lem_16729 u1 (aux_lem_20448 (algebraMap ℚ K) aux_sym_4870)
  change N.AuxNs120 D (u * aux_sym_3042 K g) at v
  have vp : u * aux_sym_3042 K g * p = p * (u * aux_sym_3042 K g) := by rw [mul_assoc, gp g a, ← mul_assoc, aux_sym_8753, mul_assoc]
  have := (T (U ∩ (aux_sym_4062 g).mulVec ⁻¹' U) (inter_mem hU (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (aux_sym_5026 g a).2) m)) _ (inter_mem aux_sym_9003 ((((aux_sym_4070 (aux_sym_4062 g)).mul_const (aux_sym_4062 g⁻¹)).eventually (p := (· ∈ O)) (by
        rwa [← aux_eq_lem_15563, mul_nonsing_inv _ aux_sym_4870.1, aux_eq_lem_4667])).and ((aux_sym_4070 (aux_sym_4062 g)).eventually (nb _ m))))).1 ((u * aux_sym_3042 K g)⁻¹ * (ρ g * u))
    (aux_lem_16729 (aux_lem_19507 v) (aux_lem_16729 r1 u1)) (fun α ⟨⟨y, ⟨aux_sym_2778, y2⟩, x, e⟩, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ => (aux_lem_14198 v).mul_left_cancel (by
      have m1 : (∃ y ∈ U, ∃ x, aux_sym_10005 D α y x) ∧ aux_sym_4062 α ∈ O := ⟨⟨y, aux_sym_2778, x, e⟩, aux_sym_5336⟩
      have aux_sym_1112 : (∃ y ∈ U, ∃ x, aux_sym_10005 D (g * α * g⁻¹) y x) ∧ aux_sym_4062 (g * α * g⁻¹) ∈ O :=
        ⟨⟨_, y2, _, ((el D).2.1 g a).2.2.2 α y x e⟩, by rwa [aux_eq_lem_15563, aux_eq_lem_15563]⟩
      have e0 := nonsing_inv_mul_cancel_right g (g * α) aux_sym_4870.1
      rw [← aux_eq_lem_15563] at aux_sym_3657
      replace aux_sym_3657 := aux_sym_3657 ((aux_sym_5026 _ (aux_sym_7426 a e.1)).2 c cm.1)
      have e1 : p * ρ α * u = u * p * aux_sym_3042 K α := u4 α m1
      have e2 : p * ρ (g * α * g⁻¹) * u = u * p * aux_sym_3042 K (g * α * g⁻¹) := u4 _ aux_sym_1112
      obtain ⟨-, s2, aux_sym_7098, -⟩ := h _ (aux_sym_4170 _ aux_sym_1112).1 (aux_sym_4170 _ aux_sym_1112).2
      have aux_sym_7858 := aux_sym_7098 g a h_step_22266 (e0.symm ▸ aux_sym_3657)
      rw [e0, aux_sym_1252 α e.1 (aux_sym_4170 α m1).2 aux_sym_3657] at aux_sym_7858
      have aux_sym_755 : u * aux_sym_3042 K g * (p * aux_sym_3042 K α) = p * ρ (g * α * g⁻¹) * (u * aux_sym_3042 K g) := by
        rw [← mul_assoc _ u, e2, mul_assoc (u * p), ← map_mul, e0, map_mul, ← mul_assoc, mul_assoc u, gp g a, ← mul_assoc, mul_assoc]
      show _ * (_ * (p * aux_sym_3042 K α)) = _ * (p * aux_sym_3042 K α * _)
      rw [mul_assoc (_⁻¹), mul_nonsing_inv_cancel_left _ _ v.1, ← mul_assoc (u * aux_sym_3042 K g), aux_sym_755, mul_assoc (p * _),
        mul_nonsing_inv_cancel_left _ _ v.1, mul_assoc, ← mul_assoc u, ← e1, ← s2, ← (h α e.1 (aux_sym_4170 α m1).2).2.1, ← mul_assoc,
        ← mul_assoc, aux_sym_7858, mul_assoc _ (ρ g) p, r2]
      simp only [mul_assoc])) (by
      rw [mul_assoc, mul_assoc, aux_sym_8753, ← mul_assoc (ρ g), r2, mul_assoc, ← mul_assoc, aux_lem_13236 v vp, mul_assoc])
  rw [← this, ← mul_assoc (u * aux_sym_3042 K g), mul_nonsing_inv_cancel_left _ _ v.1, this]

end aux_sym_6671.aux_sym_2962.AuxNs1657
