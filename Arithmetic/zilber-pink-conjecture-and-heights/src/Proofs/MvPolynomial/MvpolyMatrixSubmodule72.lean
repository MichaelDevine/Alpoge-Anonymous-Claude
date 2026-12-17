import Proofs.PowerSeries.PowerSeriesMatrixAlgHom2
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq22

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L Filter Topology aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.AuxStruct26
open aux_sym_7836 (AuxNs781 aux_sym_225 AuxNs34 aux_sym_3395)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}

section
variable {s : AuxStruct242} {E E' : aux_sym_2504 s D} {q : aux_sym_5046 s.s.N ℂ} {Z : aux_sym_3583 s.s.N ℂ} {y : aux_sym_3583 D.n ℝ}
theorem aux_lem_11706 (a : AuxNs30 s E 0 y) (b : AuxNs30 s (q * E) 0 y) : Lie.AuxNs120 s.H.L q ∧ AuxNs6441 s.H s.μ q := by
  obtain ⟨q', c, d, e⟩ := aux_eq_lem_7591 a b
  obtain ⟨-, ⟨S, h⟩, -⟩ := aux_sym_1498.1 a
  obtain rfl : q = q' := ext_iff_mulVec.2 fun z => by
    rw [← h.aux_sym_4847 z, mulVec_mulVec (S *ᵥ z), mulVec_mulVec (S *ᵥ z)]; exact congrArg (· *ᵥ _) e
  exact ⟨c, d⟩
theorem aux_lem_28338 {d α} (a : AuxNs30 s E Z y) (k : aux_sym_10430 D D d α) (e : E' * aux_decl_38 α = E) : AuxNs30 s E' Z (aux_sym_79 α y) :=
  aux_iff_lem_1267.1 (aux_lem_31210 (aux_iff_lem_1267.2 a) k ((Matrix.mul_assoc _ _ _).trans (congrArg _ e)))
theorem aux_lem_16643 (a : AuxNs30 s E Z y) (b : Lie.AuxNs120 s.H.L q) (f : AuxNs6441 s.H s.μ q) : AuxNs30 s (q * E) (q *ᵥ Z) y := by
  have := aux_lem_1256 (aux_iff_lem_1267.2 a) b f
  rwa [← Matrix.mul_assoc, show q * ex s.H (-Z) = ex s.H (q *ᵥ -Z) * q by
    simp only [ex, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, b.2, (SemiconjBy.pow_right (b.2 (-Z)) 2).eq, mul_one,
      one_mul], mulVec_neg, Matrix.mul_assoc, aux_iff_lem_1267] at this
end

theorem eq_of_mvpoly_complex_lem_2 (pd : AuxNs217) (aux_sym_8744 : auxDef_9101) (lp : aux_sym_7822) (aux_sym_4565 : auxDef_5371) (aux_sym_5655 : F.AuxNs5713) {d M α x x'} (b : aux_sym_10430 D D d α) (m : 0 < M) (h3 : 3 ∣ M)
    (aux_sym_4537 : x ∈ D.X) (h_step_22784 : x' ∈ D.X) (h : ∀ j (P : MvPolynomial (Fin (C.r M) × Fin (C.r M)) ℂ), P.IsHomogeneous j →
      (∀ z ∈ D.X, MvPolynomial.eval (fun a => C.θ M z a.1 * C.θ M (aux_sym_79 α z) a.2) P = 0) →
      MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P = 0) :
    ∃ γ ∈ D.aux_sym_5807 M, ∃ γ' ∈ D.aux_sym_5807 M, x' = aux_sym_47 γ' (aux_sym_79 α (aux_sym_47 γ x)) := by
  obtain ⟨D₂, ι, aux_sym_7211⟩ := pd D D
  obtain ⟨V, -, v1, v2⟩ := (aux_sym_5655 D ⊤ x).1 ⟨aux_sym_4537, fun _ _ _ _ => trivial, fun _ _ => aux_sym_4504.aux_lem_29828 _⟩
  obtain ⟨G, hG⟩ := (aux_sym_8744 D D D₂ ι aux_sym_7211).1 V α
  have aux_sym_7426 := ((aux_sym_8744 D D D₂ ι aux_sym_7211).2.2 V α G hG).2.1
  obtain ⟨T, t1, t2⟩ := (aux_sym_4565 D D D₂ ι aux_sym_7211 C C M V α G x (aux_sym_4062 α *ᵥ x) m h3 ⟨v1, b.2.1.2 x aux_sym_4537, fun a _ => ⟨fun a' _ =>
    (aux_eq_lem_1981 b.2.1 a a').symm, by rw [← eq_of_matrix_lem_481]; exact (aux_sym_10576.aux_sym_1028 (aux_eq_lem_6556 b.2.1) _ _).symm⟩⟩ hG).1.1
  have sg : ∀ x x', aux_sym_2838 ι (C.θ M) (C.θ M) (aux_sym_297 ι x x') = fun a => C.θ M x a.1 * C.θ M x' a.2 := fun x x' =>
    funext fun a => by simp only [aux_sym_2838, aux_eq_lem_9479, aux_eq_lem_11551]
  obtain ⟨γ, g1, z, aux_sym_7014, aux_sym_619⟩ := t2.ge (show aux_sym_297 ι x x' ∈ _ from ⟨(aux_sym_7211.2.1 x x').2 ⟨aux_sym_4537, h_step_22784⟩, fun _ u => by
    obtain ⟨j, P, aux_sym_7167, -, rfl⟩ := t1 u
    simp only [sg]
    refine h j P aux_sym_7167 fun z c => ?_
    rw [← sg]
    exact (t2.le ⟨1, one_mem _, _, ⟨(aux_sym_7211.2.1 _ _).2 ⟨c, b.2.1.2 _ c⟩, by
      rw [aux_lem_4899, aux_sym_7426]; exact ⟨(v2.ge ⟨c, aux_sym_4504.aux_lem_29828 _⟩).2, (mulVec_sub _ _ _).symm⟩⟩, (aux_sym_10665.P.aux_sym_324 _).symm⟩).2 _ u⟩)
  obtain ⟨γ₁, a1, γ₂, a2, a3⟩ := ((lp D D D₂ ι aux_sym_7211).1 M γ h3).1 g1
  obtain ⟨z₁, z₂, rfl⟩ := aux_eq_lem_12433 (e := ι) z
  rw [aux_sym_47, a3, aux_eq_lem_12761 _ Int.cast_zero, aux_eq_lem_9546, aux_lem_16450] at aux_sym_619
  have aux_sym_2634 := aux_sym_7014.2
  rw [aux_lem_4899, aux_sym_7426, mulVec_sub, sub_left_inj] at aux_sym_2634
  refine ⟨_, inv_mem a1, γ₂, a2, aux_sym_619.2.trans (congrArg (aux_sym_47 γ₂) ?_)⟩
  rw [show x = aux_sym_47 γ₁ z₁ from aux_sym_619.1, ← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel, aux_sym_10665.P.aux_sym_324]
  exact aux_sym_2634.2
theorem aux_sym_11025 (pd : AuxNs217) (aux_sym_8744 : auxDef_9101) (lp : aux_sym_7822) (aux_sym_4565 : auxDef_5371) (aux_sym_5655 : F.AuxNs5713) : auxDef_12295 := fun ln aux_sym_10648 aux_sym_4186 pos li D C g aux_sym_10991 => by
  obtain ⟨c₁, h, pos⟩ := pos D C g aux_sym_10991
  obtain ⟨c₂, -, li⟩ := li D C g aux_sym_10991
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have aux_sym_4537 := ((p2 _ _ (((p2 U h l).2 _ (aux_lem_13917 (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have h_step_22784 := ((p2 _ _ (((p2 U' h' l').2 _ (aux_lem_13917 (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := complex_eq_lem_348 (j := 1) s
  obtain ⟨Z', s', z⟩ := complex_eq_lem_348 (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)) z
  subst e1
  have aux_sym_6886 := (p2 U h l).1 M k y E a
  have aux_sym_7858 : h⁻¹ * E' * aux_decl_38 α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have aux_sym_755 : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := aux_lem_11706 (q := h'⁻¹ * h) (aux_lem_31210 aux_sym_6886 b aux_sym_7858) (by rw [aux_sym_755]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := exists_of_complex_lem_11 ln aux_sym_6886 s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : aux_sym_5109 e.toAuxStruct242 (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => aux_sym_79 α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (AuxNs30 e.toAuxStruct242 · · (aux_sym_79 α (w z))) aux_sym_755 (mulVec_smul _ z Z)).mp (aux_lem_16643 (aux_lem_28338 u b aux_sym_7858) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, aux_sym_1305, f1⟩ := (aux_sym_10648 D C p e.v k₀ M wt m.1 m.2.1).2.1 x aux_sym_4537
  obtain ⟨κ', f', h_step_9921, h_step_34432⟩ := (aux_sym_10648 D C p e.v k₀ M wt m.1 m.2.1).2.1 x' h_step_22784
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (h_step_34432 a)
  obtain ⟨v, aux_sym_6589⟩ := power_series_alg_hom_eq_lem_3 aux_sym_4186 e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [aux_sym_6589]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [aux_sym_6589]) r'
  refine eq_of_mvpoly_complex_lem_2 (C := C) pd aux_sym_8744 lp aux_sym_4565 aux_sym_5655 b m.1 m.2.1 aux_sym_4537 h_step_22784 fun j P aux_sym_7167 u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← aux_eq_lem_15152 aux_sym_7167]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (aux_sym_79 α (w z)) * C.θ M (aux_sym_79 α (w z)) a.2 /
    C.θ 3 (aux_sym_79 α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact aux_lem_9163 (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x aux_sym_4537)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero aux_sym_1305 (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero h_step_9921 (pow_ne_zero _ (s2' a).1.2.1))))

theorem aux_sym_472 (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (c2 : F.aux_sym_2246) {U y} (o : D.aux_sym_5787 U y) {γ} (g : γ ∈ D.aux_sym_5807 3)
    (e : aux_sym_47 γ '' D.aux_sym_179 U y = D.aux_sym_179 U y) : (∀ z ∈ D.aux_sym_5619 U, aux_sym_5088 γ *ᵥ z = z) ∧ ∀ a ∈ U, aux_sym_5088 γ *ᵥ a ∈ U := by
  obtain ⟨V, l, t, w⟩ := (aux_sym_5655 D U y).1 o
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := c2 D V y γ g t (w.symm ▸ e)
  refine ⟨fun z m => aux_sym_5555 z (aux_iff_lem_1823.2 fun x a => aux_iff_lem_1823.1 m x (l a)), fun z k => ?_⟩
  have q : aux_sym_4713 V ⊓ D.pp y = aux_sym_4713 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (aux_sym_2070.2 l)) (by
    rw [finrank_eq_lem_40 o, finrank_eq_lem_40 t.1]; exact Nat.mul_le_mul_left 2 ((aux_sym_5791 D U y o).2.1 V t.1 w.ge).1)
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := eq_zero_of_submodule_lem_9 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (aux_eq_zero_lem_1310 t.1 _ (aux_sym_7515 a) (aux_eq_zero_lem_1400 k)) j)) z
  have c := sub_mem k (l aux_sym_8407)
  rw [← add_sub_cancel b z, mulVec_add]
  generalize z - b = u at aux_sym_6691 c
  have n : ∀ x, (∀ r ∈ aux_sym_4713 V, ad D.L ℝ x *ᵥ r ∈ aux_sym_4713 V) → ad D.L ℝ x *ᵥ aux_sym_8218 u ∈ aux_sym_4713 U ⊓ D.pp y → ad D.L ℝ x *ᵥ aux_sym_8218 u = 0 :=
    fun x a m => aux_eq_zero_lem_1310 t.1 _ (q.ge m).1 fun r d => by rw [aux_eq_lem_8861, aux_eq_zero_lem_1400 aux_sym_6691 _ (a r d), neg_zero]
  have h := n y (aux_sym_10238 t.1.2.2) ⟨o.2.2 _ c, _, rfl⟩
  rw [aux_sym_5555 u (aux_iff_lem_1823.2 fun x a => (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 (t.2 ((⊥ : aux_sym_5898 D.n).comap (ad D.L ℚ u).mulVecLin)
    (fun a (m : _ = 0) b (m' : _ = 0) => (aux_sym_211 u a b).trans (by
      rw [show ad D.L ℚ u *ᵥ a = 0 from m, show ad D.L ℚ u *ᵥ b = 0 from m', aux_eq_zero_lem_1359]; simp)) (fun x ⟨a, v, e⟩ =>
        comap_iff_of_matrix_lem.2 (by
          rw [← aux_eq_lem_11692, aux_eq_lem_10312, n x (aux_lem_13239 t.1.2.1 x a) ⟨aux_lem_13239 o.2.1 x (aux_sym_2070.2 l a) _ (aux_sym_7515 c), ad D.L ℝ v *ᵥ aux_sym_8218 u, by
            rw [← e, mulVecLin_apply, mulVecLin_apply, aux_sym_211, h, mulVec_zero, add_zero]⟩, neg_zero]
          exact zero_mem _)) a)))]
  exact add_mem (l (aux_sym_5336.le ⟨b, aux_sym_8407, rfl⟩)) c
theorem aux_sym_56 {α : Type} {T : Set α} (f : T.Finite) (R : ℕ → α → Prop) (h3 : AuxNs34 p 3) (h : ∀ M, AuxNs34 p M → ∃ a ∈ T, R M a) :
    ∃ a, ∀ M, AuxNs34 p M → ∃ M', AuxNs34 p M' ∧ M ∣ M' ∧ R M' a := by
  by_contra! c
  choose M m k using c
  have l : AuxNs34 p (3 * ∏ a ∈ f.toFinset, M a) := ⟨mul_pos three_pos (Finset.prod_pos fun a _ => (m a).1), dvd_mul_right _ _,
    h3.2.2.mul_left (Nat.Coprime.prod_left fun a _ => (m a).2.2)⟩
  obtain ⟨a, t, r⟩ := h _ l
  exact k a _ l ((Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 t)).mul_left _) r
theorem aux_sym_3086 {j M M' : ℕ} {k : aux_sym_5046 D.n (aux_sym_1633 p)} (h : M ∣ M') : aux_sym_4240 D j M' k ⊆ aux_sym_4240 D j M k := fun _ a =>
  ⟨a.1, aux_sym_2605.2 fun q => (aux_sym_2605.1 a.2 q).mono (aux_sym_7175 q h)⟩
theorem aux_lem_29360 (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (c2 : F.aux_sym_2246) (aux_sym_3939 : F.compactDef_3) : primeDef_134 := by
  intro D p _ U t y j z k hk h3 G h
  have o := aux_lem_4423 G.1
  have aux_sym_2187 : AuxNs34 p 3 := ⟨three_pos, dvd_rfl, aux_sym_10146 h3⟩
  obtain ⟨T, hT⟩ := (aux_lem_28755 D (p ^ j) 3 three_pos).1
  obtain ⟨⟨β, Y⟩, r⟩ := aux_sym_56 ((T.finite_toSet.sep fun β => aux_sym_79 β z ∈ D.X).biUnion fun β b => ((aux_sym_3939 D U y o).1 {aux_sym_79 β z}
    (Set.singleton_subset_iff.2 b.2) isCompact_singleton).image (Prod.mk β)) (fun M a => ∃ x ∈ D.aux_sym_179 U y, ∃ β ∈ aux_sym_4240 D j M k,
      z = aux_sym_79 β x ∧ ∃ δ ∈ D.aux_sym_5807 3, β * (aux_sym_5088 δ * a.1) = 1 ∧ aux_sym_47 δ⁻¹ '' D.aux_sym_179 U y = a.2) aux_sym_2187 fun M m => by
    obtain ⟨x, a, β, b, rfl⟩ := h M m
    obtain ⟨β', b', δ, d, e⟩ := hT _ (aux_lem_33225 b.1)
    have u : aux_sym_47 δ⁻¹ x = aux_sym_79 β' (aux_sym_79 β x) := by
      rw [← aux_sym_10665.P.aux_sym_324 (aux_sym_79 β' _), ← inv_mul_cancel δ, aux_sym_10665.P.aux_sym_10662, ← aux_eq_lem_2869 δ, ← aux_lem_12298, ← e, ← aux_lem_12298, aux_eq_lem_14076 b.1, aux_lem_7875]
    have i := (aux_iff_lem_611.1 (inv_mem d)).1
    exact ⟨(β', _), Set.mem_biUnion (x := β') ⟨b', u ▸ aux_sym_10665.P.aux_sym_9938 i a.1⟩ ⟨_, ⟨⟨_, i, rfl⟩, _, ⟨x, a, u⟩, rfl⟩, rfl⟩,
      x, a, β, b, rfl, δ, d, e ▸ aux_eq_lem_8832 b.1, rfl⟩
  obtain ⟨M₀, -, m0, x, a, β₀, b, e, δ₀, d, u, v⟩ := r 3 aux_sym_2187
  have : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ w ∈ D.aux_sym_5807 3, aux_sym_47 w '' D.aux_sym_179 U y = D.aux_sym_179 U y ∧ ∃ β ∈ aux_sym_4240 D j M k, β * aux_sym_5088 w = β₀ :=
    fun M m c => by
      obtain ⟨M', -, m', -, -, β₁, b', -, δ, d', u', v'⟩ := r (3 * M) ⟨by omega, dvd_mul_right _ _, aux_sym_2187.2.2.mul_left c⟩
      refine ⟨δ * δ₀⁻¹, mul_mem d' (inv_mem d), ?_, β₁, aux_sym_3086 ((dvd_mul_left _ _).trans m') b',
        (IsUnit.of_mul_eq_one_right _ u).mul_right_cancel ?_⟩
      · simpa only [Set.image_image, ← aux_sym_10665.P.aux_sym_10662, mul_inv_cancel, aux_sym_10665.P.aux_sym_324, Set.image_id'] using
          congrArg (aux_sym_47 δ '' ·) (v.trans v'.symm)
      · rw [u, mul_assoc, ← mul_assoc (aux_sym_5088 _), ← aux_lem_23664, inv_mul_cancel_right, u']
  choose! w aux_sym_3055 aux_sym_2416 β₁ aux_sym_9490 aux_sym_4648 using this
  refine ⟨x, a, w, β₀, aux_sym_3086 m0 b, e, fun M m c => aux_sym_2605.2 fun q => ?_, fun M m => ?_⟩
  · have := ((aux_lem_8454 (norm_nonneg _)).aux_sym_828 (aux_sym_2605.1 (aux_sym_9490 M m c).2 q).symm (norm_nonneg _) (K.aux_lem_12701 (aux_lem_17792 h3 hk))
      (aux_lem_9608 aux_decl_168 (aux_sym_9490 M m c).1)).mul (aux_lem_24390 (w M)) (norm_nonneg _) one_pos.le
    rwa [mul_one, aux_eq_lem_16587 h3 hk.1, sub_mul, one_mul, mul_assoc, ← aux_eq_lem_7517, aux_sym_4648 M m c] at this
  obtain ⟨s1, s2⟩ := aux_sym_472 aux_sym_5791 aux_sym_5655 c2 o (aux_sym_3055 M m.1 m.2.2) (aux_sym_2416 M m.1 m.2.2)
  exact ⟨⟨aux_sym_3055 M m.1 m.2.2, funext fun i => Int.cast_injective (α := ℚ) (((Int.castRingHom ℚ).map_mulVec _ t i).trans
    (congrFun (s1 (aux_sym_7755 t) (aux_iff_lem_1823.2 fun a b => by rw [aux_eq_lem_10312, G.2.2.1 a b, neg_zero])) i)), s2⟩, _, aux_sym_9490 M m.1 m.2.2, by
      rw [← aux_eq_lem_2869, ← aux_lem_12298, aux_sym_4648 M m.1 m.2.2, e]⟩

end aux_sym_6671.aux_sym_5162.Q
