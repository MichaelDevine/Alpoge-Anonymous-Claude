import Proofs.Matrix.MatrixDetTrace35
import Proofs.Topology.SubgroupComplexTendstoDefs
import Proofs.Matrix.MatrixDetRingHom33
import Proofs.Matrix.MatrixDetTraceEq42
import Proofs.Matrix.MatrixSubgroupComplex18
set_option autoImplicit false
namespace aux_sym_2281.MatrixSubgroupNs4
open Matrix Complex Set Filter AuxNs383 AuxNs383.AuxNs4960 AuxNs383.aux_sym_4958 AuxNs383.aux_sym_5538 AuxNs383.AuxNs6120
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 aux_sym_108 aux_sym_5808 aux_sym_822 aux_sym_9137 toR aux_sym_345)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → aux_sym_3628 g → aux_sym_3628 g} {j : G → aux_sym_3628 g → ℂ} {ν : aux_sym_3628 g → ℝ} {τ : aux_sym_3628 g}

theorem aux_sym_95 (τ : aux_sym_3628 g) : 1 ≤ aux_decl_268 τ := le_add_of_nonneg_right (trace_le_lem_3 _)
theorem aux_le_lem_7679 (τ : aux_sym_3628 g) (p q : aux_sym_6975 g) : |aux_sym_822 τ p q| ≤ aux_decl_268 τ := by
  have := Finset.single_le_sum (f := fun x : aux_sym_6975 g × aux_sym_6975 g => aux_sym_822 τ x.1 x.2 ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (p, q))
  rw [aux_decl_268, aux_lem_30529, ← sq_abs] at *
  nlinarith [sq_nonneg (|aux_sym_822 τ p q| - 1), abs_nonneg (aux_sym_822 τ p q)]
theorem aux_le_lem_4164 (h : τ ∈ aux_sym_5808 g) (p : aux_sym_6975 g) : aux_sym_9137 τ p p ≤ aux_decl_268 τ ∧ (aux_sym_9137 τ)⁻¹ p p ≤ aux_decl_268 τ := by
  have e : (aux_sym_9137 τ)⁻¹ = -(aux_sym_822 τ * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
    rw [aux_sym_9137, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_822 _), ((aux_sym_9078.aux_lem_18853 g).1 _ h).1, neg_one_mul, mul_neg,
      J_squared, neg_neg])
  have b := fun p q => abs_le'.1 (aux_le_lem_7679 τ p q)
  rw [e, aux_sym_9137]
  rcases p with p | p
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inr p) (.inl p)).1 (b (.inl p) (.inr p)).2
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inl p) (.inr p)).2 (b (.inr p) (.inl p)).1
theorem aux_sym_2810 (δ : aux_sym_5458 g) (h : τ ∈ aux_sym_5808 g) (p q : aux_sym_6975 g) : |(δ.1 p q : ℝ)| ≤ 2 * (aux_decl_268 τ * aux_decl_268 (aux_sym_47 δ.1 τ)) := by
  have m := aux_sym_2533.aux_sym_9938 δ h
  have b := aux_sym_9849 ((aux_sym_9078.aux_lem_18853 g).1 _ m).2.2.1 (toR (aux_sym_345 δ.1) *ᵥ Pi.single q 1) p
  rw [(aux_eq_lem_13167 δ).2 τ h, single_dotProduct, one_mul, mulVec_single_one (aux_sym_9137 τ), col_apply,
    show (toR (aux_sym_345 δ.1) *ᵥ Pi.single q 1) p = δ.1 p q by simp [toR, aux_sym_345]] at b
  nlinarith [(aux_le_lem_4164 h q).1, (aux_le_lem_4164 m p).2, aux_sym_95 τ, aux_sym_95 (aux_sym_47 δ.1 τ)]
theorem aux_le_lem_7593 (h : τ ∈ aux_sym_5808 g) (p q : Fin g) : ‖τ p q‖ ≤ (2 * g + 2) * aux_decl_268 τ ^ 2 := by
  have hY := h.2
  have d : ∀ i, τ.map im i i ≤ aux_decl_268 τ := fun i => by
    have b := (hY.inv.posSemidef.conjTranspose_mul_mul_same (τ.map re)).diag_nonneg (i := i)
    rw [show (τ.map re)ᴴ = τ.map re from h.1.map re] at b
    have c : -(-(τ.map im i i + (τ.map re * (τ.map im)⁻¹ * τ.map re) i i)) ≤ _ := (abs_le'.1 (aux_le_lem_7679 τ (.inl i) (.inr i))).2
    linarith
  have y : ∀ i k, |τ.map im i k| ≤ 2 * aux_decl_268 τ := fun i k => by
    have b := aux_sym_9849 hY.inv (τ.map im *ᵥ Pi.single k 1) i
    rw [nonsing_inv_nonsing_inv _ hY.det_pos.ne'.isUnit, mulVec_mulVec, nonsing_inv_mul _ hY.det_pos.ne'.isUnit,
      one_mulVec, dotProduct_single, mul_one, mulVec_single_one, col_apply, col_apply] at b
    linarith [d i, d k]
  have x : |τ.map re p q| ≤ g * (aux_decl_268 τ * (2 * aux_decl_268 τ)) := by
    rw [← nonsing_inv_mul_cancel_right (τ.map im) (τ.map re) hY.det_pos.ne'.isUnit, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (aux_decl_268 τ * (2 * aux_decl_268 τ))
      fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (aux_le_lem_7679 τ (.inl p) (.inl k)) (y k q) (abs_nonneg _) (zero_le_one.trans (aux_sym_95 τ))
  exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add x (y p q)).trans (by nlinarith [aux_sym_95 τ]))
theorem aux_decl_178 {h : aux_sym_3628 g → ℂ} (hh : h ∈ aux_sym_4913 𝔥) (h0 : h τ ≠ 0) {T : Set (aux_sym_3628 g)} (hT : T.Finite) :
    τ ∉ T → ∃ f ∈ aux_sym_4913 𝔥, f τ ≠ 0 ∧ (∀ x, h x = 0 → f x = 0) ∧ ∀ x ∈ T, f x = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨h, hh, h0, fun _ => id, nofun⟩
  | @insert y T _ _ ih =>
    intro n
    obtain ⟨f, ⟨f1, C, k, f2⟩, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩ := ih fun u => n (.inr u)
    obtain ⟨p, q, b⟩ : ∃ p q, τ p q ≠ y p q := by_contra fun c =>
      n (.inl (Matrix.ext fun p q => by_contra fun z => c ⟨p, q, z⟩))
    refine ⟨fun x => (x p q - y p q) * f x, ⟨(show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x p q - y p q by
      fun_prop).differentiableOn.mul f1, (2 * g + 2 + ‖y p q‖) * C, 2 + k, fun x u => ?_⟩,
      mul_ne_zero (sub_ne_zero.2 b) aux_sym_2616, fun x u => mul_eq_zero_of_right _ (aux_sym_9157 x u),
      forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_self _) _, fun x u => mul_eq_zero_of_right _ (aux_sym_3991 x u)⟩⟩
    rw [norm_mul, pow_add, mul_mul_mul_comm]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_) (f2 x u) (norm_nonneg _) (by positivity)
    linarith [aux_le_lem_7593 u.1 p q, le_mul_of_one_le_right (norm_nonneg (y p q)) (one_le_pow₀ (n := 2) (aux_sym_95 x))]

theorem size (d : AuxStruct249 𝔥 a j ν) : ∃ (c : ℕ) (u : G → ℝ), Summable u ∧ ∀ γ, ∀ x ∈ aux_sym_108 𝔥,
    (aux_decl_268 x * aux_decl_268 (a γ x))⁻¹ ^ c ≤ u γ := by
  obtain ⟨G₀, aux_sym_4494, up⟩ := d.up
  have mul := fun δ γ x u => (((d.mul x u).2 γ).2 δ).1
  let N : Subgroup G := ⟨⟨⟨{γ | ∀ τ ∈ aux_sym_108 𝔥, a γ τ = τ}, fun {γ δ} u v x t => by rw [mul γ δ x t, v x t, u x t]⟩,
    fun x t => (d.mul x t).1⟩, fun {γ} u x t => by
      rw [← congrArg (a γ⁻¹) (u x t), ← mul _ _ x t, inv_mul_cancel, (d.mul x t).1]⟩
  have : Finite N := d.ker.to_subtype
  have b : ∀ γ : G, ∃ δ : aux_sym_5458 g, ∀ x ∈ aux_sym_108 𝔥, a γ x = aux_sym_47 δ.1 (a ((γ⁻¹ : G) : G ⧸ G₀).out⁻¹ x) := fun γ => by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₀ γ⁻¹
    obtain ⟨δ, -, e⟩ := up s s.2
    exact ⟨δ, fun x u => by
      rw [← e _ ((d.mul x u).2 _).1, ← mul _ _ x u, hs, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
  choose δ hδ using b
  choose s hs using QuotientGroup.mk_out_eq_mul N
  have b : ∀ β : G, ∃ C : ℝ, ∀ x ∈ aux_sym_108 𝔥, aux_decl_268 (a β x) ≤ C * aux_decl_268 x := fun β => by
    obtain ⟨-, ψ, -, e⟩ := d.rat β
    exact (aux_lem_12023 ψ).imp fun C h x u => by rw [aux_decl_268, e x u]; exact h _
  choose C hC using b
  obtain ⟨B, hB⟩ := (finite_range fun q : G ⧸ G₀ => C q.out⁻¹).bddAbove
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ((G ⧸ G₀) × N)
  have r : ∀ γ, 0 ≤ ∑ p : aux_sym_6975 g × aux_sym_6975 g, |((δ γ).1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := aux_exists_lem_451 (fun γ (i : Option (aux_sym_6975 g × aux_sym_6975 g)) => i.elim ((e ((γ⁻¹ : G), s γ) : ℕ) : ℤ)
      fun p => (δ γ).1 p.1 p.2) (fun γ γ' h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (e.injective (Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h none))))
      have aux_sym_7858 : (δ γ).1 = (δ γ').1 := Matrix.ext fun p q => congrFun h (some (p, q))
      have aux_sym_755 : (γ : G ⧸ N) = γ' := QuotientGroup.eq.2 fun x u => by
        rw [mul _ _ x u, hδ γ' x u, ← e1, ← aux_sym_7858, ← hδ γ x u, ← mul _ _ x u, inv_mul_cancel, (d.mul x u).1]
      exact mul_right_cancel ((hs γ).symm.trans (by rw [aux_sym_755, hs γ', e2])))
    (fun γ => 1 + ∑ p : aux_sym_6975 g × aux_sym_6975 g, |((δ γ).1 p.1 p.2 : ℝ)|) (k + 1) 1 (fun γ => le_add_of_nonneg_right (r γ)) (by
      rintro γ (_ | p)
      · have : ((e ((γ⁻¹ : G), s γ) : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Fin.is_lt _).le
        simp only [Option.elim, Int.cast_natCast, Nat.abs_cast]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)]
      · have := Finset.single_le_sum (f := fun p : aux_sym_6975 g × aux_sym_6975 g => |((δ γ).1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)
        simp only [Option.elim]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)])
  refine ⟨m, _, hm.mul_left ((1 + Fintype.card (aux_sym_6975 g × aux_sym_6975 g) * (2 * B)) ^ m), fun γ x u => ?_⟩
  have p1 := aux_sym_95 x
  have p2 := aux_sym_95 (a γ x)
  have aux_sym_838 := r γ
  have aux_sym_2364 := Finset.sum_le_card_nsmul Finset.univ (fun p : aux_sym_6975 g × aux_sym_6975 g => |((δ γ).1 p.1 p.2 : ℝ)|)
    (2 * (B * aux_decl_268 x * aux_decl_268 (a γ x))) fun p _ => (aux_sym_2810 (δ γ) ((d.mul x u).2 _).1.1 p.1 p.2).trans (by
      rw [← hδ γ x u]
      have := (hC _ x u).trans (mul_le_mul_of_nonneg_right (hB ⟨(γ⁻¹ : G), rfl⟩) (zero_le_one.trans p1))
      gcongr)
  rw [Finset.card_univ, nsmul_eq_mul] at aux_sym_2364
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]
theorem aux_sym_373 (d : AuxStruct249 𝔥 a j ν) (Γ : Subgroup G) :
    aux_sym_25 (aux_sym_108 𝔥) (fun γ : Γ => a γ) (fun γ => j γ) (fun x => √(ν x)) aux_decl_268 := by
  obtain ⟨C, n, n0, h⟩ := d.nu
  obtain ⟨c, u, hu, h1⟩ := size d
  refine ⟨fun γ x t => ((d.mul x t).2 γ).1, fun x t => (d.mul x t).1, fun γ δ x t => ((d.mul x t).2 δ).2 γ,
    fun γ x t => ?_, fun x t => ⟨Real.sqrt_pos.2 (h x t).1, aux_sym_95 x⟩, ⟨C, 2 * n, by omega, fun x t => ?_⟩,
    c, _, hu.subtype _, fun γ => h1 γ⟩
  · rw [← d.aux_sym_3790 γ x t, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [pow_mul, Real.sq_sqrt (h x t).1.le]
    exact (h x t).2.2

theorem aux_sym_4706 : auxDef_3304 := by
  intro aux_sym_1335 g 𝔥 G _ a j ν d Γ W
  have K := aux_sym_373 d Γ
  obtain ⟨C, n, -, hν⟩ := d.nu
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, Subset.antisymm ?_
    fun x u => ⟨1, one_mem _, x, u, (d.mul x (e.subset u).1).1.symm⟩⟩, fun ⟨h, e⟩ => ?_⟩
  · obtain ⟨k, f1, -, B, f2⟩ := t u
    refine ⟨f1, 1 + B * C ^ k, n * k, fun x v => ?_⟩
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := hν x v
    have aux_sym_5404 := one_le_pow₀ (n := n * k) (aux_sym_95 x)
    have aux_sym_9087 : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le aux_sym_6691)
      (pow_nonneg (zero_le_one.trans (aux_sym_95 x)) _)) aux_sym_8407.le
    have aux_sym_7089 := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) aux_sym_6691)).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right (f2 x v) (show 0 ≤ C ^ k * aux_decl_268 x ^ (n * k) by positivity)))
    nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
  · rintro _ ⟨γ, u, x, v, rfl⟩
    exact e.superset ⟨((d.mul x (e.subset v).1).2 γ).1, fun f b => (t b).elim fun k c => by
      rw [c.2.1 γ u x (e.subset v).1, (e.subset v).2 f b, mul_zero]⟩
  obtain ⟨h1, h2⟩ := aux_iff_lem_658.1 h
  refine aux_iff_lem_658.2 ⟨h1, fun x u z => ?_⟩
  obtain ⟨h, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h2 x u z
  obtain ⟨f, ⟨f1, f2⟩, aux_sym_2616, aux_sym_9157, aux_sym_3991⟩ := aux_decl_178 aux_sym_8407 aux_sym_6691 (((K.fin u).image fun γ : Γ => a γ x).diff (t := {x})) fun v => v.2 rfl
  obtain ⟨k, aux_sym_5336, ⟨B, aux_sym_5555⟩, aux_sym_3657⟩ := ((K.aux_sym_82 f2 u aux_sym_2616 fun γ v v' => aux_sym_3991 _ ⟨⟨γ, v, rfl⟩, v'⟩).and_eventually
    ((K.aux_decl_379 f2).and (K.aux_sym_6532 f2))).exists
  have ad : aux_sym_9078.aux_sym_7570 𝔥 x := ⟨u.1, d.sp, u.2.elim fun Y v => (((aux_sym_9078.aux_lem_18853 g).1 x u.1).2.2.2.2 Y).1 v.2 ▸ v.1⟩
  refine ⟨_, ⟨k, (aux_sym_1335 g 𝔥 x ad).2 Γ (aux_sym_4826 (fun γ : Γ => a γ) (fun γ => j γ) k f) (fun γ => ?_) fun R => ?_,
    fun γ v y t => K.aux_decl_3 k ⟨γ, v⟩ t, B ^ 2, fun y t => ?_⟩, aux_sym_5336, fun y t => ?_⟩
  · exact (DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => f (of τ)) f1 (differentiableOn_pi.2 fun p =>
      differentiableOn_pi.2 fun q => (d.aux_sym_5811 γ).2 p q) fun y t => K.mem γ _ t).mul
      (((d.aux_sym_5811 γ).1.pow k).inv fun y t => pow_ne_zero _ (K.aux_sym_9316 γ t))
  · obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_3657 R
    refine ⟨_, aux_sym_3055.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    obtain ⟨c1, c2, -⟩ := hν y t
    have aux_sym_10146 := zero_le_one.trans (aux_sym_95 y)
    have aux_sym_10046 : 1 ≤ √(ν y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul c1.le, Real.one_le_sqrt, ← mul_assoc, mul_comm (ν y)]
      exact c2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_10146 r n)
        (pos_of_mul_pos_left (one_pos.trans_le c2) (pow_nonneg aux_sym_10146 _)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) aux_sym_10046)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (aux_sym_2416 γ y t r) (by positivity)
  · refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) (aux_sym_5555 y t) 2)
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt (hν y t).1.le]
    rfl
  · exact (tsum_congr fun γ : Γ => div_eq_zero_iff.2 (.inl (aux_sym_9157 _ (aux_sym_5404 _ (e.subset ⟨γ.1, γ.2, y, t, rfl⟩))))).trans tsum_zero

end aux_sym_2281.MatrixSubgroupNs4
