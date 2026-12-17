import Proofs.Polynomial.PolyMatrixSubmoduleEq15

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix aux_sym_3199 Polynomial
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}
  {c c₁ c₂ c₃ : aux_sym_8668 y U ρ i}

theorem aux_decl_416 (aux_sym_2050 : linearMapDef_16) (h : aux_sym_3254 y U ρ τ i) (z : aux_sym_3135 U ρ τ i) (c : aux_sym_8668 y U ρ i) : ∃ α : aux_sym_1863 U ρ i ≃ₐ[ℚ] aux_sym_1863 U ρ i,
    ∀ x (m : x ∈ U), c.γ.1 * (α ⟨ρ x, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩).1 * c.γ⁻¹.1 = c.ρ' x := by
  obtain ⟨α, a1, a2, a3, aux_sym_6438⟩ := (aux_sym_2050 D g).choose_spec y U ρ τ i h c.ρ' c.τ _ c.re (by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc i, h.im.1, neg_mul, one_mul, mul_neg, Units.mul_inv]) (c.aux_sym_1126 (aux_sym_3254.aux_sym_6562 h))
  obtain ⟨_, _, d⟩ := z.dA
  let a := (aux_sym_6934 _ _ c.γ.mul_inv c.γ.inv_mul).comp (AlgHom.ofLinearMap (α ∘ₗ (aux_sym_1863 U ρ i).val.toLinearMap) a1
    fun a b => aux_sym_6438 _ a.2 _ b.2)
  have e : ∀ x, a x = c.γ⁻¹.1 * α x * c.γ.1 := fun _ => rfl
  have e1 : a ⟨i, Algebra.subset_adjoin (.inl rfl)⟩ = i := by
    simp only [e, a2, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have m : ∀ x, a x ∈ aux_sym_1863 U ρ i := fun x => ((Algebra.adjoin_adjoin_coe_preimage (R := ℚ)).ge.trans (Algebra.adjoin_le
    (S := (aux_sym_1863 U ρ i).comap a) (by
      rintro ⟨j, p⟩ (q | ⟨x, m, rfl⟩)
      · cases show j = i from q
        exact (congrArg (· ∈ aux_sym_1863 U ρ i) e1).mpr p
      change c.γ⁻¹.1 * α (ρ x) * c.γ.1 ∈ aux_sym_1863 U ρ i
      refine d.aux_sym_7769 fun b q => (aux_iff_lem_2104 c.γ c.γ b _ _).1 ?_ |>.symm
      simpa only [a3 x m, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using
        c.aux_sym_1126 (fun _ p => q _ (Algebra.subset_adjoin p)) x m))) trivial
  have s : Function.Surjective (a.codRestrict _ m) := fun x => by
    let W := Units.map (aux_sym_4055 (ι := aux_sym_6975 g) ℚ_[2]).toMonoidHom c.γ⁻¹ * c.V 2
    have := Algebra.adjoin_le (S := (aux_sym_5053 ℚ_[2] a.range).comap (aux_sym_6934 _ _ W.inv_mul W.mul_inv)) (Set.image_subset_iff.2 fun _ =>
      mem_of_matrix_subalgebra_lem (by
        refine Set.forall_mem_insert.2 ⟨?_, Set.forall_mem_image.2 fun x m => ?_⟩
        · exact Algebra.subset_adjoin ⟨_, ⟨_, e1⟩, (Units.eq_mul_inv_iff_mul_eq W).2 (z.aux_sym_208.1 (c.aux_sym_10673 z).1 _ (aux_sym_3254.aux_sym_6562 h)).symm⟩
        have p := c.aux_sym_10462 2 _ (Submodule.subset_span ⟨x, m, rfl⟩)
        have := aux_mem_lem_1173 (ρ := c.ρ') (K := ℚ_[2]) (S := (aux_sym_5053 ℚ_[2] a.range).toSubmodule.comap (LinearMap.mulLeftRight ℚ_[2]
          (aux_sym_4055 ℚ_[2] c.γ⁻¹.1, aux_sym_4055 ℚ_[2] c.γ.1))) (fun x m => Algebra.subset_adjoin ⟨_, ⟨⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩,
            rfl⟩, show aux_sym_4055 ℚ_[2] (c.γ⁻¹.1 * α (ρ x) * c.γ.1) = aux_sym_4055 _ c.γ⁻¹.1 * aux_sym_4055 ℚ_[2] (c.ρ' x) * aux_sym_4055 _ c.γ.1 by
              rw [a3 x m, map_mul, map_mul]⟩) _ p.1.1
        rw [(Units.eq_mul_inv_iff_mul_eq _).2 p.2.symm, aux_eq_lem_6151] at this
        exact (congrArg (· ∈ aux_sym_5053 ℚ_[2] a.range) (show _ * (_ * _ * _) * _ = _ * _ * _ * (_ * _) by
          simp only [mul_assoc]; rfl)).mp this))
      (mul_mem (mul_mem (c.aux_sym_10673 z).2 (Algebra.subset_adjoin ⟨_, x.2, rfl⟩)) (c.aux_sym_10673 z).1)
    replace this : W.1 * (W⁻¹.1 * aux_sym_4055 _ x.1 * W.1) * W⁻¹.1 ∈ aux_sym_5053 ℚ_[2] a.range := this
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at this
    obtain ⟨f, k⟩ := (Algebra.linearMap ℚ ℚ_[2]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    exact (submodule_linear_map_iff_lem_2.1 ((matrix_submodule_eq_of_subalgebra_lem _).le this) f).imp fun _ p => Subtype.ext (p.trans (Matrix.ext fun _ _ => LinearMap.congr_fun k _))
  exact ⟨.ofBijective _ ⟨(LinearMap.injective_iff_surjective (f := (a.codRestrict _ m).toLinearMap)).2 s, s⟩, fun x p =>
    show _ * (_ * α (ρ x) * _) * _ = _ by
      simp only [a3 x p, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]⟩

theorem aux_eq_lem_3283 (aux_sym_2050 : linearMapDef_16) : auxDef_7066 fun {_ g} y U ρ τ i c => aux_sym_3254 y U ρ τ i → aux_sym_3135 U ρ τ i → ∃ f : aux_sym_8668 y U ρ i → Fin c,
    ∀ c₁ c₂, f c₁ = f c₂ → ∃ φ : (AuxNs196 g ℚ)ˣ, AuxNs1221 c₁ c₂ φ.1 := fun D g => ⟨_, fun y U ρ τ i h z => by
  choose α hα using aux_decl_416 aux_sym_2050 h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((aux_sym_1863 U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (aux_sym_1863 U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : aux_sym_1863 U ρ i}, x ∈ Subalgebra.center ℚ (aux_sym_1863 U ρ i) ↔ ∀ a ∈ aux_sym_1863 U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := aux_eq_lem_11638 (card_lem_97 fun p : aux_sym_6975 g × aux_sym_6975 g => aux_lem_21111 (T := fun x : aux_sym_1863 U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (aux_decl_388 (S := (fun x => aux_sym_4055 ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (aux_sym_6975 g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (aux_sym_4055 ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff aux_lem_30062] at n
        exact congrArg _ (sub_eq_zero.1 (d.aux_sym_115 (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((aux_sym_4055 ℂ).toRatAlgHom.comp (aux_sym_1863 U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => aux_sym_4055 ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (aux_lem_30062 e))
  have mem := fun c (p : aux_sym_6975 g × aux_sym_6975 g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (aux_sym_1863 U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (aux_sym_1863 U ρ i).toSubmodule)
    ((aux_sym_1863 U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : aux_sym_1863 U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, aux_sym_6544⟩ := d.aux_sym_7584 F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (aux_iff_lem_2104 _ _ _ _ _).2 (aux_eq_lem_9089 n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (aux_iff_lem_2104 _ _ _ _ _).2 ((aux_sym_6544 _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩

theorem aux_lem_27267 (l1 : aux_sym_9078.AuxNs382) (aux_sym_6612 : auxDef_6514) (r1 : auxDef_8587) (aux_sym_2050 : linearMapDef_16) : auxDef_388 := fun D g => by
  classical
  obtain ⟨a, h1⟩ := aux_eq_lem_3283 aux_sym_2050 D g
  refine ⟨a * ((2 + 1) ^ Fintype.card (aux_sym_6975 g) ^ 2 + 1), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (aux_sym_6975 g) ^ 2 + 1)) (R := fun c₁ c₂ : aux_sym_8668 y U ρ i => ∀ φ, AuxNs1221 c₁ c₂ φ →
      aux_sym_4055 ℝ φ * aux_sym_822 c₁.τ = aux_sym_822 c₂.τ * aux_sym_4055 ℝ φ) aux_exists_lem_132 fun o => by
    let T := fun j : AuxNs196 g ℝ => j * j = -1 ∧ AuxNs1221 o o (j - aux_sym_822 o.τ) ∧
      ∀ b ∈ aux_sym_4879 U ρ i, aux_sym_4055 ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * aux_sym_4055 ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using AuxNs1221.aux_sym_119 z (aux_sym_3254.aux_sym_6562 h) ((aux_sym_5892 o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := aux_eq_lem_11638 (aux_lem_21111 (T := T) (aux_decl_388 (S := aux_sym_5816 '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) aux_sym_5816) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff aux_injective_lem_311] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) aux_sym_5816 (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => aux_injective_lem_311 e)
    choose! u hu using fun c (p : ∃ φ : (AuxNs196 g ℚ)ˣ, AuxNs1221 o c φ.1) => show ∃ u : (AuxNs196 g ℝ)ˣ, AuxNs1221 o c u.1 from
      p.elim fun φ p => ⟨Units.map (aux_sym_4055 (ι := aux_sym_6975 g) ℝ).toMonoidHom φ, p.aux_sym_4055 ℝ⟩
    have t : ∀ c, (∃ φ : (AuxNs196 g ℚ)ˣ, AuxNs1221 o c φ.1) → T ((u c)⁻¹.1 * aux_sym_822 c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).aux_decl_130.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨aux_lem_9646.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (aux_sym_822 _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := aux_lem_9646.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (aux_sym_6612 _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.aux_sym_10238 c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (aux_sym_6612 _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (aux_sym_6249 _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * aux_sym_822 c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := AuxNs1221.aux_sym_119 z (aux_sym_3254.aux_sym_6562 h) (((hu _ q).aux_decl_130.mul (s.aux_sym_4055 ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (aux_iff_lem_2104 (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩

end aux_sym_6671.aux_sym_4958
