import Proofs.IntermediateField.IntermediateFieldPolyMatrix24

set_option autoImplicit false
open aux_sym_4729.AuxNs619 (aux_sym_9563 aux_sym_3759 aux_sym_3147 aux_sym_7410 aux_le_lem_1436 aux_sym_4611 aux_sym_5202)
variable {R₀ : ℕ} (B₀ : aux_sym_4729.aux_sym_6058 R₀)
include B₀

section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.AuxStruct292
open Matrix aux_sym_3199
open aux_sym_9078 (AuxNs196 aux_sym_6975 aux_sym_2941)
variable {g l : ℕ} [Fact l.Prime]
theorem of_card_lem_103 (l1 : aux_sym_9078.AuxNs382) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6612 : auxDef_6514) (r1 : auxDef_8587) (D : AuxStruct54) {g : ℕ} (io : Fintype.card (aux_sym_6975 g) ≤ R₀) :
    aux_sym_9563 9 R₀ (aux_sym_4729.AuxNs619.auxDef_10851 D g) := ⟨(Fintype.card (aux_sym_6975 g)).factorial, (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun y U ρ τ i u M M0 => by
  clear io
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, aux_sym_3759, o⟩ := aux_sym_4440 u.re.1.1.2.1 ((aux_sym_5655 D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (aux_sym_6975 g)).factorial_pos
  generalize (Fintype.card (aux_sym_6975 g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (aux_sym_4881 U ρ i m l), (N : ℚ_[l]) • x ∈ padicMatrixSubringDef l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (aux_sym_4881 U ρ i m l ∪ aux_sym_7932 (aux_sym_4881 U ρ i m l)), aux_sym_9445 s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := matrix_exists_of_subalgebra_lem (Algebra.adjoin ℚ_[l] (aux_sym_4881 U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd aux_sym_3759.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := aux_sym_5268.aux_sym_176 ⟨e, by rw [z.aux_sym_7356 m l m0]; exact ⟨_, _, d.aux_sym_10091⟩, s, fun x h => by
      have := aux_lem_15538 (padic_mem_lem c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_640 (fun l _ => Submonoid.closure (aux_sym_4881 U ρ i m l ∪ {x ∈ aux_sym_7932 (aux_sym_4881 U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) aux_sym_3759) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact aux_lem_15538 (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact aux_lem_15538 (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := aux_sym_6622 aux_sym_7014 aux_sym_619
  have c := (l1 g).1 τ u.re.2.1
  have p : aux_sym_7730 y U ρ i (J (Fin g) ℚ) (aux_sym_9078.aux_sym_822 τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [aux_sym_7157]; exact c.2.2.1, fun x h => (aux_sym_6612 D g U ρ y τ u.re x h).2⟩, u.un, u.aux_sym_822⟩
  obtain ⟨τ', -, u'⟩ := p.aux_sym_3782 E
  have q : ∀ (l : ℕ) [Fact l.Prime], aux_sym_4881 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' aux_sym_4881 U ρ i m l :=
    fun l _ => eq_of_matrix_alg_hom_lem_2 (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ aux_sym_4881 U ρ i m l, aux_sym_92 x = -x := fun l _ x h =>
    aux_iff_lem_278.1 (mem_of_linear_map_subring_lem_2 u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := aux_sym_2634 l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← aux_sym_92, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := eq_of_matrix_alg_hom_lem_4 _ (E.inj _) h
    exact e _ _ x (aux_sym_2634 l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (aux_sym_2634 l _ (Submonoid.subset_closure (.inr ⟨aux_mem_lem_1636 (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (aux_sym_7848 ℂ A) (by rw [← E.map]; exact n))⟩
end aux_sym_6671.aux_sym_4958.AuxStruct292
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix aux_sym_3199 Polynomial
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}
  {c c₁ c₂ c₃ : aux_sym_8668 y U ρ i}
theorem of_card_lem_40 (aux_sym_2050 : linearMapDef_16) (D : AuxStruct54) {g : ℕ} (io : Fintype.card (aux_sym_6975 g) ≤ R₀) : aux_sym_9563 8 R₀ (aux_sym_4729.AuxNs619.auxDef_6678 D g) :=
  ⟨((Fintype.card (aux_sym_6975 g) + 1) ^ Fintype.card (aux_sym_6975 g) ^ 2) ^ Fintype.card (aux_sym_6975 g × aux_sym_6975 g) + 1, by
    rw [Fintype.card_prod]; exact (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun y U ρ τ i h z => by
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
end aux_sym_6671.aux_sym_4958
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix aux_sym_3199 Polynomial
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}
  {c c₁ c₂ c₃ : aux_sym_8668 y U ρ i}
theorem aux_lem_8195 (l1 : aux_sym_9078.AuxNs382) (aux_sym_6612 : auxDef_6514) (r1 : auxDef_8587) (aux_sym_2050 : linearMapDef_16) (D : AuxStruct54) {g : ℕ} (io : Fintype.card (aux_sym_6975 g) ≤ R₀) :
    aux_sym_9563 9 R₀ (aux_sym_4729.AuxNs619.auxDef_10661 D g) := by
  classical
  obtain ⟨a, a₀, h1⟩ := of_card_lem_40 B₀ aux_sym_2050 D io
  refine ⟨a * ((2 + 1) ^ Fintype.card (aux_sym_6975 g) ^ 2 + 1), (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun y U ρ τ i h => ?_⟩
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
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.AuxNs2759
open Matrix aux_sym_3199 Topology
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975)
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ} {c₁ c₂ c₃ : aux_sym_8668 y U ρ i}
variable {l m : ℕ} [Fact l.Prime] {n n' χ : AuxNs196 g ℚ_[l]}
variable (u : aux_sym_3254 y U ρ τ i) (z : aux_sym_3135 U ρ τ i) (m0 : 0 < m)
include u
include z m0
omit u z m0 in
theorem aux_lem_13998 (aux_sym_8374 : auxDef_8587) (aux_sym_4978 : auxDef_7272) (aux_sym_734 : auxDef_6416) (D : AuxStruct54) {g : ℕ} (io : Fintype.card (aux_sym_6975 g) ≤ R₀) : aux_sym_9563 9 R₀ (aux_sym_4729.AuxNs619.auxDef_1804 D g) :=
  ⟨Fintype.card (Fin (Fintype.card (aux_sym_6975 g)) → Fin (Fintype.card (aux_sym_6975 g) + 1)) + Fintype.card (aux_sym_6975 g), by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun y U ρ τ i m M G l _ aux_sym_2908 => by
  have u := G.un
  have z := (aux_sym_8374 D g).choose_spec y U ρ τ i u
  have e := z.aux_sym_7356 m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := matrix_exists_of_subalgebra_lem (Algebra.adjoin ℚ_[l] (aux_sym_4881 U ρ i m l))
  have L : aux_sym_5268 (aux_sym_4881 U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.aux_sym_10091⟩, 0, fun o k =>
    aux_lem_1410.2 ((Submonoid.closure_le (S := (padicMatrixSubringDef l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r aux_sym_1771 c₁ c₂ T φ ⟨χ, a, b, b'⟩ aux_sym_9820 pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.aux_sym_205
    let S : Setoid (aux_sym_8668 y U ρ i) := ⟨fun c c' => ∃ χ : (AuxNs196 g ℚ_[l])ˣ, AuxNs1221 c c' χ.1, fun _ => ⟨1, aux_lem_10975⟩, fun ⟨_, h⟩ => ⟨_, aux_lem_28311 h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, aux_lem_7356 h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (aux_sym_4055 ℚ_[l]).toMonoidHom φ, aux_lem_13109 k⟩] at h₁ h
    obtain ⟨a, aux_sym_9440, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (aux_sym_225 u z G.pos (hχ c₂)) (aux_sym_225 u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.aux_sym_8494 l aux_sym_2908 k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.aux_sym_8494 l aux_sym_2908 k₂)) (c₂.int l).1.2⟩
    convert aux_lem_7356 (aux_lem_7356 (aux_lem_28311 h₁) (hχ c₂)) (up ((aux_iff_lem_187 (c₁ := c₂) u z G.pos).1 aux_sym_9440)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have aux_sym_4537 := (aux_iff_lem_187 u z G.pos).2 (aux_sym_9054 (aux_lem_7356 (aux_lem_13109 pr.1) (aux_lem_28311 a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.aux_decl_343 (G.aux_sym_8494 l aux_sym_2908) aux_sym_4537 (fun v mv aux_sym_1850 => by
    have := aux_sym_3763 pr (aux_lem_7356 (aux_lem_28311 a) (up ((aux_iff_lem_187 (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem aux_sym_1850 (c₁.int l).1.2)) b') (aux_sym_9820.aux_sym_208 _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at aux_sym_4537 n ⊢
    obtain ⟨P⟩ := (aux_sym_734 l).1
    have c : Continuous fun x : AuxNs196 g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := aux_sym_9567 (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := mem_of_linear_map_subalgebra_lem (e ▸ aux_sym_4537) f
    have m₁ := e ▸ mem_of_subalgebra_lem_4 (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.aux_sym_4978 (G.aux_sym_8494 l aux_sym_2908) P j m₁ n₀ fun a k a0 => by
      rw [show (aux_sym_4055 ℚ_[l] (x.map f)).map P.j = aux_sym_4055 ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine aux_sym_4978 r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (aux_sym_1771 _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := det_trace_ne_zero_lem (I.pm j)
    refine ⟨t, (q t _ aux_sym_4537.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (aux_sym_6975 g))
    (Fintype.card (Fin (Fintype.card (aux_sym_6975 g)) → Fin (Fintype.card (aux_sym_6975 g) + 1))))
  convert aux_lem_15538 (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [aux_eq_lem_9471, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩
end aux_sym_6671.aux_sym_4958.AuxNs2759
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.aux_sym_2197
open Matrix aux_sym_6671.L aux_sym_3199
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}
theorem aux_lem_30177 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (l1 : aux_sym_9078.AuxNs382) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6612 : auxDef_6514) (r1 : auxDef_8587) (D : AuxStruct54) {g : ℕ}
    (io : Fintype.card (aux_sym_6975 g) ≤ R₀) (n₀ : D.n ≤ R₀) (k₀ : (aux_sym_9261 D.L ℤ).det.natAbs ≤ R₀) : aux_sym_9563 20 R₀ (aux_sym_4729.AuxNs619.auxDef_9881 D g) := by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨aux_sym_6769 D.n (Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) + Fintype.card (aux_sym_6975 g) ^ 2 * (Fintype.card (aux_sym_6975 g)).factorial + 2 +
    (aux_sym_9261 D.L ℤ).det.natAbs, by
      rw [aux_sym_6769, aux_decl_57, aux_decl_57, Fintype.card_prod]; exact (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun y U ρ τ i m M N h aux_sym_9054 c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ aux_sym_5249 l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    mem_of_prime_lem_34 fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @aux_sym_8482 (aux_sym_6975 g) _ _ D y U (aux_sym_5249 l) (fun c => aux_sym_2962.AuxNs5446.eq_of_complex_lem_251 a2) aux_sym_10256 aux_sym_5655 h.un.re.1 N aux_sym_9054 (mem_of_prime_lem_34 fun d => n (d.mul_left _))
    (aux_sym_4729.AuxNs619.aux_sym_8819 (u _ (le_add_left le_rfl))) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (aux_sym_2837 l1 aux_sym_6612 h nm) (aux_sym_2837 l1 aux_sym_6612 h nm)
  obtain ⟨π, q⟩ := hf (aux_sym_267 l1 aux_sym_6612 h nm c₁) (aux_sym_267 l1 aux_sym_6612 h nm c₂)
  obtain ⟨b, b', d, bi⟩ := aux_sym_288 (Γ := aux_sym_5249 l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).aux_sym_6050 p
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := aux_sym_6451 d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q T
  obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_181 d aux_sym_2416 aux_sym_9490 aux_sym_4648 c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => aux_sym_2616 _ _ (aux_sym_1492 x e) (fun a o => aux_sym_1126 c₁ o e) fun a o => aux_sym_1126 c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (aux_sym_4257 ψ k.1)⟩, ?_⟩
  have t : T ∈ (aux_sym_5249 l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (aux_sym_5249 l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (aux_sym_5249 l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (aux_sym_490 c₂ (d.m' j).1 (bi j).1) (aux_sym_1323 t))
      (aux_sym_490 c₁ (Subalgebra.mul_mem _ (d.m' j).2 aux_sym_2416) (Subring.mul_mem _ (bi j).2 aux_sym_3055))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this
end aux_sym_6671.aux_sym_4958.aux_sym_2197
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix aux_sym_3199 Polynomial
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}
  {c c₁ c₂ c₃ : aux_sym_8668 y U ρ i}
theorem of_card_lem_24 (l1 : aux_sym_9078.AuxNs382) (aux_sym_4870 : auxDef_11765) (r1 : auxDef_8587) (aux_sym_8753 : auxDef_794) {S : aux_sym_10109} {D : AuxStruct54} {g G : ℕ} (hG : 4 * Fintype.card (aux_sym_6975 g) = G) (g₀ : G ≤ R₀)
    (aux_sym_8265 : aux_sym_3759 R₀ (aux_sym_4729.AuxNs619.auxDef_10851 D g)) (gp : aux_sym_3759 R₀ (aux_sym_4729.AuxNs619.auxDef_9881 D G)) (is : aux_sym_3759 R₀ (aux_sym_4729.AuxNs619.auxDef_10661 D G)) (bp : aux_sym_3759 R₀ (aux_sym_4729.AuxNs619.auxDef_1804 D G))
    (aux_sym_4629 : aux_sym_3759 R₀ (aux_sym_4729.AuxNs619.auxDef_6422 S D G)) (aux_sym_1771 : aux_sym_3759 R₀ (aux_sym_4729.AuxNs619.auxDef_9286 G)) (fl : aux_sym_3759 R₀ (aux_sym_4729.AuxNs619.auxDef_5104 G)) : aux_sym_9563 20 R₀ (aux_sym_4729.AuxNs619.auxDef_4318 S D g) := by
  classical
  obtain ⟨m, m₀, aux_sym_8265⟩ := aux_sym_8265
  dsimp only [aux_sym_4729.AuxNs619.auxDef_10851, aux_sym_4729.AuxNs4961.aux_sym_2926] at aux_sym_8265
  rw [hG] at aux_sym_8265
  clear hG
  obtain ⟨a, a₀, gp⟩ := gp
  obtain ⟨b, b₀, is⟩ := is
  obtain ⟨c, c₀, bp⟩ := bp
  obtain ⟨d, d₀, aux_sym_4629⟩ := aux_sym_4629
  obtain ⟨e, e₀, aux_sym_1771⟩ := aux_sym_1771
  obtain ⟨f, f₀, fl⟩ := fl
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), by rw [hC]; exact (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun y k U N ρ τ i r hk un cr aux_sym_9054 => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := aux_sym_8265 y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) aux_sym_9054.1
  obtain ⟨ρ, τ, i, h, h_step_3123⟩ := aux_sym_8265 y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_4629⟩ := aux_sym_4629 y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk aux_sym_1492
  obtain ⟨T, t1, t2⟩ := aux_sym_4293 (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : aux_sym_9078.aux_sym_5458 G, aux_sym_9078.aux_sym_47 γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (aux_sym_1771 _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, h_step_19389⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨aux_sym_5892 c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, h_step_19389, fun T aux_sym_4812 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h aux_sym_9054 c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 aux_sym_1323) T aux_sym_4812
          refine ⟨φ, p.1, of_matrix_prime_lem_6 fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((aux_sym_8753 D G).choose_spec y U ρ τ i h.un r (h_step_3123 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) aux_sym_4812 p) fun v => ?_, fun ψ v => p.2 _ (AuxNs1221.aux_sym_92 z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h aux_sym_9054 c₁ c₂ l v T aux_sym_4812
          have o : AuxNs1221 c₁ c₂ (φ - φ') := (aux_sym_5892 c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (aux_lem_30062 ((eq_zero_of_matrix_trace_lem_3 ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (aux_eq_lem_6915 l1 c₁.re.2.1 c₂.re.2.1 (h_step_19389 _ o)) (by
              rw [← aux_eq_lem_12815, ← map_mul, trace_eq_of_matrix_lem, mul_sub, trace_sub, p.2 _ (o.aux_sym_92 z), p'.2 _ (o.aux_sym_92 z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), aux_eq_lem_9471, Rat.cast_natCast]
          exact aux_lem_15538 (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := fl k₁ τ T aux_sym_5555 fun σ s => by
    obtain ⟨x, v, w⟩ := aux_sym_4629 σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, aux_sym_5336.trans aux_sym_7167, aux_sym_4350, aux_sym_725.trans ?_, fun x p => ?_,
    fun σ u s w => (aux_sym_5151 σ s).imp fun v p => ⟨p.1, p.2, aux_sym_4870 S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (of_matrix_prime_lem_6 fun l _ => ?_).ex
    rw [aux_eq_lem_9471, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact aux_lem_15538 (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [aux_sym_7755, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (aux_eq_lem_6151 ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' aux_sym_9054.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))
end aux_sym_6671.aux_sym_4958
end
end
