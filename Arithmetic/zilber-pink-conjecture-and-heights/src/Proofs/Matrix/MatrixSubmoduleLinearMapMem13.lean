import Proofs.Padic.PadicMatrixDet3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix AuxStruct54 aux_sym_6671.L
variable {D : AuxStruct54} {p : ℕ} {U : aux_sym_5898 D.n}
theorem aux_mem_lem_2153 {v : aux_sym_3583 D.n (aux_sym_1633 p)} (h : ∀ q : auxDef_9580 p, (fun i => v i q) ∈ auxDef_11078 ℚ_[q.1.1] U) : v ∈ aux_sym_3568 p U := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  have k : ∀ x, LinearMap.toMatrix' (U.subtype ∘ₗ f) *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  generalize LinearMap.toMatrix' (U.subtype ∘ₗ f) = π at k
  have e : aux_sym_4055 p π *ᵥ v = v := funext fun i => funext fun q => by
    have := mem_of_submodule_lem_9 (W := ⊥) (π.map Rat.cast - 1) (fun x m => by
      rw [sub_mulVec, aux_eq_lem_10834, one_mulVec, k, show f x = ⟨x, m⟩ from LinearMap.congr_fun hf ⟨x, m⟩, sub_self]
      exact zero_mem _) _ (h q)
    rw [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact congrFun ((aux_eq_lem_14931 q (aux_sym_4055 p π) v).trans this) i
  rw [← e, show aux_sym_4055 p π *ᵥ v = ∑ j, v j • aux_sym_10311 p (π *ᵥ Pi.single j 1) from funext fun i => by
    simp only [mulVec_single_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (dotProduct_comm _ _).trans rfl]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Set.mem_of_eq_of_mem (k _) (f _).2, rfl⟩)
theorem aux_mem_lem_1734 {F : Type} [Field F] [CharZero F] (h : D.Sub U) {x : aux_sym_3583 D.n F} (m : x ∈ auxDef_11078 F U) : ∀ y ∈ auxDef_11078 F U, ad D.L F x *ᵥ y ∈ auxDef_11078 F U :=
  mem_of_submodule_lem_9 _ fun y u => aux_eq_lem_10312 (L := D.L) x _ ▸ neg_mem (mem_of_submodule_lem_9 _ (fun z v => by rw [aux_eq_lem_9353, aux_eq_lem_10834]; exact aux_mem_lem_205 (h y u z v)) x m)
theorem mem_of_submodule_lem_14 {n : ℕ} {F : Type} [Field F] {A : aux_sym_5046 n F} {W : Submodule F (aux_sym_3583 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (k : ℕ) :
    ∀ x ∈ W, A ^ k *ᵥ x ∈ W := aux_mem_lem_1918 h (pow_mem (Algebra.self_mem_adjoin_singleton F A) k)
theorem aux_sym_4070 (grp : auxDef_14198) (aux_sym_9570 : auxDef_4023) (wr : polyFinrankDef_3) (aux_sym_5862 : auxDef_5186) (aux_sym_5155 : auxDef_12510) (keep : auxDef_6238) (aux_sym_4751 : auxDef_10135) (h_step_18688 : AuxNs5964.detNormAevalDef) : aux_sym_2321 :=
    fun D C g aux_sym_10991 => by
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, aux_sym_9570⟩ := aux_sym_9570 D C g aux_sym_10991
  refine ⟨c1 + c2 + 3, by omega, fun p hp e eg hc r₀ U t y u γ θ N a 𝔱 x δ f pr h2 ne gen mk aux_sym_6587 cg aux_sym_5923 aux_sym_5344 aux_sym_5702 mt tγ aux_sym_1305 h_step_28898 h_step_18751
    ⟨m, θ', m0, h_step_32873, aux_sym_7857⟩ => ?_⟩
  obtain ⟨aux_sym_10825, G2, -, aux_sym_2249, -⟩ := grp p e eg (by omega)
  obtain ⟨h_step_33612, aux_sym_8977⟩ := aux_sym_9570 p e eg (by omega)
  have h3 : 3 < p := by omega
  have I := (aux_sym_10825 e.aux_sym_6952 (.inl (.inr rfl))).2
  have aux_sym_1524 := fun g (m : g ∈ aux_sym_2902 D p) => (aux_sym_8977 g m).1
  obtain ⟨γ', h_step_45020, l'⟩ := aux_sym_2249 _ _ _ mk
  obtain rfl : γ = γ' := eq_of_prime_lem_114 hp.out h3 fun M l => aux_sym_2605.2 fun q =>
    (aux_sym_2605.1 (aux_sym_6587 M l.1 l.2.2) q).symm.trans (aux_sym_2605.1 (l' M l.1 l.2.2) q)
  have aux_sym_6810 := aux_lem_21089 gen.1.2.2 fun a h => aux_lem_15332 (gen.2.2.1 a h)
  have h_step_25618 : Commute γ (aux_sym_4055 p θ) := aux_eq_lem_14660 aux_sym_5344.2.1 (aux_sym_1524 _ h_step_45020.1) (eq_of_prime_lem_4 hp.out h3 aux_sym_6587 (aux_sym_4751 D C _ y u mk t aux_sym_6810))
  have r := K.aux_eq_lem_4967 h3 aux_sym_5702.1
  have l := K.aux_eq_lem_16587 h3 aux_sym_5702.1
  have aux_sym_5436 := (K.aux_lem_17792 h3 aux_sym_5702).1
  let φ := aux_sym_4629 r l
  have h_step_45438 : Function.Injective φ := fun z z' h => ((aux_sym_1524 a aux_sym_5702.1).1.mul_left_cancel ((aux_sym_1524 _ aux_sym_5436).1.mul_right_cancel h))
  have ta : ∀ g, aux_sym_9778 a 𝔱 g ↔ ∀ q, ∀ z ∈ 𝔱, aux_sym_1686 q (φ g) *ᵥ aux_decl_230 _ z = aux_decl_230 _ z := fun g =>
    ⟨fun h q z m => aux_iff_lem_1801.1 ((mulVec_mulVec _ _ _).symm.trans (h z m)) q,
      fun h z m => (mulVec_mulVec _ _ _).trans (aux_iff_lem_1801.2 fun q => h q z m)⟩
  have h_step_33103 : ∀ α g, aux_sym_4055 p α * a = a * g → φ g = aux_sym_4055 p α := fun α g h => (congrArg (· * a⁻¹) h.symm).trans (by
    rw [mul_assoc, r, mul_one])
  have h_step_24928 : ∀ g ∈ aux_sym_2902 D p, φ g ∈ aux_sym_2902 D p := fun g m => K.aux_mem_lem_2510 (K.aux_mem_lem_2510 aux_sym_5702.1 m) aux_sym_5436
  have φv : ∀ q g v, aux_sym_1686 q g *ᵥ aux_sym_1686 q a⁻¹ *ᵥ v = aux_sym_1686 q a⁻¹ *ᵥ aux_sym_1686 q (φ g) *ᵥ v := fun q g v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, show φ g = a * g * a⁻¹ from rfl, ← mul_assoc, ← mul_assoc, l, one_mul]
  have lv : ∀ q v, aux_sym_1686 q a⁻¹ *ᵥ aux_sym_1686 q a *ᵥ v = v := fun q v => by rw [mulVec_mulVec, ← map_mul, l, map_one, one_mulVec]
  obtain ⟨q₀, rfl⟩ : ∃ q₀ : auxDef_9580 p, q₀.1.1 = r₀ := ⟨⟨⟨r₀, pr⟩, ne⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := aux_sym_5344.aux_sym_352 h_step_18688 gen.1.1 aux_sym_6810 m0 (A := aux_sym_1686 q₀ γ ^ f) ((h_step_25618.map (aux_sym_1686 q₀)).pow_left f)
  have h_step_8182 := h_step_28898.mul (h_step_32873.pow i)
  have h_step_54755 : φ (γ ^ f * aux_sym_4055 p θ ^ (m * i)) = aux_sym_4055 p (δ * θ' ^ i) := by
    rw [map_mul, pow_mul, map_pow φ _ i, h_step_33103 _ _ h_step_18751, h_step_33103 _ _ aux_sym_7857, aux_eq_lem_7517, aux_eq_lem_15127]
  generalize δ * θ' ^ i = ρ at h_step_8182 h_step_54755
  have fx : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → ad D.L _ (aux_decl_230 _ (aux_sym_7755 t)) *ᵥ aux_sym_1686 q₀ a⁻¹ *ᵥ aux_decl_230 _ z = 0 ∧
      aux_sym_1686 q₀ γ *ᵥ aux_sym_1686 q₀ a⁻¹ *ᵥ aux_decl_230 _ z = aux_sym_1686 q₀ a⁻¹ *ᵥ aux_decl_230 _ z := fun k aux_sym_5270 z h => (hi k aux_sym_5270 _ (by
    have := φv q₀ ((γ ^ f * aux_sym_4055 p θ ^ (m * i)) ^ k) (aux_decl_230 _ z)
    rw [map_pow φ, h_step_54755, ← aux_eq_lem_15127 ρ, aux_iff_lem_1801.1 ((aux_eq_lem_14197 _ z).trans (congrArg _ h)) q₀, map_pow, map_mul, map_pow, map_pow] at this
    exact this)).imp_right fun w => aux_eq_lem_3237 h2 (mul_pos aux_sym_1305 aux_sym_5270) (aux_lem_22820 aux_sym_6587 q₀ cg) (by rwa [pow_mul])
  have reg : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → z ∈ 𝔱 := fun k aux_sym_5270 z h => (mt.2 z).2 fun w v => by
    have s := fx k aux_sym_5270 w ((h_step_8182.pow k).2.2 w v)
    have := eq_zero_of_prime_lem_13 q₀ aux_sym_6587 aux_sym_5923 s.1 (fx k aux_sym_5270 z h).1 s.2 (fx k aux_sym_5270 z h).2
    rw [← aux_sym_10576.aux_sym_1028 (aux_lem_21868 (aux_sym_1524 _ aux_sym_5436) q₀).2, aux_eq_lem_9353, aux_eq_lem_10834, ← mulVec_zero (aux_sym_1686 q₀ a⁻¹), ← aux_eq_zero_lem_2135] at this
    exact aux_eq_lem_5779 (mulVec_injective_of_isUnit (aux_lem_21868 (aux_sym_1524 _ aux_sym_5436) q₀).1 this)
  obtain ⟨t₀, m₀, aux_sym_5862⟩ := aux_sym_5862 D 𝔱 x mt
  have aux_sym_6979 := fun g (m : g ∈ aux_sym_2902 D p) (h : aux_sym_9778 a 𝔱 g) q => aux_sym_5862 _ _ (aux_lem_21868 (aux_sym_1524 _ (h_step_24928 g m)) q) ((ta g).1 h q)
  have cm : ∀ g ∈ aux_sym_2902 D p, ∀ g' ∈ aux_sym_2902 D p, aux_sym_9778 a 𝔱 g → aux_sym_9778 a 𝔱 g' → g * g' = g' * g := fun g m g' m' h h' => h_step_45438 (aux_eq_lem_11073 fun q => by
    rw [map_mul, map_mul, map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aux_sym_6979 g' m' h' q)
      (Algebra.commute_of_mem_adjoin_singleton_of_commute (aux_sym_6979 g m h q) (Commute.refl _)).symm)
  have aux_sym_8806 : ∀ g ∈ aux_sym_2902 D p, aux_sym_9778 a 𝔱 g → g *ᵥ aux_sym_10311 p (aux_sym_7755 t) = aux_sym_10311 p (aux_sym_7755 t) := fun g m h => aux_iff_lem_1801.2 fun q =>
    aux_sym_5344.aux_sym_35 (aux_lem_21868 (aux_sym_1524 g m) q) m0 (by
      have := congrArg (aux_sym_1686 q) (cm g m _ (aux_mem_lem_2534 (K.aux_mem_lem_2260 aux_sym_5344.1) _) h ((ta _).2 fun q z v => by
        rw [h_step_33103 _ _ aux_sym_7857]; exact (aux_eq_lem_10834 _ z).trans (congrArg _ (h_step_32873.2.2 z v))))
      rwa [map_mul, map_mul, map_pow] at this)
  have aux_sym_8463 : ∀ q, ∀ z ∈ 𝔱, aux_sym_1686 q a⁻¹ *ᵥ aux_decl_230 _ z ∈ auxDef_11078 _ U := fun q z v => by
    rw [← inv_eq_right_inv (A := aux_sym_1686 q a) (B := aux_sym_1686 q a⁻¹) (by rw [← map_mul, r, map_one])]
    refine aux_sym_5155 D U y 𝔱 x ρ gen.1 gen.2.2.2.2 mt h_step_8182 reg _ _ (aux_sym_1686 q (γ ^ f * aux_sym_4055 p θ ^ (m * i))) (aux_lem_21868 (aux_sym_1524 a aux_sym_5702.1) q) ?_
      (fun z v => ?_) z v
    · rw [← map_mul, show ρ.map Rat.cast = aux_sym_1686 q (aux_sym_4055 p ρ) from rfl, ← map_mul, ← h_step_54755, show φ _ = a * _ * a⁻¹ from rfl, mul_assoc, l,
        mul_one]
    · rw [map_mul, map_pow, map_pow, ← mulVec_mulVec, aux_lem_995 (show aux_sym_1686 q (aux_sym_4055 p θ) *ᵥ aux_decl_230 _ z = aux_decl_230 _ z from (aux_eq_lem_10834 θ z).trans
        (congrArg _ (pow_one θ ▸ ((aux_sym_5344.2.2 1 one_pos).2 z).2 (gen.2.2.1 z v))))]
      exact mem_of_submodule_lem_14 (aux_mem_lem_1917 (keep D C _ y u U mk gen.1) aux_sym_6587 q) f _ (aux_mem_lem_205 v)
  refine ⟨⟨aux_sym_5702, ⟨x, mt⟩, fun g n => ⟨⟨fun h => (ta g).2 fun q => (wr D 𝔱 x mt).1 ρ h_step_8182 reg _ _
    (h_step_33612 _ ((I _ ((I _ (aux_mem_lem_2506 aux_sym_5702)).2.2 g n)).2.2 _ (aux_mem_lem_2506 (K.aux_lem_17792 h3 aux_sym_5702))) q) ?_, fun h => ⟨cm g (G2 n) γ h_step_45020.1 h tγ,
      aux_eq_lem_14660 aux_sym_5344.2.1 (aux_sym_1524 g (G2 n)) (aux_sym_8806 g (G2 n) h)⟩⟩, fun g' m' => cm g (G2 n) g' (G2 m')⟩⟩,
    fun z v => aux_mem_lem_2153 fun q => aux_eq_lem_14931 q _ _ ▸ aux_sym_8463 q z v, fun g m h => ⟨aux_sym_8806 g (G2 m) h, fun z v => aux_mem_lem_2153 fun q => ?_⟩⟩
  · have := (((Commute.pow_right h.1 f).mul_right (Commute.pow_right h.2 (m * i))).map φ).map (aux_sym_1686 q)
    rwa [h_step_54755] at this
  rw [aux_eq_lem_14931, ← lv q fun i => aux_sym_10311 p z i q, φv]
  exact aux_mem_lem_1918 (W := (auxDef_11078 _ U).comap (aux_sym_1686 q a⁻¹).mulVecLin) (fun x w => show aux_sym_1686 q a⁻¹ *ᵥ _ ∈ auxDef_11078 _ U by
    rw [aux_sym_10576.aux_sym_1028 (aux_lem_21868 (aux_sym_1524 _ aux_sym_5436) q).2]; exact aux_mem_lem_1734 gen.1.2.1 (aux_sym_8463 q t₀ m₀) _ w) (aux_sym_6979 g (G2 m) h q) _
      (show aux_sym_1686 q a⁻¹ *ᵥ _ ∈ auxDef_11078 _ U by rw [lv]; exact aux_mem_lem_205 v)

end aux_sym_6671.aux_sym_4504.A
