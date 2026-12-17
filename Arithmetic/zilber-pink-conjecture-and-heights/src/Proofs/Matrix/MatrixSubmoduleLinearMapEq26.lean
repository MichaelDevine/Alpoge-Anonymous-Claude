import Proofs.Matrix.MatrixSubmodulePrimeDefs
import Proofs.Matrix.MatrixFinrankSubmoduleEqZero8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.LT.A AuxNs6498.AuxNs6648 Complex Submodule
open Top (AuxStruct28)
variable {D : AuxStruct54} {E : Top.aux_sym_6424} {p : AuxStruct28 D E} (a : p.AuxNs366) (j : Fin p.m)
include a

theorem aux_eq_lem_1079 (σ l) : ∃ ρ, (p.P j).μ ρ = (p.P j).μ σ - p.A j *ᵥ Pi.single l ((p.P j).μ σ l) :=
  a j σ _ ⟨_, .s 0 l .z, by simp⟩
theorem aux_ne_zero_lem_798 (l) : ∃ σ, (p.P j).μ σ l ≠ 0 := by
  obtain ⟨-, aux_sym_4960, -, σ, h⟩ := p.aux_sym_7902 j
  refine Set.eq_univ_iff_forall.1 ((p.P j).aux_sym_1814.1.con {l | ∃ σ, (p.P j).μ σ l ≠ 0} ((Function.ne_iff.1 h).imp fun _ u => ⟨σ, u⟩) ?_) l
  rintro i ⟨σ, u⟩ k d
  obtain ⟨ρ, e⟩ := aux_eq_lem_1079 a j σ i
  by_contra! z
  simp only [Set.mem_setOf_eq, not_exists, not_not] at z
  simpa [z, u, d, show p.A j k i = p.A j i k from congrFun₂ aux_sym_4960 i k] using congrFun e k
theorem aux_ne_zero_lem_717 {v} (h : v ≠ 0) : ∃ σ, v ⬝ᵥ (p.P j).μ σ ≠ 0 := by
  by_contra! z
  obtain ⟨l, u⟩ := complex_ne_zero_lem_76 (p.P j) h
  obtain ⟨σ, w⟩ := aux_ne_zero_lem_798 a j l
  obtain ⟨ρ, e⟩ := aux_eq_lem_1079 a j σ l
  have := z ρ
  rw [e, dotProduct_sub, z, dotProduct_mulVec, dotProduct_single, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim (Int.cast_ne_zero.1 u) w
theorem aux_mem_lem_1712 {x} (h : ∀ σ, B D.L (S σ (aux_sym_135 D.y₀)) x = 0) : x ∈ T p := (aux_sym_5469 p).2 fun j τ i => by
  obtain ⟨q, R⟩ := aux_sym_676 D.mem (aux_mem_lem_925 p j)
  have t := aux_sym_9805 (p.P j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S τ.symm x) ((p.P j).e i)) (by simp) (aux_lem_26841 _ i) (t.e0 i) ⟨aux_mem_lem_925 p j _ _ (aux_mem_lem_1976 i), fun l => by
    obtain ⟨σ, w⟩ := aux_ne_zero_lem_798 a j l
    obtain ⟨ρ, e⟩ := aux_eq_lem_1079 a j σ l
    replace e : ∀ i, ((p.P j).μ ρ i : ℂ) = (p.P j).μ σ i - p.A j i l * (p.P j).μ σ l := fun i => by
      rw [e, Pi.sub_apply, mulVec, dotProduct_single, Int.cast_sub, Int.cast_mul]
    have y : ∀ (σ : aux_sym_5908) v (m : ℤ), B D.L (aux_sym_135 D.y₀) (S σ v) = (I * m) • S σ v → B D.L (S σ.symm (-I • aux_sym_135 D.y₀)) v = (m : ℂ) • v :=
      fun σ v m u => by
        rw [← aux_eq_lem_4070 σ v, ← aux_eq_lem_8101, map_smul, LinearMap.smul_apply, u, smul_smul, eq_of_complex_lem_864, neg_mul, ← mul_assoc, I_mul_I]; simp
    have ye := fun σ i => y σ _ _ (aux_sym_4448 (p.P j) σ i)
    have aux_sym_886 := fun σ i => y σ _ (-(p.P j).μ σ i) ((aux_sym_7270 (p.P j) p.cm σ i).trans (by simp))
    have k : ∀ v ∈ W (p.P j), B D.L (S σ.symm (-I • aux_sym_135 D.y₀) - S ρ.symm (-I • aux_sym_135 D.y₀) - ((p.P j).μ σ l : ℂ) • aux_sym_231 (p.P j) l) v = 0 :=
      aux_iff_lem_929.1 (aux_lem_12184 aux_lem_33340 fun i => by
        simp only [mem_bot, map_sub, map_smul (B D.L), LinearMap.sub_apply, LinearMap.smul_apply, ye, aux_sym_886, t.he, t.aux_sym_106, smul_smul, ← sub_smul,
          Int.cast_neg, e]
        exact ⟨smul_eq_zero_of_left (by ring) _, smul_eq_zero_of_left (by ring) _⟩)
    have z : ∀ σ : aux_sym_5908, B D.L (S σ (-I • aux_sym_135 D.y₀)) (S τ.symm x) = 0 := fun σ => by
      rw [eq_of_complex_lem_834, aux_eq_lem_10052, eq_of_complex_lem_864, map_smul, LinearMap.smul_apply, h, smul_zero, map_zero]
    have aux_sym_5336 := k _ (aux_mem_lem_925 p j (S τ.symm x) _ (aux_mem_lem_1976 i))
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, aux_sym_7980 (S _ (-I • aux_sym_135 D.y₀)), z, ye, map_zero, LinearMap.zero_apply,
      zero_add, ← sub_smul, sub_eq_zero, e] at aux_sym_5336
    rw [sub_sub_cancel, mul_comm, mul_smul] at aux_sym_5336
    rw [single_one_vecMul]
    exact smul_right_injective _ (Int.cast_ne_zero.2 w : ((p.P j).μ σ l : ℂ) ≠ 0) aux_sym_5336.symm⟩
  exact ⟨τ c, by rw [← eq_of_complex_lem_864, e, aux_eq_lem_8101, aux_eq_lem_4214]⟩
omit a
variable {𝔱 : aux_sym_5898 D.n} {l : ℕ} {H : aux_sym_7836.AuxNs4060 D.n l} {P : aux_sym_5046 D.n ℂ} (m : aux_sym_6412 D 𝔱 H P) {o : Fin D.n}
include m
theorem aux_sym_6412.aux_sym_7635 (z) : P *ᵥ P⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 m.un), one_mulVec]
theorem aux_sym_6412.aux_sym_9412 {x y} (h : P *ᵥ x = P *ᵥ y) : x = y := mulVec_injective_iff_isUnit.2 m.un h
theorem aux_sym_6412.aux_decl_11 (x y) : P *ᵥ B H.L x y = B D.L (P *ᵥ x) (P *ᵥ y) := by rw [complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec, m.hm, ← mulVec_mulVec]
theorem aux_sym_6412.aux_decl_457 (i) : P *ᵥ aux_sym_8738 i ≠ 0 := fun u => aux_ne_zero_lem_291 (m.aux_sym_9412 (u.trans (mulVec_zero P).symm))
theorem aux_sym_6412.aux_lem_22552 (aux_sym_543 : H.wt o ≠ 0) (σ) : ∃ i, ∃ c : ℂ, c ≠ 0 ∧ S σ (P *ᵥ aux_sym_8738 o) = c • P *ᵥ aux_sym_8738 i := by
  have u : P *ᵥ (P⁻¹ * P.map σ) *ᵥ aux_sym_8738 o = S σ (P *ᵥ aux_sym_8738 o) := by
    rw [← mulVec_mulVec, m.aux_sym_7635, eq_of_matrix_complex_lem_243, show S σ (aux_sym_8738 o) = aux_sym_8738 o from funext fun i => show σ (aux_sym_8738 o i) = _ by simp [Pi.single_apply, apply_ite σ]]
  obtain ⟨i, v⟩ : ∃ i, (P⁻¹ * P.map σ) i o ≠ 0 := by
    by_contra! z
    rw [mulVec_single_one, show col _ o = 0 from funext z, mulVec_zero] at u
    exact aux_ne_zero_lem_852 (m.aux_decl_457 o) u.symm
  exact ⟨i, _, v, by rw [← u, (m.sj σ).aux_sym_139 v ((m.sj σ).aux_ne_zero_lem_383 v aux_sym_543), mulVec_smul]⟩
include a
theorem aux_mem_lem_1642 {h} (u : h ∈ aux_sym_8497 H) : P *ᵥ h ∈ T p := aux_mem_lem_1712 a fun σ => by
  have : S σ (aux_sym_135 D.y₀) ∈ aux_sym_13 𝔱 := aux_lem_4604 (V := (aux_sym_13 𝔱).comap (S σ)).2 (fun v w => show S σ (LT.A.aux_decl_38 v) ∈ aux_sym_13 𝔱 by
    rw [show S σ (LT.A.aux_decl_38 v) = LT.A.aux_decl_38 v from funext fun i => map_ratCast σ _]; exact aux_sym_8779.2 w) (aux_lem_1289.2 m.aux_sym_7269.1.2.2)
  rw [← m.aux_sym_7635 (S σ _)] at this ⊢
  rw [← m.aux_decl_11, aux_eq_zero_lem_194 m.σ ((m.aux_sym_1814 _).1 this) u, mulVec_zero]
theorem aux_mem_lem_1824 {t} (u : t ∈ T p) : P⁻¹ *ᵥ t ∈ aux_sym_8497 H :=
  aux_mem_lem_1709 m.σ fun h v => m.aux_sym_9412 (by rw [m.aux_decl_11, m.aux_sym_7635, aux_eq_zero_lem_263 (aux_mem_lem_1642 a m v) u, mulVec_zero])
theorem complex_sum_eq_lem_67 (τ : aux_sym_5908) {h} (u : h ∈ aux_sym_8497 H) : ∃ c : _ → ℂ, ∀ w x, AuxNs6498.AuxNs6648.aux_sym_9454 (p.P j) w x →
    B D.L (P *ᵥ h) (S τ x) = τ (∑ k, w k * c k) • S τ x :=
  (complex_sum_eq_lem_39 (aux_lem_16898 p τ.symm _ (aux_mem_lem_1642 a m u)) j).imp fun c e w x v => by rw [eq_of_complex_lem_834, e w x v, eq_of_complex_lem_864]
theorem aux_lem_3931 (aux_sym_543 : H.wt o ≠ 0) : ∃ j τ w x, w ≠ 0 ∧ AuxNs6498.AuxNs6648.aux_sym_9454 (p.P j) w x ∧ P *ᵥ aux_sym_8738 o = S τ x := by
  by_contra! z
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (aux_sym_3583 D.n ℂ), ∀ y, y ∈ V ↔ (P⁻¹ *ᵥ y) o = 0 :=
    ⟨LinearMap.ker ((LinearMap.proj o).comp P⁻¹.mulVecLin), fun _ => Iff.rfl⟩
  have := (hV _).1 (all p (fun j τ y u => span_le (p := comap (S τ) V).2 (by
    rintro y (⟨i, rfl⟩ | ⟨-, w, aux_sym_6643, -, v⟩)
    · exact (hV _).2 (aux_mem_lem_1824 a m (aux_lem_16898 p τ _ (aux_mem_lem_1744 p j i)) o aux_sym_543)
    refine (hV (S τ y)).2 (by_contra fun d => ?_)
    obtain ⟨c, e⟩ := mem_span_singleton.1 (mem_of_submodule_complex_lem_3 m.σ (W := ℂ ∙ P⁻¹ *ᵥ S τ y) (fun h u _ s => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 s
      obtain ⟨b, e⟩ := complex_sum_eq_lem_67 a j m τ u
      exact mem_span_singleton.2 ⟨c * τ (∑ k, w k * b k), m.aux_sym_9412 (by
        rw [m.aux_decl_11, mulVec_smul, mulVec_smul, m.aux_sym_7635, map_smul, e w _ v, smul_smul])⟩) (mem_span_singleton_self _) d aux_sym_543)
    exact z j τ w (τ.symm c • y) aux_sym_6643 ⟨smul_mem _ _ v.1, fun i => by rw [map_smul, v.2, smul_comm]⟩ (by
      rw [← e, mulVec_smul, m.aux_sym_7635, eq_of_complex_lem_864, τ.apply_symm_apply])) ((aux_sym_676 D.mem (aux_mem_lem_925 p j)).choose_spec.span u)) (P *ᵥ aux_sym_8738 o))
  rw [m.aux_sym_9412 (m.aux_sym_7635 _)] at this
  simp at this
theorem aux_lem_14833 {τ w x y i} {c : ℂ} (aux_sym_4220 : AuxNs6498.AuxNs6648.aux_sym_9454 (p.P j) w x) (aux_sym_10634 : AuxNs6498.AuxNs6648.aux_sym_9454 (p.P j) (-w) y) (e : P *ᵥ aux_sym_8738 o = S τ x) (v : c ≠ 0)
    (u : S τ y = c • P *ᵥ aux_sym_8738 i) : H.wt o + H.wt i = 0 := funext fun r => Int.cast_injective (α := ℂ) (by
  obtain ⟨h, h1, h2⟩ := aux_exists_lem_4 m.σ (Pi.single r 1)
  obtain ⟨c, b⟩ := complex_sum_eq_lem_67 a j m τ h1
  have aux_sym_8407 := b _ _ aux_sym_4220
  have aux_sym_6691 := b _ _ aux_sym_10634
  rw [← e, ← m.aux_decl_11, aux_eq_lem_7534 h1, mulVec_smul, h2] at aux_sym_8407
  rw [u, map_smul, ← m.aux_decl_11, aux_eq_lem_7534 h1, mulVec_smul, h2, smul_comm] at aux_sym_6691
  replace aux_sym_8407 := smul_left_injective ℂ (m.aux_decl_457 o) aux_sym_8407
  replace aux_sym_6691 := smul_left_injective ℂ (smul_ne_zero v (m.aux_decl_457 i)) aux_sym_6691
  simp only [dotProduct_single, mul_one, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, map_neg] at aux_sym_8407 aux_sym_6691
  rw [Pi.add_apply, Int.cast_add, aux_sym_8407, aux_sym_6691, add_neg_cancel, Pi.zero_apply, Int.cast_zero])
omit a m

theorem aux_sym_10991 : auxDef_3777 := fun D 𝔱 l H P ⟨E, p, a⟩ m o aux_sym_543 => by
  obtain ⟨j, τ, w, x, aux_sym_6643, aux_sym_4220, e⟩ := aux_lem_3931 a m aux_sym_543
  have x0 : x ≠ 0 := fun u => m.aux_decl_457 o (by rw [e, u, map_zero])
  obtain ⟨ρ, d⟩ := aux_ne_zero_lem_717 a j aux_sym_6643
  refine ⟨⟨τ.symm.trans ρ, ?_⟩, (W (p.P j)).comap (S τ.symm), fun y z u => ?_, ?_, fun σ => ?_⟩
  · rw [e, ← aux_eq_lem_10052, aux_eq_lem_4070, aux_sym_4220.aux_sym_4448 p.cm]
    exact smul_ne_zero (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)) (aux_ne_zero_lem_852 x0)
  · rw [mem_comap, aux_eq_lem_8101]
    exact aux_mem_lem_925 p j _ _ u
  · rw [mem_comap, e, aux_eq_lem_4070]
    exact aux_sym_4220.1
  obtain ⟨χ, s⟩ : ∃ χ, S σ (P *ᵥ aux_sym_8738 o) = S τ (S χ x) := ⟨(τ.trans σ).trans τ.symm, by rw [e, ← aux_eq_lem_10052 τ.symm, aux_eq_lem_4214, aux_eq_lem_10052]⟩
  by_cases q : aux_sym_360 E χ (.refl ℂ)
  swap
  · refine .inr fun z u => ?_
    have := (aux_sym_9805 (p.P j)).aux_sym_1126 (p.aux_sym_7902 j).1 q aux_sym_4220.1 (mem_comap.1 u)
    rw [s, ← aux_eq_lem_4214 τ z, ← aux_eq_lem_8101]
    exact (congrArg (S τ) this).trans (map_zero _)
  refine .inl ((of_complex_lem_411 (P := p.P j) p.cm q).elim (fun k => ?_) fun k => ?_)
  · obtain ⟨c, u⟩ := (aux_sym_676 D.mem (aux_mem_lem_925 p j)).choose_spec.line w x _ aux_sym_6643 aux_sym_4220 x0 (k w x aux_sym_4220)
    exact ⟨o, τ c, .inl rfl, by rw [s, ← u, eq_of_complex_lem_864, e]⟩
  obtain ⟨i, c, v, u⟩ := m.aux_lem_22552 aux_sym_543 σ
  exact ⟨i, c, .inr (aux_lem_14833 a j m aux_sym_4220 (k w x aux_sym_4220) e v (s.symm.trans u)), u⟩

end aux_sym_6671.aux_sym_6390.aux_sym_8820
