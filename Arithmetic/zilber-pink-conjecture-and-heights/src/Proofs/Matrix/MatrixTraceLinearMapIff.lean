import Proofs.MvPolynomial.MvpolyPolyMatrix175
import Proofs.Matrix.MatrixTraceSubmoduleLt3
import Proofs.IntermediateField.IntermediateFieldMatrixDetEqZero2
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.M
open Matrix Complex aux_sym_6671.Lie aux_sym_6671.L aux_sym_6671.Top aux_sym_6671.Top.U aux_sym_6671.LT.M.aux_sym_96
open scoped ComplexOrder
variable {n r : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} {E : aux_sym_6424} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem aux_lem_2037 (P : AuxNs2409 L J E A ⊤) (aux_sym_5952 : J ∈ aux_sym_8060 L) (cm : aux_sym_3590 E) (aux_sym_1303 : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ R : aux_sym_96 L J E s,
      (∀ x, R.ρ x = 0 ↔ ∀ i, aux_sym_1028 L ℂ x (P.e i) = 0 ∧ aux_sym_1028 L ℂ x (P.f i) = 0) ∧
        ∀ M, (∀ x, M * R.ρ x = R.ρ x * M) → ∃ w : ℂ, M = w • 1 := by
  have : LieAlgebra.IsKilling ℂ (G L) := aux_lem_29580 L ℂ aux_sym_5952
  obtain ⟨ϖ, ⟨aux_sym_6643, w⟩, aux_sym_8248⟩ := aux_sym_1303
  have d := det_ne_zero_lem_42 P.aux_sym_1814.1
  have t := P.aux_sym_1814.1.two
  obtain ⟨s, a, aux_sym_8801, aux_sym_2926⟩ := aux_lem_23118 d w
  have r' := aux_lem_9844 t P.aux_sym_1814.1.neg aux_sym_8801 aux_sym_2926
  have top := aux_sym_4373.top P aux_sym_5952 cm
  obtain ⟨sf, aux_sym_1168⟩ : _ ∧ AuxNs297 (L := G L) A P.e P.f := aux_sym_4373.aux_sym_1168 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := aux_sym_1168.matrix_linear_map_eq_zero_of_det_lem d t ne r' aux_eq_lem_1928 top
  have o := (a 0).2 .z
  have ne' : ∀ i, aux_sym_9407 s i ≠ 0 := fun i => (P.aux_sym_1814.1.con {i | aux_sym_9407 s i ≠ 0} ((Function.ne_iff.1 aux_sym_6643).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (complex_eq_lem_700 t aux_sym_8801 aux_sym_2926 i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have aux_sym_6829 : ∀ i p q, aux_sym_9407 s i p q ∈ E := fun i p q => by rw [aux_sym_9407, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have aux_sym_5608 : ∀ M, (∀ x, M * ρ x = ρ x * M) → ∃ w : ℂ, M = w • 1 := fun M u => by
    obtain ⟨e, k⟩ := eq_of_matrix_det_lem_48 d t aux_sym_8801 aux_sym_2926 (M := M) fun i => ⟨by rw [← (val i).1]; exact u _, by rw [← (val i).2]; exact u _⟩
    have y : ∀ m (b : aux_decl_482 A ϖ m), M.diag ⟨m, (a m).2 b⟩ = M.diag ⟨0, o⟩ := fun m b => by
      induction b with
      | z => rfl
      | s m i b ih => exact (k ⟨m, (a m).2 b⟩ i).trans ih
    exact ⟨M.diag ⟨0, o⟩, e.trans ((congrArg diagonal (funext fun m : s => y m ((a m).1 m.2))).trans (smul_one_eq_diagonal _).symm)⟩
  refine ⟨s, ⟨0, o⟩, ⟨ρ, _, lie, aux_sym_1558 (L := G L) top lie val z, mem_of_matrix_linear_map_lem ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (aux_sym_6829 i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (aux_sym_6829 i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (aux_sym_4373.aux_sym_9789 P cm i))) _, ?_⟩, aux_sym_3752 (linearMapComplexDef_34 L) aux_sym_5353 aux_eq_lem_9080 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => aux_eq_zero_lem_300 aux_sym_5952 (ext_of_mulVec_single fun l => (aux_sym_4373.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, fun x => ⟨aux_decl_255 (L := G L) top lie val aux_sym_1168 r' d t ne ne', z x⟩, aux_sym_5608⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [aux_sym_1028, aux_sym_211, u, v, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : aux_sym_3583 n ℂ) := congrArg (fun w : aux_sym_3583 n ℂ => σ ∘ w)
      (aux_decl_255 (L := G L) top lie val aux_sym_1168 r' d t ne ne' (b σ.symm) i).1
    rwa [complex_eq_lem_65, aux_eq_lem_7625, aux_decl_149] at this
  obtain ⟨q, hq⟩ := aux_decl_431 (L := G L) (x := σ.symm ∘ aux_sym_135 J) lie val z aux_sym_1168 d (complex_eq_lem_700 t aux_sym_8801 aux_sym_2926) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(complex_eq_lem_194 (P.aux_sym_4448 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (complex_eq_lem_194 (aux_sym_4373.aux_sym_106 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := aux_eq_lem_9399 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (aux_sym_8248 _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (aux_sym_4373.aux_sym_178 P aux_sym_5952 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((aux_sym_4373.aux_sym_1168 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, sum_prod_eq_of_finset_lem, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem aux_sym_96.matrix_iff_lem_4 (R : aux_sym_96 L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ R' : aux_sym_96 L J E τ, ∀ x, R'.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o ∧ (R'.ρ x = 0 ↔ R.ρ x = 0) := by
  obtain ⟨Φ, d, a, b, c⟩ := matrix_trace_eq_zero_of_intermediate_field_lem (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.aux_sym_6188 k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, fun x => ⟨d _, a _, fun u => (congrArg Φ u).trans (map_zero Φ)⟩⟩
  · have := congrArg Φ (R.aux_sym_3752 x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.aux_sym_4448 σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩

theorem eq_of_trace_complex_lem (R : aux_sym_96 L J E (Fin (r + 1))) {e : Fin r → aux_sym_3583 n ℂ} (h : ∀ i, R.ρ (e i) = single i.castSucc i.succ 1 ∧ e i ∈ R.aux_sym_7508)
    {B} (t : trace B = 0) : ∃ x ∈ R.aux_sym_7508, R.ρ x = B := mem_of_matrix_trace_lem (R.aux_sym_7508.map R.ρ) (by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
  exact ⟨_, aux_sym_5836 v x, R.lie x y⟩) (fun i => ⟨⟨_, (h i).2, (h i).1⟩, _, R.aux_sym_7508.smul_mem (-R.h i.succ / R.h i.castSucc)
    (aux_mem_lem_968 (h i).2), Matrix.ext fun p q => mul_left_cancel₀ (R.aux_sym_284 p) (by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_left_comm, R.aux_decl_436, (h i).1, single_apply, single_apply,
        if_congr and_comm rfl rfl]
      split_ifs with d
      · rw [← d.1, ← d.2, star_one, neg_one_mul, mul_neg, div_mul_cancel₀ _ (R.aux_sym_284 _), neg_neg, mul_one]
      · simp)⟩) t
theorem aux_sym_4998 : aux_sym_10769.matrixSubmoduleComplexDef_8 := fun D E _ _ P cm z aux_sym_1303 => by
  obtain ⟨s, a, R₀, aux_sym_6806, aux_sym_5608⟩ := aux_lem_2037 P D.mem cm aux_sym_1303
  have := a.card_pos
  have := a.to_subtype
  obtain ⟨R, c⟩ := R₀.matrix_iff_lem_4 (Fintype.equivFinOfCardEq (α := s × Fin 3) (n := s.card * 3 - 1 + 1) (by simp; omega)).symm
  obtain ⟨D', α, aux_sym_8407, -, aux_sym_6691, P', aux_sym_5404, R', -, k, -, e⟩ := R.aux_sym_6786 cm (by omega) z
  have q : ∀ b, ad D'.L ℂ b * aux_sym_10769.aux_decl_38 α = 0 ↔ ∀ x, ad D'.L ℂ b *ᵥ aux_sym_3042 ℂ α *ᵥ x = 0 := fun b => ext_iff_mulVec.trans
    (forall_congr' fun x => by rw [zero_mulVec, ← mulVec_mulVec]; rfl)
  have q' : ∀ (σ : ℂ ≃+* ℂ) b, ad D'.L ℂ b * aux_sym_10769.aux_decl_38 α = 0 → ad D'.L ℂ (σ ∘ b) * aux_sym_10769.aux_decl_38 α = 0 := fun σ b u => (q _).2 fun x => by
    rw [← aux_eq_lem_7625 σ x, ← aux_sym_178, ← complex_eq_lem_65, (q b).1 u, aux_decl_149]
  refine ⟨D', α, aux_sym_8407, aux_sym_6691, ⟨⟨1, fun _ => _, fun _ => _, fun _ => ⊤, fun _ => P', cm, ⟨iSup_const, fun i j d =>
    (d (Subsingleton.elim i j)).elim⟩, fun _ => ⟨aux_sym_5404.1, aux_sym_8143.1, by omega, aux_sym_5404.2⟩⟩⟩, aux_lem_20427 P' D'.mem, fun σ =>
    ⟨LinearMap.ker (R'.aux_sym_68 σ), fun x y u => (R'.complex_eq_lem_227 σ x y).trans (by rw [LinearMap.mem_ker.1 u, mul_zero, zero_mul, sub_zero]),
    fun x => ?_⟩, fun x u v => R'.inj x fun σ => aux_sym_4138 _ (fun x => (c x).1) aux_sym_5608 (fun y => sub_eq_zero.1 ?_) (fun B t w => ?_) (R'.tr _)⟩
  · have y : ∀ w, aux_sym_1028 D.L ℂ (σ.symm ∘ x) w = 0 ↔ aux_sym_1028 D.L ℂ x (σ ∘ w) = 0 := fun w => ⟨fun u => by
      rw [aux_sym_1028, ← aux_eq_lem_7625 σ x, ← complex_eq_lem_65, show _ *ᵥ w = 0 from u, aux_decl_149], fun u => by rw [aux_sym_1028, ← aux_sym_2848 σ w, ← complex_eq_lem_65, show _ *ᵥ σ ∘ w = 0 from u, aux_decl_149]⟩
    rw [LinearMap.mem_ker, aux_eq_lem_9843, show σ.symm ∘ (aux_sym_10769.aux_decl_38 α *ᵥ x) = _ from aux_sym_178 σ.symm x, k]
    exact (σ.mapMatrix.map_eq_zero_iff.trans ((c _).2.trans (aux_sym_6806 _))).trans (forall_congr' fun i => and_congr (y _) (y _))
  · rw [← k, ← R'.lie, (q _).1 (q' σ x u), map_zero]
  · obtain ⟨b, m, rfl⟩ := eq_of_trace_complex_lem R' e t
    rw [← sub_eq_zero, ← R'.lie, ← aux_eq_lem_7625 σ b, ← complex_eq_lem_65, show _ *ᵥ σ.symm ∘ b = 0 from v _ (q' _ b ((q b).2 fun y => ?_)), aux_decl_149, map_zero]
    rw [aux_eq_lem_10312, neg_eq_zero]
    exact aux_eq_lem_6575 cm (aux_sym_5836 m _) (zero_mem _) (by rw [R'.lie, k, w, sub_self, map_zero])
end aux_sym_6671.LT.M
