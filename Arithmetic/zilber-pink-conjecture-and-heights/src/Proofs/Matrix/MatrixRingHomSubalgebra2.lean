import Proofs.Matrix.MatrixRingHomSubalgebra
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealLocalRingDefs3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix X MvPowerSeries
open aux_sym_5566.AuxNs3190 (mem_of_ring_hom_subring_lem)
set_option maxHeartbeats 1000000 in
theorem aux_lem_32458 (aux_sym_3657 : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 10)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e => aux_decl_714 e → AuxNs4736 e) (aux_sym_6857 : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 3)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) localRingRingHomDef) (aux_sym_4711 : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 5)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) AuxNs2621) (aux_sym_847 : auxDef_715) (aux_sym_9957 : auxDef_8135) (aux_sym_1523 : idealDef_93) : coprimeDef := aux_sym_6671.aux_sym_4504.AuxNs4825.up (
  (aux_sym_3657.aux_decl_400 (aux_sym_6857.aux_decl_400 (aux_sym_4711.aux_decl_400 (AuxNs3010.aux_decl_400 aux_sym_847 (aux_exists_lem_268 aux_sym_1523))))).mono fun {_ _ p _} e ⟨J, aux_sym_6857, aux_sym_4711, aux_sym_847, _, aux_sym_1523⟩ r ok N 𝔞 P aux_sym_6313 m M c a ha x E₀ o => by
  replace J := J ok
  obtain ⟨pr, w, -⟩ := J.aux_sym_4114 r N 𝔞
  obtain ⟨x₀, k₀, e0, O, F₀⟩ := J.eq_of_coprime_lem_3 aux_sym_6313 w m c ha o
  obtain rfl := aux_sym_5407 e0
  obtain ⟨⟨f, k⟩, ⟨F, rfl, rfl⟩, -⟩ := J.aux_sym_7575 ha (r := r) pr.wn.1 F₀
  obtain ⟨aux_sym_5336, aux_sym_5555, G₁, ⟨φ₀, l₀, b⟩, q⟩ := aux_iff_lem_1770.1 F
  obtain ⟨_, _, _, -, -, -, -, -, n, n'⟩ := 𝔞.ok
  have a0 := of_ring_hom_lem_48 aux_sym_5336 constantCoeff
  have aux_sym_6713 : k.map constantCoeff ∈ aux_sym_5566.G e.H ⊤ ⊤ := aux_sym_4711 _ a0.1 (by
    obtain ⟨k₁, -, -, aux_sym_442, c₃, z, t, -⟩ := aux_sym_6313
    obtain ⟨E₁, o₁, e₁⟩ := aux_eq_lem_10663 J.aux_lem_226 t m
    obtain ⟨E₂, o₂, e₂⟩ := O
    obtain ⟨g, aux_sym_9945, rfl⟩ := e.fld_1150.aux_sym_9570 _ _ a ha c₃ t.1 _ _ _ _ _ _ o₂ o₁
    refine J.mem_of_ring_hom_lem_24 (e.w.V.subtype.comp e.ι) (mem_of_ring_hom_subring_lem e.K.subtype aux_sym_105 (fun _ _ => trivial) w.1) ?_
    exact (aux_lem_207 _ _ _).symm.trans (aux_decl_336 o₂ (e₂.symm.trans (e₁.trans (Matrix.mul_assoc _ _ _).symm))) ▸
      mul_mem (mem_of_ring_hom_subring_lem e.K.subtype aux_sym_105 (fun _ _ => trivial) aux_sym_442) aux_sym_9945)
  have g1 : k ∈ aux_sym_5566.G e.H ⊤ ⊤ := by
    rw [← nonsing_inv_mul_cancel_right _ k (det_lem_27 (of_ring_hom_lem_48 a0 C))]
    refine mul_mem (aux_sym_6857 _ C _ (aux_lem_31527 aux_sym_5336 (aux_lem_28887 (of_ring_hom_lem_48 a0 C))) fun i j u => ?_) (mem_of_ring_hom_subring_lem (A' := ⊤) (C : e.W →+* aux_sym_4890 1 e.W) (J.aux_sym_8248 (.id _)) (fun _ _ => trivial) aux_sym_6713)
    have : (k * ((k.map constantCoeff).map C)⁻¹ - 1).map constantCoeff = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← aux_lem_25977 (det_lem_27 a0), Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero]
      exact mul_nonsing_inv _ (det_lem_27 a0)
    exact not_isUnit_zero ((congrArg IsUnit (congrFun₂ this i j)).mp (u.map constantCoeff))
  have := (J.aux_sym_7314.2 p e.toLoc).2.2.2.2.2.1
  have aux_sym_7225 : AuxNs3051 e a r.φ _ _ := ⟨φ₀, l₀, aux_lem_18129 b r.ι r.aux_sym_9569.2.1⟩
  obtain ⟨a', ha', κ, h_step_42506, x', g, G₂, aux_sym_6129, aux_sym_4870, s, ⟨φ₁, l₁, b'⟩, q'⟩ := ok.aux_sym_8502 _ (c.pow_left 2) a ha _ _ _ (aux_sym_3807 r) _ r.ρ N _ _ (𝔞.G'.map r.ι)
    ((𝔞.Γ * k).map r.ι) r.res.1 r.res.2.1 (J.aux_sym_297 ha o (J.aux_decl_266 r.aux_sym_3807.1) aux_lem_8257) (fun v => (r.res.2.2.2 _).2 ⟨f v, by simp⟩) aux_sym_7225
    (of_det_lem_20 (aux_sym_9586 _) r.aux_sym_3807.1 (aux_decl_902 q r.ι r.aux_sym_9569.2.1) (J.aux_lem_24327 ha r.aux_sym_3807.1 r.aux_sym_3807.2.1 aux_sym_7225) (det_lem_27 (of_ring_hom_lem_48 aux_sym_5336 _)) (aux_decl_667 aux_sym_5555 _)
      (by rw [aux_lem_17408]; exact aux_sym_7042 n)) (of_ring_hom_lem_53 pr.wn.2 _) (by rw [aux_lem_17408]; exact aux_sym_7042 n')
    (of_ring_hom_lem_133 (aux_lem_22164 (J.aux_lem_8525 aux_sym_6857 (J.aux_mem_lem_2741 aux_sym_847 aux_sym_6313)).1 (aux_lem_2884 (J.aux_sym_8248 C) g1)) _) (aux_decl_902 (aux_sym_828 q pr.aux_sym_1126) r.ι r.aux_sym_9569.2.1)
  rw [← aux_sym_7757, ← aux_eq_lem_14773 r.aux_sym_9569.2.1, aux_eq_lem_14343 q] at s
  rw [← ring_hom_eq_lem_73 r.aux_sym_9569.2.1] at q'
  obtain ⟨al, h_step_41827⟩ := ok.alg _ (c.pow_left 2) a ha _ _ _ (aux_sym_3807 r) N a' ha' κ _ _ _ (aux_lem_24526 r.aux_sym_3807.1 s)
  have := aux_sym_7689.aux_sym_94 r
  have le : (r.ι.comp f).range ⊔ (r.ι.comp C).range ≤ r.ι.range := sup_le (fun _ ⟨_, e⟩ => ⟨_, e⟩) fun _ ⟨_, e⟩ => ⟨_, e⟩
  have up : ∀ v, IsAlgebraic ↥((r.ι.comp f).range ⊔ (r.ι.comp C).range) v → IsAlgebraic r.ι.range v := fun v h =>
    h.ringHom_of_comp_eq (Subring.inclusion le) (RingHom.id r.O)
      (Subring.inclusion_injective _) rfl
  obtain ⟨Γ', hΓ⟩ := (aux_lem_9223 ((J.aux_sym_1573 J.pS).ring_hom_lem_5 pr).up (aux_lem_9638 aux_sym_5336)).2.1
  obtain ⟨f', k', F', t⟩ := aux_sym_1523 r _ _ _ x' G₂ _ g (aux_sym_10933.aux_lem_7800 e ha' l₁) (aux_sym_9957 p _ _ a'.t ⟨a'.aux_sym_6746, a'.aux_sym_7045⟩ a'.aux_sym_4369) aux_sym_6129 (fun i => up _ (al i))
    (fun i j => IsAlgebraic.of_smul (y := (p : r.ι.range) ^ (2 * (2 * N + 0))) (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ fun z =>
      r.aux_sym_3807.1.1.ne_zero (congrArg Subtype.val z))) (by
      have e1 : (g * (aux_sym_7757 r.φ₁ 𝔞.G 𝔞.Γ N * k).map r.ι * Γ'.map r.ι) i j = (p : r.O) ^ (2 * (2 * N + 0)) * g i j := by
        rw [mul_assoc, ← Matrix.map_mul, hΓ]
        simp [mul_apply, one_apply, apply_ite r.ι, mul_comm]
      exact (congrArg (IsAlgebraic r.ι.range) e1).mp (sum_mem fun l _ => mul_mem (up _ (h_step_41827 i l)) (isAlgebraic_algebraMap (⟨_, Γ' l j, rfl⟩ : r.ι.range)) :
        ∑ l, _ * r.ι (Γ' l j) ∈ Subalgebra.algebraicClosure r.ι.range r.O))) aux_sym_4870
    (of_ring_hom_lem_53 pr.wn.2 _) b' q'
  have aux_sym_3262 : ringHomDef_179 a a' r N κ f f' (k'⁻¹ * aux_sym_7757 r.φ₁ 𝔞.G 𝔞.Γ N * k) := ⟨x', _, aux_lem_3969 t, by
    rwa [mul_assoc, ← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (det_lem_27 F'.1)]⟩
  obtain ⟨d, i, I, π, R⟩ := J.aux_sym_3555 r N 𝔞
  obtain ⟨z, Y, aux_sym_7331, -, -, tr⟩ := R.aux_sym_8492 _ (c.pow_left 2) a ha a' ha' κ f f' k k' _ _ aux_sym_3262 F ⟨φ₁, l₁, F'⟩
  obtain ⟨t₀, ev, aux_sym_6589⟩ := R.ex
  obtain ⟨α, y, -, -, _, E', -, o', -⟩ := tr t₀ ev aux_sym_6589
  obtain ⟨y', E'', h_step_39265⟩ := a'.ex _ (e.ι.comp (constantCoeff.comp f')) _ _ o' fun v h =>
    (DFunLike.congr_fun (R.ev t₀ ev aux_sym_6589).2.1 _).symm.trans (congrArg ev ((congrArg i (J.aux_decl_623 ha' h).symm).trans (J.aux_sym_2745 ha' R.pd aux_sym_7331 h)))
  exact ⟨a', _, ⟨y', κ * P.a, _⟩, ha, ha', m, K.aux_lem_15787 h_step_42506 m, f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨⟨φ₁, l₁, F'⟩, E'', h_step_39265, rfl⟩, by
    rwa [mul_assoc, K.aux_eq_lem_4967 J.aux_lem_226 m.1, mul_one]⟩)
end aux_sym_6671.aux_sym_4504.aux_sym_6424
