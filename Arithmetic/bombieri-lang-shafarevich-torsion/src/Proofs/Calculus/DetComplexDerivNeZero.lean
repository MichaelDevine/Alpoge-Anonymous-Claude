import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.Topology.ComplexTendstoNhds2

set_option autoImplicit false
open Filter Topology
namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_6529
variable {n a : ℕ} {Z Y : AuxNs6851 n} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} {c : AuxStruct121 n Z.M}

theorem aux_sym_8781 (pl : detComplexEventuallyDef_2) (h : auxDef_2363 a Z Γ) (hc : complexDerivDef_28 c) {x : Z.M} (m : x ∈ c.source) : (aux_sym_211 (toP c (c x))).det ≠ 0 :=
  (pow_ne_zero_iff h.1.ne').1 (left_ne_zero_of_mul ((pl n a Z Γ h).1 c x hc m).2.1)

theorem aux_decl_22 (pl : detComplexEventuallyDef_2) (cl : AuxNs6112) (h : AuxNs151 a Z Γ Y π Ω) (hc : complexDerivDef_28 c) {y : Y.M} (m : π y ∈ c.source) :
    ContinuousAt (fun w => (aux_sym_211 (toP c (c (π w)))).det * Ω w) y := by
  obtain ⟨-, -, k₁, k₂, -⟩ := cl n a Z Γ Y π Ω h
  obtain ⟨c', m', u⟩ := k₁ c y m
  obtain ⟨h', k, -⟩ := k₂ c' c u
  have e : ∀ d : AuxStruct121 n Y.M, aux_sym_4476 1 Ω d = detComplexDef_3 Ω d := fun d => funext fun z => by rw [aux_sym_4476, detComplexDef_3, pow_one]
  have p : auxDef_2363 1 Y Ω := ⟨one_pos, fun w => ⟨(pow_ne_zero_iff h.aux_sym_3187.1.ne').1 ((h.pow w).trans_ne (h.aux_sym_3187.2 _).1),
    (h.top w).imp fun d l => ⟨l.1, l.2.1, (e d).symm ▸ l.2.2⟩⟩⟩
  have q : DifferentiableAt ℂ (aux_sym_4476 1 Ω c') (c' y) := Filter.Eventually.self_of_nhds ((pl n 1 Y Ω p).1 c' y (h' hc) m').1
  refine (q.continuousAt.comp (c'.continuousAt m')).congr ?_
  filter_upwards [c'.open_source.mem_nhds m'] with w l
  rw [Function.comp_apply, aux_sym_4476, pow_one, c'.left_inv l, (k _ (c'.map_source l)).2.2.1, (u w l).2]
end aux_sym_6529

theorem aux_lem_7825 : AuxStruct12 → detComplexEventuallyDef_2 → AuxNs6112 → auxDef_5546 := by
  intro _ pl cl n a Z Γ Y π Ω h Z₀ Γ₀ Y₀ π₀ Ω₀ Φ h₀ ⟨ρ, r⟩
  have k₀ := (cl n a Z₀ Γ₀ Y₀ π₀ Ω₀ h₀).1
  refine aux_sym_6529.lift Φ k₀ (cl n a Z Γ Y π Ω h).1 h₀.pow h.pow h₀.bij h.bij (fun x => (r x).1)
    (fun x => (pow_ne_zero_iff h.aux_sym_3187.1.ne').1 (left_ne_zero_of_mul ((r x).1.trans_ne (h.aux_sym_3187.2 _).1))) fun y => ?_
  obtain ⟨c₀, c, a₀, a₁, m₀, m, k⟩ := (r (π₀ y)).2
  refine ⟨fun x => (aux_sym_211 (toP c (c x))).det, aux_sym_6529.aux_sym_8781 pl h.aux_sym_3187 a₁ m, fun w e => aux_sym_6529.aux_decl_22 pl cl h a₁ (e.symm ▸ m),
    ((k.comp k₀.continuousAt).mul (aux_sym_6529.aux_decl_22 pl cl h₀ a₀ m₀)).congr ?_⟩
  filter_upwards [k₀.continuousAt.preimage_mem_nhds (c₀.open_source.mem_nhds m₀)] with w l
  have d := aux_sym_6529.aux_sym_8781 pl h₀.aux_sym_3187 a₀ l
  simp only [Function.comp_apply, Pi.mul_apply]
  field_simp

end aux_sym_7646.aux_sym_8701
