module
public import Proofs.MvPolynomial.MvpolyLinearMapIdeal
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq8

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]

private theorem alg_hom_lem_26 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o c a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (algHomDef_263 B y c)
        ((1 : T) ⊗ₜ[B] (⟨_, aux_mem_lem_2352 y a c⟩ : aux_sym_7565 B y c)) =
      ((auxDef_4159 B T hy o c)⁻¹ * auxDef_4159 B T hy o a : (T ⊗[B] aux_sym_2624 B y)ˣ) := by
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, auxDef_4159, auxDef_4159, ← map_inv,
    ← map_mul, Units.coe_map]
  change _ = (1 : T) ⊗ₜ[B] _
  congr 1
  ext
  simp [algHomDef_263, auxDef_6989, mul_comm (y o / y c), div_mul_div_cancel₀ (hy o)]

private theorem alg_hom_eq_lem_290 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (algHomDef_263 B y o)
        ((1 : T) ⊗ₜ[B] (⟨_, aux_mem_lem_2352 y a o⟩ : aux_sym_7565 B y o)) = auxDef_4159 B T hy o a := by
  rfl

theorem aux_lem_27679 : auxDef_8601 := by
  intro hk hh hm B K ι T _ _ _ _ _ y hy o hg hc
  refine ⟨fun G hG => ?_, fun d G hG h0 c => ?_⟩
  · have h := congrArg (Algebra.TensorProduct.map (AlgHom.id T T) (algHomDef_263 B y o))
      (RingHom.mem_ker.1 ((hk B K ι T y o hy hg).ge (Ideal.mem_sup_left hG)))
    rw [comp_aeval_apply, map_zero] at h
    simpa only [alg_hom_eq_lem_290 hy] using h
  · have h : aeval (fun a => (1 : T) ⊗ₜ[B] (⟨_, aux_mem_lem_2352 y a c⟩ : aux_sym_7565 B y c)) G = 0 := by
      refine hc c ?_
      rw [comp_aeval_apply, map_zero]
      simp only [alg_hom_lem_26 hy o c, Units.val_mul]
      rw [aeval_lem_22 hG, h0, mul_zero]
    have hG' := (hk B K ι T y c hy hg).le (RingHom.mem_ker.2 h)
    refine hh T ι _ c d G (hm B T ι (algebraMap B T) (aux_decl_31 B y) fun H hH m => ?_) hG hG'
    exact RingHom.mem_ker.2 (hg H (RingHom.mem_ker.1 hH) m)

end aux_sym_5167.aux_sym_6953.AuxNs1443
