import Proofs.NumberField.NumberFieldPlaceMatrix6

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField NumberField.mixedEmbedding Module
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

abbrev auxDef_14109 := WithLp 2 (euclidean.mixedSpace F × euclidean.mixedSpace F)

def aux_sym_4519 (x : mixedSpace F) (ε : ℝ) : F × F →+ auxDef_14109 F where
  toFun p := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • mixedEmbedding F p.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F p.2 + x * mixedEmbedding F p.1)))
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add, Prod.snd_add]
      abel

def placeSumDef (u v : mixedSpace F) : ℝ :=
  ∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w * v.1 w + ∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (u.2 w * v.2 w).re

end aux_sym_5167.aux_sym_10058
