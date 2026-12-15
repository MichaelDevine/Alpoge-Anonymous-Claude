module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.AbelianHeights.DualAbelianHeightsIff
public import Proofs.ArtinGalois.DualArtinGalois30
public import Proofs.CoreArithmetic.NeronCoreArithmeticEqPart6
public import Proofs.AbelianHeights.NeronMatrixLinearEq

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain Neron ArtinGaloisNs2892 Module
open scoped nonZeroDivisors

public theorem submodule_eq_lem_72 : IsCoreArithmeticEqPred2336 := by
  rintro K₀ g L K _ _ _ _ m _ H convex_measure_prop_lem_1812 ⟨c₀, hc₀, ne⟩ sub ⟨I, I₀, rfl, le⟩
  let 𝔟 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers L (𝓞 L) (m.primeSpectrumCoeffDef L K)
      zero_mem' := fun O _ _ => by rw [map_zero, zero_smul]; exact WittSubspaceIdealsNs.matrix_linear_eq_lem_11186 _
      add_mem' := fun ha hb O h k => by rw [map_add, add_smul]; exact WittSubspaceIdealsNs.matrix_linear_prop_lem_244 (ha O h k) (hb O h k)
      smul_mem' := fun r c hc O h k => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact WittSubspaceIdealsNs.abelian_heights_prop_lem_114 (fun _ hx _ hy => O.mul_mem hx hy) (k r) (hc O h k) }
  let J : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔟, FractionalIdeal.isFractional_of_le sub⟩
  have J₀ : J ≠ 0 := fun q => ne (FractionalIdeal.eq_zero_iff.1 q c₀ hc₀)
  have basis := ((K₀.core_arithmetic_eq_lem_14966 L K g).1 m).1
  obtain ⟨L₁, _, _, a, h⟩ := K₀.core_arithmetic_eq_lem_6562 g L K m I 1 I₀ one_pos convex_measure_prop_lem_1812 ⟨L, _, ‹_›, RingHom.id L, by
    intro L' K' _ _ _ _ _ b hb j hj w' c hc
    obtain rfl : j = b := RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
    let _ := j.toAlgebra
    obtain ⟨a'⟩ : Nonempty (L' →+* ArtinGaloisStruct462) := ⟨(IsAlgClosed.lift : L' →ₐ[ℚ] ArtinGaloisStruct462)⟩
    obtain ⟨s, hs'⟩ := (K₀.core_arithmetic_eq_lem_21558 L' a').1 w'
    obtain ⟨w, hs⟩ := (K₀.core_arithmetic_eq_lem_21558 L (a'.comp j)).2.1 s
    obtain ⟨O, matrix_linear_le_lem_2338, matrixLinearDef_184, val_iff_lem_392⟩ := ideal_eq_lem_84 L K g _ J J₀ rfl w
    obtain ⟨T, hT⟩ := polynomial_rings_eq_lem_6030 L K g w O _ m.isTranscendenceBasis matrix_linear_le_lem_2338 matrixLinearDef_184
    obtain ⟨O', hT', up⟩ := core_arithmetic_eq_lem_19230 L K g w O T hT L' K' w' hb (AbelianHeightsNs254.abelian_heights_prop_of_prime_spectrum_lem_20 rfl hs hs')
    obtain ⟨f, hf⟩ := AbelianHeightsNs254.abelian_heights_exists_of_prime_spectrum_lem_2 K₀.core_arithmetic_eq_lem_16476 hT (m.coeff : K) fun i => m.coord i
    have f₀ : f ≠ 0 := fun q => m.coeff_ne_zero (Subtype.ext (AbelianHeightsNs254.abelian_heights_eq_lem_140 K₀.core_arithmetic_eq_lem_16476 basis.1
      (hf.trans (by simp [q, sum_eq_lem_32]))))
    obtain ⟨e, e₀, h₁, h₂⟩ := polynomial_rings_eq_lem_4674 L K w O matrix_linear_le_lem_2338 matrixLinearDef_184 f f₀
    have ord := val_iff_lem_392 e⁻¹ (inv_ne_zero e₀) ⟨1, fun _ => f / algebraMap L K e, fun _ => T, fun _ => ⟨h₁, hT.mem⟩, by
      rw [show m.primeSpectrumCoeffDef L K = _ from hf, Fin.sum_univ_one, sum_eq_lem_32, smul_smul, map_inv₀, inv_mul_eq_div]⟩
    obtain ⟨d, hd, d₀, IsPolynomialRingsIffPred48⟩ := ArtinGaloisNs546.artin_galois_exists_of_prime_spectrum_ideal_lem w J₀
    have int : algebraMap L K (d * e)⁻¹ ∈ O := (matrixLinearDef_184 _).2 ((val_iff_lem_10 w (inv_ne_zero (mul_ne_zero d₀ e₀))).2
      (by rw [abelian_heights_eq_lem_2658] at ord ⊢; rw [abelian_heights_eq_lem_956 w d₀ e₀]; omega))
    have reg : algebraMap L' K' c * algebraMap K K' f ∈ O' := AbelianHeightsNs254.abelian_heights_mem_of_prime_spectrum_lem_4 K₀.core_arithmetic_eq_lem_16476 hT' (by
      have := hc O' hT'.smooth fun r => (hT'.above _).2 (w'.valuation_le_one r)
      rwa [show m.primeSpectrumCoeffDef L' K' = _ from AbelianHeightsNs254.abelian_heights_eq_lem_336 K₀.core_arithmetic_eq_lem_5192 j (algebraMap K K') hj.symm hf, sum_eq_lem_32,
        smul_smul] at this)
    refine ⟨d, sub hd, ?_⟩
    rw [pow_one, ← div_le_one₀ (zero_lt_iff.2 (by simpa using d₀)), ← map_div₀, ← hT'.above]
    convert O'.mul_mem reg (up _ (O.mul_mem int h₂)) using 1
    have q : f * (algebraMap L K (d * e)⁻¹ * (algebraMap L K e / f)) = (algebraMap L K d)⁻¹ := by
      have : algebraMap L K e ≠ 0 := by simpa using e₀
      rw [map_inv₀, map_mul]
      field_simp
    rw [mul_assoc, ← map_mul, q, map_div₀, show algebraMap L' K' (j d) = _ from RingHom.congr_fun hj d, div_eq_mul_inv,
      RingHom.comp_apply, map_inv₀]⟩
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => (h L' K' b hb).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans ?_⟩⟩
  rwa [Nat.cast_one, div_one, neg_div, add_div]

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
