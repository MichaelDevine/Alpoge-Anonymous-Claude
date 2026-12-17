module
public import Proofs.General.AuxDefs20
public import Proofs.NumberField.NumberFieldValuationDerivationIff
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation2
public import Proofs.General.AuxLemmas605
public import Proofs.NumberField.NumberFieldFinrankSubmodule6

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain AuxNs4886 AuxNs6285 Module
open scoped nonZeroDivisors

public theorem aux_lem_4949 : auxDef_11026 := by
  rintro K₀ g L K _ _ _ _ m _ H aux_sym_10975 ⟨c₀, hc₀, ne⟩ sub ⟨I, I₀, rfl, le⟩
  let 𝔟 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers_2 L (𝓞 L) (m.kaehlerAlgHomCoeffDef L K)
      zero_mem' := fun O _ _ => by rw [map_zero, zero_smul]; exact AuxNs1097.aux_lem_26445 _
      add_mem' := fun ha hb O h k => by rw [map_add, add_smul]; exact AuxNs1097.aux_lem_3403 (ha O h k) (hb O h k)
      smul_mem' := fun r c hc O h k => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact AuxNs1097.aux_lem_4640 (fun _ hx _ hy => O.mul_mem hx hy) (k r) (hc O h k) }
  let J : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔟, FractionalIdeal.isFractional_of_le sub⟩
  have J₀ : J ≠ 0 := fun q => ne (FractionalIdeal.eq_zero_iff.1 q c₀ hc₀)
  have basis := ((K₀.aux_sym_6498 L K g).1 m).1
  obtain ⟨L₁, _, _, a, h⟩ := K₀.aux_sym_2960 g L K m I 1 I₀ one_pos aux_sym_10975 ⟨L, _, ‹_›, RingHom.id L, by
    intro L' K' _ _ _ _ _ b hb j hj w' c hc
    obtain rfl : j = b := RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
    let _ := j.toAlgebra
    obtain ⟨a'⟩ : Nonempty (L' →+* aux_sym_7787) := ⟨(IsAlgClosed.lift : L' →ₐ[ℚ] aux_sym_7787)⟩
    obtain ⟨s, hs'⟩ := (K₀.aux_sym_9273 L' a').1 w'
    obtain ⟨w, hs⟩ := (K₀.aux_sym_9273 L (a'.comp j)).2.1 s
    obtain ⟨O, aux_sym_10448, aux_sym_1303, aux_sym_8914⟩ := aux_lem_5044 L K g _ J J₀ rfl w
    obtain ⟨T, hT⟩ := aux_lem_26967 L K g w O _ m.isTranscendenceBasis aux_sym_10448 aux_sym_1303
    obtain ⟨O', hT', up⟩ := aux_lem_24929 L K g w O T hT L' K' w' hb (AuxNs3041.of_number_field_ring_hom_lem_10 rfl hs hs')
    obtain ⟨f, hf⟩ := AuxNs3041.aux_lem_25460 K₀.aux_sym_7109 hT (m.coeff : K) fun i => m.coord i
    have f₀ : f ≠ 0 := fun q => m.coeff_ne_zero (Subtype.ext (AuxNs3041.aux_eq_lem_901 K₀.aux_sym_7109 basis.1
      (hf.trans (by simp [q, aux_sym_198]))))
    obtain ⟨e, e₀, h₁, h₂⟩ := aux_lem_21183 L K w O aux_sym_10448 aux_sym_1303 f f₀
    have ord := aux_sym_8914 e⁻¹ (inv_ne_zero e₀) ⟨1, fun _ => f / algebraMap L K e, fun _ => T, fun _ => ⟨h₁, hT.mem⟩, by
      rw [show m.kaehlerAlgHomCoeffDef L K = _ from hf, Fin.sum_univ_one, aux_sym_198, smul_smul, map_inv₀, inv_mul_eq_div]⟩
    obtain ⟨d, hd, d₀, aux_sym_9748⟩ := AuxNs1368.ne_zero_of_number_field_lem_8 w J₀
    have int : algebraMap L K (d * e)⁻¹ ∈ O := (aux_sym_1303 _).2 ((aux_iff_lem_41 w (inv_ne_zero (mul_ne_zero d₀ e₀))).2
      (by rw [aux_eq_lem_13783] at ord ⊢; rw [aux_eq_lem_4844 w d₀ e₀]; omega))
    have reg : algebraMap L' K' c * algebraMap K K' f ∈ O' := AuxNs3041.mem_of_subalgebra_lem_28 K₀.aux_sym_7109 hT' (by
      have := hc O' hT'.smooth fun r => (hT'.above _).2 (w'.valuation_le_one r)
      rwa [show m.kaehlerAlgHomCoeffDef L' K' = _ from AuxNs3041.aux_lem_3786 K₀.aux_sym_2426 j (algebraMap K K') hj.symm hf, aux_sym_198,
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

end aux_sym_5167.aux_sym_6953.AuxNs4104
