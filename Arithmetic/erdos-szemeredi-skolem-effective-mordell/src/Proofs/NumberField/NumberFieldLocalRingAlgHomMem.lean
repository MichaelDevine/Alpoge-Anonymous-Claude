module
public import Proofs.NumberField.NumberFieldValuationDerivation2
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry Module IsLocalRing aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs2374

private theorem alg_hom_mem_lem {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (Algebra.IsIntegral.isIntegral c).isAlgebraic
  obtain ⟨y, hy, hyc⟩ := hc.exists_integral_multiple
  have aux_sym_6589 : O.valuation.Integers O :=
    { hom_inj := Subtype.coe_injective
      map_le_one := O.valuation_le_one
      exists_of_le_one := fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).mp h⟩, rfl⟩ }
  have h1 : IsIntegral O (algebraMap k K (y • c)) :=
    (hyc.map (IsScalarTower.toAlgHom ℤ k K)).tower_top
  have h2 : algebraMap k K (y • c) ∈ O :=
    (O.valuation_le_one_iff _).mp (aux_sym_6589.isIntegral_iff_v_le_one.mp h1)
  have h3 : (((y : ℚ)⁻¹ : ℚ) : K) ∈ O := hO _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hy' : (y : K) ≠ 0 := Int.cast_ne_zero.mpr hy
  have : algebraMap k K c = (((y : ℚ)⁻¹ : ℚ) : K) * algebraMap k K (y • c) := by
    rw [zsmul_eq_mul, map_mul, map_intCast, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ hy', one_mul]
  rw [this]
  exact mul_mem h3 h2

private theorem aux_mem_lem_747 {k K : Type} [Field k] [Field K] [Algebra k K] (O : ValuationSubring K)
    {s : ℕ} (t : Fin s → K) (hk : ∀ c : k, algebraMap k K c ∈ O) (ht : ∀ j, t j ∈ O) {f : K}
    (hf : f ∈ Algebra.adjoin k (Set.range t)) : f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ht j
  | algebraMap c => exact hk c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end AuxNs2374

open AuxNs2374 in
theorem aux_lem_10091 : AuxNs2374 := by
  intro h_step_26574 h_step_6052 h_step_8850 k _ _ V U s t K ω κ O hU ht hK hκ hO
  obtain ⟨x, hxU, -, O', h_step_40423, hdom⟩ := h_step_26574 k V U O hU fun f hf =>
    aux_mem_lem_747 O t (alg_hom_mem_lem O hO.1) hO.2 ((ht f).mp hf)
  obtain ⟨I, -, hI⟩ := h_step_6052 k V U s t x ht hxU
  have h_step_29658 : ∀ j, AuxNs1037 x (t j) := fun j =>
    (ht (t j)).mpr (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun l => h_step_29658 (I l)
  have aux_sym_4336 : sumDef_84 x (κ⁻¹ • ω) := by
    rw [hK.2]
    have h := (hκ x hxU).2.2
    rwa [inv_div, div_eq_mul_inv, mul_comm] at h
  obtain ⟨T, c, z, hc, hz, hω⟩ := aux_sym_4336
  choose c' hc' using hc
  choose z' hz' using hz
  obtain ⟨σ, hσ⟩ := h_step_8850 k V.K (V.X.presheaf.stalk x) V.dim y (fun a => by
      obtain ⟨e, he, hD⟩ := hI (algebraMap _ V.K a) ⟨a, rfl⟩
      choose e' aux_sym_7719 using he
      exact ⟨e', by simp only [aux_sym_7719, hy, hD]⟩) T c' z'
  refine ⟨I, algebraMap _ V.K σ, h_step_40423 (hdom.1 σ), ?_⟩
  rw [hω]
  simpa only [aux_sym_245, hc', hz', hy, Function.comp_def] using hσ

end aux_sym_5167.AuxNs416
