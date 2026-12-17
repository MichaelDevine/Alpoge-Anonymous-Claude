module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.NumberField.NumberFieldDerivationKaehlerEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs2309
open AlgebraicGeometry IsLocalRing aux_sym_5167.V.aux_sym_956 AuxNs4790

variable {k : Type} [Field k] {V : AuxNs4790 k}

theorem ne_zero_of_sheaf_lem {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) : ∃ x ∈ U.1, ∃ f ∈ algHomDef_261 Y x, f ≠ 0 := by
  obtain ⟨U', hU'⟩ : ∃ U' : V.X.affineOpens, Y.ideal U' ≠ ⊥ := by
    by_contra! H
    exact hY (Scheme.IdealSheafData.ext (funext H))
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'
  obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1
    fun hb => ha0 ((basicOpen_eq_bot_iff a).1 hb)
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, h_step_48449, hyU⟩ := nonempty_preirreducible_inter U'.1.isOpen U.1.isOpen
    ⟨z, V.X.basicOpen_le a hz⟩ ⟨x, hx⟩
  have : Nonempty U'.1 := ⟨⟨y, h_step_48449⟩⟩
  refine ⟨y, hyU, _, ⟨U', h_step_48449, a, ha, rfl⟩, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField V.X h_step_48449 a]
  exact fun h0 => ha0 (Scheme.germToFunctionField_injective V.X U'.1 (h0.trans (map_zero _).symm))

theorem ne_zero_of_sheaf_lem_2 {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) {n : ℕ} {h : Fin n → V.K} (hh : sumDef_33 Y U h) : ∃ i, h i ≠ 0 := by
  obtain ⟨x, hx, f, hf, aux_sym_706⟩ := ne_zero_of_sheaf_lem hY hU
  obtain ⟨c, -, rfl⟩ := (hh x hx f).1 hf
  by_contra! H
  simp [H] at aux_sym_706

theorem mem_of_sheaf_lem_6 {W : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X}
    (hx : x ∈ U.1) {n : ℕ} {j : Fin n → V.K} (hj : sumDef_33 W U j) (l : Fin n) : j l ∈ algHomDef_261 W x := by
  refine (hj x hx (j l)).2 ⟨fun i => if i = l then 1 else 0, fun i => ?_, by simp [ite_mul]⟩
  dsimp only
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

theorem le_of_sheaf_lem {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X} (hx : x ∈ U.1)
    {n : ℕ} {h : Fin n → V.K} (hh : sumDef_33 Y U h) {O : ValuationSubring V.K}
    (hO : ∀ f, AuxNs1037 x f → f ∈ O) {i₀ : Fin n} (hi₀ : ∀ i, O.valuation (h i) ≤ O.valuation (h i₀))
    {f : V.K} (hf : f ∈ algHomDef_261 Y x) : O.valuation f ≤ O.valuation (h i₀) := by
  obtain ⟨c, hc, rfl⟩ := (hh x hx f).1 hf
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _ (hc i)))).trans (hi₀ i)

theorem matrix_det_eq_of_derivation_lem_14 {K : Type} [Field K] [CharZero K] {m : ℕ} (d : Fin m → Derivation ℚ K K) (u : Fin m → K) :
    (Matrix.of fun a b => d b (u a) / u a).det = (∏ a, u a)⁻¹ * aux_sym_211 d u := by
  rw [← Finset.prod_inv_distrib, aux_sym_211, ← Matrix.det_mul_column]
  congr 1
  ext a b
  simp [div_eq_inv_mul]

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs2309

namespace aux_sym_5167.AuxNs416.AuxNs4368
open AlgebraicGeometry IsLocalRing aux_sym_5167.V.aux_sym_956 AuxNs4790 AuxNs2309

theorem aux_lem_3532 : AuxNs2309 := by
  intro h_step_27643 h_step_11496 hFE h_step_35767 k _ _ V U s n t τ aux_sym_1508 K φ κ Y W c h j hU ht aux_sym_2511 hK hκ hM hY hW
  obtain ⟨h_step_33655, h_step_30850, h_step_5457⟩ := hM
  obtain ⟨i', hi'⟩ := ne_zero_of_sheaf_lem_2 h_step_33655 hU hY
  refine ⟨⟨i', hi'⟩, ne_zero_of_sheaf_lem_2 h_step_30850 hU hW, fun l hl O hO h_step_44625 => ?_⟩
  have h_step_1921 : mvpolyAlgHomAevalDef_18 k V.dim O := h_step_35767 k V.K V.dim O hO
  let S : Subalgebra k V.K := { O.toSubring with algebraMap_mem' := h_step_1921.1 }
  have hreg : ∀ f, (∀ x ∈ U.1, AuxNs1037 x f) → f ∈ O := fun f hf =>
    Algebra.adjoin_le (S := S) (by rintro _ ⟨i, rfl⟩; exact h_step_44625.2 i) ((ht f).1 hf)
  obtain ⟨x, hxU, hdom⟩ := h_step_27643 k V U O hU hreg
  have h_step_10145 : ∀ f, AuxNs1037 x f → f ∈ O := by
    rintro f ⟨a, rfl⟩
    exact hdom.1 a
  have h_step_18868 : κ ≠ 0 := fun h0 => (hκ x hxU).1 (by simp [h0])
  have h_step_1004 : φ ≠ 0 := fun h0 => hK.1 (by simp [h0])
  have hη : sumDef_84 x (κ⁻¹ • φ • aux_sym_245 τ) := by
    rw [hK.2 x κ⁻¹]
    have := (hκ x hxU).2.2
    rwa [inv_div, div_eq_inv_mul] at this
  obtain ⟨u, g, f, h_step_47080, aux_sym_706, h_step_13428, h_step_54261⟩ :=
    h_step_5457 x O h_step_1921 h_step_10145 hdom.2 _ hη (j l) (mem_of_sheaf_lem_6 hxU hW l)
  have h_step_4656 := AuxNs6660.eq_of_number_field_derivation_lem_2 hFE (h_step_11496 k V) aux_sym_1508 aux_sym_2511 h_step_13428
  have h_step_234 : κ⁻¹ * φ = g * (Matrix.of fun a b => aux_sym_1508 b (u a) / u a).det := by
    rw [h_step_4656, matrix_det_eq_of_derivation_lem_14]
    ring
  set D := (Matrix.of fun a b => aux_sym_1508 b (u a) / u a).det
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp [h_step_18868, h_step_1004] at h_step_234
  have : Nonempty (Fin n) := ⟨i'⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (h i)
  refine ⟨u, i₀, ?_⟩
  have aux_sym_3753 : κ / (φ * j l) * D * (j l * g) = 1 := by
    calc κ / (φ * j l) * D * (j l * g) = κ * (g * D) / φ := by field_simp
      _ = 1 := by rw [← h_step_234]; field_simp
  have h_step_2030 : (κ / (φ * j l)) ^ c.den * h i₀ ^ c.num * D ^ c.den * (j l * g) ^ c.den = h i₀ ^ c.num := by
    calc _ = (κ / (φ * j l) * D * (j l * g)) ^ c.den * h i₀ ^ c.num := by ring
      _ = h i₀ ^ c.num := by rw [aux_sym_3753, one_pow, one_mul]
  have hA : O.valuation ((j l * g) ^ c.den) ≠ 0 := by simp [hl, hg0]
  have h_step_48416 : O.valuation ((j l * g) ^ c.den) ≤ O.valuation (h i₀ ^ c.num) := by
    have hsplit : (j l * g) ^ c.den = ((j l * g) ^ c.den / f ^ c.num) * f ^ c.num := by
      field_simp
    rw [hsplit, map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_step_54261)).trans ?_
    rw [map_pow, map_pow]
    exact pow_le_pow_left' (le_of_sheaf_lem hxU hY h_step_10145 hi₀ h_step_47080) _
  rw [← h_step_2030, map_mul] at h_step_48416
  have := mul_le_mul_left h_step_48416 (O.valuation ((j l * g) ^ c.den))⁻¹
  rwa [mul_assoc, mul_inv_cancel₀ hA, mul_one] at this

end aux_sym_5167.AuxNs416.AuxNs4368
