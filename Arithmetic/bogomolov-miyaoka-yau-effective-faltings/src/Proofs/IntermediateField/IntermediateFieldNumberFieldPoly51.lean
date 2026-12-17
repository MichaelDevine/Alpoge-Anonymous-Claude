module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace82
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq4
public import Proofs.Galois.GaloisIntermediateFieldPolyDefs
public import Proofs.IntermediateField.IntermediateFieldPolyAlgHom8

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

theorem aux_sym_2482.aux_lem_13785 {g d c : ℕ} {X : aux_sym_2482 g d} (hX : X.auxDef_12194 c)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : AuxNs2901 (X.place l hl).aux_sym_1599 c := by
  intro i hi hic h0
  have aux_sym_1515 : ∀ a : X.F, a ≠ 0 → l.valuation X.F a = 1 → (X.place l hl).reduction.valuationDef (algebraMap X.F X.L a) = 1 := by
    intro a ha aux_sym_6589
    have hmem : algebraMap X.F X.L a ∈ (X.place l hl).reduction.W := ((X.place l hl).liesOver a).2 aux_sym_6589.le
    have hinv : algebraMap X.F X.L a⁻¹ ∈ (X.place l hl).reduction.W :=
      ((X.place l hl).liesOver a⁻¹).2 (by rw [map_inv₀, aux_sym_6589, inv_one])
    have hu : IsUnit (⟨algebraMap X.F X.L a, hmem⟩ : (X.place l hl).reduction.W) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp; exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 ha))⟩
    exact ((X.place l hl).reduction.W.valuation_eq_one_iff _).1 hu
  have aux_sym_6589 : l.valuation X.F (i : X.F) = 1 := by
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := X.F) (v := l)).2 (hX l hl i hi hic)
    simpa using this
  have h1 := aux_sym_1515 (i : X.F) (Nat.cast_ne_zero.2 hi.ne') aux_sym_6589
  rw [map_natCast, ← AuxNs353.aux_iff_lem_649] at h1
  apply h1
  have hn : (X.place l hl).reduction.aux_sym_269 (i : X.L) = i := by
    have h := (X.place l hl).reduction.aux_eq_lem_8651 (i : (X.place l hl).reduction.W)
    rw [map_natCast] at h
    simpa using h
  rw [hn, ← map_natCast (algebraMap (X.place l hl).aux_sym_1599 (X.place l hl).fld_1608), h0, map_zero]

theorem aux_sym_2482.exists_of_poly_alg_hom_lem_2 {g d : ℕ} {X : aux_sym_2482 g d} {J : ℝ}
    {e : Fin (aux_sym_8316 g d) → X.K} (he : X.AuxNs63 J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
    {la : aux_sym_6503 g d} {aux_sym_10304 : (X.place l hl).aux_sym_1599[X][Y]}
    (hG : AuxNs5568 (((4 : ℕ) : ℤ) • aux_sym_10661 (X.place l hl).aux_sym_1599
      ((X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (X.place l hl).coord)))
      (auxDef_11738 (fun a => (X.place l hl).reduction.aux_sym_269
        (algebraMap X.K X.L (e a / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4))) la) aux_sym_10304) :
    ∃ G, X.AuxNs6201 e la G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have h_step_52168 := (X.place l hl).good.aux_lem_417
  obtain ⟨sp, aux_sym_2720⟩ := h_step_52168.aux_exists_lem_60
  have hD : aux_sym_1376 X.F X.x (X.place l hl).coord ≠ 0 := AuxNs353.AuxNs456.aux_ne_zero_lem_641 hx hz
  have h_step_6366 : ∀ a, e a ∈ X.aux_sym_4787 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have h_step_47537 : ∀ a, e a ∈ X.aux_decl_422 l hl 4 := fun a => by
    rw [← he.fld_2602 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have h_step_39866 : ∀ a, algebraMap X.K X.L (e a / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.AuxNs6697 X.F X.x (X.place l hl).coord 4 (e a) from h_step_47537 a).mem
  have h_step_2066 : ∀ i, auxDef_11738 e la i ∈ X.aux_sym_4787 4 := fun i => by
    simp only [auxDef_11738, sumDef_201]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (h_step_6366 a) _
  set s : Fin 3 → X.K := fun i => auxDef_11738 e la i / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4 with hs
  have h_step_22872 : ∀ i, algebraMap X.K X.L (s i) =
      sumDef_201 (fun a => algebraMap X.K X.L (e a / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4)) (la i) := fun i => by
    simp only [hs, auxDef_11738, sumDef_201, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have h_step_12165 : ∀ i, algebraMap X.K X.L (s i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [h_step_22872]; exact (AuxNs353.aux_eq_lem_15525 h_step_39866 _).1
  have hsL : ∀ i, algebraMap X.K X.L (s i) ∈
      aux_sym_2217 (((4 : ℕ) : ℤ) • aux_sym_10661 X.aux_sym_354 (algebraMap X.K X.L (X.place l hl).coord)) := fun i =>
    (AuxNs353.aux_iff_lem_2018 (k := X.aux_sym_354) (L := X.L) hx
      (AuxNs353.AuxNs456.of_alg_hom_lem_211 X.F hz) (n := 4)).2 (h_step_2066 i)
  have hres : (fun i => (X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (s i))) =
      auxDef_11738 (fun a => (X.place l hl).reduction.aux_sym_269
        (algebraMap X.K X.L (e a / aux_sym_1376 X.F X.x (X.place l hl).coord ^ 4))) la := funext fun i => by
    rw [h_step_22872, (AuxNs353.aux_eq_lem_15525 h_step_39866 _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • aux_sym_10661 X.aux_sym_354 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • aux_sym_10661 (X.place l hl).aux_sym_1599
        ((X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, aux_sym_2720.aux_eq_lem_13484 h_step_52168 hz]
  have hc : AuxNs5568 ((((4 : ℕ) : ℤ) • aux_sym_10661 X.aux_sym_354 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.aux_sym_269 (algebraMap X.K X.L (s i))) aux_sym_10304 := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, -⟩ := aux_sym_2720.poly_alg_hom_eq_lem_15 X.F hsL h_step_12165 hc
  have hxs := alg_hom_lem_174 X.aux_sym_354 X.L hx
  have hw : algebraMap X.K X.L (aux_sym_1376 X.F X.x (X.place l hl).coord) ≠ 0 :=
    (_root_.map_ne_zero _).2 hD
  obtain ⟨hm, -, -⟩ := hG₀.aux_lem_129 (pow_ne_zero 4 hw)
  have aux_sym_2075 : ((4 : ℕ) : ℤ) • aux_sym_10661 X.aux_sym_354 (algebraMap X.K X.L (X.place l hl).coord) -
      aux_sym_3308 X.aux_sym_354 (algebraMap X.K X.L (aux_sym_1376 X.F X.x (X.place l hl).coord) ^ 4) = X.aux_sym_7840 := by
    rw [aux_sym_2482.aux_sym_7840, aux_eq_lem_2051 hxs hz.isSeparating, ← alg_hom_eq_lem_232 X.aux_sym_354 X.L hx,
      ← zpow_natCast, aux_eq_lem_4976]
    simp only [smul_add, Nat.cast_ofNat]
    abel
  have h_step_55675 : (fun j => algebraMap X.K X.L (s j) * algebraMap X.K X.L (aux_sym_1376 X.F X.x (X.place l hl).coord) ^ 4) =
      auxDef_11738 (fun a => algebraMap X.K X.L (e a)) la := funext fun j => by
    rw [← aux_sym_2482.alg_hom_eq_lem_294, hs, ← map_pow (algebraMap X.K X.L), ← map_mul (algebraMap X.K X.L),
      div_mul_cancel₀ _ (pow_ne_zero 4 hD)]
  rw [aux_sym_2075, h_step_55675] at hm
  obtain ⟨G, -, hG'⟩ := aux_sym_2482.aux_lem_6792 hm
  exact ⟨G, hG'⟩

end aux_sym_5167.aux_sym_3096
