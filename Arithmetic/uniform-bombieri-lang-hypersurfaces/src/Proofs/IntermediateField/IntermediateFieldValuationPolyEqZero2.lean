module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5
public import Proofs.IntermediateField.IntermediateFieldPolyFinrank16
public import Proofs.General.AlgHomSubalgebraSubringIff
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq34
public import Proofs.IntermediateField.IntermediateFieldValuationKaehler2
public import Proofs.IntermediateField.IntermediateFieldPolySubmodule11
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation49
public import Proofs.IntermediateField.IntermediateFieldKaehlerPolyEq2
public import Proofs.Ideal.IdealLocalizationAlgHom2
public import Proofs.IntermediateField.IntermediateFieldValuationPoly39

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace AuxNs1765

open Polynomial IntermediateField aux_sym_5167.aux_sym_9420

variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}

theorem eq_zero_of_aeval_lem (ht : Transcendental k t) {p : k[X]} (h : aeval t p = 0) : p = 0 := by
  by_contra hp
  exact ht ⟨p, hp, h⟩

theorem eq_of_poly_aeval_lem_3 (ht : Transcendental k t) {p q : k[X]} (h : aeval t p = aeval t q) : p = q :=
  sub_eq_zero.mp (eq_zero_of_aeval_lem ht (by rw [map_sub, h, sub_self]))

theorem poly_aeval_ne_zero_lem_16 (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) (n : ℕ) :
    ∀ a b : k[X], b ≠ 0 → b.natDegree = n → q = aeval t a / aeval t b → q ∈ Algebra.adjoin k ({t} : Set K) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b aux_sym_989 hn hq
  have aux_sym_8036 : ∀ {p : k[X]}, p ≠ 0 → aeval t p ≠ 0 := fun hp h0 => hp (eq_zero_of_aeval_lem ht h0)
  by_cases hu : IsUnit b
  · obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨C c⁻¹ * a, ?_⟩
    rw [hq]
    simp [div_eq_mul_inv, mul_comm]
  · obtain ⟨P, hP, b₁, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu aux_sym_989
    obtain ⟨a', b', hb', hq'⟩ := h P hP
    have h_step_49532 : b' ≠ 0 := fun h0 => hb' (h0 ▸ dvd_zero P)
    have hP0 : P ≠ 0 := left_ne_zero_of_mul aux_sym_989
    have h_step_16301 : b₁ ≠ 0 := right_ne_zero_of_mul aux_sym_989
    have heq : a * b' = a' * (P * b₁) := by
      apply eq_of_poly_aeval_lem_3 ht
      rw [hq, div_eq_div_iff (aux_sym_8036 aux_sym_989) (aux_sym_8036 h_step_49532)] at hq'
      rw [map_mul, map_mul, hq']
    have hPa : P ∣ a := by
      have hd : P ∣ a * b' := ⟨a' * b₁, by rw [heq]; ring⟩
      exact (hP.prime.dvd_or_dvd hd).resolve_right hb'
    obtain ⟨a₁, rfl⟩ := hPa
    refine ih b₁.natDegree ?_ a₁ b₁ h_step_16301 rfl ?_
    · rw [← hn, natDegree_mul hP0 h_step_16301]
      have := hP.natDegree_pos
      omega
    · rw [hq, map_mul, map_mul, mul_div_mul_left _ _ (aux_sym_8036 hP0)]

theorem mem_of_poly_aeval_lem_3 (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) :
    q ∈ Algebra.adjoin k ({t} : Set K) := by
  obtain ⟨a, b, hb, hq⟩ := h X irreducible_X
  exact poly_aeval_ne_zero_lem_16 ht h _ a b (fun h0 => hb (h0 ▸ dvd_zero X)) rfl hq

theorem poly_aeval_ne_zero_lem_3 (hfin : FiniteDimensional k⟮t⟯ K) (x : K) :
    ∃ g : k[X], g ≠ 0 ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t g * x) := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨y, hy, hint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k ({t} : Set K)) x).exists_integral_multiple
  obtain ⟨g, hg⟩ : (y : K) ∈ (aeval (R := k) t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact y.2
  replace hg : aeval t g = (y : K) := hg
  refine ⟨g, ?_, ?_⟩
  · rintro rfl
    exact hy (Subtype.ext (by simpa using hg.symm))
  · rw [hg]
    simpa [Algebra.smul_def] using hint

theorem aeval_eq_of_poly_lem_32 {O : ValuationSubring K} (hk : algHomDef_96 k K O) (h_step_38711 : t ∈ O)
    (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) {g : k[X]} (hg : g ≠ 0) :
    O.valuation (aeval t g) = 1 := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hg
  | unit u hu =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [aeval_C]
    refine aux_sym_7555.aux_eq_lem_15137 ((_root_.map_ne_zero _).mpr hc.ne_zero) (hk c) ?_
    rw [← map_inv₀]
    exact hk _
  | mul a p ha hp ih =>
    rw [map_mul, Valuation.map_mul, ih ha, mul_one]
    exact le_antisymm ((O.valuation_le_one_iff _).mpr (aux_sym_7555.aux_sym_8037 hk h_step_38711 p))
      (not_lt.mp (hP p hp))

theorem mem_of_poly_aeval_lem_2 (hfin : FiniteDimensional k⟮t⟯ K) {O : ValuationSubring K} (hk : algHomDef_96 k K O)
    (h_step_38711 : t ∈ O) (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) (x : K) : x ∈ O := by
  obtain ⟨g, hg, hint⟩ := poly_aeval_ne_zero_lem_3 hfin x
  have h1 : aeval t g * x ∈ O := (aux_sym_4304 k K t _).mpr hint O hk h_step_38711
  have aux_sym_6589 := aeval_eq_of_poly_lem_32 hk h_step_38711 hP hg
  have hg0 : aeval t g ≠ 0 := fun h0 => by
    rw [h0, map_zero] at aux_sym_6589
    exact zero_ne_one aux_sym_6589
  have hinv : (aeval t g)⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, aux_sym_6589, inv_one])
  have hm := mul_mem hinv h1
  rwa [← mul_assoc, inv_mul_cancel₀ hg0, one_mul] at hm

theorem poly_aeval_exists_lem (hfin : FiniteDimensional k⟮t⟯ K) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : x ∈ polyDef_201 k K t P) :
    ∃ b : k[X], ¬ P ∣ b ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t b * x) := by
  obtain ⟨g, hg, hint⟩ := poly_aeval_ne_zero_lem_3 hfin x
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hg hP
  refine ⟨b, hb, (aux_sym_4304 k K t _).mp fun O hk h_step_38711 => ?_⟩
  have hgx : aeval t (P ^ n * b) * x ∈ O := (aux_sym_4304 k K t _).mpr hint O hk h_step_38711
  by_cases hlt : O.valuation (aeval t P) < 1
  · exact mul_mem (aux_sym_7555.aux_sym_8037 hk h_step_38711 b) (hx O ⟨hk, h_step_38711, hlt⟩)
  · have h1 : O.valuation (aeval t P) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (aux_sym_7555.aux_sym_8037 hk h_step_38711 P)) (not_lt.mp hlt)
    have e : aeval t (P ^ n * b) * x = aeval t P ^ n * (aeval t b * x) := by
      rw [map_mul, map_pow]
      ring
    rw [← O.valuation_le_one_iff] at hgx ⊢
    rwa [e, Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul] at hgx

theorem trace_aeval_eq_of_poly_lem_2 (s x : K) (b : k[X]) :
    (Algebra.trace k⟮t⟯ K (s * (aeval t b * x)) : K) = aeval t b * Algebra.trace k⟮t⟯ K (s * x) := by
  have hb : aeval t b = algebraMap k⟮t⟯ K (aeval (AdjoinSimple.gen k t) b) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [hb, mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  rfl

theorem aux_lem_26444 : auxDef_6693 := by
  intro hD k K _ _ _ _ t s ht hfin
  constructor
  · intro hreg f hf
    refine mem_of_poly_aeval_lem_3 ht fun P hP => ?_
    have hloc := (hD k K t P ht hfin hP s).mp fun O hO => hreg O hO.1 hO.2.1
    exact hloc f fun O hO => (aux_sym_4304 k K t f).mpr hf O hO.1 hO.2.1
  · intro aux_sym_6778 O hk h_step_38711
    by_cases hP : ∃ P : k[X], Irreducible P ∧ O.valuation (aeval t P) < 1
    · obtain ⟨P, hP, hlt⟩ := hP
      refine (hD k K t P ht hfin hP s).mpr (fun x hx => ?_) O ⟨hk, h_step_38711, hlt⟩
      obtain ⟨b, hb, hint⟩ := poly_aeval_exists_lem hfin hP hx
      have hmem := aux_sym_6778 _ hint
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨a, ha⟩ := hmem
      refine ⟨a, b, hb, ?_⟩
      have aux_sym_989 : aeval t b ≠ 0 := fun h0 => hb (eq_zero_of_aeval_lem ht h0 ▸ dvd_zero P)
      rw [trace_aeval_eq_of_poly_lem_2] at ha
      rw [eq_div_iff aux_sym_989, mul_comm]
      exact ha.symm
    · push Not at hP
      have hs := mem_of_poly_aeval_lem_2 hfin hk h_step_38711 (fun P hP' => not_lt.mpr (hP P hP')) s
      exact Submodule.subset_span ⟨s, hs, t, h_step_38711, rfl⟩

end AuxNs1765

open aux_sym_5167.aux_sym_9420 in
theorem aux_decl_175 : AuxNs1765 :=
  AuxNs1765.aux_lem_26444 (aux_lem_21540 aux_lem_8151 aux_lem_17812 aux_lem_21908 aux_lem_11471
    aux_lem_26016 aux_lem_3517)

end AuxNs3019.AuxNs6255
