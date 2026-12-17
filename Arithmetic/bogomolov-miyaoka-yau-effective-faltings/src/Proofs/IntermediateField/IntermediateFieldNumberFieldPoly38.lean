import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs6215

open Module IntermediateField NumberField Polynomial IsLocalRing
open aux_sym_5167.aux_sym_7962.Field (laurentAlgHomDef_5 auxDef_10119)
open scoped LaurentSeries

section Gauss
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

def AuxNs369 (q : O[X]) : Prop := q.map (IsLocalRing.residue O) ≠ 0

theorem of_poly_lem_96 {p q : O[X]} (hp : AuxNs369 O p) (hq : AuxNs369 O q) : AuxNs369 O (p * q) := by
  unfold AuxNs369 at *; rw [Polynomial.map_mul]; exact mul_ne_zero hp hq

theorem aux_lem_9471 : AuxNs369 O 1 := by unfold AuxNs369; simp

theorem ne_zero_of_poly_lem_19 {q : O[X]} (hq : AuxNs369 O q) : q ≠ 0 := by
  rintro rfl; exact hq (by simp)

theorem aux_decl_231 (r : F[X]) (hr : r ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ r' : O[X],
    AuxNs369 O r' ∧ r = C c * r'.map (algebraMap O F) := by
  obtain ⟨n, hn, hmax⟩ := r.support.exists_max_image (fun m => O.valuation (r.coeff m))
    (Polynomial.support_nonempty.mpr hr)
  have hc : r.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have hcoeff : ∀ m, (C (r.coeff n)⁻¹ * r).coeff m ∈ O := by
    intro m
    rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hm : m ∈ r.support
    · have h0 : (0 : _) < O.valuation (r.coeff n) := by
        rw [zero_lt_iff, Ne, map_eq_zero]; exact hc
      exact (inv_mul_le_one₀ h0).mpr (hmax m hm)
    · rw [Polynomial.notMem_support_iff.mp hm]; simp
  have hl : C (r.coeff n)⁻¹ * r ∈ Polynomial.lifts (algebraMap O F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m; exact ⟨⟨_, hcoeff m⟩, rfl⟩
  obtain ⟨r', hr'⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨r.coeff n, hc, r', ?_, ?_⟩
  · intro h
    have h1 : r'.coeff n = 1 := by
      apply Subtype.ext
      have := congrArg (fun p => p.coeff n) hr'
      simp only [Polynomial.coeff_map, coeff_C_mul] at this
      simpa [inv_mul_cancel₀ hc] using this
    have := congrArg (fun p => p.coeff n) h
    simp [h1] at this
  · rw [hr', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end Gauss


section h_step_42078
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (y : K)

theorem aeval_lem_43 (q : O[X]) : aeval y (q.map (algebraMap O F)) = aeval y q :=
  Polynomial.aeval_map_algebraMap F y q

theorem aeval_ne_zero_lem_27 (hy : Transcendental F y) {q : O[X]} (hq : q ≠ 0) : aeval y q ≠ 0 := by
  rw [← aeval_lem_43]
  intro h
  apply hq
  have h2 := (transcendental_iff.mp hy) _ h
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h2)

def polyAevalDef_11 : Set K := {f | ∃ p q : O[X], AuxNs369 O q ∧ aeval y q * f = aeval y p}

def subringDef_15 : Subring K where
  carrier := polyAevalDef_11 O y
  zero_mem' := ⟨0, 1, aux_lem_9471 O, by simp⟩
  one_mem' := ⟨1, 1, aux_lem_9471 O, by simp⟩
  add_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * q' + p' * q, q * q', of_poly_lem_96 O hq hq', ?_⟩
    simp only [map_mul, map_add]; rw [← ha, ← hb]; ring
  mul_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * p', q * q', of_poly_lem_96 O hq hq', ?_⟩
    simp only [map_mul]; rw [← ha, ← hb]; ring
  neg_mem' := by
    rintro a ⟨p, q, hq, ha⟩
    exact ⟨-p, q, hq, by simp [← ha]⟩

variable {y}

def aux_sym_3533 (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤) : ValuationSubring K where
  toSubring := subringDef_15 O y
  mem_or_inv_mem' := by
    intro f
    have hf : f ∈ F⟮y⟯ := by rw [htop]; trivial
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F _).mp hf
    by_cases hr : r = 0
    · left; exact ⟨0, 1, aux_lem_9471 O, by simp [hr]⟩
    by_cases hs : s = 0
    · left; exact ⟨0, 1, aux_lem_9471 O, by simp [hs]⟩
    obtain ⟨c, hc, r', hr', rfl⟩ := aux_decl_231 O r hr
    obtain ⟨d, hd, s', hs', rfl⟩ := aux_decl_231 O s hs
    have hr0 : aeval y r' ≠ 0 := aeval_ne_zero_lem_27 O y hy (ne_zero_of_poly_lem_19 O hr')
    have hs0 : aeval y s' ≠ 0 := aeval_ne_zero_lem_27 O y hy (ne_zero_of_poly_lem_19 O hs')
    have aux_sym_6653 : algebraMap F K d ≠ 0 := by simpa using hd
    have hc0 : algebraMap F K c ≠ 0 := by simpa using hc
    simp only [map_mul, aeval_C, aeval_lem_43]
    rcases O.mem_or_inv_mem (c / d) with h | h
    · left
      refine ⟨C ⟨c / d, h⟩ * r', s', hs', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨c / d, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (c / d) * _
      rw [map_div₀]
      field_simp
    · right
      rw [inv_div] at h
      refine ⟨C ⟨d / c, h⟩ * s', r', hr', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨d / c, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (d / c) * _
      rw [map_div₀, inv_div]
      field_simp

end h_step_42078

section h_step_51325
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem aux_sym_8037 (p : O[X]) : aeval y p ∈ aux_sym_3533 O hy htop := ⟨p, 1, aux_lem_9471 O, by simp⟩

include hy htop in
theorem aux_lem_242 {p : O[X]} (hp : AuxNs369 O p) : (aeval y p)⁻¹ ∈ aux_sym_3533 O hy htop :=
  ⟨1, p, hp, by rw [mul_inv_cancel₀ (aeval_ne_zero_lem_27 O y hy (ne_zero_of_poly_lem_19 O hp))]; simp⟩

theorem aux_lem_47 {q : O[X]} (hq : AuxNs369 O q) : ∃ n, IsUnit (q.coeff n) := by
  by_contra h
  push Not at h
  apply hq
  ext n
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (h n))

include hy in
theorem of_poly_aeval_lem_11 {r s : F[X]} (h : aeval y r = aeval y s) : r = s := by
  have := (transcendental_iff.mp hy) (r - s) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

include hy htop in
theorem aux_sym_5914 (a : F) : algebraMap F K a ∈ aux_sym_3533 O hy htop ↔ a ∈ O := by
  constructor
  · rintro ⟨p, q, hq, h⟩
    obtain ⟨n, hn⟩ := aux_lem_47 hq
    have h2 : C a * q.map (algebraMap O F) = p.map (algebraMap O F) := by
      apply of_poly_aeval_lem_11 hy
      rw [map_mul, aeval_C, aeval_lem_43, aeval_lem_43, ← h, mul_comm]
    have h3 := congrArg (fun r => r.coeff n) h2
    simp only [coeff_C_mul, Polynomial.coeff_map] at h3
    have aux_sym_6589 : O.valuation ((q.coeff n : O) : F) = 1 := (O.valuation_eq_one_iff _).mp hn
    rw [← O.valuation_le_one_iff]
    have h4 : O.valuation a * O.valuation ((q.coeff n : O) : F) ≤ 1 := by
      rw [← map_mul]; exact (O.valuation_le_one_iff _).mpr (by
        change a * algebraMap O F (q.coeff n) ∈ O
        rw [h3]; exact (p.coeff n).2)
    rwa [aux_sym_6589, mul_one] at h4
  · intro ha
    exact ⟨C ⟨a, ha⟩, 1, aux_lem_9471 O, by
      simp only [map_one, one_mul, aeval_C]; rfl⟩

include hy htop in
theorem poly_alg_hom_mem_of_aeval_lem {r : F[X]} (hr : aeval y r ∈ aux_sym_3533 O hy htop) :
    r ∈ Polynomial.lifts (algebraMap O F) := by
  by_cases h0 : r = 0
  · rw [h0]; exact (Polynomial.lifts _).zero_mem
  obtain ⟨c, hc, r', hr', rfl⟩ := aux_decl_231 O r h0
  have hc' : c ∈ O := by
    rw [← aux_sym_5914 hy htop]
    have := (aux_sym_3533 O hy htop).mul_mem _ _ hr (aux_lem_242 hy htop hr')
    rwa [map_mul, aeval_C, aeval_lem_43, mul_assoc,
      mul_inv_cancel₀ (aeval_ne_zero_lem_27 O y hy (ne_zero_of_poly_lem_19 O hr')), mul_one] at this
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  refine ⟨⟨c, hc'⟩ * r'.coeff n, ?_⟩
  simp [coeff_C_mul]

end h_step_51325

section h_step_46075
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}

def aux_sym_362 {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) : A →+* B where
  toFun a := ⟨a.1, h a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aux_lem_25584 {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) {f : K} (hf : IsIntegral A f) :
    IsIntegral B f :=
  IsIntegral.map_of_comp_eq (aux_sym_362 h) (RingHom.id K) (RingHom.ext fun _ => rfl) hf

variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem aux_eq_lem_61 (aux_sym_446 : aux_sym_354 F y = Algebra.adjoin F {y}) :
    aux_sym_354 O y = Algebra.adjoin O {y} := by
  apply le_antisymm
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin O {y}).toSubring f := hf
    have h_step_11714 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (Algebra.adjoin F {y}).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      change aeval y q ∈ Algebra.adjoin F {y}
      rw [← aeval_lem_43, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    have h_step_28077 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (aux_sym_3533 O hy htop).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact aux_sym_8037 hy htop q
    have hF : f ∈ aux_sym_354 F y := aux_lem_25584 h_step_11714 hi
    have hV : IsIntegral (aux_sym_3533 O hy htop) f := aux_lem_25584 h_step_28077 hi
    obtain ⟨v, aux_sym_6589⟩ := IsIntegrallyClosed.isIntegral_iff.mp hV
    have h_step_6581 : f ∈ aux_sym_3533 O hy htop := by rw [← aux_sym_6589]; exact v.2
    rw [aux_sym_446, Algebra.adjoin_singleton_eq_range_aeval] at hF
    obtain ⟨r, rfl⟩ := hF
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).mp (poly_alg_hom_mem_of_aeval_lem hy htop h_step_6581)
    change aeval y (q.map (algebraMap O F)) ∈ _
    rw [aeval_lem_43, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  · intro f hf
    show IsIntegral (Algebra.adjoin O {y}) f
    exact isIntegral_algebraMap (x := (⟨f, hf⟩ : Algebra.adjoin O {y}))

end h_step_46075

section aux_sym_5890
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

def aux_decl_345 : O →+* aux_sym_3533 O hy htop where
  toFun a := ⟨algebraMap O K a, by
    rw [IsScalarTower.algebraMap_apply O F K]; exact (aux_sym_5914 hy htop _).mpr a.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem alg_hom_eq_lem_416 (a : O) : (aux_decl_345 O hy htop a).1 = algebraMap F K (a : F) := by
  change algebraMap O K a = _; rw [IsScalarTower.algebraMap_apply O F K]; rfl

theorem aux_lem_18827 : IsLocalHom (aux_decl_345 O hy htop) := by
  constructor
  intro a ha
  have aux_sym_8036 : (a : F) ≠ 0 := by
    intro h0
    have : aux_decl_345 O hy htop a = 0 := by
      ext; rw [alg_hom_eq_lem_416, h0]; simp
    rw [this] at ha; exact not_isUnit_zero ha
  obtain ⟨u, hu⟩ := ha
  have hinv : algebraMap F K (a : F)⁻¹ ∈ aux_sym_3533 O hy htop := by
    have h1 : ((u⁻¹ : (aux_sym_3533 O hy htop)ˣ) : aux_sym_3533 O hy htop).1 * (aux_decl_345 O hy htop a).1 = 1 := by
      rw [← hu]; exact congrArg Subtype.val (Units.inv_mul u)
    rw [alg_hom_eq_lem_416] at h1
    rw [map_inv₀, inv_eq_of_mul_eq_one_left h1]
    exact ((u⁻¹ : (aux_sym_3533 O hy htop)ˣ) : aux_sym_3533 O hy htop).2
  have ha' := (aux_sym_5914 hy htop _).mp hinv
  exact IsUnit.of_mul_eq_one (⟨_, ha'⟩ : O) (Subtype.ext (mul_inv_cancel₀ aux_sym_8036))

def auxDef_3954 : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField (aux_sym_3533 O hy htop) :=
  @IsLocalRing.ResidueField.map _ _ _ _ _ _ (aux_decl_345 O hy htop) (aux_lem_18827 O hy htop)

theorem local_ring_lem_19 (a : O) : auxDef_3954 O hy htop (IsLocalRing.residue O a) =
    IsLocalRing.residue _ (aux_decl_345 O hy htop a) := by
  have := aux_lem_18827 O hy htop
  exact IsLocalRing.ResidueField.map_residue _ a

def gen : aux_sym_3533 O hy htop := ⟨y, by simpa using aux_sym_8037 hy htop (Polynomial.X : O[X])⟩

def aux_sym_18 : O[X] →+* aux_sym_3533 O hy htop := Polynomial.eval₂RingHom (aux_decl_345 O hy htop) (gen O hy htop)

theorem aeval_eq_of_poly_lem_66 (p : O[X]) : (aux_sym_18 O hy htop p).1 = aeval y p := by
  have : (aux_sym_3533 O hy htop).subtype.comp (aux_sym_18 O hy htop) = (aeval y).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, aux_sym_18, Polynomial.coe_eval₂RingHom, eval₂_C]
      change (aux_decl_345 O hy htop a).1 = _
      rw [alg_hom_eq_lem_416]; simp [IsScalarTower.algebraMap_apply O F K]
    · simp [aux_sym_18, gen]
  exact congrArg (fun φ => φ p) this

theorem local_ring_eval_of_poly_lem (p : O[X]) : IsLocalRing.residue _ (aux_sym_18 O hy htop p) =
    (p.map (IsLocalRing.residue O)).eval₂ (auxDef_3954 O hy htop)
      (IsLocalRing.residue _ (gen O hy htop)) := by
  have : (auxDef_3954 O hy htop).comp (IsLocalRing.residue O) =
      (IsLocalRing.residue _).comp (aux_decl_345 O hy htop) := RingHom.ext (local_ring_lem_19 O hy htop)
  rw [Polynomial.eval₂_map, this, aux_sym_18, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]

theorem local_ring_ne_zero_of_poly_lem {p : O[X]} (hp : AuxNs369 O p) :
    IsLocalRing.residue _ (aux_sym_18 O hy htop p) ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  refine IsUnit.of_mul_eq_one (⟨_, aux_lem_242 hy htop hp⟩ : aux_sym_3533 O hy htop) (Subtype.ext ?_)
  change (aux_sym_18 O hy htop p).1 * (aeval y p)⁻¹ = 1
  rw [aeval_eq_of_poly_lem_66]; exact mul_inv_cancel₀ (aeval_ne_zero_lem_27 O y hy (ne_zero_of_poly_lem_19 O hp))

end aux_sym_5890

section AuxNs5301
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

theorem aux_lem_9128 (h_step_22934 : laurentAlgHomDef_10) (h_step_31583 : PerfectField (IsLocalRing.ResidueField O))
    (w : AbsoluteValue F ℝ) (hw : ∀ a, a ∈ O ↔ w a ≤ 1) : auxDef_9106 0 w (gen O hy htop) := by
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (aux_sym_3533 O hy htop)) :=
    (auxDef_3954 O hy htop).toAlgebra
  have hx : Transcendental (IsLocalRing.ResidueField O)
      (IsLocalRing.residue _ (gen O hy htop)) := by
    rw [transcendental_iff]
    intro p hp
    by_contra h0
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective p
    apply local_ring_ne_zero_of_poly_lem O hy htop h0
    rw [local_ring_eval_of_poly_lem]; rw [Polynomial.aeval_def] at hp; exact hp
  have h_step_32622 : (IsLocalRing.ResidueField O)⟮IsLocalRing.residue _ (gen O hy htop)⟯ = ⊤ := by
    rw [eq_top_iff]; rintro ℓ -
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective ℓ
    obtain ⟨p, q, hq, h⟩ : ∃ p q : O[X], AuxNs369 O q ∧ aeval y q * f.1 = aeval y p := f.2
    have h1 : aux_sym_18 O hy htop q * f = aux_sym_18 O hy htop p := Subtype.ext (by
      change (aux_sym_18 O hy htop q).1 * f.1 = (aux_sym_18 O hy htop p).1
      rw [aeval_eq_of_poly_lem_66, aeval_eq_of_poly_lem_66, h])
    have h2 := congrArg (IsLocalRing.residue _) h1
    have aux_sym_8036 := local_ring_ne_zero_of_poly_lem O hy htop hq
    rw [map_mul, local_ring_eval_of_poly_lem, local_ring_eval_of_poly_lem] at h2
    rw [local_ring_eval_of_poly_lem] at aux_sym_8036
    refine (IntermediateField.mem_adjoin_simple_iff _ _).mpr
      ⟨p.map (IsLocalRing.residue O), q.map (IsLocalRing.residue O), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact eq_div_of_mul_eq aux_sym_8036 (by rw [mul_comm]; exact h2)
  refine ⟨IsLocalRing.ResidueField O, IsLocalRing.ResidueField (aux_sym_3533 O hy htop), inferInstance,
    inferInstance, inferInstance, IsLocalRing.residue _, ?_, IsLocalRing.residue_surjective,
    ?_, ?_, ?_, ?_⟩
  · intro a; rw [aux_sym_5914 hy htop, hw]
  · ext ℓ; constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have h_step_15612 : a ∈ O := (aux_sym_5914 hy htop a).mp (by rw [ha]; exact f.2)
      refine ⟨IsLocalRing.residue O ⟨a, h_step_15612⟩, ?_⟩
      change auxDef_3954 O hy htop _ = _
      rw [local_ring_lem_19]; congr 1; ext; rw [alg_hom_eq_lem_416]; exact ha
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨aux_decl_345 O hy htop a, ⟨a, (alg_hom_eq_lem_416 O hy htop a).symm⟩, ?_⟩
      change _ = auxDef_3954 O hy htop _; rw [local_ring_lem_19]
  · have := h_step_31583
    exact ((h_step_22934 _ _).1 _ hx h_step_32622).1
  · rintro ⟨c, hc⟩
    exact hx (hc ▸ isAlgebraic_algebraMap c)
  · rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr h_step_32622,
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (show F⟮(gen O hy htop).1⟯ = ⊤ from htop)]

end AuxNs5301

section AuxNs6470
variable {F : Type} [Field F]

theorem coeff_ne_zero_of_laurent_lem {z : F⸨X⸩} (hz : z ≠ 0) : z.coeff z.order ≠ 0 :=
  fun h => hz (HahnSeries.coeff_order_eq_zero.mp h)

theorem laurent_alg_hom_eq_lem_2 (c : F) : algebraMap F F⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C]; rfl

theorem aux_le_lem_9660 (z : F⸨X⸩) (h : ∀ m < 0, z.coeff m = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have hz : z ≠ 0 := by rintro rfl; simp at hlt
  exact coeff_ne_zero_of_laurent_lem hz (h _ hlt)

theorem coeff_eq_lem_127 (c : F) (z : F⸨X⸩) (m : ℤ) :
    (algebraMap F F⸨X⸩ c * z).coeff m = c * z.coeff m := by
  rw [laurent_alg_hom_eq_lem_2, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem eq_of_laurent_alg_hom_lem_6 {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hΦ : AuxNs3968.auxDef_8378 μ Φ) {z : F⸨X⸩}
    (h : (Φ z).order = -1) : z.order = -1 := by
  have h_step_1519 : Φ z ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h; norm_num at h
  have hz : z ≠ 0 := by rintro rfl; exact h_step_1519 (map_zero Φ)
  rcases lt_trichotomy z.order (-1) with hlt | heq | hgt
  · have h1 := (hΦ z.order z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)).2
    have h2 : (Φ z).coeff z.order ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (Units.ne_zero _) (coeff_ne_zero_of_laurent_lem hz)
    have := HahnSeries.order_le_of_coeff_ne_zero h2
    omega
  · exact heq
  · have h1 := (hΦ 0 z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega))).1
    have h3 := coeff_ne_zero_of_laurent_lem h_step_1519
    rw [h] at h3
    exact absurd (h1 _ (by omega)) h3

end AuxNs6470

section auxDef_5462
variable {F K : Type} [Field F] [PerfectField F] [Field K] [Algebra F K]

theorem aux_lem_30252 (hPL : Field.AuxNs1230) (hPl : AuxNs2209) {j : K →ₐ[F] F⸨X⸩} (hg : auxDef_11259 F K 0)
    (ht : ∃ t, (j t).order = 1) {u f : K} (hu : F⟮u⟯ = ⊤) (aux_sym_1189 : laurentAlgHomDef_5 j u) (h_step_47659 : (j u).order = -1)
    (h_step_22105 : laurentAlgHomDef_5 j f) (aux_sym_4852 : (j f).order = -1) : F⟮f⟯ = ⊤ := by
  have h_step_30572 : j f ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at aux_sym_4852; norm_num at aux_sym_4852
  have h_step_48874 : j u ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h_step_47659; norm_num at h_step_47659
  have cf : (j f).coeff (-1) ≠ 0 := aux_sym_4852 ▸ coeff_ne_zero_of_laurent_lem h_step_30572
  have aux_sym_1945 : (j u).coeff (-1) ≠ 0 := h_step_47659 ▸ coeff_ne_zero_of_laurent_lem h_step_48874
  set a := (j f).coeff (-1) / (j u).coeff (-1) with ha
  have ha0 : a ≠ 0 := div_ne_zero cf aux_sym_1945
  set g := f - algebraMap F K a * u with h_step_45057
  have h_step_52986 : 0 ≤ (j g).order := by
    apply aux_le_lem_9660
    intro m hm
    rw [h_step_45057, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, coeff_eq_lem_127]
    rcases lt_or_eq_of_le (show m ≤ -1 by omega) with hm' | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (aux_sym_4852 ▸ hm'),
        HahnSeries.coeff_eq_zero_of_lt_order (h_step_47659 ▸ hm')]; simp
    · rw [ha]; field_simp; ring
  have aux_sym_3246 : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → g ∈ W := by
    intro W hW
    by_cases hp : ∃ y ∈ W, (j y).order < 0
    · exact sub_mem (h_step_22105 W hW hp) (mul_mem (hW a) (aux_sym_1189 W hW hp))
    · push Not at hp
      exact (hPL F K 0 j hg ht).2 W hW hp g h_step_52986
  have h_step_28077 : auxDef_145 F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have h_step_2276 : IsAlgebraic F g := ((hPl F K h_step_28077).2.1 g).mp aux_sym_3246
  obtain ⟨b, hb⟩ : g ∈ (algebraMap F K).range := by
    by_contra hn
    exact (hg.2 g hn).1 h_step_2276
  have h_step_12282 : u = (algebraMap F K a)⁻¹ * (f - algebraMap F K b) := by
    have hak : algebraMap F K a ≠ 0 := by simpa using ha0
    rw [hb, h_step_45057]; field_simp; ring
  rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, h_step_12282]
  exact mul_mem (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
    (sub_mem (IntermediateField.mem_adjoin_simple_self F f) (IntermediateField.algebraMap_mem _ _))

end auxDef_5462

section Main
open NumberField

theorem aux_lem_24133 {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) {y : K}
    (h : (j y).order < 0) : y ∉ (algebraMap F K).range := by
  rintro ⟨c, rfl⟩
  rw [AlgHom.commutes, laurent_alg_hom_eq_lem_2, HahnSeries.order_C] at h
  exact lt_irrefl _ h

theorem aux_decl_21 : auxDef_13789 := by
  intro b h_step_22934 hA h_step_41516 F K _ _ _ _ g w O j hO hg ht hg0
  subst hg0
  have h_step_8360 := (b.aux_sym_1798 F K w O ∅ 0 hO).1
  have h_step_31583 : PerfectField (IsLocalRing.ResidueField O) := by
    have := h_step_8360.2; exact PerfectField.ofFinite
  have aux_sym_9800 : ∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 → ∃ (V : ValuationSubring K) (φ : V),
      φ.1 = y ∧ laurentAlgHomDef_3 0 w.1 j φ ∧ aux_sym_354 O y = Algebra.adjoin O {y} := by
    intro y htop h_step_26621
    have hy : Transcendental F y := (hg.2 y (aux_lem_24133 j h_step_26621)).1
    have aux_sym_446 := ((h_step_22934 F K).1 y hy htop).2
    have hoff := (((h_step_22934 F K).2 j hg ht).2 y htop h_step_26621).1
    exact ⟨aux_sym_3533 O hy htop, gen O hy htop, rfl,
      ⟨aux_lem_9128 O hy htop h_step_22934 h_step_31583 w.1 hO, hoff, h_step_26621⟩, aux_eq_lem_61 hy htop aux_sym_446⟩
  refine ⟨aux_sym_9800, ?_⟩
  intro V φ hφ
  obtain ⟨μ, Φ, hΦ, -, hex⟩ := hA F K 0 w O j hO hg ht V φ hφ.1
  obtain ⟨f, hfo, h_step_54281, -, h_step_20863⟩ := hex 1 (by norm_num)
  have h_step_20863 := h_step_20863 one_pos
  have aux_sym_4852 : (j f.1).order = -1 := eq_of_laurent_alg_hom_lem_6 hΦ (by rw [h_step_54281]; rfl)
  obtain ⟨u, hu, h_step_47659⟩ := ((h_step_22934 F K).2 j hg ht).1
  obtain ⟨aux_sym_1189, h_step_32715⟩ := ((h_step_22934 F K).2 j hg ht).2 u hu h_step_47659
  have hftop : F⟮f.1⟯ = ⊤ := aux_lem_30252 b.aux_sym_2113 b.aux_sym_9854 hg ht hu aux_sym_1189 h_step_32715 hfo aux_sym_4852
  have h_step_2091 : (j f.1).order < 0 := by rw [aux_sym_4852]; norm_num
  obtain ⟨-, -, -, -, aux_sym_446⟩ := aux_sym_9800 f.1 hftop h_step_2091
  refine ⟨f.1, hftop, h_step_2091, ?_⟩
  have e1 := (h_step_41516 F K 0 w O j hO hg ht V φ hφ).1
  have e2 := (h_step_41516 F K 0 w O j hO hg ht V f h_step_20863).1
  have : aux_sym_354 O φ.1 = aux_sym_354 O f.1 := by
    ext x; rw [e1, e2]
  rw [this, aux_sym_446]

end Main

end AuxNs6215

theorem AuxNs6215 : auxDef_13789 := by
  exact _root_.aux_sym_5167.AuxNs2369.AuxNs6215.aux_decl_21

end aux_sym_5167.AuxNs2369
