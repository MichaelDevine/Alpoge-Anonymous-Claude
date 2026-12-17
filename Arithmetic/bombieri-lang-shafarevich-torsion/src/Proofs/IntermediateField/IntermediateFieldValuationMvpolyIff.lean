module
public import Proofs.General.AuxLemmas259
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs1914
open IsLocalRing
open scoped NNReal

section Units
variable {K : Type} [Field K] (w : Valuation K ℝ≥0)

theorem aux_iff_lem_14 (a : w.valuationSubring) : IsUnit a ↔ w (a : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w ((u : w.valuationSubring) : K) ≤ 1 := (u : w.valuationSubring).2
    have h2 : w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : K) ≤ 1 :=
      ((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring).2
    have h3 : w ((u : w.valuationSubring) : K) *
        w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : K) = 1 := by
      rw [← map_mul]
      have := congrArg (fun x : w.valuationSubring => (x : K)) u.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [this, map_one]
    refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_nonneg_of_lt_one_left (by simp) hlt h2
    rw [h3] at this
    exact lt_irrefl _ this
  · intro h
    have ha : (a : K) ≠ 0 := fun h0 => by simp [h0] at h
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show w (a : K)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]
    · simp [ha]

theorem aux_iff_lem_54 (a : w.valuationSubring) :
    residue w.valuationSubring a = 0 ↔ w (a : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, aux_iff_lem_14]
  exact ⟨fun h => lt_of_le_of_ne (show w (a : K) ≤ 1 from a.2) h, ne_of_lt⟩

theorem aux_eq_lem_8491 (a : w.valuationSubring) (h : residue w.valuationSubring a ≠ 0) : w (a : K) = 1 :=
  le_antisymm a.2 (not_lt.1 fun hlt => h ((aux_iff_lem_54 w a).2 hlt))

end Units

section auxDef_5648
variable (s : aux_sym_3292)

theorem mvpoly_coeff_ne_zero_lem_6 {ι σ : Type} [Fintype ι] (P : ι → MvPolynomial σ aux_sym_7787) (h : ∃ i, P i ≠ 0) :
    ∃ (c : aux_sym_7787) (Q : ι → MvPolynomial σ s.v.valuationSubring), c ≠ 0 ∧
      (∀ i, P i = MvPolynomial.C c * (Q i).map s.v.valuationSubring.subtype) ∧
      ∃ i d, s.v ((Q i).coeff d : aux_sym_7787) = 1 := by
  classical
  let S : Finset (Σ _ : ι, σ →₀ ℕ) := Finset.univ.sigma fun i => (P i).support
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hi
    exact ⟨⟨i, d⟩, by simp [S, MvPolynomial.mem_support_iff, hd]⟩
  obtain ⟨⟨i₀, d₀⟩, h₀, hmax⟩ := S.exists_max_image (fun x => s.v ((P x.1).coeff x.2)) hS
  set c := (P i₀).coeff d₀ with h_step_47321
  have hc0 : c ≠ 0 := by simpa [S, MvPolynomial.mem_support_iff] using h₀
  have hpos : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff s.v).2 hc0)
  have hle : ∀ i d, s.v ((P i).coeff d) ≤ s.v c := fun i d => by
    by_cases hd : (P i).coeff d = 0
    · simp [hd]
    · exact hmax ⟨i, d⟩ (by simp [S, MvPolynomial.mem_support_iff, hd])
  have hmem : ∀ i, ∃ Q : MvPolynomial σ s.v.valuationSubring,
      Q.map s.v.valuationSubring.subtype = MvPolynomial.C c⁻¹ * P i := by
    intro i
    have : MvPolynomial.C c⁻¹ * P i ∈ Set.range (MvPolynomial.map s.v.valuationSubring.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro a ha
      obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
      refine ⟨⟨_, ?_⟩, rfl⟩
      show s.v ((MvPolynomial.C c⁻¹ * P i).coeff d) ≤ 1
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
      exact (inv_mul_le_one₀ hpos).2 (hle i d)
    obtain ⟨Q, hQ⟩ := this
    exact ⟨Q, hQ⟩
  choose Q hQ using hmem
  refine ⟨c, Q, hc0, fun i => ?_, i₀, d₀, ?_⟩
  · rw [hQ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have := congrArg (fun p : MvPolynomial σ aux_sym_7787 => p.coeff d₀) (hQ i₀)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← h_step_47321] at this
    change s.v (s.v.valuationSubring.subtype ((Q i₀).coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end auxDef_5648

section Constants
variable {F : Type} [Field F] [Algebra aux_sym_7787 F] (s : aux_sym_3292) (v : Valuation F ℝ≥0)
  (hc : ∀ c, v (algebraMap aux_sym_7787 F c) = s.v c)

def auxDef_734 : s.v.valuationSubring →+* v.valuationSubring :=
  ((algebraMap aux_sym_7787 F).comp s.v.valuationSubring.subtype).codRestrict v.valuationSubring
    fun a => by
      show v (algebraMap aux_sym_7787 F (a : aux_sym_7787)) ≤ 1
      rw [hc]; exact a.2

theorem alg_hom_eq_lem_89 (a : s.v.valuationSubring) :
    ((auxDef_734 s v hc a : v.valuationSubring) : F) = algebraMap aux_sym_7787 F a := rfl

instance : IsLocalHom (auxDef_734 s v hc) := ⟨fun a ha => by
  rw [aux_iff_lem_14] at ha ⊢
  rwa [alg_hom_eq_lem_89, hc] at ha⟩

def aux_sym_3465 : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (auxDef_734 s v hc)).fieldRange

theorem aux_iff_lem_246 {y : ResidueField v.valuationSubring} :
    y ∈ aux_sym_3465 s v hc ↔ ∃ c : s.v.valuationSubring, residue _ (auxDef_734 s v hc c) = y := by
  rw [aux_sym_3465, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def reduce : s.v.valuationSubring →+* aux_sym_3465 s v hc :=
  (ResidueField.map (auxDef_734 s v hc)).rangeRestrictField.comp (residue _)

theorem aux_lem_25203 (c : s.v.valuationSubring) :
    ((reduce s v hc c : aux_sym_3465 s v hc) : ResidueField v.valuationSubring) =
      residue _ (auxDef_734 s v hc c) :=
  ResidueField.map_residue _ _

theorem aux_lem_20171 : Function.Surjective (reduce s v hc) := by
  rintro ⟨y, hy⟩
  obtain ⟨c, rfl⟩ := (aux_iff_lem_246 s v hc).1 hy
  exact ⟨c, Subtype.ext (aux_lem_25203 s v hc c)⟩

theorem aux_iff_lem_1298 (c : s.v.valuationSubring) : reduce s v hc c = 0 ↔ s.v (c : aux_sym_7787) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, aux_lem_25203, aux_iff_lem_54, alg_hom_eq_lem_89, hc]

variable {σ : Type}

theorem mvpoly_aeval_lem_32 (x : σ → v.valuationSubring) (P : MvPolynomial σ s.v.valuationSubring) :
    residue _ (MvPolynomial.eval₂ (auxDef_734 s v hc) x P) =
      MvPolynomial.aeval (fun i => residue _ (x i)) (P.map (reduce s v hc)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1

theorem aeval_eval_lem (x : σ → v.valuationSubring) (P : MvPolynomial σ s.v.valuationSubring) :
    ((MvPolynomial.eval₂ (auxDef_734 s v hc) x P : v.valuationSubring) : F) =
      MvPolynomial.aeval (fun i => (x i : F)) (P.map s.v.valuationSubring.subtype) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (auxDef_734 s v hc) x P

end Constants

section Gauss
variable {F : Type} [Field F] [Algebra aux_sym_7787 F] (s : aux_sym_3292) (v : Valuation F ℝ≥0)
  (hc : ∀ c, v (algebraMap aux_sym_7787 F c) = s.v c) {g : ℕ}

abbrev auxDef_11271 (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) : Fin g → ResidueField v.valuationSubring :=
  fun i => residue v.valuationSubring ⟨T i, hT i⟩

theorem mvpoly_aeval_eq_lem_28 (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1)
    (P : MvPolynomial (Fin g) s.v.valuationSubring) :
    ((MvPolynomial.eval₂ (auxDef_734 s v hc) (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) P :
      v.valuationSubring) : F) = MvPolynomial.aeval T (P.map s.v.valuationSubring.subtype) :=
  aeval_eval_lem s v hc _ P

theorem aux_lem_6478 (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1)
    (h : AlgebraicIndependent (aux_sym_3465 s v hc) (auxDef_11271 v T hT)) : AuxNs4021 s.v v T := by
  intro P
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨c, Q, hc0, hPQ, _, d, hd⟩ := mvpoly_coeff_ne_zero_lem_6 s (fun _ : Unit => P) ⟨(), hP⟩
  have hPR : P = MvPolynomial.C c * (Q ()).map s.v.valuationSubring.subtype := hPQ ()
  have aux_sym_1515 : v (MvPolynomial.aeval T ((Q ()).map s.v.valuationSubring.subtype)) = 1 := by
    rw [← mvpoly_aeval_eq_lem_28 s v hc T hT]
    refine aux_eq_lem_8491 v _ fun h0 => ?_
    rw [mvpoly_aeval_lem_32] at h0
    have h1 := (algebraicIndependent_iff.1 h) _ h0
    have h2 := congrArg (fun p : MvPolynomial (Fin g) (aux_sym_3465 s v hc) => p.coeff d) h1
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [aux_iff_lem_1298, hd] at h2
    exact lt_irrefl _ h2
  have hcoeff : ∀ d', s.v (P.coeff d') = s.v c * s.v ((Q ()).coeff d' : aux_sym_7787) := fun d' => by
    rw [hPR, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul] <;> rfl
  conv_lhs => rw [hPR, map_mul, MvPolynomial.aeval_C, map_mul, aux_sym_1515, mul_one, hc]
  refine le_antisymm (Finset.le_sup_of_le (b := d) ?_ ?_) (Finset.sup_le fun d' _ => ?_)
  · rw [MvPolynomial.mem_support_iff]
    intro h0
    have := hcoeff d
    rw [hd, mul_one, h0, map_zero] at this
    exact hc0 ((Valuation.zero_iff s.v).1 this.symm)
  · rw [hcoeff, hd, mul_one]
  · rw [hcoeff]
    exact mul_le_of_le_one_right (by simp) ((Q ()).coeff d').2

theorem aux_lem_7100 (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) (hG : AuxNs4021 s.v v T) :
    AlgebraicIndependent (aux_sym_3465 s v hc) (auxDef_11271 v T hT) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ (aux_lem_20171 s v hc) Q
  by_contra aux_sym_8036
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 aux_sym_8036
  rw [MvPolynomial.coeff_map, Ne, aux_iff_lem_1298, not_lt] at hd
  have h0 := (mvpoly_aeval_lem_32 s v hc (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) P).trans hQ
  rw [aux_iff_lem_54, mvpoly_aeval_eq_lem_28 s v hc T hT, hG] at h0
  have hle : s.v ((P.coeff d : s.v.valuationSubring) : aux_sym_7787) ≤
      ((P.map s.v.valuationSubring.subtype).support.sup fun d =>
        s.v ((P.map s.v.valuationSubring.subtype).coeff d)) := by
    refine Finset.le_sup_of_le (b := d) ?_ (le_of_eq (by rw [MvPolynomial.coeff_map] <;> rfl))
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h1
    have : s.v ((P.coeff d : s.v.valuationSubring) : aux_sym_7787) = 0 := by
      rw [show ((P.coeff d : s.v.valuationSubring) : aux_sym_7787) = s.v.valuationSubring.subtype (P.coeff d)
        from rfl, h1, map_zero]
    rw [this] at hd
    exact absurd hd (by simp)
  exact lt_irrefl _ (lt_of_le_of_lt (hd.trans hle) h0)

theorem intermediate_field_lem_25 (T : Fin g → F) (hT : ∀ i, v (T i) ≤ 1) (hB : AuxNs146 aux_sym_7787 T)
    (hG : AuxNs4021 s.v v T) :
    FiniteDimensional (IntermediateField.adjoin (aux_sym_3465 s v hc) (Set.range (auxDef_11271 v T hT)))
      (ResidueField v.valuationSubring) := by
  classical
  set E := IntermediateField.adjoin (aux_sym_3465 s v hc) (Set.range (auxDef_11271 v T hT))
  set K := IntermediateField.adjoin aux_sym_7787 (Set.range T)
  haveI : FiniteDimensional K F := hB.2
  have hind := aux_lem_7100 s v hc T hT hG
  have h_step_26774 : ∀ P : MvPolynomial (Fin g) (aux_sym_3465 s v hc), MvPolynomial.aeval (auxDef_11271 v T hT) P ∈ E :=
    fun P => IntermediateField.algebra_adjoin_le_adjoin _ _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  refine Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt
    (rank_le (n := Module.finrank K F) fun S hS => ?_) (Cardinal.natCast_lt_aleph0 (n := Module.finrank K F)))
  choose x hx using fun y : S => residue_surjective (y : ResidueField v.valuationSubring)
  suffices hli : LinearIndependent K fun y : S => ((x y : v.valuationSubring) : F) by
    simpa using hli.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro a ha y₀
  by_contra hy₀
  have h_step_43002 : ∀ y, ∃ N D : MvPolynomial (Fin g) aux_sym_7787, MvPolynomial.aeval T D ≠ 0 ∧
      (a y : F) * MvPolynomial.aeval T D = MvPolynomial.aeval T N := by
    intro y
    obtain ⟨r, hr, t, ht, he⟩ := IntermediateField.mem_adjoin_iff_div.1 (a y).2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨N, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨D, rfl⟩ := (AlgHom.mem_range _).1 ht
    by_cases hD : MvPolynomial.aeval T D = 0
    · exact ⟨0, 1, by simp, by simp [he, hD]⟩
    · exact ⟨N, D, hD, by rw [he, div_mul_cancel₀ _ hD]⟩
  choose N D hD h_step_22190 using h_step_43002
  let B : S → MvPolynomial (Fin g) aux_sym_7787 := fun y => N y * ∏ y' ∈ Finset.univ.erase y, D y'
  have hB' : ∀ y, MvPolynomial.aeval T (B y) = (a y : F) * ∏ y', MvPolynomial.aeval T (D y') := by
    intro y
    simp only [B]
    rw [map_mul, map_prod, ← h_step_22190, mul_assoc]
    exact congrArg _ (Finset.mul_prod_erase _ (fun y' => MvPolynomial.aeval T (D y')) (Finset.mem_univ y))
  have aux_sym_8200 : ∏ y', MvPolynomial.aeval T (D y') ≠ 0 := Finset.prod_ne_zero_iff.2 fun y' _ => hD y'
  have hsum : ∑ y, MvPolynomial.aeval T (B y) * ((x y : v.valuationSubring) : F) = 0 := by
    simp only [hB']
    have := congrArg (fun z => (∏ y', MvPolynomial.aeval T (D y')) * z) ha
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, Finset.mul_sum, mul_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h_step_3820 : ∃ y, B y ≠ 0 := ⟨y₀, fun h0 => by
    have := hB' y₀
    rw [h0, map_zero] at this
    exact mul_ne_zero (fun h => hy₀ (ZeroMemClass.coe_eq_zero.1 h)) aux_sym_8200 this.symm⟩
  obtain ⟨c, Q, hc0, h_step_50631, y₁, d, hd⟩ := mvpoly_coeff_ne_zero_lem_6 s B h_step_3820
  have h1 : ∀ y, MvPolynomial.aeval T (B y) = algebraMap aux_sym_7787 F c *
      ((MvPolynomial.eval₂ (auxDef_734 s v hc) (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) :
        v.valuationSubring) : F) := fun y => by
    rw [mvpoly_aeval_eq_lem_28 s v hc T hT, h_step_50631 y, map_mul, MvPolynomial.aeval_C]
  have h_step_21604 : ∑ y, ((MvPolynomial.eval₂ (auxDef_734 s v hc)
      (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) : v.valuationSubring) : F) *
        ((x y : v.valuationSubring) : F) = 0 := by
    have h2 : algebraMap aux_sym_7787 F c * ∑ y, ((MvPolynomial.eval₂ (auxDef_734 s v hc)
        (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) : v.valuationSubring) : F) *
          ((x y : v.valuationSubring) : F) = 0 := by
      rw [Finset.mul_sum, ← hsum]
      exact Finset.sum_congr rfl fun y _ => by rw [h1, mul_assoc]
    exact (mul_eq_zero.1 h2).resolve_left ((map_ne_zero _).2 hc0)
  have h_step_35674 : ∑ y, MvPolynomial.eval₂ (auxDef_734 s v hc)
      (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) (Q y) * x y = 0 := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, ZeroMemClass.coe_zero]
    exact h_step_21604
  have hres : ∑ y, (⟨MvPolynomial.aeval (auxDef_11271 v T hT) ((Q y).map (reduce s v hc)), h_step_26774 _⟩ : E) •
      (y : ResidueField v.valuationSubring) = 0 := by
    have := congrArg (residue v.valuationSubring) h_step_35674
    rw [map_sum, map_zero] at this
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) this
    rw [map_mul, mvpoly_aeval_lem_32, hx y, Algebra.smul_def] <;> rfl
  have h3 := congrArg Subtype.val ((Fintype.linearIndependent_iff.1 hS) _ hres y₁)
  have h4 := (algebraicIndependent_iff.1 hind) _ h3
  have h5 := congrArg (fun p : MvPolynomial (Fin g) (aux_sym_3465 s v hc) => p.coeff d) h4
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h5
  rw [aux_iff_lem_1298, hd] at h5
  exact lt_irrefl _ h5

end Gauss

end aux_sym_5167.aux_sym_6953.Dual.AuxNs1914
