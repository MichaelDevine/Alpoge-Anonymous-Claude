import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix80

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2628
open Matrix aux_sym_6671.AuxNs6498

open IsLocalRing in
theorem norm_iff_of_ring_hom_prime_lem {p : ℕ} [Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (a : V) : a ∈ maximalIdeal V ↔ ‖j a‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  have ha : ‖j a‖ ≤ 1 := (hV a).1 a.2
  constructor
  · intro hu
    by_contra hlt
    have h1 : ‖j a‖ = 1 := le_antisymm ha (not_lt.1 hlt)
    have ha0 : (a : ℂ) ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    have hb : (a : ℂ)⁻¹ ∈ V := (hV _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
    exact hu (IsUnit.of_mul_eq_one ⟨_, hb⟩ (Subtype.ext (by simp [ha0])))
  · rintro hlt ⟨u, hu⟩
    have hb : ‖j ((u⁻¹ : Vˣ) : V)‖ ≤ 1 := (hV _).1 (u⁻¹ : Vˣ).1.2
    have hm : ((u : V) : ℂ) * ((u⁻¹ : Vˣ) : V) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    have := congrArg (fun t => ‖j t‖) hm
    simp only [map_mul, norm_mul, map_one, norm_one] at this
    rw [hu] at this
    have h0 : 0 ≤ ‖j ((u⁻¹ : Vˣ) : V)‖ := norm_nonneg _
    nlinarith [norm_nonneg (j (a : ℂ))]

open IsLocalRing Polynomial in
theorem finset_sum_eq_zero_of_ring_hom_lem {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (z : V) : ∃ (d : ℕ) (a : ℕ → ℕ),
      residue V z ^ d + ∑ i ∈ Finset.range d, (a i : ResidueField V) * residue V z ^ i = 0 := by
  obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (j z) one_pos
  have hz : ‖j z‖ ≤ 1 := (hV z).1 z.2
  have hw1 : ‖(w : ℂ_[p])‖ ≤ 1 := by
    rw [dist_eq_norm] at hw
    have := IsUltrametricDist.norm_add_le_max (j z) ((w : ℂ_[p]) - j z)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le hz hw.le)
  have h_step_3140 : ‖w‖ ≤ 1 := by rwa [← PadicComplex.norm_extends]
  set f := minpoly ℚ_[p] w with h_step_21895
  have hint : IsIntegral ℚ_[p] w := Algebra.IsIntegral.isIntegral w
  have hf : f.Monic := minpoly.monic hint
  have aux_sym_4750 : spectralValue f = ‖w‖ := PadicAlgCl.spectralNorm_eq p w
  have h_step_36023 : ∀ n, ‖f.coeff n‖ ≤ 1 := by
    intro n
    rcases lt_trichotomy n f.natDegree with h | h | h
    · have h1 := le_ciSup (spectralValueTerms_bddAbove f) n
      rw [spectralValueTerms_of_lt_natDegree f h] at h1
      change _ ≤ spectralValue f at h1
      rw [aux_sym_4750] at h1
      by_contra hc
      have hpos : (0 : ℝ) < 1 / ((f.natDegree : ℝ) - n) := by
        have : (n : ℝ) < f.natDegree := by exact_mod_cast h
        exact one_div_pos.2 (by linarith)
      have := Real.one_lt_rpow (not_le.1 hc) hpos
      linarith
    · rw [h, hf.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
  set ι : ℚ_[p] →+* ℂ := (j.symm : ℂ_[p] →+* ℂ).comp (algebraMap ℚ_[p] ℂ_[p]) with hι
  have h_step_55591 : ∀ c, ‖j (ι c)‖ = ‖c‖ := by
    intro c; simp only [hι, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact norm_algebraMap' ℂ_[p] c
  set w' : ℂ := j.symm (w : ℂ_[p]) with hw'
  have h_step_12785 : w' ∈ V := (hV _).2 (by rw [hw', RingEquiv.apply_symm_apply]; exact hw1)
  have hzw : residue V z = residue V ⟨w', h_step_12785⟩ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, norm_iff_of_ring_hom_prime_lem j V hV]
    change ‖j ((z : ℂ) - w')‖ < 1
    rw [map_sub, hw', RingEquiv.apply_symm_apply, ← dist_eq_norm]; exact hw
  have h_step_5169 : ∀ n, ι (f.coeff n) ∈ V := fun n => (hV _).2 (by rw [h_step_55591]; exact h_step_36023 n)
  have aux_sym_5102 : ∑ i ∈ Finset.range (f.natDegree + 1), ι (f.coeff i) * w' ^ i = 0 := by
    have h0 := minpoly.aeval ℚ_[p] w
    have h1 := congrArg ((j.symm : ℂ_[p] →+* ℂ).comp (algebraMap (PadicAlgCl p) ℂ_[p])) h0
    rw [map_zero, aeval_def, hom_eval₂, eval₂_eq_sum_range] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  have h_step_17249 : ∑ i ∈ Finset.range (f.natDegree + 1), (⟨ι (f.coeff i), h_step_5169 i⟩ : V) * ⟨w', h_step_12785⟩ ^ i = 0 := by
    apply Subtype.ext; simpa using aux_sym_5102
  have happ : ∀ n, ∃ a : ℕ, residue V ⟨ι (f.coeff n), h_step_5169 n⟩ = (a : ResidueField V) := by
    intro n
    let c' : ℤ_[p] := ⟨f.coeff n, h_step_36023 n⟩
    obtain ⟨a, -, ha⟩ := PadicInt.exists_mem_range c'
    refine ⟨a, ?_⟩
    rw [← map_natCast (residue V), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, norm_iff_of_ring_hom_prime_lem j V hV]
    rw [mem_maximalIdeal, PadicInt.mem_nonunits] at ha
    change ‖j (ι (f.coeff n) - (a : ℂ))‖ < 1
    rw [← map_natCast ι a, ← map_sub, h_step_55591]
    have e : ((c' - a : ℤ_[p]) : ℚ_[p]) = f.coeff n - a := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    rw [PadicInt.norm_def, e] at ha
    exact ha
  choose a ha using happ
  refine ⟨f.natDegree, a, ?_⟩
  have h2 := congrArg (residue V) h_step_17249
  rw [map_zero, map_sum, Finset.sum_range_succ] at h2
  simp only [map_mul, map_pow, ← hzw, ha] at h2
  rw [← h2, add_comm]
  congr 1
  have : residue V ⟨ι (f.coeff f.natDegree), h_step_5169 _⟩ = 1 := by
    rw [← map_one (residue V)]; congr 1; apply Subtype.ext; simp [hf.coeff_natDegree]
  rw [← ha, this, one_mul]

open IsLocalRing Polynomial in
theorem lt_of_ring_hom_prime_lem {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (x : ResidueField V) : ∃ e : ℕ, 0 < e ∧ x ^ p ^ e = x := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, norm_iff_of_ring_hom_prime_lem j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  letI : Algebra (ZMod p) (ResidueField V) := (ZMod.castHom dvd_rfl (ResidueField V)).toAlgebra
  obtain ⟨z, rfl⟩ := residue_surjective x
  obtain ⟨d, a, aux_sym_5150⟩ := finset_sum_eq_zero_of_ring_hom_lem j V hV z
  have aux_sym_8921 : degree (∑ i : Fin d, C ((a i : ℕ) : ZMod p) * X ^ (i : ℕ)) < d :=
    degree_sum_fin_lt _
  have hint : IsIntegral (ZMod p) (residue V z) := by
    refine ⟨_, monic_X_pow_add aux_sym_8921, ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, ← aux_sym_5150]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_natCast]
  set y := residue V z
  haveI := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod p) {y}) := Module.finite_of_finite (ZMod p)
  letI : Fintype (IntermediateField.adjoin (ZMod p) {y}) := Fintype.ofFinite _
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := IntermediateField.adjoin (ZMod p) {y})
  rw [ZMod.card] at hcard
  refine ⟨Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {y}), Module.finrank_pos, ?_⟩
  have h1 := FiniteField.pow_card (⟨y, IntermediateField.mem_adjoin_simple_self (ZMod p) y⟩ :
    IntermediateField.adjoin (ZMod p) {y})
  rw [hcard] at h1
  exact congrArg Subtype.val h1


open IsLocalRing in
theorem of_ring_hom_prime_lem_5 {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) : CharP (ResidueField V) p := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, norm_iff_of_ring_hom_prime_lem j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 hp0

open Polynomial in
theorem eq_of_prime_lem_145 {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] (c : K) (hc : c ^ p = c) :
    ∃ n : ℕ, (n : K) = c := by
  classical
  by_contra aux_sym_8036
  simp only [not_exists] at aux_sym_8036
  have : ExpChar K p := ExpChar.prime hp.out
  have hP0 : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp.out.one_lt
  have aux_sym_8921 : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp.out.one_lt
  have hinj : Set.InjOn (fun n : ℕ => (n : K)) (Finset.range p : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < p := Finset.mem_range.1 ha
    have hb' : b < p := Finset.mem_range.1 hb
    have h1 := (CharP.natCast_eq_natCast K p).1 hab
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
  have hS : insert c ((Finset.range p).image (fun n : ℕ => (n : K))) ⊆ (X ^ p - X : K[X]).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hc
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      have := map_natCast (frobenius K p) n
      rwa [frobenius_def] at this
  have hcard : (insert c ((Finset.range p).image (fun n : ℕ => (n : K)))).card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    intro hmem
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hmem
    exact aux_sym_8036 n hn
  have := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

theorem aux_eq_lem_7558 {K : Type} [CommRing K] {p e : ℕ} (x : K) (hx : x ^ p ^ e = x) (m : ℕ) :
    x ^ p ^ (e * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem lt_of_finset_lem_11 {K : Type} [CommRing K] {p : ℕ} (hx : ∀ x : K, ∃ e, 0 < e ∧ x ^ p ^ e = x)
    (s : Finset K) : ∃ e, 0 < e ∧ ∀ x ∈ s, x ^ p ^ e = x := by
  classical
  refine Finset.induction_on s ⟨1, one_pos, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨e, he, hs⟩ := ih
  obtain ⟨f, hf, ha⟩ := hx a
  refine ⟨e * f, Nat.mul_pos he hf, fun x hx' => ?_⟩
  rcases Finset.mem_insert.1 hx' with rfl | hx'
  · rw [mul_comm]; exact aux_eq_lem_7558 x ha e
  · exact aux_eq_lem_7558 x (hs x hx') f

def ringHomDef_151 {A : Type} [CommRing A] (f : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | n + 1 => f.comp (ringHomDef_151 f n)

theorem eq_of_ring_hom_lem_351 {A : Type} [CommRing A] (f : A →+* A) (a b : ℕ) :
    (ringHomDef_151 f a).comp (ringHomDef_151 f b) = ringHomDef_151 f (a + b) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show (f.comp (ringHomDef_151 f a)).comp (ringHomDef_151 f b) = f.comp (ringHomDef_151 f (a + b))
    rw [RingHom.comp_assoc, ih]

theorem eq_of_ring_hom_lem_408 {A B : Type} [CommRing A] [CommRing B] (f : A →+* A) (f' : B →+* B) (g : A →+* B)
    (h : g.comp f = f'.comp g) (n : ℕ) : g.comp (ringHomDef_151 f n) = (ringHomDef_151 f' n).comp g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show g.comp (f.comp (ringHomDef_151 f n)) = (f'.comp (ringHomDef_151 f' n)).comp g
    rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, ih, RingHom.comp_assoc]

theorem aux_eq_lem_6264 {K : Type} [CommRing K] (p : ℕ) [ExpChar K p] (n : ℕ) (x : K) :
    ringHomDef_151 (frobenius K p) n x = x ^ p ^ n := by
  induction n with
  | zero => simp [ringHomDef_151]
  | succ n ih =>
    show frobenius K p (ringHomDef_151 (frobenius K p) n x) = _
    rw [ih, frobenius_def, ← pow_mul, pow_succ]

def mvpolyRingHomFinsetDef_3 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial ι A :=
  ∏ i ∈ Finset.range n, MvPolynomial.map (ringHomDef_151 f i) h

theorem mvpoly_eq_of_ring_hom_lem_12 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (a b : ℕ) :
    mvpolyRingHomFinsetDef_3 f h (a + b) = mvpolyRingHomFinsetDef_3 f h a * MvPolynomial.map (ringHomDef_151 f a) (mvpolyRingHomFinsetDef_3 f h b) := by
  unfold mvpolyRingHomFinsetDef_3
  rw [Finset.prod_range_add, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, eq_of_ring_hom_lem_351]

theorem eq_of_mvpoly_ring_hom_lem_23 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) :
    mvpolyRingHomFinsetDef_3 f h 1 = h := by
  unfold mvpolyRingHomFinsetDef_3
  rw [Finset.prod_range_one]
  exact MvPolynomial.map_id h

theorem of_mvpoly_ring_hom_lem_2 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) {k : ℕ}
    (hh : h.IsHomogeneous k) (n : ℕ) : (mvpolyRingHomFinsetDef_3 f h n).IsHomogeneous (n * k) := by
  have := MvPolynomial.IsHomogeneous.prod (Finset.range n) (fun i => MvPolynomial.map (ringHomDef_151 f i) h)
    (fun _ => k) (fun i _ => hh.map _)
  simpa [mvpolyRingHomFinsetDef_3] using this

theorem mvpoly_eq_of_ring_hom_lem_3 {A B : Type} [CommRing A] [CommRing B] {ι : Type} (f : A →+* A) (f' : B →+* B)
    (g : A →+* B) (hc : g.comp f = f'.comp g) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial.map g (mvpolyRingHomFinsetDef_3 f h n) = mvpolyRingHomFinsetDef_3 f' (MvPolynomial.map g h) n := by
  unfold mvpolyRingHomFinsetDef_3
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, MvPolynomial.map_map, eq_of_ring_hom_lem_408 f f' g hc]

theorem mvpoly_complex_eq_lem_11 {V : ValuationSubring ℂ} {n : ℕ} (x : Fin n → V) (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval (fun j => (x j : ℂ)) g = ((MvPolynomial.eval x g : V) : ℂ) := by
  have := MvPolynomial.eval₂_comp_left (algebraMap V ℂ) (RingHom.id V) x g
  rw [RingHom.comp_id] at this
  rw [MvPolynomial.aeval_def]
  exact this.symm

theorem mvpoly_complex_eq_lem_29 {V : ValuationSubring ℂ} {n : ℕ} (a : Fin n → ℂ) (ha : ∀ l, a l ∈ V)
    (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval a g = ((MvPolynomial.eval (fun l => (⟨a l, ha l⟩ : V)) g : V) : ℂ) :=
  mvpoly_complex_eq_lem_11 (fun l => (⟨a l, ha l⟩ : V)) g

theorem mvpoly_eval_eq_of_ring_hom_lem_10 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (x : Fin n → A)
    (g : MvPolynomial (Fin n) A) :
    f (MvPolynomial.eval x g) = MvPolynomial.eval (fun l => f (x l)) (MvPolynomial.map f g) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left f (RingHom.id A) x g
  rw [RingHom.comp_id] at this
  exact this

theorem aux_mem_lem_1817 {D : AuxStruct54} (c y : aux_sym_3583 D.n ℝ) (hy : y ∈ D.X) : y ∈ D.aux_sym_179 ⊤ c := by
  refine ⟨hy, ?_⟩
  show y - c ∈ Submodule.span ℝ (aux_sym_8218 '' ((⊤ : aux_sym_5898 D.n) : Set (aux_sym_3583 D.n ℚ)))
  rw [pi_eq_sum_univ (y - c)]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j
  simp only [aux_sym_8218]
  split_ifs <;> simp

section h_step_49773
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} {v : aux_sym_360 p}
open IsLocalRing

theorem mvpoly_eval_iff_lem_5 (g : MvPolynomial (Fin (C.r 3)) v.V) (y : aux_sym_3583 D.n ℝ) :
    AuxNs6498.aux_sym_3254 v C g y ↔ ∃ i, ∃ hi : AuxNs6498.AuxStruct76 v C i y, MvPolynomial.eval (fun l => residue v.V ⟨_, hi.2.2.1 l⟩)
      (MvPolynomial.map (residue v.V) g) ≠ 0 := by
  constructor
  · rintro ⟨i, hi, aux_sym_6589⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      mvpoly_complex_eq_lem_29 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff] at aux_sym_6589
    rw [← mvpoly_eval_eq_of_ring_hom_lem_10 (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact aux_sym_6589
  · rintro ⟨i, hi, aux_sym_8036⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      mvpoly_complex_eq_lem_29 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff]
    rw [← mvpoly_eval_eq_of_ring_hom_lem_10 (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not] at aux_sym_8036
    exact aux_sym_8036

theorem of_mvpoly_lem_464 (g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V) (y : aux_sym_3583 D.n ℝ) (h : AuxNs6498.aux_sym_3254 v C (g₁ * g₂) y) :
    AuxNs6498.aux_sym_3254 v C g₁ y ∧ AuxNs6498.aux_sym_3254 v C g₂ y := by
  obtain ⟨i, hi, aux_sym_8036⟩ := (mvpoly_eval_iff_lem_5 _ _).1 h
  rw [map_mul, map_mul] at aux_sym_8036
  exact ⟨(mvpoly_eval_iff_lem_5 _ _).2 ⟨i, hi, left_ne_zero_of_mul aux_sym_8036⟩, (mvpoly_eval_iff_lem_5 _ _).2 ⟨i, hi, right_ne_zero_of_mul aux_sym_8036⟩⟩

theorem of_mvpoly_lem_71 {g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V}
    (hm : MvPolynomial.map (residue v.V) g₁ = MvPolynomial.map (residue v.V) g₂) (y : aux_sym_3583 D.n ℝ)
    (h : AuxNs6498.aux_sym_3254 v C g₁ y) : AuxNs6498.aux_sym_3254 v C g₂ y := by
  rw [mvpoly_eval_iff_lem_5] at h ⊢
  rw [← hm]
  exact h

theorem aux_sym_10663 {σ : ℂ ≃+* ℂ} (hσ : v.auxDef_8896 σ) {x : ℂ} (hx : x ∈ v.V) : σ x ∈ v.V := by
  have h1 : σ x - x ^ p ∈ v.V := v.V.mem_of_valuation_le_one _ (hσ x hx).le
  have h2 : x ^ p ∈ v.V := pow_mem hx p
  simpa using add_mem h1 h2

def ringHomComplexDef_65 {σ : ℂ ≃+* ℂ} (hσ : v.auxDef_8896 σ) : v.V →+* v.V where
  toFun x := ⟨σ x, aux_sym_10663 hσ x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem complex_eq_of_ring_hom_lem {σ : ℂ ≃+* ℂ} (hσ : v.auxDef_8896 σ) (x : v.V) : ((ringHomComplexDef_65 hσ x : v.V) : ℂ) = σ x := rfl

theorem eq_of_ring_hom_complex_lem_66 {σ : ℂ ≃+* ℂ} (hσ : v.auxDef_8896 σ) (x : v.V) :
    residue v.V (ringHomComplexDef_65 hσ x) = residue v.V x ^ p := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]
  have := hσ x x.2
  simpa using this

theorem mvpoly_exists_of_ring_hom_complex_lem {σ : ℂ ≃+* ℂ} (hσ : v.auxDef_8896 σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (g : MvPolynomial (Fin (C.r 3)) v.V) (y : aux_sym_3583 D.n ℝ) (hy : AuxNs6498.aux_sym_3254 v C g y) :
    ∃ y', AuxNs6498.aux_sym_3254 v C (MvPolynomial.map (ringHomComplexDef_65 hσ) g) y' := by
  obtain ⟨i, hi, aux_sym_6589⟩ := hy
  have hex := C.ex 3 σ (by norm_num) (dvd_refl 3) hζ
  obtain ⟨y', u, hM, h_step_21196⟩ := hex.1 y hi.1
  obtain ⟨-, hy', s, hs, hθ⟩ := hex.2 y y' u hM h_step_21196
  have hr : ∀ l, C.θ 3 y' l / C.θ 3 y' i = σ (C.θ 3 y l / C.θ 3 y i) := by
    intro l
    rw [hθ, map_div₀]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hs
  have hunit : ∀ z : v.V, v.V.valuation (z : ℂ) = 1 → v.V.valuation (σ z) = 1 := by
    intro z hz
    have hu : IsUnit z := (v.V.valuation_eq_one_iff z).2 hz
    have := (v.V.valuation_eq_one_iff (ringHomComplexDef_65 hσ z)).1 (hu.map (ringHomComplexDef_65 hσ))
    simpa using this
  refine ⟨y', i, ⟨hy', ?_, ?_, ?_⟩, ?_⟩
  · rw [hθ]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hs ((map_ne_zero σ).2 hi.2.1)
  · intro l; rw [hr]; exact aux_sym_10663 hσ (hi.2.2.1 l)
  · obtain ⟨T, hT, aux_sym_9572⟩ := hi.2.2.2
    refine ⟨T, hT, fun l hl => ?_⟩
    rw [hr]; exact hunit ⟨_, hi.2.2.1 l⟩ (aux_sym_9572 l hl)
  · have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      mvpoly_complex_eq_lem_29 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    have e2 : MvPolynomial.aeval (fun l => C.θ 3 y' l / C.θ 3 y' i) (MvPolynomial.map (ringHomComplexDef_65 hσ) g) =
        ((MvPolynomial.eval (fun l => ringHomComplexDef_65 hσ (⟨_, hi.2.2.1 l⟩ : v.V))
          (MvPolynomial.map (ringHomComplexDef_65 hσ) g) : v.V) : ℂ) := by
      have := mvpoly_complex_eq_lem_11 (fun l => ringHomComplexDef_65 hσ (⟨_, hi.2.2.1 l⟩ : v.V)) (MvPolynomial.map (ringHomComplexDef_65 hσ) g)
      have h_step_55675 : (fun l => C.θ 3 y' l / C.θ 3 y' i) =
          fun l => ((ringHomComplexDef_65 hσ (⟨_, hi.2.2.1 l⟩ : v.V) : v.V) : ℂ) := funext fun l => hr l
      rw [← this, h_step_55675]
    rw [e2, ← mvpoly_eval_eq_of_ring_hom_lem_10 (ringHomComplexDef_65 hσ) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, complex_eq_of_ring_hom_lem]
    rw [e1] at aux_sym_6589
    exact hunit _ aux_sym_6589

theorem mvpoly_exists_of_ring_hom_complex_lem_2 {σ : ℂ ≃+* ℂ} (hσ : v.auxDef_8896 σ) (hζ : σ (C.ζ 3) = C.ζ 3) (n : ℕ) :
    ∀ (g : MvPolynomial (Fin (C.r 3)) v.V) (y : aux_sym_3583 D.n ℝ), AuxNs6498.aux_sym_3254 v C g y →
      ∃ y', AuxNs6498.aux_sym_3254 v C (MvPolynomial.map (ringHomDef_151 (ringHomComplexDef_65 hσ) n) g) y' := by
  induction n with
  | zero =>
    intro g y hy
    refine ⟨y, ?_⟩
    show AuxNs6498.aux_sym_3254 v C (MvPolynomial.map (RingHom.id _) g) y
    rw [MvPolynomial.map_id]; exact hy
  | succ n ih =>
    intro g y hy
    obtain ⟨aux_sym_2778, h1⟩ := ih g y hy
    obtain ⟨y2, h2⟩ := mvpoly_exists_of_ring_hom_complex_lem hσ hζ _ aux_sym_2778 h1
    refine ⟨y2, ?_⟩
    rw [MvPolynomial.map_map] at h2
    exact h2

theorem exists_of_mvpoly_ring_hom_lem {r m : ℕ} {c : aux_sym_3583 D.n ℝ} {σ : ℂ ≃+* ℂ} (hσ : v.auxDef_8896 σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (hD : AuxNs6498.AuxNs235 v C r m c ⊤) {k : ℕ} (h : MvPolynomial (Fin (C.r 3)) v.V) (hh : h.IsHomogeneous k)
    (y₀ : aux_sym_3583 D.n ℝ) (hy₀ : AuxNs6498.aux_sym_3254 v C h y₀) (j : ℕ) :
    ∃ y, AuxNs6498.aux_sym_3254 v C (mvpolyRingHomFinsetDef_3 (ringHomComplexDef_65 hσ) h (2 ^ j)) y := by
  induction j with
  | zero => exact ⟨y₀, by rw [pow_zero, eq_of_mvpoly_ring_hom_lem_23]; exact hy₀⟩
  | succ j ih =>
    obtain ⟨aux_sym_2778, h1⟩ := ih
    obtain ⟨y2, h2⟩ := mvpoly_exists_of_ring_hom_complex_lem_2 hσ hζ (2 ^ j) _ aux_sym_2778 h1
    have hk := of_mvpoly_ring_hom_lem_2 (ringHomComplexDef_65 hσ) h hh (2 ^ j)
    obtain ⟨aux_sym_7635, hi1, hu1⟩ := h1
    obtain ⟨aux_sym_4725, aux_sym_3241, hu2⟩ := h2
    obtain ⟨-, α, -, -, -, -, h3⟩ := hD (2 ^ j * k) _ _ hk (hk.map (ringHomDef_151 (ringHomComplexDef_65 hσ) (2 ^ j)))
      ⟨aux_sym_2778, aux_mem_lem_1817 c aux_sym_2778 hi1.1, ⟨aux_sym_7635, hi1, hu1⟩⟩ ⟨y2, aux_mem_lem_1817 c y2 aux_sym_3241.1, ⟨aux_sym_4725, aux_sym_3241, hu2⟩⟩
    rw [pow_succ, mul_two, mvpoly_eq_of_ring_hom_lem_12]
    exact ⟨_, h3⟩

end h_step_49773

open IsLocalRing in
theorem aux_lem_22337 : auxDef_10340 := by
  rintro D C p v r m c σ hC hσ hζ hD k h hh ⟨y₀, hy₀⟩
  classical
  obtain ⟨u, ⟨h_step_34820, j, hj⟩, hu⟩ := hC
  have := h_step_34820
  have hV : ∀ x, x ∈ v.V ↔ ‖j x‖ ≤ 1 := fun x => (hu x).trans (by rw [hj])
  have : CharP (ResidueField v.V) p := of_ring_hom_prime_lem_5 j v.V hV
  have : ExpChar (ResidueField v.V) p := ExpChar.prime h_step_34820.out
  have hcomm : (residue v.V).comp (ringHomComplexDef_65 hσ) = (frobenius (ResidueField v.V) p).comp (residue v.V) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def]
    exact eq_of_ring_hom_complex_lem_66 hσ x
  have aux_sym_989 : MvPolynomial.map (residue v.V) h ≠ 0 := by
    intro h0
    obtain ⟨i, hi, aux_sym_8036⟩ := (mvpoly_eval_iff_lem_5 h y₀).1 hy₀
    rw [h0, map_zero] at aux_sym_8036
    exact aux_sym_8036 rfl
  obtain ⟨e, he, aux_sym_2136⟩ := lt_of_finset_lem_11 (lt_of_ring_hom_prime_lem j v.V hV)
    ((MvPolynomial.map (residue v.V) h).support.image fun d => (MvPolynomial.map (residue v.V) h).coeff d)
  have hfix : MvPolynomial.map (ringHomDef_151 (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) =
      MvPolynomial.map (residue v.V) h := by
    ext d
    rw [MvPolynomial.coeff_map, aux_eq_lem_6264]
    by_cases hd : (MvPolynomial.map (residue v.V) h).coeff d = 0
    · rw [hd, zero_pow (pow_ne_zero _ h_step_34820.out.ne_zero)]
    · exact aux_sym_2136 _ (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 hd))
  have hQb : MvPolynomial.map (residue v.V) (mvpolyRingHomFinsetDef_3 (ringHomComplexDef_65 hσ) h e) =
      mvpolyRingHomFinsetDef_3 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e :=
    mvpoly_eq_of_ring_hom_lem_3 _ _ _ hcomm h e
  have h_step_7463 : MvPolynomial.map (frobenius (ResidueField v.V) p)
      (mvpolyRingHomFinsetDef_3 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
      mvpolyRingHomFinsetDef_3 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e := by
    have h1 : mvpolyRingHomFinsetDef_3 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        (∏ i ∈ Finset.range e, MvPolynomial.map (ringHomDef_151 (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h)) *
        MvPolynomial.map (ringHomDef_151 (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) := by
      unfold mvpolyRingHomFinsetDef_3; exact Finset.prod_range_succ' _ _
    have h2 : mvpolyRingHomFinsetDef_3 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        mvpolyRingHomFinsetDef_3 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e *
        MvPolynomial.map (ringHomDef_151 (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) := by
      unfold mvpolyRingHomFinsetDef_3; exact Finset.prod_range_succ _ _
    have h3 : MvPolynomial.map (frobenius (ResidueField v.V) p)
        (mvpolyRingHomFinsetDef_3 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
        ∏ i ∈ Finset.range e, MvPolynomial.map (ringHomDef_151 (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h) := by
      unfold mvpolyRingHomFinsetDef_3
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [MvPolynomial.map_map]
      rfl
    have h4 : MvPolynomial.map (ringHomDef_151 (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) =
        MvPolynomial.map (residue v.V) h := MvPolynomial.map_id _
    rw [h3]
    rw [h1, h4, hfix] at h2
    exact mul_right_cancel₀ aux_sym_989 h2
  have hfp : ∀ d, ∃ n : ℕ, (n : ResidueField v.V) =
      (MvPolynomial.map (residue v.V) (mvpolyRingHomFinsetDef_3 (ringHomComplexDef_65 hσ) h e)).coeff d := by
    intro d
    apply eq_of_prime_lem_145
    have := congrArg (fun q => q.coeff d) h_step_7463
    rw [MvPolynomial.coeff_map, frobenius_def] at this
    rw [hQb]
    exact this
  choose nn hnn using hfp
  obtain ⟨h', hh'⟩ : ∃ h' : MvPolynomial (Fin (C.r 3)) ℤ, h' =
      ∑ d ∈ (mvpolyRingHomFinsetDef_3 (ringHomComplexDef_65 hσ) h e).support, MvPolynomial.monomial d (nn d : ℤ) := ⟨_, rfl⟩
  have h_step_36023 : ∀ d, h'.coeff d = if d ∈ (mvpolyRingHomFinsetDef_3 (ringHomComplexDef_65 hσ) h e).support then (nn d : ℤ) else 0 := by
    intro d
    rw [hh', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have h_step_14648 := of_mvpoly_ring_hom_lem_2 (ringHomComplexDef_65 hσ) h hh e
  have h_step_2979 : h'.IsHomogeneous (e * k) := by
    intro d hd
    rw [h_step_36023] at hd
    split_ifs at hd with hm
    · exact h_step_14648 (MvPolynomial.mem_support_iff.1 hm)
    · exact absurd rfl hd
  have h_step_23599 : MvPolynomial.map (residue v.V) (h'.map (Int.castRingHom v.V)) =
      MvPolynomial.map (residue v.V) (mvpolyRingHomFinsetDef_3 (ringHomComplexDef_65 hσ) h e) := by
    ext d
    simp only [MvPolynomial.coeff_map]
    rw [h_step_36023]
    split_ifs with hd
    · have := hnn d
      rw [MvPolynomial.coeff_map] at this
      rw [← this]
      simp
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      simp
  obtain ⟨aux_sym_2778, hy1⟩ := exists_of_mvpoly_ring_hom_lem hσ hζ hD h hh y₀ hy₀ e
  have hle : e ≤ 2 ^ e := e.lt_two_pow_self.le
  rw [← Nat.add_sub_cancel' hle, mvpoly_eq_of_ring_hom_lem_12] at hy1
  have h_step_8187 := (of_mvpoly_lem_464 _ _ _ hy1).1
  refine ⟨e * k, h', h_step_2979, ⟨aux_sym_2778, of_mvpoly_lem_71 h_step_23599.symm aux_sym_2778 h_step_8187⟩, fun y hy => ?_⟩
  have hQ := of_mvpoly_lem_71 h_step_23599 y hy
  rw [← Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.2 he.ne'), mvpoly_eq_of_ring_hom_lem_12, eq_of_mvpoly_ring_hom_lem_23] at hQ
  exact (of_mvpoly_lem_464 _ _ _ hQ).1

end aux_sym_6671.AuxNs2628
