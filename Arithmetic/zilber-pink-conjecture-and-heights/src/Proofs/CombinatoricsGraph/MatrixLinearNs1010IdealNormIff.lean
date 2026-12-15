import Mathlib
import Proofs.SchemesCurves.MatrixLinearNs1010SubmodulePred4

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1010
open Matrix PureShimura.CoreArithmeticNs3762

open IsLocalRing in
theorem ideal_norm_iff_of_prime_lem {p : ℕ} [Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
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
theorem sum_exists_of_prime_norm_lem {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (z : V) : ∃ (d : ℕ) (a : ℕ → ℕ),
      residue V z ^ d + ∑ i ∈ Finset.range d, (a i : ResidueField V) * residue V z ^ i = 0 := by
  obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (j z) one_pos
  have hz : ‖j z‖ ≤ 1 := (hV z).1 z.2
  have hw1 : ‖(w : ℂ_[p])‖ ≤ 1 := by
    rw [dist_eq_norm] at hw
    have := IsUltrametricDist.norm_add_le_max (j z) ((w : ℂ_[p]) - j z)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le hz hw.le)
  have h_step_hyp_3576 : ‖w‖ ≤ 1 := by rwa [← PadicComplex.norm_extends]
  set f := minpoly ℚ_[p] w with h_step_hyp_24744
  have hint : IsIntegral ℚ_[p] w := Algebra.IsIntegral.isIntegral w
  have hf : f.Monic := minpoly.monic hint
  have artin_galois_eq_lem_4258 : spectralValue f = ‖w‖ := PadicAlgCl.spectralNorm_eq p w
  have h_step_hyp_40776 : ∀ n, ‖f.coeff n‖ ≤ 1 := by
    intro n
    rcases lt_trichotomy n f.natDegree with h | h | h
    · have h1 := le_ciSup (spectralValueTerms_bddAbove f) n
      rw [spectralValueTerms_of_lt_natDegree f h] at h1
      change _ ≤ spectralValue f at h1
      rw [artin_galois_eq_lem_4258] at h1
      by_contra hc
      have hpos : (0 : ℝ) < 1 / ((f.natDegree : ℝ) - n) := by
        have : (n : ℝ) < f.natDegree := by exact_mod_cast h
        exact one_div_pos.2 (by linarith)
      have := Real.one_lt_rpow (not_le.1 hc) hpos
      linarith
    · rw [h, hf.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
  set ι : ℚ_[p] →+* ℂ := (j.symm : ℂ_[p] →+* ℂ).comp (algebraMap ℚ_[p] ℂ_[p]) with hι
  have h_ne_zero_hyp_2058 : ∀ c, ‖j (ι c)‖ = ‖c‖ := by
    intro c; simp only [hι, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact norm_algebraMap' ℂ_[p] c
  set w' : ℂ := j.symm (w : ℂ_[p]) with hw'
  have h_mem_hyp_1036 : w' ∈ V := (hV _).2 (by rw [hw', RingEquiv.apply_symm_apply]; exact hw1)
  have hzw : residue V z = residue V ⟨w', h_mem_hyp_1036⟩ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ideal_norm_iff_of_prime_lem j V hV]
    change ‖j ((z : ℂ) - w')‖ < 1
    rw [map_sub, hw', RingEquiv.apply_symm_apply, ← dist_eq_norm]; exact hw
  have h_mem_hyp_452 : ∀ n, ι (f.coeff n) ∈ V := fun n => (hV _).2 (by rw [h_ne_zero_hyp_2058]; exact h_step_hyp_40776 n)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∑ i ∈ Finset.range (f.natDegree + 1), ι (f.coeff i) * w' ^ i = 0 := by
    have h0 := minpoly.aeval ℚ_[p] w
    have h1 := congrArg ((j.symm : ℂ_[p] →+* ℂ).comp (algebraMap (PadicAlgCl p) ℂ_[p])) h0
    rw [map_zero, aeval_def, hom_eval₂, eval₂_eq_sum_range] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  have h_sum_mem_hyp_50 : ∑ i ∈ Finset.range (f.natDegree + 1), (⟨ι (f.coeff i), h_mem_hyp_452 i⟩ : V) * ⟨w', h_mem_hyp_1036⟩ ^ i = 0 := by
    apply Subtype.ext; simpa using witt_subspace_prop_of_mvpoly_poly_lem_138
  have happ : ∀ n, ∃ a : ℕ, residue V ⟨ι (f.coeff n), h_mem_hyp_452 n⟩ = (a : ResidueField V) := by
    intro n
    let c' : ℤ_[p] := ⟨f.coeff n, h_step_hyp_40776 n⟩
    obtain ⟨a, -, ha⟩ := PadicInt.exists_mem_range c'
    refine ⟨a, ?_⟩
    rw [← map_natCast (residue V), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ideal_norm_iff_of_prime_lem j V hV]
    rw [mem_maximalIdeal, PadicInt.mem_nonunits] at ha
    change ‖j (ι (f.coeff n) - (a : ℂ))‖ < 1
    rw [← map_natCast ι a, ← map_sub, h_ne_zero_hyp_2058]
    have e : ((c' - a : ℤ_[p]) : ℚ_[p]) = f.coeff n - a := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    rw [PadicInt.norm_def, e] at ha
    exact ha
  choose a ha using happ
  refine ⟨f.natDegree, a, ?_⟩
  have h2 := congrArg (residue V) h_sum_mem_hyp_50
  rw [map_zero, map_sum, Finset.sum_range_succ] at h2
  simp only [map_mul, map_pow, ← hzw, ha] at h2
  rw [← h2, add_comm]
  congr 1
  have : residue V ⟨ι (f.coeff f.natDegree), h_mem_hyp_452 _⟩ = 1 := by
    rw [← map_one (residue V)]; congr 1; apply Subtype.ext; simp [hf.coeff_natDegree]
  rw [← ha, this, one_mul]

open IsLocalRing Polynomial in
theorem combinatorics_graph_lt_of_prime_norm_lem_2 {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (x : ResidueField V) : ∃ e : ℕ, 0 < e ∧ x ^ p ^ e = x := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, ideal_norm_iff_of_prime_lem j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  letI : Algebra (ZMod p) (ResidueField V) := (ZMod.castHom dvd_rfl (ResidueField V)).toAlgebra
  obtain ⟨z, rfl⟩ := residue_surjective x
  obtain ⟨d, a, matrix_det_le_of_cont_lem⟩ := sum_exists_of_prime_norm_lem j V hV z
  have IsPolyCoeffNatDegLePred6 : degree (∑ i : Fin d, C ((a i : ℕ) : ZMod p) * X ^ (i : ℕ)) < d :=
    degree_sum_fin_lt _
  have hint : IsIntegral (ZMod p) (residue V z) := by
    refine ⟨_, monic_X_pow_add IsPolyCoeffNatDegLePred6, ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, ← matrix_det_le_of_cont_lem]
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
theorem combinatorics_graph_prop_of_prime_norm_lem_4 {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) : CharP (ResidueField V) p := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, ideal_norm_iff_of_prime_lem j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 hp0

open Polynomial in
theorem combinatorics_graph_eq_of_prime_lem_110 {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] (c : K) (hc : c ^ p = c) :
    ∃ n : ℕ, (n : K) = c := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists] at coeff_ne_zero_of_val_lem
  have : ExpChar K p := ExpChar.prime hp.out
  have hP0 : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp.out.one_lt
  have IsPolyCoeffNatDegLePred6 : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp.out.one_lt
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
    exact coeff_ne_zero_of_val_lem n hn
  have := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

theorem combinatorics_graph_eq_lem_2796 {K : Type} [CommRing K] {p e : ℕ} (x : K) (hx : x ^ p ^ e = x) (m : ℕ) :
    x ^ p ^ (e * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem combinatorics_graph_exists_lem_212 {K : Type} [CommRing K] {p : ℕ} (hx : ∀ x : K, ∃ e, 0 < e ∧ x ^ p ^ e = x)
    (s : Finset K) : ∃ e, 0 < e ∧ ∀ x ∈ s, x ^ p ^ e = x := by
  classical
  refine Finset.induction_on s ⟨1, one_pos, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨e, he, hs⟩ := ih
  obtain ⟨f, hf, ha⟩ := hx a
  refine ⟨e * f, Nat.mul_pos he hf, fun x hx' => ?_⟩
  rcases Finset.mem_insert.1 hx' with rfl | hx'
  · rw [mul_comm]; exact combinatorics_graph_eq_lem_2796 x ha e
  · exact combinatorics_graph_eq_lem_2796 x (hs x hx') f

def absDef_492 {A : Type} [CommRing A] (f : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | n + 1 => f.comp (absDef_492 f n)

theorem combinatorics_graph_eq_lem_4878 {A : Type} [CommRing A] (f : A →+* A) (a b : ℕ) :
    (absDef_492 f a).comp (absDef_492 f b) = absDef_492 f (a + b) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show (f.comp (absDef_492 f a)).comp (absDef_492 f b) = f.comp (absDef_492 f (a + b))
    rw [RingHom.comp_assoc, ih]

theorem combinatorics_graph_eq_lem_5712 {A B : Type} [CommRing A] [CommRing B] (f : A →+* A) (f' : B →+* B) (g : A →+* B)
    (h : g.comp f = f'.comp g) (n : ℕ) : g.comp (absDef_492 f n) = (absDef_492 f' n).comp g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show g.comp (f.comp (absDef_492 f n)) = (f'.comp (absDef_492 f' n)).comp g
    rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, ih, RingHom.comp_assoc]

theorem combinatorics_graph_eq_lem_2290 {K : Type} [CommRing K] (p : ℕ) [ExpChar K p] (n : ℕ) (x : K) :
    absDef_492 (frobenius K p) n x = x ^ p ^ n := by
  induction n with
  | zero => simp [absDef_492]
  | succ n ih =>
    show frobenius K p (absDef_492 (frobenius K p) n x) = _
    rw [ih, frobenius_def, ← pow_mul, pow_succ]

def mvpolyPolyMvpolyDef_208 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial ι A :=
  ∏ i ∈ Finset.range n, MvPolynomial.map (absDef_492 f i) h

theorem mvpoly_poly_eq_lem_1062 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (a b : ℕ) :
    mvpolyPolyMvpolyDef_208 f h (a + b) = mvpolyPolyMvpolyDef_208 f h a * MvPolynomial.map (absDef_492 f a) (mvpolyPolyMvpolyDef_208 f h b) := by
  unfold mvpolyPolyMvpolyDef_208
  rw [Finset.prod_range_add, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, combinatorics_graph_eq_lem_4878]

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_16 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) :
    mvpolyPolyMvpolyDef_208 f h 1 = h := by
  unfold mvpolyPolyMvpolyDef_208
  rw [Finset.prod_range_one]
  exact MvPolynomial.map_id h

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_8 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) {k : ℕ}
    (hh : h.IsHomogeneous k) (n : ℕ) : (mvpolyPolyMvpolyDef_208 f h n).IsHomogeneous (n * k) := by
  have := MvPolynomial.IsHomogeneous.prod (Finset.range n) (fun i => MvPolynomial.map (absDef_492 f i) h)
    (fun _ => k) (fun i _ => hh.map _)
  simpa [mvpolyPolyMvpolyDef_208] using this

theorem mvpoly_poly_eq_lem_192 {A B : Type} [CommRing A] [CommRing B] {ι : Type} (f : A →+* A) (f' : B →+* B)
    (g : A →+* B) (hc : g.comp f = f'.comp g) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial.map g (mvpolyPolyMvpolyDef_208 f h n) = mvpolyPolyMvpolyDef_208 f' (MvPolynomial.map g h) n := by
  unfold mvpolyPolyMvpolyDef_208
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, MvPolynomial.map_map, combinatorics_graph_eq_lem_5712 f f' g hc]

theorem mvpoly_poly_eq_lem_786 {V : ValuationSubring ℂ} {n : ℕ} (x : Fin n → V) (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval (fun j => (x j : ℂ)) g = ((MvPolynomial.eval x g : V) : ℂ) := by
  have := MvPolynomial.eval₂_comp_left (algebraMap V ℂ) (RingHom.id V) x g
  rw [RingHom.comp_id] at this
  rw [MvPolynomial.aeval_def]
  exact this.symm

theorem mvpoly_poly_eq_lem_2330 {V : ValuationSubring ℂ} {n : ℕ} (a : Fin n → ℂ) (ha : ∀ l, a l ∈ V)
    (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval a g = ((MvPolynomial.eval (fun l => (⟨a l, ha l⟩ : V)) g : V) : ℂ) :=
  mvpoly_poly_eq_lem_786 (fun l => (⟨a l, ha l⟩ : V)) g

theorem mvpoly_poly_eq_lem_1056 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (x : Fin n → A)
    (g : MvPolynomial (Fin n) A) :
    f (MvPolynomial.eval x g) = MvPolynomial.eval (fun l => f (x l)) (MvPolynomial.map f g) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left f (RingHom.id A) x g
  rw [RingHom.comp_id] at this
  exact this

theorem submodule_lt_lem_8 {D : PolynomialRingsNs280} (c y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : y ∈ D.X) : y ∈ D.submoduleAbsDef ⊤ c := by
  refine ⟨hy, ?_⟩
  show y - c ∈ Submodule.span ℝ (matrix_linear_prop_of_prime_lem_26 '' ((⊤ : MatrixLinearNs1520 D.n) : Set (IsPolynomialRingsEqPred490 D.n ℚ)))
  rw [pi_eq_sum_univ (y - c)]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j
  simp only [matrix_linear_prop_of_prime_lem_26]
  split_ifs <;> simp

section h_step_hyp_56224
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} {v : CoreArithmeticNs226 p}
open IsLocalRing

theorem mvpoly_poly_ne_zero_lem_282 (g : MvPolynomial (Fin (C.r 3)) v.V) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    CoreArithmeticNs3762.CoreArithmeticNs1252 v C g y ↔ ∃ i, ∃ hi : CoreArithmeticNs3762.CoreArithmeticNs812 v C i y, MvPolynomial.eval (fun l => residue v.V ⟨_, hi.2.2.1 l⟩)
      (MvPolynomial.map (residue v.V) g) ≠ 0 := by
  constructor
  · rintro ⟨i, hi, core_arithmetic_eq_lem_15176⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      mvpoly_poly_eq_lem_2330 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff] at core_arithmetic_eq_lem_15176
    rw [← mvpoly_poly_eq_lem_1056 (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact core_arithmetic_eq_lem_15176
  · rintro ⟨i, hi, coeff_ne_zero_of_val_lem⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      mvpoly_poly_eq_lem_2330 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff]
    rw [← mvpoly_poly_eq_lem_1056 (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not] at coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_170 (g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V) (y : IsPolynomialRingsEqPred490 D.n ℝ) (h : CoreArithmeticNs3762.CoreArithmeticNs1252 v C (g₁ * g₂) y) :
    CoreArithmeticNs3762.CoreArithmeticNs1252 v C g₁ y ∧ CoreArithmeticNs3762.CoreArithmeticNs1252 v C g₂ y := by
  obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := (mvpoly_poly_ne_zero_lem_282 _ _).1 h
  rw [map_mul, map_mul] at coeff_ne_zero_of_val_lem
  exact ⟨(mvpoly_poly_ne_zero_lem_282 _ _).2 ⟨i, hi, left_ne_zero_of_mul coeff_ne_zero_of_val_lem⟩, (mvpoly_poly_ne_zero_lem_282 _ _).2 ⟨i, hi, right_ne_zero_of_mul coeff_ne_zero_of_val_lem⟩⟩

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_32 {g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V}
    (hm : MvPolynomial.map (residue v.V) g₁ = MvPolynomial.map (residue v.V) g₂) (y : IsPolynomialRingsEqPred490 D.n ℝ)
    (h : CoreArithmeticNs3762.CoreArithmeticNs1252 v C g₁ y) : CoreArithmeticNs3762.CoreArithmeticNs1252 v C g₂ y := by
  rw [mvpoly_poly_ne_zero_lem_282] at h ⊢
  rw [← hm]
  exact h

theorem combinatorics_graph_mem_lem_384 {σ : ℂ ≃+* ℂ} (hσ : v.IsValLtPred4 σ) {x : ℂ} (hx : x ∈ v.V) : σ x ∈ v.V := by
  have h1 : σ x - x ^ p ∈ v.V := v.V.mem_of_valuation_le_one _ (hσ x hx).le
  have h2 : x ^ p ∈ v.V := pow_mem hx p
  simpa using add_mem h1 h2

def combinatoricsGraphDef_654 {σ : ℂ ≃+* ℂ} (hσ : v.IsValLtPred4 σ) : v.V →+* v.V where
  toFun x := ⟨σ x, combinatorics_graph_mem_lem_384 hσ x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem combinatorics_graph_eq_lem_100 {σ : ℂ ≃+* ℂ} (hσ : v.IsValLtPred4 σ) (x : v.V) : ((combinatoricsGraphDef_654 hσ x : v.V) : ℂ) = σ x := rfl

theorem combinatorics_graph_eq_lem_3864 {σ : ℂ ≃+* ℂ} (hσ : v.IsValLtPred4 σ) (x : v.V) :
    residue v.V (combinatoricsGraphDef_654 hσ x) = residue v.V x ^ p := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]
  have := hσ x x.2
  simpa using this

theorem mvpoly_poly_exists_lem_58 {σ : ℂ ≃+* ℂ} (hσ : v.IsValLtPred4 σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (g : MvPolynomial (Fin (C.r 3)) v.V) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : CoreArithmeticNs3762.CoreArithmeticNs1252 v C g y) :
    ∃ y', CoreArithmeticNs3762.CoreArithmeticNs1252 v C (MvPolynomial.map (combinatoricsGraphDef_654 hσ) g) y' := by
  obtain ⟨i, hi, core_arithmetic_eq_lem_15176⟩ := hy
  have hex := C.ex 3 σ (by norm_num) (dvd_refl 3) hζ
  obtain ⟨y', u, hM, h_mem_hyp_1704⟩ := hex.1 y hi.1
  obtain ⟨-, hy', s, hs, hθ⟩ := hex.2 y y' u hM h_mem_hyp_1704
  have hr : ∀ l, C.θ 3 y' l / C.θ 3 y' i = σ (C.θ 3 y l / C.θ 3 y i) := by
    intro l
    rw [hθ, map_div₀]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hs
  have hunit : ∀ z : v.V, v.V.valuation (z : ℂ) = 1 → v.V.valuation (σ z) = 1 := by
    intro z hz
    have hu : IsUnit z := (v.V.valuation_eq_one_iff z).2 hz
    have := (v.V.valuation_eq_one_iff (combinatoricsGraphDef_654 hσ z)).1 (hu.map (combinatoricsGraphDef_654 hσ))
    simpa using this
  refine ⟨y', i, ⟨hy', ?_, ?_, ?_⟩, ?_⟩
  · rw [hθ]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hs ((map_ne_zero σ).2 hi.2.1)
  · intro l; rw [hr]; exact combinatorics_graph_mem_lem_384 hσ (hi.2.2.1 l)
  · obtain ⟨T, hT, val_fld_5822⟩ := hi.2.2.2
    refine ⟨T, hT, fun l hl => ?_⟩
    rw [hr]; exact hunit ⟨_, hi.2.2.1 l⟩ (val_fld_5822 l hl)
  · have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      mvpoly_poly_eq_lem_2330 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    have e2 : MvPolynomial.aeval (fun l => C.θ 3 y' l / C.θ 3 y' i) (MvPolynomial.map (combinatoricsGraphDef_654 hσ) g) =
        ((MvPolynomial.eval (fun l => combinatoricsGraphDef_654 hσ (⟨_, hi.2.2.1 l⟩ : v.V))
          (MvPolynomial.map (combinatoricsGraphDef_654 hσ) g) : v.V) : ℂ) := by
      have := mvpoly_poly_eq_lem_786 (fun l => combinatoricsGraphDef_654 hσ (⟨_, hi.2.2.1 l⟩ : v.V)) (MvPolynomial.map (combinatoricsGraphDef_654 hσ) g)
      have h_eq_hyp_9734 : (fun l => C.θ 3 y' l / C.θ 3 y' i) =
          fun l => ((combinatoricsGraphDef_654 hσ (⟨_, hi.2.2.1 l⟩ : v.V) : v.V) : ℂ) := funext fun l => hr l
      rw [← this, h_eq_hyp_9734]
    rw [e2, ← mvpoly_poly_eq_lem_1056 (combinatoricsGraphDef_654 hσ) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, combinatorics_graph_eq_lem_100]
    rw [e1] at core_arithmetic_eq_lem_15176
    exact hunit _ core_arithmetic_eq_lem_15176

theorem mvpoly_poly_exists_lem_222 {σ : ℂ ≃+* ℂ} (hσ : v.IsValLtPred4 σ) (hζ : σ (C.ζ 3) = C.ζ 3) (n : ℕ) :
    ∀ (g : MvPolynomial (Fin (C.r 3)) v.V) (y : IsPolynomialRingsEqPred490 D.n ℝ), CoreArithmeticNs3762.CoreArithmeticNs1252 v C g y →
      ∃ y', CoreArithmeticNs3762.CoreArithmeticNs1252 v C (MvPolynomial.map (absDef_492 (combinatoricsGraphDef_654 hσ) n) g) y' := by
  induction n with
  | zero =>
    intro g y hy
    refine ⟨y, ?_⟩
    show CoreArithmeticNs3762.CoreArithmeticNs1252 v C (MvPolynomial.map (RingHom.id _) g) y
    rw [MvPolynomial.map_id]; exact hy
  | succ n ih =>
    intro g y hy
    obtain ⟨core_arithmetic_le_lem_1694, h1⟩ := ih g y hy
    obtain ⟨y2, h2⟩ := mvpoly_poly_exists_lem_58 hσ hζ _ core_arithmetic_le_lem_1694 h1
    refine ⟨y2, ?_⟩
    rw [MvPolynomial.map_map] at h2
    exact h2

theorem combinatorics_graph_exists_of_mvpoly_poly_lem {r m : ℕ} {c : IsPolynomialRingsEqPred490 D.n ℝ} {σ : ℂ ≃+* ℂ} (hσ : v.IsValLtPred4 σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (hD : CoreArithmeticNs3762.ConvexMeasureNs58 v C r m c ⊤) {k : ℕ} (h : MvPolynomial (Fin (C.r 3)) v.V) (hh : h.IsHomogeneous k)
    (y₀ : IsPolynomialRingsEqPred490 D.n ℝ) (hy₀ : CoreArithmeticNs3762.CoreArithmeticNs1252 v C h y₀) (j : ℕ) :
    ∃ y, CoreArithmeticNs3762.CoreArithmeticNs1252 v C (mvpolyPolyMvpolyDef_208 (combinatoricsGraphDef_654 hσ) h (2 ^ j)) y := by
  induction j with
  | zero => exact ⟨y₀, by rw [pow_zero, combinatorics_graph_eq_of_mvpoly_poly_lem_16]; exact hy₀⟩
  | succ j ih =>
    obtain ⟨core_arithmetic_le_lem_1694, h1⟩ := ih
    obtain ⟨y2, h2⟩ := mvpoly_poly_exists_lem_222 hσ hζ (2 ^ j) _ core_arithmetic_le_lem_1694 h1
    have hk := combinatorics_graph_prop_of_mvpoly_poly_lem_8 (combinatoricsGraphDef_654 hσ) h hh (2 ^ j)
    obtain ⟨core_arithmetic_le_lem_4728, hi1, hu1⟩ := h1
    obtain ⟨core_arithmetic_le_lem_2850, norm_le_lem_352, hu2⟩ := h2
    obtain ⟨-, α, -, -, -, -, h3⟩ := hD (2 ^ j * k) _ _ hk (hk.map (absDef_492 (combinatoricsGraphDef_654 hσ) (2 ^ j)))
      ⟨core_arithmetic_le_lem_1694, submodule_lt_lem_8 c core_arithmetic_le_lem_1694 hi1.1, ⟨core_arithmetic_le_lem_4728, hi1, hu1⟩⟩ ⟨y2, submodule_lt_lem_8 c y2 norm_le_lem_352.1, ⟨core_arithmetic_le_lem_2850, norm_le_lem_352, hu2⟩⟩
    rw [pow_succ, mul_two, mvpoly_poly_eq_lem_1062]
    exact ⟨_, h3⟩

end h_step_hyp_56224

open IsLocalRing in
theorem combinatorics_graph_eq_lem_4202 : IsMvpolyPolyExistsPred230 := by
  rintro D C p v r m c σ hC hσ hζ hD k h hh ⟨y₀, hy₀⟩
  classical
  obtain ⟨u, ⟨h_le_hyp_9768, j, hj⟩, hu⟩ := hC
  have := h_le_hyp_9768
  have hV : ∀ x, x ∈ v.V ↔ ‖j x‖ ≤ 1 := fun x => (hu x).trans (by rw [hj])
  have : CharP (ResidueField v.V) p := combinatorics_graph_prop_of_prime_norm_lem_4 j v.V hV
  have : ExpChar (ResidueField v.V) p := ExpChar.prime h_le_hyp_9768.out
  have hcomm : (residue v.V).comp (combinatoricsGraphDef_654 hσ) = (frobenius (ResidueField v.V) p).comp (residue v.V) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def]
    exact combinatorics_graph_eq_lem_3864 hσ x
  have polynomial_rings_eq_lem_496 : MvPolynomial.map (residue v.V) h ≠ 0 := by
    intro h0
    obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := (mvpoly_poly_ne_zero_lem_282 h y₀).1 hy₀
    rw [h0, map_zero] at coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem rfl
  obtain ⟨e, he, core_arithmetic_eq_lem_4516⟩ := combinatorics_graph_exists_lem_212 (combinatorics_graph_lt_of_prime_norm_lem_2 j v.V hV)
    ((MvPolynomial.map (residue v.V) h).support.image fun d => (MvPolynomial.map (residue v.V) h).coeff d)
  have hfix : MvPolynomial.map (absDef_492 (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) =
      MvPolynomial.map (residue v.V) h := by
    ext d
    rw [MvPolynomial.coeff_map, combinatorics_graph_eq_lem_2290]
    by_cases hd : (MvPolynomial.map (residue v.V) h).coeff d = 0
    · rw [hd, zero_pow (pow_ne_zero _ h_le_hyp_9768.out.ne_zero)]
    · exact core_arithmetic_eq_lem_4516 _ (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 hd))
  have hQb : MvPolynomial.map (residue v.V) (mvpolyPolyMvpolyDef_208 (combinatoricsGraphDef_654 hσ) h e) =
      mvpolyPolyMvpolyDef_208 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e :=
    mvpoly_poly_eq_lem_192 _ _ _ hcomm h e
  have h_eq_hyp_1298 : MvPolynomial.map (frobenius (ResidueField v.V) p)
      (mvpolyPolyMvpolyDef_208 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
      mvpolyPolyMvpolyDef_208 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e := by
    have h1 : mvpolyPolyMvpolyDef_208 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        (∏ i ∈ Finset.range e, MvPolynomial.map (absDef_492 (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h)) *
        MvPolynomial.map (absDef_492 (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) := by
      unfold mvpolyPolyMvpolyDef_208; exact Finset.prod_range_succ' _ _
    have h2 : mvpolyPolyMvpolyDef_208 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        mvpolyPolyMvpolyDef_208 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e *
        MvPolynomial.map (absDef_492 (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) := by
      unfold mvpolyPolyMvpolyDef_208; exact Finset.prod_range_succ _ _
    have h3 : MvPolynomial.map (frobenius (ResidueField v.V) p)
        (mvpolyPolyMvpolyDef_208 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
        ∏ i ∈ Finset.range e, MvPolynomial.map (absDef_492 (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h) := by
      unfold mvpolyPolyMvpolyDef_208
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [MvPolynomial.map_map]
      rfl
    have h4 : MvPolynomial.map (absDef_492 (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) =
        MvPolynomial.map (residue v.V) h := MvPolynomial.map_id _
    rw [h3]
    rw [h1, h4, hfix] at h2
    exact mul_right_cancel₀ polynomial_rings_eq_lem_496 h2
  have hfp : ∀ d, ∃ n : ℕ, (n : ResidueField v.V) =
      (MvPolynomial.map (residue v.V) (mvpolyPolyMvpolyDef_208 (combinatoricsGraphDef_654 hσ) h e)).coeff d := by
    intro d
    apply combinatorics_graph_eq_of_prime_lem_110
    have := congrArg (fun q => q.coeff d) h_eq_hyp_1298
    rw [MvPolynomial.coeff_map, frobenius_def] at this
    rw [hQb]
    exact this
  choose nn hnn using hfp
  obtain ⟨h', hh'⟩ : ∃ h' : MvPolynomial (Fin (C.r 3)) ℤ, h' =
      ∑ d ∈ (mvpolyPolyMvpolyDef_208 (combinatoricsGraphDef_654 hσ) h e).support, MvPolynomial.monomial d (nn d : ℤ) := ⟨_, rfl⟩
  have h_step_hyp_40776 : ∀ d, h'.coeff d = if d ∈ (mvpolyPolyMvpolyDef_208 (combinatoricsGraphDef_654 hσ) h e).support then (nn d : ℤ) else 0 := by
    intro d
    rw [hh', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have h_step_hyp_16638 := combinatorics_graph_prop_of_mvpoly_poly_lem_8 (combinatoricsGraphDef_654 hσ) h hh e
  have h_exp_hyp_8 : h'.IsHomogeneous (e * k) := by
    intro d hd
    rw [h_step_hyp_40776] at hd
    split_ifs at hd with hm
    · exact h_step_hyp_16638 (MvPolynomial.mem_support_iff.1 hm)
    · exact absurd rfl hd
  have h_step_hyp_26672 : MvPolynomial.map (residue v.V) (h'.map (Int.castRingHom v.V)) =
      MvPolynomial.map (residue v.V) (mvpolyPolyMvpolyDef_208 (combinatoricsGraphDef_654 hσ) h e) := by
    ext d
    simp only [MvPolynomial.coeff_map]
    rw [h_step_hyp_40776]
    split_ifs with hd
    · have := hnn d
      rw [MvPolynomial.coeff_map] at this
      rw [← this]
      simp
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      simp
  obtain ⟨core_arithmetic_le_lem_1694, hy1⟩ := combinatorics_graph_exists_of_mvpoly_poly_lem hσ hζ hD h hh y₀ hy₀ e
  have hle : e ≤ 2 ^ e := e.lt_two_pow_self.le
  rw [← Nat.add_sub_cancel' hle, mvpoly_poly_eq_lem_1062] at hy1
  have h_step_hyp_9322 := (combinatorics_graph_prop_of_mvpoly_poly_lem_170 _ _ _ hy1).1
  refine ⟨e * k, h', h_exp_hyp_8, ⟨core_arithmetic_le_lem_1694, combinatorics_graph_prop_of_mvpoly_poly_lem_32 h_step_hyp_26672.symm core_arithmetic_le_lem_1694 h_step_hyp_9322⟩, fun y hy => ?_⟩
  have hQ := combinatorics_graph_prop_of_mvpoly_poly_lem_32 h_step_hyp_26672 y hy
  rw [← Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.2 he.ne'), mvpoly_poly_eq_lem_1062, combinatorics_graph_eq_of_mvpoly_poly_lem_16] at hQ
  exact (combinatorics_graph_prop_of_mvpoly_poly_lem_170 _ _ _ hQ).1

end PureShimura.MatrixLinearNs1010
