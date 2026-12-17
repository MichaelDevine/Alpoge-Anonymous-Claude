import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.WittVector.WittMvpolyMatrix79

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

private def mvpoly_coeff_aux {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem coeff_eq_of_mvpoly_linear_map_lem_5 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (mvpoly_coeff_aux L G).coeff b = L (G.coeff b) := rfl

private theorem coeff_aeval_of_mvpoly_lem_2 {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (mvpoly_coeff_aux L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : mvpoly_coeff_aux L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [coeff_eq_of_mvpoly_linear_map_lem_5, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : mvpoly_coeff_aux L (f + g) = mvpoly_coeff_aux L f + mvpoly_coeff_aux L g := by
      ext b
      simp only [coeff_eq_of_mvpoly_linear_map_lem_5, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem witt_mvpoly_of_prime_lem_3 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (AuxStruct4 R fun _ : ι => m + 1)) + aux_sym_3790 p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (AuxStruct4 ℤ fun _ : ι => m + 1)) + aux_sym_3790 p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [aux_sym_3790, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def wittPrimeCoeffDef_4 {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : aux_sym_384 fun _ : ι => m + 1) : AuxStruct4 ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (AuxStruct4 ℤ fun _ : ι => m + 1)) + aux_sym_3790 p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem aux_lem_23388 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : AuxStruct4 R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (AuxStruct4 R fun _ : ι => m + 1)) + aux_sym_3790 p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (wittPrimeCoeffDef_4 p m a v)) G := by
  simp only [ev, witt_mvpoly_of_prime_lem_3 (R := R), WittVector.map_coeff]
  rfl

theorem aux_lem_21707 : wittSubmodulePrimeDef := by
  intro h_step_5337 h_step_21132 p _ m B d K A ι _ _ _ _ _ Z G hB hd aux_sym_8976 h_step_27836 γ
  by_contra hγ
  obtain ⟨L, hL, aux_sym_5944⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have h_step_10613 : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [aux_sym_5944, Submodule.mem_bot] at this
  let f : AuxStruct4 K fun _ : ι => m + 1 := mvpoly_coeff_aux L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := coeff_eq_of_mvpoly_linear_map_lem_5 L G
  have key := h_step_5337 h_step_21132 p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply aux_sym_8976
    intro h_step_42077
    exact (mem_support_iff.mp hb) (by rw [hcoeff, h_step_10613 _ h_step_42077])
  · intro a ha c hc
    apply h_step_27836 a ha c
    intro h_step_12891
    rw [mem_support_iff, aux_lem_23388, coeff_aeval_of_mvpoly_lem_2, ← aux_lem_23388] at hc
    exact hc (h_step_10613 _ h_step_12891)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

private lemma prod_mem_lem_14 {p : ℕ} {m : ℕ} {K S η : Type} [Field K]
    [CommRing S] [Algebra K S] (x : η → WittVector p S) (γ : aux_sym_87 fun _ : η => m + 1) :
    γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) ∈
      submoduleDef_114 p K (m + 1) x (aux_sym_377 p (1 : η → ℝ) γ) := by
  refine ⟨monomial γ (1 : K), ?_, ?_⟩
  · change monomial γ (1 : K) ∈ restrictSupport K _
    rw [mem_restrictSupport_iff]
    intro a ha
    have : a = γ := by simpa using support_monomial_subset ha
    simp only [Set.mem_ofPred_eq, this, le_refl]
  · simp [ev, aeval_monomial]

private lemma coeff_sum_eq_lem_11 {p : ℕ} {m : ℕ} {S η : Type} [CommRing S]
    (x : η → WittVector p S) (F : AuxStruct4 S fun _ : η => m + 1) :
    ev S _ x F = ∑ γ ∈ F.support, F.coeff γ * γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [ev, aeval_monomial]
  rfl

theorem aux_lem_18161 : wittMatrixSubmoduleDef_2 := by
  intro hL p _ m c d K S ι κ η _ _ _ _ ν w 𝔅 k G hν hG aux_sym_8921
  obtain ⟨hmono, -, hmul, -, -, -, -, hsub⟩ := hL p K (m + 1) η S w
  set y : ι × κ → WittVector p S := fun q => ν q.1 q.2
  set z : ι → WittVector p S := fun l => ν l k
  rw [coeff_sum_eq_lem_11]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  rw [coeff_map]
  change ev S _ y (G.coeff γ) * _ ∈ _
  rw [coeff_sum_eq_lem_11, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b hb => ?_
  have aux_sym_989 : (G.coeff γ).coeff b ≠ 0 := mem_support_iff.mp hb
  have hB : (G.coeff γ).coeff b ∈ 𝔅 := hG γ b
  have h1 := hsub (ι × κ) y c _ (fun q => hν q.1 q.2) (prod_mem_lem_14 (K := K) y b)
  have h2 := hsub ι z c _ (fun l => hν l k) (prod_mem_lem_14 (K := K) z γ)
  have h3 := hmul _ _ _ _ h1 h2
  have hle : (c : ℝ) * aux_sym_377 p (1 : ι × κ → ℝ) b + c * aux_sym_377 p (1 : ι → ℝ) γ ≤ ((c * d : ℕ) : ℝ) := by
    have := aux_sym_8921 γ b aux_sym_989
    rw [← mul_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  rw [mul_assoc]
  exact Submodule.mul_mem_mul hB (hmono hle h3)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

theorem aux_lem_19351 : wittMvpolyPrimeDef_31 → wittMvpolySubmoduleDef_26 → wittMvpolyPrimeDef_45 →
    wittMvpolyMatrixDef_10 → wittMvpolyPrimeDef_55 → wittMvpolyMatrixDef_12 := by
  intro hC hL hO hR h_step_12375 p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    h_step_17180 hxv hu h_step_16022 hI hA
  by_cases aux_sym_3163 : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have h_step_17208 := h_step_12375 p m t k K S σ ν ρ Q x aux_sym_3163 h_step_17180 (IsUnit.of_mul_eq_one _ ha')
    subst h_step_17208
    have h0 : aux_sym_6637 p m x v (0 : AuxNs536 K (m + 1) (σ ⊕ ν)) = 0 := by simp [aux_sym_6637]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have h_step_28334 : t ≤ k := Nat.le_of_not_lt aux_sym_3163
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk h_step_28334 hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        h_step_16022 hI')
      (fun I' hI' h_step_50472 => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ h_step_17180
        (fun l => (hxv l).1) hu hg hI' h_step_50472) hI hA

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs3341

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem eval_mem_of_mvpoly_ideal_lem {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B)
    (a h : ι → B) (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

private theorem witt_aeval_eq_of_mvpoly_lem_7 {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (i : ν) :
    wittMvpolyRingHomDef p K (wittMvpolyEvalDef p m x g) (ρ i) = WittVector.map C (wittMvpolyRingHomDef p K x (ρ i)) +
      eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S)
        (aeval g (wittMvpolyAlgHomDef p ρ x (.inr i))) := by
  set φ := eval₂Hom (WittVector.map (C : S →+* AuxStruct4 S fun _ : σ ⊕ ν => m + 1))
    (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S) with hφ
  have key : ∀ P : MvPolynomial (σ ⊕ ν) (WittVector p K),
      wittMvpolyRingHomDef p K (wittMvpolyEvalDef p m x g) P = φ (aeval g (aeval (fun l => C (x l) + X l)
        (MvPolynomial.map (WittVector.map (algebraMap K S)) P))) := by
    intro P
    have h := congrArg (fun f => f P) (MvPolynomial.ringHom_ext
      (f := wittMvpolyRingHomDef p K (wittMvpolyEvalDef p m x g))
      (g := φ.comp ((aeval g).toRingHom.comp ((aeval (fun l => C (x l) + X l)).toRingHom.comp
        (MvPolynomial.map (WittVector.map (algebraMap K S)))))) ?_ ?_)
    · exact h
    · intro a
      simp only [aux_sym_5167.aux_sym_10678.AuxNs243.wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_C, RingHom.coe_comp,
        Function.comp_apply, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
        algebraMap_eq, hφ]
      refine WittVector.ext fun n => ?_
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    · intro l
      simp only [aux_sym_5167.aux_sym_10678.AuxNs243.wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X, RingHom.coe_comp,
        Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
        map_add, aeval_C, algebraMap_eq, hφ, wittMvpolyEvalDef]
      rw [eval₂_add, eval₂_C]
  rw [key]
  simp only [wittMvpolyAlgHomDef, Sum.elim_inr, map_sub, aeval_C, algebraMap_eq, hφ, coe_eval₂Hom,
    eval₂_C]
  abel

private theorem mvpoly_coeff_eq_zero_of_finsupp_lem {ι R : Type} [CommSemiring R] (i : ι) (I : ι →₀ ℕ)
    (h : Finsupp.single i 1 ≠ I) : (X i : MvPolynomial ι R).coeff I = 0 := by
  classical
  rw [MvPolynomial.coeff_X']
  exact if_neg h

private theorem finsupp_eq_lem_10 {ι : Type} (ω : ι → ℤ) (s : ι) :
    Finsupp.weight ω (Finsupp.single s (1 : ℕ)) = ω s := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp

private def wittCoeffDef_14 (p m : ℕ) (Γ T : ℕ) {κ S : Type} [CommRing S]
    (a : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ idealFinsetDef p m Γ T κ S

private theorem witt_eval_of_mvpoly_lem_6 (hSub : AuxNs312) {Γ T : ℕ} {K S κ : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (hΓ : 2 * m + 2 ≤ Γ)
    (D : MvPolynomial κ (WittVector p S)) (hD : ∀ a ∈ D.support, T < a.degree) :
    wittCoeffDef_14 p m Γ T (eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : κ => m + 1) S) D) := by
  classical
  set Φ : ℤ → Submodule K S := fun n => if 0 ≤ n then ⊤ else ⊥ with hΦ
  set ω : (aux_sym_384 fun _ : κ => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2) with hω
  have hmono : Monotone Φ := by
    intro a b hab
    simp only [hΦ]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  have h1 : (1 : S) ∈ Φ 0 := by simp [hΦ]
  have hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    simp only [hΦ]
    split_ifs with ha hb hab <;> simp_all <;> omega
  obtain ⟨aux_sym_1264, aux_sym_8200, -⟩ := hSub p m K S κ Φ ω hmono h1 hmul
  let aux_sym_8611 : ℤ → WittVector p (AuxStruct4 S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  have hmem : ∀ {n : ℤ} {s : S}, 0 ≤ n → s ∈ Φ n := fun hn => by simp [hΦ, hn]
  have h_step_42546 : ∀ γ γ' a, γ' ≤ γ → aux_sym_8611 γ a → aux_sym_8611 γ' a := by
    intro γ γ' a h ha j hj I
    refine hmono ?_ (ha j hj I)
    have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
    have := mul_le_mul_of_nonneg_left (show γ' - 2 * (j : ℤ) ≤ γ - 2 * j by linarith) hp
    linarith
  have hC : ∀ c : WittVector p S, aux_sym_8611 0 (WittVector.map C c) := by
    intro c j hj I
    rw [WittVector.map_coeff, coeff_C]
    split_ifs with h
    · subst h
      apply hmem
      have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      have hj0 : (0 : ℤ) ≤ j := by positivity
      rw [map_zero]
      nlinarith
    · exact Submodule.zero_mem _
  have hU : ∀ l, aux_sym_8611 Γ (aux_sym_3790 p (fun _ : κ => m + 1) S l) := by
    intro l j hj I
    simp only [aux_sym_3790, WittVector.coeff_mk]
    split_ifs with hjm
    · by_cases h : Finsupp.single (⟨(l, j), hjm⟩ : aux_sym_384 fun _ : κ => m + 1) 1 = I
      · subst h
        apply hmem
        exact sub_nonneg.mpr (finsupp_eq_lem_10 ω _).ge
      · have h0 : (X (⟨(l, j), hjm⟩ : aux_sym_384 fun _ : κ => m + 1) : AuxStruct4 S fun _ : κ => m + 1).coeff
            I = 0 := by
          exact mvpoly_coeff_eq_zero_of_finsupp_lem _ _ h
        erw [h0]
        exact Submodule.zero_mem _
    · simp
  have aux_sym_5406 : ∀ γ a (n : ℕ), aux_sym_8611 γ a → aux_sym_8611 ((n : ℤ) * γ) (a ^ n) := by
    intro γ a n ha
    induction n with
    | zero => simpa using hC 1
    | succ n ih =>
      rw [pow_succ]
      have e : ((n + 1 : ℕ) : ℤ) * γ = (n : ℤ) * γ + γ := by push_cast; ring
      rw [e]
      exact aux_sym_8200 _ _ _ _ ih ha
  have h_step_16576 : ∀ (a : κ →₀ ℕ) (s : WittVector p S), aux_sym_8611 ((a.degree : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : κ => m + 1) S) (monomial a s)) := by
    intro a s
    rw [coe_eval₂Hom, eval₂_monomial]
    have h_step_52675 : ∀ t : Finset κ, aux_sym_8611 (((∑ l ∈ t, a l : ℕ) : ℤ) * Γ)
        (∏ l ∈ t, aux_sym_3790 p (fun _ : κ => m + 1) S l ^ a l) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using hC 1
      | insert l t hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl]
        have e : (((a l + ∑ i ∈ t, a i : ℕ) : ℤ) * Γ) =
            (a l : ℤ) * Γ + ((∑ i ∈ t, a i : ℕ) : ℤ) * Γ := by push_cast; ring
        rw [e]
        exact aux_sym_8200 _ _ _ _ (aux_sym_5406 _ _ (a l) (hU l)) ih
    have := aux_sym_8200 _ _ _ _ (hC s) (h_step_52675 a.support)
    rw [zero_add] at this
    exact this
  have aux_sym_3246 : aux_sym_8611 (((T + 1 : ℕ) : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : κ => m + 1) S) D) := by
    rw [D.as_sum, map_sum]
    refine Finset.sum_induction _ (aux_sym_8611 (((T + 1 : ℕ) : ℤ) * Γ))
        (fun a b ha hb => (aux_sym_1264 _ _ _ ha hb).1)
      ?_ ?_
    · intro j hj I
      simp
    · intro a ha
      refine h_step_42546 _ _ _ ?_ (h_step_16576 a _)
      have := hD a ha
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  intro j hj I hI
  have h_step_39648 := aux_sym_3246 j hj I
  have aux_sym_8036 := mem_support_iff.mp hI
  have hnn : 0 ≤ Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j) := by
    by_contra hneg
    have hbot : Φ (Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j)) = ⊥ := by
      simp only [hΦ, hneg, ite_false]
    rw [hbot, Submodule.mem_bot] at h_step_39648
    exact aux_sym_8036 h_step_39648
  have hidx : ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight ω I := by
    simp only [index, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, hω]
    refine Finset.sum_congr rfl fun v _ => ?_
    have aux_sym_6589 : v.1.2 < m + 1 := v.2
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_step_55945 : (2 * m + 2 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
  have aux_sym_4786 : (0 : ℤ) ≤ T := by positivity
  have hX : (T : ℤ) + 1 ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j := by push_cast; nlinarith
  have hpX := mul_le_mul_of_nonneg_right hpj
      (show (0 : ℤ) ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j by linarith)
  have : (T : ℤ) < index p m Γ I := by rw [hidx]; linarith
  exact_mod_cast this

private theorem coeff_mem_of_witt_lem_14 {Γ T : ℕ} {κ S : Type} [CommRing S]
    (a b : WittVector p (AuxStruct4 S fun _ : κ => m + 1)) (hb : wittCoeffDef_14 p m Γ T b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j ∈ idealFinsetDef p m Γ T κ S := by
  set b' : WittVector p (AuxStruct4 S fun _ : κ => m + 1) :=
    WittVector.mk p fun i => if i ≤ m then b.coeff i else 0 with hb'
  have aux_sym_6778 : (a + b).coeff j = (a + b').coeff j := by
    have h1 : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) b' := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hb', WittVector.coeff_mk]
      simp [show (i : ℕ) ≤ m by omega]
    have h2 : WittVector.truncate (j + 1) (a + b) = WittVector.truncate (j + 1) (a + b') := by
      rw [map_add, map_add, h1]
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h2
    simpa only [WittVector.coeff_truncate] using this
  have h0 : a.coeff j = (a + 0).coeff j := by rw [add_zero]
  rw [aux_sym_6778, h0, WittVector.add_coeff, WittVector.add_coeff]
  have hf : Function.uncurry ![a.coeff, b'.coeff] =
      Function.uncurry ![a.coeff, (0 : WittVector p (AuxStruct4 S fun _ : κ => m + 1)).coeff] +
        fun q : Fin 2 × ℕ => if q.1 = 1 then b'.coeff q.2 else 0 := by
    funext ⟨k, i⟩
    fin_cases k <;> simp
  simp only [WittVector.peval, aeval_def]
  rw [hf]
  refine eval_mem_of_mvpoly_ideal_lem _ _ _ _ (fun q => ?_) _
  split_ifs
  · simp only [hb', WittVector.coeff_mk]
    split_ifs with h
    · exact hb _ h
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
private theorem aux_mem_lem_2156 {Γ T : ℕ} {K S κ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (a b : aux_sym_3628 p ν (AuxStruct4 S fun _ : κ => m + 1))
    (h : ∀ i, ∀ j ≤ m, (a i).coeff j - (b i).coeff j ∈ idealFinsetDef p m Γ T κ S)
    (M : AuxNs536 K (m + 1) ν) :
    ev K _ a M - ev K _ b M ∈ idealFinsetDef p m Γ T κ S := by
  have hab : (fun v : aux_sym_384 fun _ : ν => m + 1 => (a v.1.1).coeff v.1.2) =
      (fun v => (b v.1.1).coeff v.1.2) + fun v =>
          (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2 := by
    funext v; simp
  have key := eval_mem_of_mvpoly_ideal_lem (algebraMap K (AuxStruct4 S fun _ : κ => m + 1))
    (fun v : aux_sym_384 fun _ : ν => m + 1 => (b v.1.1).coeff v.1.2)
    (fun v => (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2) (idealFinsetDef p m Γ T κ S)
    (fun v => h _ _ (Nat.lt_succ_iff.mp v.2)) M
  rw [← hab] at key
  simpa only [ev, aeval_def] using key

end AuxNs3341

open AuxNs3341 in
theorem aux_lem_29058 : AuxNs3341 := by
  intro hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w M hΓ hg
  refine aux_mem_lem_2156 _ _ (fun i j hj => ?_) M
  obtain ⟨-, -, hgi, -⟩ := hg (Sum.inr i)
  have hD := witt_eval_of_mvpoly_lem_6 (p := p) (K := K) (m := m) (Γ := Γ) (T := T) (κ := σ ⊕ ν) (S := S)
    hSub hΓ _ hgi
  have he : wittMvpolyRingHomDef p K (wittMvpolyEvalDef p m x g) (ρ i) =
      (WittVector.map C (wittMvpolyRingHomDef p K x (ρ i)) + aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) +
        eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S)
          (aeval g (wittMvpolyAlgHomDef p ρ x (.inr i)) - X (.inr i)) := by
    rw [witt_aeval_eq_of_mvpoly_lem_7, map_sub]
    simp only [coe_eval₂Hom, eval₂_X]
    ring
  rw [he]
  exact coeff_mem_of_witt_lem_14 _ _ hD hj

end aux_sym_5167.AuxNs1036

end
