import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWittPart2
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem
import Proofs.WittSubspace.Arithmetic2WittWittCoeffEqPart2

section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Polynomial

variable {γ ι : Type}

theorem witt_subspace_eq_lem_2296 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (abelianHeightsDef_36 c x) = abelianHeightsDef_36 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [abelianHeightsDef_36]) fun i => by cases i <;> simp [abelianHeightsDef_36]

theorem witt_subspace_prop_of_mvpoly_poly_lem_276 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : MatrixLinearNs402 I c) : MatrixLinearNs402 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) :=
      fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem coeff_ne_zero_of_mvpoly_poly_lem_20 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω]
    [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : ArtinGaloisNs1088 p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x))
    {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (abelianHeightsDef_36 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → CoreArithmeticNs16 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* CoreArithmeticNs16 K fun _ : ι => n := abelianHeightsDef_36 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : CoreArithmeticNs16 K (fun _ : ι => n) →ₐ[K] Polynomial (CoreArithmeticNs16 K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* Polynomial (CoreArithmeticNs16 K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, abelianHeightsDef_36]) fun i => ?_
    rcases i with g | l
    · simp [h, abelianHeightsDef_36, φ]
    · have coeff_ne_zero_of_val_lem : (⟨(e l, 0), hn⟩ : ConvexMeasureNs106 fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : ConvexMeasureNs106 fun _ : ι => n => w.1.1) h')
      simp only [h, abelianHeightsDef_36, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg coeff_ne_zero_of_val_lem)
  have hQ : (φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* Polynomial (CoreArithmeticNs16 K fun _ : ι => n)) (W.eval₂ h (v θ)) =
      W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* Polynomial (CoreArithmeticNs16 K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have coeff_ne_zero_of_val_lem : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (ev K (fun _ : ι => n) x : CoreArithmeticNs16 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (abelianHeightsDef_36 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, abelianHeightsDef_36]) fun i => ?_
      rcases i with g | l
      · simp [h, abelianHeightsDef_36, ev]
      · simp only [h, abelianHeightsDef_36, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
  exact (map_ne_zero_iff _ hx).2 coeff_ne_zero_of_val_lem

def injDef_92 {ζ : Type} (n : ℕ) (v : ConvexMeasureNs106 fun _ : ζ => n) : ConvexMeasureNs106 fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem inj_eq_lem_414 {ζ : Type} (n : ℕ) : Function.Injective (injDef_92 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [injDef_92, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem mvpoly_poly_mem_of_prime_lem_10 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : CoreArithmeticNs16 K fun _ : ζ => n} (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 k) :
        MvPolynomial.rename (injDef_92 n) R ∈ IsSubmoduleAbsLePred p _ K 1 k := by
  classical
  refine supp_iff_lem_50.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (inj_eq_lem_414 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (supp_iff_lem_50.1 hR a ha)
  rw [deg_ne_lem, deg_ne_lem, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (inj_eq_lem_414 n)]
  rfl

theorem witt_subspace_eq_of_prime_lem_40 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem mvpoly_poly_mem_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n)
    (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : CoreArithmeticNs16 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : CoreArithmeticNs16 K fun _ : ζ => n) ∈ IsSubmoduleAbsLePred p _ K 1
      ((p : ℝ) / (p : ℝ) ^ n) := by
    refine supp_iff_lem_50.2 fun a ha => le_of_eq ?_
    rw [supp_iff_lem_32.1 (PolynomialRingsNs940.mvpoly_poly_supp_mem_lem_18 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [val_iff_lem_160]
  have := abs_mem_lem_232 h1 (p ^ (n - 1))
  rwa [witt_subspace_eq_of_prime_lem_40 p hn] at this

theorem sum_eq_lem_212 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (IsConvexMeasureExistsPred82 : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← IsConvexMeasureExistsPred82 j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem coeff_ne_zero_of_witt_prime_lem_2 (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (mvpolyPolyIdealDef ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (mvpolyPolyIdealDef ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (mvpolyPolyIdealDef ε i) = _
    rw [mvpolyPolyIdealDef, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
        ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end Arithmetic2.V.CombinatoricsGraphNs30

end

end

section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30
open PlacedTensorLiouville Arithmetic2.V Polynomial NumberField

theorem coeff_eq_lem_192 {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']

theorem mvpoly_poly_eq_lem_1994 {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : WittMvpolyPolyStruct34 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, coeff_eq_lem_192]
  have h0 : mvpolyPolyIdealDef ε 0 = 1 := by
    rw [mvpolyPolyIdealDef, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, mvpolyPolyIdealDef ε i.succ = 0 := fun i => by
    simp [mvpolyPolyIdealDef, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem fin_place_ideal_le_lem {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem witt_subspace_le_of_inf_place_lem_4 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

end Arithmetic2.V.CombinatoricsGraphNs30

end

end

section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30
open Polynomial

namespace WittSubspaceNs230

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

theorem witt_coeff_eq_of_poly_lem (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm

theorem witt_coeff_eq_zero_of_deriv_lem [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X])
    (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := Arithmetic2.WittSubspaceWittNs6.matrix_exists_of_lin_indep_lem p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), Arithmetic2.WittSubspaceWittNs6.witt_coeff_iff_lem_2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, h_step_hyp_3008⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, witt_coeff_eq_of_poly_lem, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [witt_coeff_eq_of_poly_lem, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map];
          exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 h_step_hyp_3008
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)

end WittSubspaceNs230

theorem witt_subspace_eq_lem_2738 : WittSubspaceNs230 := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have h_nat_deg_hyp_52 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        IsAlgClosed.card_roots_eq_natDegree,
      h_nat_deg_hyp_52]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine WittSubspaceNs230.witt_coeff_eq_zero_of_deriv_lem W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω))
        (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ h_le_hyp_6660 using witt_subspace_prop_of_mvpoly_poly_lem_138
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [h_le_hyp_6660] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have h_inj_hyp_118 : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map h_inj_hyp_118 Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have h_card_hyp_8 : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW h_card_hyp_8]
  rw [← heq, Multiset.map_map]
  rfl

end Arithmetic2.V.CombinatoricsGraphNs30

end

end
