module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1600

private theorem polynomial_rings_eq_zero_lem_248 {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem card_supp_le_of_mvpoly_poly_lem_30 {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((polynomial_rings_eq_zero_lem_248 _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

theorem artin_galois_prop_of_mvpoly_poly_lem_342 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hR : PolynomialRingsNs10.WittSubspaceNs60 G) {E K τ : Type} [Field E] [Field K]
    [CharZero K] [Algebra E K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {d m : ℕ} (hm : m ≤ d)
    {V : Finset E} (hV : PolynomialRingsNs2214 d V) (c : MvPolynomial (Fin m) E) (hc : c.totalDegree ≤ d)
    (h_mem_hyp_452 : ∀ α, c.coeff α ∈ V) (x : Fin m → K) (hx : ∀ l, AlgOfSize d y (x l)) :
    AlgOfSize (G^[5] d) y (aeval x c) := by
  classical
  let u : Fin m ⊕ V → K := Sum.elim x fun t => algebraMap E K t
  let A₀ : MvPolynomial (Fin m ⊕ V) ℤ :=
    ∑ α ∈ c.support, X (Sum.inr ⟨c.coeff α, h_mem_hyp_452 α⟩) * ∏ l, X (Sum.inl l) ^ α l
  have zmodDef_48 : aeval u A₀ = aeval x c := by
    simp only [A₀, u, map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inr, Sum.elim_inl]
    rw [aeval_def, eval₂_eq']
  have h_abs_hyp_36 : ∀ α ∈ c.support,
      Bounded2 (1 + m * d) (X (Sum.inr ⟨c.coeff α, h_mem_hyp_452 α⟩) * ∏ l, X (Sum.inl l) ^ α l : MvPolynomial (Fin m ⊕ V) ℤ) := by
    intro α hα
    have h := (mvpoly_poly_inj_le_lem_8 (σ := Fin m ⊕ V) (Sum.inr ⟨c.coeff α, h_mem_hyp_452 α⟩)).mul
      (Bounded2.sum_prod_mem_of_mvpoly_poly_lem (g := d) Finset.univ (fun l => (X (Sum.inl l) : MvPolynomial (Fin m ⊕ V) ℤ) ^ α l)
        fun l _ => (mvpoly_poly_prop_lem_302 _ _).mono (((polynomial_rings_eq_zero_lem_248 _ l).trans (le_totalDegree hα)).trans hc))
    simpa using h
  have hA₀ : Bounded2 (1 + m * d + c.support.card) A₀ := Bounded2.core_arithmetic_prop_lem_8 _ _ h_abs_hyp_36
  have hsupp : c.support.card ≤ (d + 1) ^ m := by
    have := card_supp_le_of_mvpoly_poly_lem_30 c (g := m) (by simp) hc
    rwa [Fintype.card_coe] at this
  have h1 : d + 1 ≤ G^[1] d := by simpa using hG.core_arithmetic_le_lem_36 d
  have h2 : m ≤ G^[1] d := hm.trans (hG.core_arithmetic_le_lem_262 1 d)
  have h3 : (d + 1) ^ m ≤ G^[2] d := hG.artin_galois_le_of_nat_deg_lem h1 h2
  have h4 : m * d ≤ G^[2] d := hG.tensor_liouville_le_lem_8 h2 (hG.core_arithmetic_le_lem_262 1 d)
  have h5 : (d + 1) ^ m + m * d ≤ G^[3] d := hG.log_le_lem_14 h3 h4
  have core_arithmetic_eq_lem_23628 : 1 ≤ G^[3] d := by have := hG.artin_galois_le_lem_3310 3 d; omega
  have h_dvd_hyp_98 : (d + 1) ^ m + m * d + 1 ≤ G^[4] d := hG.log_le_lem_14 h5 core_arithmetic_eq_lem_23628
  have h7 : 1 + m * d + c.support.card ≤ G^[4] d := by omega
  have hu : ∀ i, AlgOfSize (G^[4] d) y (u i) := by
    rintro (l | ⟨t, ht⟩)
    · exact (hx l).mono (hG.core_arithmetic_le_lem_262 4 d)
    · obtain ⟨H, hH, hb, hz⟩ := hV.2 t ht
      refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h => hH ?_,
        (hb.rename _).mono (hG.core_arithmetic_le_lem_262 4 d), ?_⟩
      · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
      · rw [aeval_rename]
        have : ((fun o : Option τ => o.elim (u (Sum.inr ⟨t, ht⟩)) y) ∘ fun _ : Unit => (none : Option τ)) =
            algebraMap E K ∘ fun _ => t := rfl
        rw [this, aeval_algebraMap_apply, hz, map_zero]
  have hq : QuotOfSize (G^[4] d) u (aeval x c) :=
    ⟨A₀, 1, hA₀.mono h7, mvpoly_poly_eq_lem_34 _, by simp, by rw [map_one, one_mul, zmodDef_48]⟩
  rw [Function.iterate_succ_apply']
  exact (hR { K := K, τ := τ, y := y, indep := hy } (G^[4] d) (Fin m ⊕ V)).1 u _ hu hq

end PolynomialRingsNs1600

open PolynomialRingsNs1600 in
theorem polynomial_rings_eq_lem_1716 : IsPolynomialRingsEqPred714 := by
  intro G G' matrix_eq_zero_lem_168 hT hC S g K _ _ _ _ Ω _ _ _ _ P o ξ T hr hP ι _ W T' w hι hind hgen η y q b h_le_hyp_8588 polynomial_rings_eq_lem_3176 h_step_hyp_23556 hbs h_mem_hyp_1712
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hR : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hg1 : 1 ≤ g := by omega
  obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ : ∃ matrix_linear_eq_lem_4104, aeval w (q matrix_linear_eq_lem_4104) ≠ 0 := by
    by_contra h
    push_neg at h
    exact polynomial_rings_eq_lem_3176.matrix_linear_ne_zero_lem_18 (by ext l; simpa using h l)
  have hqW : aeval W (q matrix_linear_eq_lem_4104) ≠ 0 := fun h => polynomial_rings_eq_lem_496 (hgen.1 _ h)
  have h_ne_zero_hyp_416 : ξ matrix_linear_eq_lem_4104 ≠ 0 := PolynomialRingsNs1216.CoreArithmeticNs62.Specialises.matrix_linear_ne_zero_lem_18 (E := S.E) h_mem_hyp_1712 hP.2.1 polynomial_rings_eq_lem_3176 polynomial_rings_eq_lem_496
  obtain ⟨val_fld_48, h_step_hyp_30254⟩ : ∃ val_fld_48 : Fin (S.r + 1) → K, val_fld_48 = (ξ matrix_linear_eq_lem_4104)⁻¹ • ξ := ⟨_, rfl⟩
  obtain ⟨η', val_fld_128⟩ : ∃ η' : Fin (S.r + 1) → Ω, η' = fun l => (aeval W (q matrix_linear_eq_lem_4104))⁻¹ * aeval W (q l) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (S.r + 1) → S.E, y' = fun l => (aeval w (q matrix_linear_eq_lem_4104))⁻¹ * aeval w (q l) := ⟨_, rfl⟩
  have h_step_hyp_61466 : P.ConvexMeasureNs74 val_fld_48 := h_step_hyp_30254 ▸ hP.2.1.smul (inv_ne_zero h_ne_zero_hyp_416)
  have h_step_hyp_18716 : η.ConvexMeasureNs74 η' := by
    rw [val_fld_128]
    exact h_le_hyp_8588.smul (inv_ne_zero hqW)
  have hyy' : y.ConvexMeasureNs74 y' := by
    rw [hy']
    exact polynomial_rings_eq_lem_3176.smul (inv_ne_zero polynomial_rings_eq_lem_496)
  have h_step_hyp_12160 : val_fld_48 matrix_linear_eq_lem_4104 = 1 := by rw [h_step_hyp_30254, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h_ne_zero_hyp_416]
  have h_step_hyp_32118 : η' matrix_linear_eq_lem_4104 = 1 := by rw [val_fld_128]; exact inv_mul_cancel₀ hqW
  have h_step_hyp_41982 : y' matrix_linear_eq_lem_4104 = 1 := by rw [hy']; exact inv_mul_cancel₀ polynomial_rings_eq_lem_496
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t := (S.artin_galois_iff_lem_510 _).1 hP.2.2.1
  have h_step_hyp_52476 : ∀ l, AlgOfSize (G g) (fun t : T => ξ t) (val_fld_48 l) := by
    intro l
    have := MatrixLinearNs708.artin_galois_prop_lem_2760 hR hyT ξ hP.2.2.2 (a := X l) (b := X matrix_linear_eq_lem_4104) ((mvpoly_poly_inj_le_lem_8 l).mono hg1)
      ((mvpoly_poly_inj_le_lem_8 matrix_linear_eq_lem_4104).mono hg1) (by simpa using h_ne_zero_hyp_416)
    simpa [h_step_hyp_30254, div_eq_inv_mul] using this
  have h_mem_hyp_1064 : Fintype.card T ≤ g := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (by simpa using hr)
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ G g := by
    have := hG.log_le_lem_14 (i := 0) (b := g) (x := Fintype.card (Fin (S.r + 1))) (y := Fintype.card T)
      (by simpa using hr) (by simpa using h_mem_hyp_1064)
    simpa using this
  obtain ⟨V, s, hV, -, h_deg_hyp_4, h_eq_hyp_4572⟩ :=
    hC (G g) (Fin (S.r + 1)) T S.E K (fun t : T => ξ t) val_fld_48 hcard hP.2.2.1 h_step_hyp_52476
  have core_arithmetic_eq_lem_9086 : ∀ c ∈ s, aeval y' c = 0 :=
    (h_eq_hyp_4572 S.E y').2 ((PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 (E := S.E) h_step_hyp_61466 hyy' h_step_hyp_12160 h_step_hyp_41982).1 h_mem_hyp_1712)
  refine (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 (E := S.E) h_step_hyp_61466 h_step_hyp_18716 h_step_hyp_12160 h_step_hyp_32118).2 ((h_eq_hyp_4572 Ω η').1 fun c hc => ?_)
  have h_norm_le_hyp_174 : AlgebraicIndependent ℚ fun t : T' => W t := (S.artin_galois_iff_lem_510 _).1 hind
  obtain ⟨u, -, combinatoricsGraphDef_132⟩ := h_step_hyp_23556.artin_galois_ne_zero_lem_280 h_step_hyp_18716
  have h_step_hyp_13048 : u * b matrix_linear_eq_lem_4104 = 1 := by
    have := congrFun combinatoricsGraphDef_132 matrix_linear_eq_lem_4104
    rw [h_step_hyp_32118, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have h_ne_zero_hyp_2068 : b matrix_linear_eq_lem_4104 ≠ 0 := right_ne_zero_of_mul_eq_one h_step_hyp_13048
  have h_step_hyp_62308 : ∀ l, AlgOfSize (G^[2] g) (fun t : T' => W t) (η' l) := by
    intro l
    have := MatrixLinearNs708.artin_galois_prop_lem_2760 hR h_norm_le_hyp_174 b hbs (a := X l) (b := X matrix_linear_eq_lem_4104) ((mvpoly_poly_inj_le_lem_8 l).mono hg1)
      ((mvpoly_poly_inj_le_lem_8 matrix_linear_eq_lem_4104).mono hg1) (by simpa using h_ne_zero_hyp_2068)
    rw [congrFun combinatoricsGraphDef_132 l, Pi.smul_apply, smul_eq_mul, eq_inv_of_mul_eq_one_left h_step_hyp_13048, ← div_eq_inv_mul]
    simpa using this.mono (hG.core_arithmetic_le_lem_262 1 (G g))
  have hsize := artin_galois_prop_of_mvpoly_poly_lem_342 hG hR h_norm_le_hyp_174 (d := G^[2] g) (hr.trans (hG.core_arithmetic_le_lem_262 2 g))
    (V := V) hV c (h_deg_hyp_4 c hc).1 (h_deg_hyp_4 c hc).2 η' h_step_hyp_62308
  have hle : G^[5] (G^[2] g) ≤ G' g := by
    rw [← Function.iterate_add_apply]
    exact (hG.core_arithmetic_le_lem_3712 (by have := hG.artin_galois_le_lem_3310 99 g; omega)).trans (by simpa using matrix_eq_zero_lem_168.2 g)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ {F : Type} [Field F] [Algebra S.E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (bind₁ (fun l => X none * rename some (q l)) c) =
        aeval (fun l => u * aeval v (q l)) c := by
    intro F _ _ v u
    have hf : (fun i => aeval (fun o : Option ι => o.elim u v) (X none * rename some (q i))) =
        fun l => u * aeval v (q l) := by
      funext l
      rw [map_mul, aeval_X, aeval_rename]
      rfl
    rw [aeval_bind₁, hf]
  by_contra h0
  have key := polynomial_rings_ne_zero_of_mvpoly_poly_lem_24 (E := S.E) (hgen.1.polynomial_rings_eq_of_mvpoly_poly_lem_1050 (q matrix_linear_eq_lem_4104) polynomial_rings_eq_lem_496)
    (fun t : T' => some (t : ι)) hind (hgen.mono hle).2 (bind₁ (fun l => X none * rename some (q l)) c)
    (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← val_fld_128]; exact hsize) (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← val_fld_128]; exact h0)
  exact key (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← hy']; exact core_arithmetic_eq_lem_9086 c hc)

end Corollaries.LogCotangent
