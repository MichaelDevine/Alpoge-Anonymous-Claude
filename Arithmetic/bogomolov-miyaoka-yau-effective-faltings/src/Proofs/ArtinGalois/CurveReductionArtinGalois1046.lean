module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs2982
public import Proofs.CoreArithmetic.CurveReductionCoeffMem72
public import Proofs.WittSubspace.CurveReductionFinrankLogEq
public import Proofs.ArtinGalois.CurveReductionLeMvpolyPolyPart2
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart5
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs3080
public import Proofs.CombinatoricsGraph.CurveReductionCoeffNatDeg
public import Proofs.PolynomialRings.CurveReductionNeZero
public import Proofs.ArtinGalois.CurveReductionArtinGaloisPrimePart2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private def artinGaloisDef_1046 (r m : ℕ) : ℕ := 4 * (r * m + 1) - 1

private def artinGaloisDef_1220 (g r m : ℕ) : ℕ := 3 * m + 2 + (8 * g - 8) * m * (r * m + 1)

private def artinGaloisDef_356 (m : ℕ) : ℕ := 4 * m + 2

private def artinGaloisDef_490 (r m e : ℕ) : ℕ := artinGaloisDef_356 m + (e + 1) * artinGaloisDef_1046 r m

private def IsArtinGaloisLePred108 (g r m e : ℕ) : ℕ := 4 * artinGaloisDef_1220 g r m - artinGaloisDef_356 m - artinGaloisDef_490 r m e

private theorem artin_galois_le_lem_234 {g r m e : ℕ} (he : e < (8 * g - 8) * m) :
    4 * m + 4 ≤ IsArtinGaloisLePred108 g r m e ∧
      IsArtinGaloisLePred108 g r m e + artinGaloisDef_356 m + artinGaloisDef_490 r m e = 4 * artinGaloisDef_1220 g r m := by
  unfold IsArtinGaloisLePred108 artinGaloisDef_490 artinGaloisDef_356 artinGaloisDef_1220 artinGaloisDef_1046
  have h1 : (e + 1) * (4 * (r * m + 1) - 1) ≤ (8 * g - 8) * m * (4 * (r * m + 1) - 1) :=
    Nat.mul_le_mul_right _ he
  have h2 : 4 * ((8 * g - 8) * m * (r * m + 1)) =
      (8 * g - 8) * m * (4 * (r * m + 1) - 1) + (8 * g - 8) * m := by
    rw [show 4 * (r * m + 1) - 1 = 4 * (r * m) + 3 by omega]
    ring
  generalize (e + 1) * (4 * (r * m + 1) - 1) = a at h1 ⊢
  generalize (8 * g - 8) * m * (4 * (r * m + 1) - 1) = b at h1 h2 ⊢
  generalize (8 * g - 8) * m * (r * m + 1) = c at h2 ⊢
  omega

private abbrev AbsStruct32 (g : ℕ) (Γ : Type) (r m : ℕ) : Type :=
  (Γ × Fin 3) ⊕ CoreArithmeticStruct508 g ⊕ (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m))

private def IsAbsLtPred20 {g : ℕ} {Γ : Type} {r m : ℕ} : AbsStruct32 g Γ r m → ℕ
  | .inl _ => 4
  | .inr (.inl i) => i.1.1
  | .inr (.inr (.inl _)) => 40
  | .inr (.inr (.inr (.inl _))) => artinGaloisDef_1046 r m
  | .inr (.inr (.inr (.inr (.inl _)))) => 4 * artinGaloisDef_1220 g r m
  | .inr (.inr (.inr (.inr (.inr (j, _, e))))) => ![artinGaloisDef_356 m, artinGaloisDef_490 r m e, IsArtinGaloisLePred108 g r m e] j

private theorem abs_lt_lem_140 {g : ℕ} {Γ : Type} {r m : ℕ} (t : AbsStruct32 g Γ r m) : 0 < IsAbsLtPred20 t := by
  rcases t with _ | i | _ | _ | _ | ⟨j, i, e⟩
  · simp [IsAbsLtPred20]
  · exact lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1
  · simp [IsAbsLtPred20]
  · simp only [IsAbsLtPred20, artinGaloisDef_1046]; omega
  · simp only [IsAbsLtPred20, artinGaloisDef_1220]; omega
  · have := (artin_galois_le_lem_234 (r := r) e.2).1
    fin_cases j <;> simp [IsAbsLtPred20, artinGaloisDef_356, artinGaloisDef_490]
    omega

theorem ArtinGaloisStruct104 {g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ] (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) :
    ∃ (CoreArithmeticStepNs2 : Type) (_ : Fintype CoreArithmeticStepNs2) (wt : CoreArithmeticStepNs2 → ℕ) (matrix_linear_lt_lem_62 : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → CoreArithmeticStepNs2)
      (prop_fld_1860 : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → CoreArithmeticStepNs2) (prop_fld_1358 : ∀ j, wt (inf j) = 40)
      (β : CoreArithmeticNs2576 ⟨g, hg, Γ, base, CoreArithmeticStepNs2, wt, matrix_linear_lt_lem_62, sec, prop_fld_1860, inf, prop_fld_1358⟩) (basis : CoreArithmeticStruct508 g → CoreArithmeticStepNs2)
      (prop_fld_62 : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        ArtinGaloisNs502.MatrixLinearNs220 ⟨⟨g, hg, Γ, base, CoreArithmeticStepNs2, wt, matrix_linear_lt_lem_62, sec, prop_fld_1860, inf, prop_fld_1358⟩, β, basis, prop_fld_62⟩ := by
  classical
  let σ : WittSubspaceNs8 := ⟨g, hg, Γ, base, AbsStruct32 g Γ r m, IsAbsLtPred20, abs_lt_lem_140, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : CoreArithmeticNs2576 σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := artinGaloisDef_1220 g r m
      eta := .inr (.inr (.inr (.inl ())))
      prop_fld_1804 := by change artinGaloisDef_1046 r m + 1 = _; unfold artinGaloisDef_1046; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      submodule_eq_zero_of_abs_lem := fun _ _ => rfl
      val_fld_4172 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      prop_fld_124 := fun _ => rfl
      val_fld_888 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      prop_fld_14 := fun _ e => (artin_galois_le_lem_234 e.2).2 }
  have aux : ∀ l, β.IsAbsPropPred48 l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  refine ⟨σ.CoreArithmeticStepNs2, σ.val_fld_4498, σ.wt, σ.matrix_linear_lt_lem_62, σ.s, σ.prop_fld_1860, σ.inf, σ.prop_fld_1358, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (artin_galois_le_lem_234 e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

theorem SchemesCurvesNs262.artin_galois_exists_of_prime_spectrum_lem {g d : ℕ} (hg : 2 ≤ g) {X : SchemesCurvesNs262 g d} (hX : X.IsIdealLePred8 (wittSubspaceDef_332 g)) {J : ℝ}
    {e : Fin (abelianHeightsDef_646 g d) → X.K} (he : X.CoreArithmeticNs26 J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ la la' : CoreArithmeticNs2422 g d, X.IsPrimeSpectrumPropPred34 e (X.place l hl) la la' ∧ (∃ G, X.PolynomialRingsNs2092 e la G) ∧
      ∃ G, X.PolynomialRingsNs2092 e la' G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have h_step_hyp_58940 := (X.place l hl).good
  have h_mem_hyp_3708 : ∀ a, (X.place l hl).reduction.ArtinGaloisNs3080 X.F X.x (X.place l hl).coord 4 (e a) := fun a => by
    show e a ∈ X.submodule_eq_lem_8 l hl 4
    rw [← he.prop_fld_2080 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have hgen : ∀ f, (X.place l hl).reduction.ArtinGaloisNs3080 X.F X.x (X.place l hl).coord 4 f →
      ∃ c : Fin (abelianHeightsDef_646 g d) → X.F, (∀ i, algebraMap X.F X.L (c i) ∈ (X.place l hl).reduction.W) ∧
        f = ∑ i, c i • e i := by
    intro f hf
    have hf' : f ∈ X.submodule_eq_lem_8 l hl 4 := hf
    rw [← he.prop_fld_2080 l hl] at hf'
    obtain ⟨c, hc, rfl⟩ := hf'
    exact ⟨c, fun a => ((X.place l hl).liesOver _).2 (hc a), rfl⟩
  have hg2 : 2 ≤ genus X.convex_measure_eq_lem_122 X.L := by rw [X.finrank_mem_lem_8]; exact hg
  have h_mem_hyp_2074 := h_step_hyp_58940.submodule_eq_of_sum_lem_2 hx hz (n := 4) (by norm_num) hg2 h_mem_hyp_3708 hgen
  have hgb : genus (X.place l hl).matrixLinearDef_232 (X.place l hl).val_fld_3638 = g := h_step_hyp_58940.finrank_mem_lem_8.symm.trans X.finrank_mem_lem_8
  have hA : (((4 : ℕ) : ℤ) • submoduleSuppDef (X.place l hl).matrixLinearDef_232
      ((X.place l hl).reduction.combinatoricsGraphDef_30 (algebraMap X.K X.L (X.place l hl).coord))).degree = (8 * g - 8 : ℕ) := by
    have hd := (deg_eq_lem_46 hz.val_fld_4008).1
    rw [hgb] at hd
    rw [map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hg' : 2 * genus (X.place l hl).matrixLinearDef_232 (X.place l hl).val_fld_3638 + 1 ≤ 8 * g - 8 := by rw [hgb]; omega
  obtain ⟨la, la', G, G', hG, hG', -, h_step_hyp_23306, -⟩ :=
    combinatorics_graph_exists_of_submodule_deg_lem_2 hA hg' (SchemesCurvesNs262.artin_galois_prop_of_prime_spectrum_lem_16 hX hl) le_rfl h_mem_hyp_2074
  exact ⟨la, la', ⟨_, G, G', fun _ => rfl, hG, hG', h_step_hyp_23306⟩,
    SchemesCurvesNs262.artin_galois_prop_of_prime_spectrum_lem_10 he hl hG, SchemesCurvesNs262.artin_galois_prop_of_prime_spectrum_lem_10 he hl hG'⟩

theorem artin_galois_exists_lem_434 {g d : ℕ} (hg : 2 ≤ g) {δ : ℝ}
    (h : ∀ (s : ArtinGaloisNs502), s.σ.g = g → s.MatrixLinearNs220 → ∀ (Ω : Type) (V : ArtinGaloisNs2982 s d Ω),
      ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).CoreArithmeticNs76 (δ * V.J o))
    {Ω : Type} (X : Ω → SchemesCurvesNs262 g d) (J : Ω → ℝ) (e : ∀ o, Fin (abelianHeightsDef_646 g d) → (X o).K)
    (hX : ∀ o, (X o).IsIdealLePred8 (wittSubspaceDef_332 g)) (matrix_eq_zero_lem_168 : ∀ o, (X o).size ≤ J o) (he : ∀ o, (X o).CoreArithmeticNs26 (J o) (e o)) :
    ∃ ρ > (0 : ℝ), ∀ o, (X o).size ≤ ρ * J o → (X o).CoreArithmeticNs76 (δ * J o) := by
  classical
  have h_lt_hyp_1466 : ∀ o, 0 ≤ J o := fun o => zero_le_one.trans ((X o).polynomial_rings_le_lem_1932.trans (matrix_eq_zero_lem_168 o))
  have hcov : ∀ o, ∃ (la la' : CoreArithmeticNs2422 g d) (G G' : (X o).F[X][Y]), (X o).PolynomialRingsNs2092 (e o) la G ∧
      (X o).PolynomialRingsNs2092 (e o) la' G' ∧ (X o).CoreArithmeticNs150 (e o) la la' G G' ∧
      ∀ P : CoreArithmeticNs226 (X o).convex_measure_eq_lem_122 (X o).L,
        P.nat_deg_exists_lem (algebraMap (X o).K (X o).L (artinGaloisDef_1340 (e o) la 0)) + (X o).abelian_heights_exists_lem_138 P ≤ 1 :=
    fun o => SchemesCurvesNs262.artin_galois_exists_lem_578 hg le_rfl (he o).span_eq
  choose la la' G G' hG hG' hC hS using hcov
  let γ : Ω → Fin 2 ⊕ CoreArithmeticNs2422 g d → CoreArithmeticNs2422 g d := fun o => Sum.elim ![la o, la' o]
    fun ga => if ∃ G, (X o).PolynomialRingsNs2092 (e o) ga G then ga else la o
  have hγ : ∀ o c, ∃ G, (X o).PolynomialRingsNs2092 (e o) (γ o c) G := by
    intro o c
    rcases c with b | ga
    · fin_cases b
      · exact ⟨_, hG o⟩
      · exact ⟨_, hG' o⟩
    · by_cases h : ∃ G, (X o).PolynomialRingsNs2092 (e o) ga G
      · simp [γ, h]
      · simpa [γ, h] using (⟨_, hG o⟩ : ∃ G, (X o).PolynomialRingsNs2092 (e o) (la o) G)
  let val_prod_le_lem : ∀ o, Fin (2 * (8 * g - 8) ^ 2 + 2) → (X o).F := fun o =>
    Fin.append (absDef_94 (2 * (8 * g - 8) ^ 2)
      (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) (G o)))) ![0, 1]
  let key : Ω → (Fin 2 ⊕ CoreArithmeticNs2422 g d → CoreArithmeticNs2422 g d) ×
      (Fin (2 * (8 * g - 8) ^ 2 + 2) → Fin (2 * (8 * g - 8) ^ 2 + 2) → Prop) :=
    fun o => (γ o, fun i j => val_prod_le_lem o i = val_prod_le_lem o j)
  refine witt_subspace_exists_lem_156 key (P := fun ρ o => (X o).size ≤ ρ * J o → (X o).CoreArithmeticNs76 (δ * J o))
    (fun ρ ρ' o _ hle hP hs => hP (hs.trans (mul_le_mul_of_nonneg_right hle (h_lt_hyp_1466 o)))) ?_
  rintro ⟨γ₀, PolynomialRingsStruct202⟩
  by_cases coeff_ne_zero_of_val_lem : ∃ o, key o = (γ₀, PolynomialRingsStruct202)
  swap
  · exact ⟨1, one_pos, fun o ho => (coeff_ne_zero_of_val_lem ⟨o, ho⟩).elim⟩
  obtain ⟨h_eq_hyp_7248, h_step_hyp_55278⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨r, first, h_eq_hyp_6100⟩ := inj_iff_lem_30 PolynomialRingsStruct202
  have h_step_hyp_54420 : ∀ o, key o = (γ₀, PolynomialRingsStruct202) → γ o = γ₀ := fun o ho => congrArg Prod.fst ho
  have hpat : ∀ o, key o = (γ₀, PolynomialRingsStruct202) → ∀ i j, PolynomialRingsStruct202 i j ↔ val_prod_le_lem o i = val_prod_le_lem o j := fun o ho i j => by
    have h2 := congrArg Prod.snd ho
    simp only [key] at h2
    rw [← h2]
  have norm_le_lem_480 : 2 ≤ r := by
    obtain ⟨-, core_arithmetic_eq_lem_7230⟩ := h_eq_hyp_6100 _ (val_prod_le_lem h_eq_hyp_7248) (hpat h_eq_hyp_7248 h_step_hyp_55278)
    obtain ⟨k₀, hk₀⟩ := core_arithmetic_eq_lem_7230 (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := core_arithmetic_eq_lem_7230 (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h => by
      rw [h, hk₁] at hk₀
      simp [val_prod_le_lem] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  obtain ⟨CoreArithmeticStepNs2, _, wt, matrix_linear_lt_lem_62, sec, prop_fld_1860, inf, prop_fld_1358, β, basis, prop_fld_62, h_step_hyp_50636, h_eq_hyp_6626, h_supp_mem_hyp_54⟩ :=
    ArtinGaloisStruct104 hg (Fin 2 ⊕ CoreArithmeticNs2422 g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial (Nat.factorial_pos _)
  let s : ArtinGaloisNs502 := ⟨⟨g, hg, Fin 2 ⊕ CoreArithmeticNs2422 g d, Sum.inl, CoreArithmeticStepNs2, wt, matrix_linear_lt_lem_62, sec, prop_fld_1860, inf, prop_fld_1358⟩, β, basis,
    prop_fld_62⟩
  have h_step_hyp_260 : ∀ o : {o // key o = (γ₀, PolynomialRingsStruct202)}, ∃ C : ArtinGaloisNs1470 (s := s) γ₀ (X o.1) (e o.1),
      C.π = absDef_494 (2 * (8 * g - 8) ^ 2) (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) (G o.1))) ∧
        C.a = fun k => val_prod_le_lem o.1 (first (Fin.cast h_step_hyp_50636 k)) := by
    rintro ⟨o, ho⟩
    obtain ⟨hinj, core_arithmetic_eq_lem_7230⟩ := h_eq_hyp_6100 _ (val_prod_le_lem o) (hpat o ho)
    suffices H : ∀ γ', γ o = γ' → ∃ C : ArtinGaloisNs1470 (s := s) γ' (X o) (e o),
        C.π = absDef_494 (2 * (8 * g - 8) ^ 2) (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) (G o))) ∧
          C.a = fun k => val_prod_le_lem o (first (Fin.cast h_step_hyp_50636 k)) from H γ₀ (h_step_hyp_54420 o ho)
    rintro _ rfl
    refine SchemesCurvesNs262.polynomial_rings_prop_lem_694 (s := s) (γ o) (hγ o) (hG o) (hG' o) (hC o) (hS o) h_eq_hyp_6626 (h_step_hyp_50636 ▸ norm_le_lem_480)
      (hinj.comp (Fin.cast_injective h_step_hyp_50636)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := core_arithmetic_eq_lem_7230 (Fin.castAdd 2 i)
      refine ⟨Fin.cast h_step_hyp_50636.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := SchemesCurvesNs262.artin_galois_exists_of_prime_spectrum_lem hg (hX o) (he o) hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  choose C h_step_hyp_1884 h_mem_hyp_3354 using h_step_hyp_260
  obtain ⟨IsNatDegLePred24, -, -, h_eq_hyp_696⟩ := matrix_linear_eq_lem_13686 (X := fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} => X o.1)
    (J := fun o => J o.1) (e := fun o => e o.1) (la := γ₀ (Sum.inl 0)) hg (fun o => (he o.1).toCoreArithmeticNs10)
    (fun o => by have h := hγ o.1 (Sum.inl 0); rw [h_step_hyp_54420 o.1 o.2] at h; exact h)
  have h_ne_zero_hyp_72 : ∀ o : {o // key o = (γ₀, PolynomialRingsStruct202)}, G o.1 = IsNatDegLePred24.map (mapRingHom (PolynomialRingsNs822.value_2 o)) := fun o => by
    have h' : (X o.1).PolynomialRingsNs2092 (e o.1) (γ o.1 (Sum.inl 0)) (G o.1) := hG o.1
    rw [h_step_hyp_54420 o.1 o.2] at h'
    exact h'.artin_galois_eq_lem_3658.convex_measure_mem_lem_14 (h_eq_hyp_696 o).artin_galois_eq_lem_3658
  have hBc : ∀ i, (fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} =>
      (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) (G o.1))).coeff i) ∈
        PolynomialRingsNs822 (fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} => (X o.1).F) (fun o => J o.1) := fun i => by
    convert PolynomialRingsNs822.coeff_mem_lem_152 (derivDef_84 (8 * g - 8) IsNatDegLePred24) (2 * (8 * g - 8) ^ 2) i using 1
    funext o
    rw [h_ne_zero_hyp_72 o, artin_galois_eq_lem_2936]
  obtain ⟨h_step_hyp_9362, hvb⟩ := PolynomialRingsNs822.coeff_mem_of_nat_deg_lem
    (fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} => natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) (G o.1)))
    (fun o => ((hG o.1).nat_deg_eq_lem_204 hg).1) (fun o => ((hG o.1).nat_deg_eq_lem_204 hg).2) hBc
  let V : ArtinGaloisNs2982 s d {o // key o = (γ₀, PolynomialRingsStruct202)} :=
    { measurableDef_6 := γ₀
      X := fun o => X o.1
      J := fun o => J o.1
      e := fun o => e o.1
      C := C
      size_le := fun o => matrix_eq_zero_lem_168 o.1
      admissible := fun o => he o.1
      matrix_linear_mem_of_mvpoly_poly_lem_218 := fun i => by
        have h : (fun o => (C o).π.coeff i) = fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} =>
            (absDef_494 (2 * (8 * g - 8) ^ 2) (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) (G o.1)))).coeff i :=
          funext fun o => by rw [h_step_hyp_1884 o]
        rw [h]
        exact h_step_hyp_9362 i
      core_arithmetic_mem_lem_138 := fun k => by
        have h : (fun o => (C o).a k) = fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} => val_prod_le_lem o.1 (first (Fin.cast h_step_hyp_50636 k)) :=
          funext fun o => by rw [h_mem_hyp_3354 o]
        rw [h]
        generalize first (Fin.cast h_step_hyp_50636 k) = j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [val_prod_le_lem] using hvb i
        · fin_cases i
          · show (fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} => val_prod_le_lem o.1 (Fin.natAdd _ 0)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} => val_prod_le_lem o.1 (Fin.natAdd _ 0)) = 0 from
              funext fun o => by simp [val_prod_le_lem]]
            exact zero_mem _
          · show (fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} => val_prod_le_lem o.1 (Fin.natAdd _ 1)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, PolynomialRingsStruct202)} => val_prod_le_lem o.1 (Fin.natAdd _ 1)) = 1 from
              funext fun o => by simp [val_prod_le_lem]]
            exact one_mem _ }
  obtain ⟨ρ, hρ, hV⟩ := h s rfl h_supp_mem_hyp_54 _ V
  exact ⟨ρ, hρ, fun o ho => hV ⟨o, ho⟩⟩

end Arithmetic2.CurveReduction
