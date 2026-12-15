import Proofs.ArtinGalois.ArtinGaloisNs400MatrixLinearNe

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.K.PolynomialRingsNs2134
open IntermediateField ArtinGaloisNs3042 UniformBounds GT Set MatrixLinearNs2160.MatrixLinearNs718.J ArtinGaloisNs928 ArtinGaloisNs928.ArtinGaloisNs400 Classical
open Fintype (card)
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] {n q : ℕ}
theorem val_prod_exists_lem_2 [CharZero Ω] (val_iff_lem_404 : IsMatrixLinearExistsPred654) (val_exists_lem_172 : IsCardValIffPred) {z : Fin n → R} {D : Fin n → Derivation Ω R R} (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) {O : ValuationSubring R} (o : MatrixLinearRingNs4 Ω O) {m a : ℕ} (m0 : 0 < m) (am : a ≤ m) {g : R}
    (h : ∀ π, MatrixLinearNs1134 O π → ArtinGaloisNs1958 D O m (g * π ^ (m - a)) 1) : ∃ (π : R) (u : Fin n → R), π ≠ 0 ∧ O.valuation π < 1 ∧ O.valuation (g / π ^ a) ≤ O.valuation ((IsDerivExistsPred14 D u / ∏ j, u j) ^ m) := by
  rcases val_iff_lem_404 Ω R polynomial_rings_iff_lem_218.fg _ z D polynomial_rings_iff_lem_218 O o with d | ⟨u, i, d, un⟩
  · have := o.1
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨β, -, h_ne_zero_hyp_1158, e⟩ := val_exists_lem_122 (fun _ : Unit => g / π ^ a) O
    obtain ⟨u, hu, l⟩ := d β
    rw [one_mul, pow_one, e] at l
    have l1 := (artin_galois_le_lem_100 _ O).trans l
    have u0 : ∏ j, u j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ z => by
      rw [IsDerivExistsPred14, Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [z]] at l1
      simp at l1
    have sqrtNormIntegralDef : O.valuation (IsDerivExistsPred14 D u) ≤ O.valuation (IsDerivExistsPred14 D u / ∏ j, u j) := by
      rw [map_div₀, le_div_iff₀ (O.valuation.pos_iff.2 u0)]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => hu j))
    refine ⟨π, u, by simpa using hπ.ne_zero, (O.valuation_lt_one_iff π).1 hπ.not_isUnit, ((val_le_lem_190 (fun _ : Unit => g / π ^ a) O ()).trans (l.trans sqrtNormIntegralDef)).trans ?_⟩
    rw [map_pow]
    exact le_self_pow₀ (l1.trans sqrtNormIntegralDef) m0.ne'
  · have l := ((val_exists_lem_172 Ω R polynomial_rings_iff_lem_218.fg _ z D polynomial_rings_iff_lem_218 O o).2.1 u i m _ 1 d un).1 (h _ un)
    have e : O.valuation (∏ j, u j) = O.valuation (u i) := by
      rw [map_prod, Finset.prod_eq_single i (fun j _ n => by simpa using d.2.2 (.X j) (MvPolynomial.X_ne_zero j) (by simpa using n.symm)) (by simp)]
    refine ⟨u i, u, un.1, un.2.1, ?_⟩
    rw [map_pow, map_div₀ _ (IsDerivExistsPred14 D u), e, div_pow, le_div_iff₀ (pow_pos (O.valuation.pos_iff.2 un.1) m), ← map_pow, ← map_mul]
    rw [one_mul] at l
    convert l using 2
    rw [pow_sub₀ _ un.1 am]; ring
variable (Ω) in
def nu_2 (y : Fin q → R) (μ : ValuationSubring R → ℕ) : PolynomialRingsNs654 Ω R := fun _ L _ _ e O => if ∀ i j, e i (y j) ∈ O then 1 else
  sInf {c | c ≠ 0 ∧ ∃ i, MatrixLinearRingNs4 Ω (O.comap (e i : R →+* L)) ∧ (¬ ∀ j, e i (y j) ∈ O) ∧ μ (O.comap (e i : R →+* L)) = c}
variable {y : Fin q → R} {μ : ValuationSubring R → ℕ}
theorem abs_exists_lem_386 (h : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (O : ValuationSubring R) (o : MatrixLinearRingNs4 Ω O) : (nu_2 Ω y μ).mvpoly_poly_eq_lem O = μ O := by
  by_cases a : ∀ j, y j ∈ O
  · rw [h O a]; exact if_pos fun _ => a
  refine (if_neg fun b => a (b ())).trans ?_
  change sInf {c | c ≠ 0 ∧ ∃ _ : Unit, MatrixLinearRingNs4 Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = _
  by_cases z : μ O = 0
  · rw [z, Nat.sInf_eq_zero]
    exact .inr (eq_empty_of_forall_notMem fun c ⟨c0, _, _, _, e⟩ => c0 e.symm)
  · rw [show {c | c ≠ 0 ∧ ∃ _ : Unit, MatrixLinearRingNs4 Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = {μ O} from
      subset_antisymm (fun c ⟨_, _, _, _, e⟩ => e.symm) (by rintro _ rfl; exact ⟨z, (), o, a, rfl⟩), csInf_singleton]
theorem IsTensorLiouvilleLtPred (O : ValuationSubring R) : MatrixLinearNs2764 {none} O.valuation (Option.elim · 1 y) ↔ ∀ j, y j ∈ O := by
  simp [MatrixLinearNs2764, Option.forall, O.valuation_le_one_iff]
theorem matrix_linear_ne_zero_lem_22 (val_exists_lem_48 : IsValExistsPred42) (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_iff_lem_404 : IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_exists_lem_172 : IsCardValIffPred) (matrix_linear_eq_lem_10120 : IsSubmoduleIffPred4) [Algebra DynamicalSetting.ArtinGaloisStruct462 Ω] [Algebra DynamicalSetting.ArtinGaloisStruct462 R] [IsScalarTower DynamicalSetting.ArtinGaloisStruct462 Ω R] {d : ℕ} {t : Fin d → Ω} {z : Fin n → R}
    {D : Fin n → Derivation Ω R R} (tb : IsTranscendenceBasis DynamicalSetting.ArtinGaloisStruct462 t) (co : ArtinGaloisNs1316 z D) (h1 : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (abs_lt_lem_418 : CoreArithmeticNs1276 D μ) : WittSubspaceNs1120 DynamicalSetting.ArtinGaloisStruct462 (nu_2 Ω y μ) t z D := by
  have := submoduleDef_248 DynamicalSetting.ArtinGaloisStruct462 Ω
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ⟨q, y, fun O _ h => if_pos fun _ => h⟩, fun l x => ?_, fun m m0 r g hg => ?_⟩
  · refine @if_congr ℕ _ _ (propDecidable _) (propDecidable _) _ _ _ _ (e.surjective.forall (p := fun i => ∀ j, e' i (y j) ∈ O.comap (α : L →+* L'))).symm rfl (congrArg sInf (Set.ext fun c => and_congr_right' ?_))
    exact (e.surjective.exists (p := fun i => MatrixLinearRingNs4 Ω ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) ∧ (¬ ∀ j, e' i (y j) ∈ O.comap (α : L →+* L')) ∧
      μ ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) = c)).symm
  · obtain ⟨m, m0, g, matrixLinearDef_936, h⟩ := abs_lt_lem_418 l x
    exact ⟨m, m0, g, matrixLinearDef_936, fun a ha => ⟨fun O o => by rw [abs_exists_lem_386 h1 O o]; exact (h a ha).1 O o, (h a ha).2⟩⟩
  choose U T h using fun i => val_exists_lem_48 Ω R n z D ⟨co.fg, co.tb, Matrix.ext fun a b => (co.dual a b).trans (by simp [Matrix.one_apply])⟩ _ {none} (Option.elim · 1 y) ⟨none, rfl, one_ne_zero⟩ m m0 (g i)
    (((matrix_linear_eq_lem_10120 Ω R co.fg _ z D co _ m _).2.2 _ (hg i).1).2.1 _ _ fun O => ⟨le_rfl, by
      by_cases a : ∀ j, y j ∈ O
      · have e1 : (nu_2 Ω y μ).mvpoly_poly_eq_lem O = 1 := if_pos fun _ => a
        have e2 : (core_arithmetic_le_lem_90 Ω {none} (Option.elim · 1 y)).mvpoly_poly_eq_lem O = 1 := if_pos fun _ => (IsTensorLiouvilleLtPred O).2 a
        omega
      · exact .inl (if_neg fun b => a ((IsTensorLiouvilleLtPred O).1 (b ())))⟩) (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin d) * m + m, fun L _ _ _ _ e _ K D' polynomial_rings_iff_lem_218 O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := val_exists_lem_122 (algebraMap Ω L ∘ b) O
  have H1 := artin_galois_le_lem_100 (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ UniformBounds.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact val_le_lem_190 (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ UniformBounds.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (polynomial_rings_iff_lem_218.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have cr := fun (u : I → Fin n → R) (g : I → L) => matrix_linear_prop_of_matrix_lem matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 polynomial_rings_iff_lem_218 o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (IsDerivExistsPred14 D (u i))) g
    (by have matrixLinearDef_486 := (UniformBounds.ArtinGaloisNs2026.core_arithmetic_prop_of_matrix_lem tb co e polynomial_rings_iff_lem_218.dual).2.2 t u; rwa [dg, Matrix.det_one, one_mul] at matrixLinearDef_486) fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩
  have hg' : ∀ i, O.valuation (e i (g (K i))) ≤ UniformBounds.ht (algebraMap Ω L ∘ b) O * O.valuation (e i (IsDerivExistsPred14 D (u i)) / ∏ b, e i (u i b)) ^ m := fun i => by
    have r := ArtinGaloisNs400.mvpoly_poly_eq_lem_4 (e i) O H1 (hT _) (hu i)
    rwa [matrix_det_prod_eq_lem_42, map_div₀, map_prod] at r
  obtain ⟨a, a'⟩ := cr u (fun i => e i (g (K i))) hg'
  have k : ArtinGaloisNs1958 D' O m (_ * π ^ (m - m ⌈/⌉ (if ∀ i j, e i (y j) ∈ O then 1 else 0 : ℕ))) _ := IsCoreArithmeticEqPred2 p hβ H1 a fun h1 of => a' h1 fun i c => val_eq_lem_62 (e i : R →+* L) O (hu' i (fun c m =>
    (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))) ((IsTensorLiouvilleLtPred _).2 (of i)) c)
  by_cases c1 : ∀ i j, e i (y j) ∈ O
  · rw [if_pos c1] at k
    rwa [show nu_2 Ω y μ I L e O = 1 from if_pos c1]
  rw [if_neg c1] at k
  by_cases c2 : nu_2 Ω y μ I L e O = 0
  · rwa [c2]
  obtain ⟨i, IsConvexMeasureLePred102, e0⟩ : ∃ i, MatrixLinearRingNs4 Ω (O.comap (e i : R →+* L)) ∧ μ (O.comap (e i : R →+* L)) = nu_2 Ω y μ I L e O := by
    rw [nu_2, if_neg c1] at c2 ⊢
    obtain ⟨-, i, a, -, b⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero c2))
    exact ⟨i, a, b⟩
  have am : m ⌈/⌉ nu_2 Ω y μ I L e O ≤ m := (ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero c2)).2 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero c2))
  obtain ⟨ϖ, w, h_step_hyp_17952, h_step_hyp_40416, hw⟩ := val_prod_exists_lem_2 val_iff_lem_404 val_exists_lem_172 co IsConvexMeasureLePred102 m0 am (g := g (K i)) (by rw [← e0, ← abs_exists_lem_386 h1 _ IsConvexMeasureLePred102]; exact (hg _).1 _ IsConvexMeasureLePred102)
  generalize m ⌈/⌉ nu_2 Ω y μ I L e O = s at am hw
  have mvpoly_poly_eq_lem_1986 := (cr (Function.update u i w) (Function.update (fun i => e i (g (K i))) i (e i (g (K i) / ϖ ^ s))) fun j => by
    by_cases matrix_eq_lem_2552 : j = i
    · subst matrix_eq_lem_2552
      rw [ArtinGaloisNs400.val_mem_lem, map_pow, map_pow, map_div₀ _ (IsDerivExistsPred14 D w), map_prod] at hw
      simp only [Function.update_self]
      exact hw.trans (le_mul_of_one_le_left' H1)
    · simp only [Function.update_of_ne matrix_eq_lem_2552]
      exact hg' j).1
  have polynomial_rings_eq_lem_4406 : O.valuation (e i ϖ) ≤ O.valuation π := p.2.2 _ (not_le.1 fun l => h_step_hyp_40416.not_ge (by
    rw [← map_one (O.comap (e i : R →+* L)).valuation, ArtinGaloisNs400.val_mem_lem, map_one, map_one]; exact l))
  have polynomial_rings_eq_lem_3516 := mvpoly_poly_eq_lem_1986.smul (g' := (e i ϖ / π) ^ s) (γ' := UniformBounds.ht (algebraMap Ω L ∘ b) O ^ (card I + card (Fin d) * m + m)) ((mul_le_of_le_one_left' (by
    rw [map_pow, map_div₀]; exact pow_le_one' (div_le_one_of_le₀ polynomial_rings_eq_lem_4406 zero_le) _)).trans (pow_le_pow_right' H1 (Nat.le_add_right _ _)))
  convert polynomial_rings_eq_lem_3516 using 1
  have := (map_ne_zero (e i)).2 h_step_hyp_17952
  have := p.1
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, pow_sub₀ _ p.1 am, map_div₀, map_pow, div_pow]
  field_simp
end ProjectiveVarieties.K.PolynomialRingsNs2134
