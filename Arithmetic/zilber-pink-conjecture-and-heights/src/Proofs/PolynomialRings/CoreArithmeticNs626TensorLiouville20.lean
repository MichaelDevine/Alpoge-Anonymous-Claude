import Proofs.MatrixLinear.ArtinGaloisNs1838MvpolyPolySupp
import Proofs.MatrixLinear.AMatrixLinearExists
import Proofs.SchemesCurves.CoreArithmeticNs626Ext

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A PolynomialRingsNs280 MvPolynomial
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsDisjointExistsPred12 coreArithmeticDef_830 ArtinGaloisNs950)

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L M N d k : ℕ} {a a' : CoreArithmeticNs3552 e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (CoreArithmeticNs1920 D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : CoreArithmeticNs1920 e.s.N B}
  {α : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {E E' : ArtinGaloisNs1316 e} {κ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
theorem tensorLiouvilleDef_20 {K : Type} [Field K] [CharZero K] (k : ℕ) : (p : K) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)
theorem det_lt_of_coprime_lem (h : M.Coprime p) : 0 < 3 * M := Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun z => (combinatorics_graph_prop_lem_2 (p := p)).ne_one (by simpa [z] using h))
theorem val_mem_lem_76 {ξ} {Γ : CoreArithmeticNs1920 e.s.N ℂ} (o : a'.ArtinGaloisNs2186 ξ y E') (h : ArtinGaloisNs3002 D D d α) (u : (p : ℂ) ^ k • (E' * coeff_deg_sum_mem_lem α) = Γ * E) : IsUnit Γ.det := by
  refine (isUnit_iff_isUnit_det _).1 (vecMul_injective_iff_isUnit.1 fun v w r => ?_)
  by_cases n : Nonempty (Fin e.s.N)
  · have t : ∀ v : IsPolynomialRingsEqPred490 e.s.N ℂ, (of (fun _ => (p : ℂ) ^ k • v) : CoreArithmeticNs1920 e.s.N ℂ) * E' = of (fun _ => v ᵥ* Γ) * E * coeff_deg_sum_mem_lem α⁻¹ := fun v => by
      show ((p : ℂ) ^ k • (of (fun _ => v) : CoreArithmeticNs1920 e.s.N ℂ)) * E' = _
      rw [show (of fun _ => v ᵥ* Γ : CoreArithmeticNs1920 e.s.N ℂ) = of (fun _ => v) * Γ from rfl, Matrix.mul_assoc _ Γ, ← u, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, matrix_linear_eq_lem_3484 h, Matrix.mul_one]
    have := t v
    rw [show v ᵥ* Γ = w ᵥ* Γ from r, ← t w] at this
    exact smul_right_injective _ (tensorLiouvilleDef_20 (K := ℂ) (p := p) k) (congrFun (matrix_linear_mem_lem_1272 o this) n.some)
  · exact funext fun i => (n ⟨i⟩).elim
variable (𝓗 k) in
def SchemesCurvesNs922 (j : e.W →+* P) (u : a.R → P) (u' : a'.R → P) (G Γ : CoreArithmeticNs1920 e.s.N P) (χ : P →+* e.w.V) : Prop := χ.comp j = e.ι ∧
  ∃ α ∈ 𝓗, ∃ (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V), ∃ y E E' c', ⇑x = χ ∘ u ∧ ⇑x' = χ ∘ u' ∧ a.ArtinGaloisNs2186 x y E ∧ a'.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E' ∧ (p : ℂ) ^ k • (E' * coeff_deg_sum_mem_lem α) = c' * E ∧
    c' * (G.map χ).map e.w.V.subtype = (Γ.map χ).map e.w.V.subtype
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : CoreArithmeticNs1920 e.s.N P} (T : coreArithmeticDef_830 a a' 𝓗 B ι ι' ω ζ k c)
include T
theorem polynomial_rings_eq_lem_1218 [Field K] [IsAlgClosed K] (χ : P →+* K) (h : ∀ f, (∀ ev, SchemesCurvesNs922 k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    ∃ w, ∃ z : B →+* K, e.ι w = ζ ∧ z ω = χ (j w) ∧ (∀ r, z (ι r) = χ (u r)) ∧ (∀ r, z (ι' r) = χ (u' r)) ∧ c.map z * G.map χ = Γ.map χ := by
  obtain ⟨fin, q, matrix_linear_prop_of_prime_lem_26, -, hq⟩ := T.fin
  let w : e.W := ⟨⟨ζ.1, (e.hK.2 _).2 fun ε l => ⟨_, Subfield.subset_closure ⟨q, matrix_linear_prop_of_prime_lem_26, congrArg Subtype.val hq⟩, by simpa using l⟩⟩, ζ.2⟩
  have : ∀ t : {ev // SchemesCurvesNs922 k 𝓗 j u u' G Γ ev}, ∃ z : B →+* e.w.V, z ω = t.1 (j w) ∧ (∀ r, z (ι r) = t.1 (u r)) ∧
      (∀ r, z (ι' r) = t.1 (u' r)) ∧ c.map z * G.map t.1 = Γ.map t.1 := by
    rintro ⟨t, h0, α, m, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩
    obtain ⟨z, z0, rfl, rfl, rfl⟩ := (T.matrix_linear_nonempty_lem_12 x x' c').2 ⟨α, m, y, E, E', o, o', h3⟩
    exact ⟨z, z0.trans (RingHom.congr_fun h0 w).symm, congrFun h1, congrFun h2,
      Matrix.map_injective e.w.V.subtype_injective ((Matrix.map_mul (f := e.w.V.subtype)).trans h4)⟩
  choose z h0 h1 h2 h3 using this
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := lo fin Subtype.val z χ (fun f k => h f fun t m => k ⟨t, m⟩) (sup_le
    (fun _ ⟨r, k⟩ => ⟨u r, k ▸ funext fun t => (h1 t r).symm⟩) fun _ ⟨r, k⟩ => ⟨u' r, k ▸ funext fun t => (h2 t r).symm⟩)
  have o : ∀ b f, (∀ t, z t b = t.1 f) → Z b = χ f := fun b f k => by simpa using IsConvexMeasureExistsPred82 Unit (fun _ => b) 1 f (by simpa using k)
  exact ⟨w, Z, rfl, o _ _ h0, fun r => o _ _ (h1 · r), fun r => o _ _ (h2 · r),
    Matrix.ext fun i l => IsConvexMeasureExistsPred82 _ (c i) (G · l) (Γ i l) fun t => congrFun₂ (h3 t) i l⟩
theorem polynomial_rings_prop_lem_800 (χ : P →+* e.w.V) (hj : χ.comp j = e.ι) (h : ∀ f, (∀ ev, SchemesCurvesNs922 k 𝓗 j u u' G Γ ev → ev f = 0) → χ f = 0) :
    SchemesCurvesNs922 k 𝓗 j u u' G Γ χ := by
  obtain ⟨w, z, rfl, h0, h1, h2, h3⟩ := polynomial_rings_eq_lem_1218 T (e.w.V.subtype.comp χ) fun f k => congrArg Subtype.val (h f k)
  have l : ι.range ⊔ ι'.range ≤ e.w.V.toSubring.comap z := sup_le (fun _ ⟨r, k⟩ => k ▸ show z (ι r) ∈ e.w.V from h1 r ▸ (χ _).2)
    fun _ ⟨r, k⟩ => k ▸ show z (ι' r) ∈ e.w.V from h2 r ▸ (χ _).2
  have i : ∀ b, z b ∈ e.w.V := fun b => poly_eq_zero_lem_8 _ (matrix_linear_prop_lem_304 T.fin.1 z _ (fun _ h => l h) b)
  obtain ⟨α, m, y, E, E', o, o', k⟩ := (T.matrix_linear_nonempty_lem_12 _ _ _).1 ⟨z.codRestrict _ i,
    Subtype.ext (h0.trans (congrArg Subtype.val (RingHom.congr_fun hj w))), rfl, rfl, rfl⟩
  exact ⟨hj, α, m, _, _, y, E, E', _, funext fun r => Subtype.ext (h1 r), funext fun r => Subtype.ext (h2 r), o, o', k, h3⟩
end
def polynomialRingsDef_930 (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : CoreArithmeticNs1920 e.s.N P) : CoreArithmeticNs1734.MatrixLinearNs100 e a a' →+* P :=
  eval₂Hom j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2))
variable (a a') in
def polynomialRingsDef_1016 : CoreArithmeticNs1920 e.s.N (CoreArithmeticNs1734.MatrixLinearNs100 e a a') := of fun i l => .X (.inr (.inr (i, l)))
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : CoreArithmeticNs1920 e.s.N P)
theorem polynomial_rings_eq_lem_6506 : (polynomialRingsDef_930 j x x' Γ).comp C = j := RingHom.ext fun _ => eval₂Hom_C _ _ _
theorem polynomial_rings_eq_lem_1006 (r) : polynomialRingsDef_930 j x x' Γ (.X (.inl r)) = x r := eval₂Hom_X' _ _ _
theorem polynomial_rings_eq_lem_384 (r) : polynomialRingsDef_930 j x x' Γ (.X (.inr (.inl r))) = x' r := eval₂Hom_X' _ _ _
theorem matrix_eq_lem_2190 : (polynomialRingsDef_1016 a a').map (polynomialRingsDef_930 j x x' Γ) = Γ := Matrix.ext fun _ _ => eval₂Hom_X' _ _ _
end
theorem witt_subspace_eq_lem_6 {n m : Type} (f : P →+* B) (g : Matrix n m P) : ((p : P) ^ k • g).map f = (p : B) ^ k • g.map f := Matrix.ext fun _ _ => by simp
theorem prod_eq_lem_6 {n : ℕ} (f : P →+* B) : (1 : CoreArithmeticNs1920 n P).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem matrix_iff_lem_116 {Γ : CoreArithmeticNs1920 e.s.N ℂ} (u : (p : ℂ) ^ N • E' = Γ * E) : ∃ c', (p : ℂ) ^ k • E' = c' * E ∧ (p : ℂ) ^ N • c' = (p : ℂ) ^ k • Γ :=
  ⟨((p : ℂ) ^ k / p ^ N) • Γ, by rw [Matrix.smul_mul, ← u, smul_smul, div_mul_cancel₀ _ (tensorLiouvilleDef_20 N)], by
    rw [smul_smul, mul_div_cancel₀ _ (tensorLiouvilleDef_20 N)]⟩
theorem IsSubmoduleIffPred {α₀ o} (l : 0 < L) (h : IsNormLePred52 L (matrix_linear_prop_lem_860 p α₀) κ) : α ∈ ArtinGaloisNs950 e.w D L N o α₀ ↔ ArtinGaloisNs3002 D D (p ^ N) α ∧ IsNormLePred52 L (matrix_linear_prop_lem_860 p α) κ ∧ (o → IsDisjointExistsPred12 e.w D α) :=
  and_congr_right' (and_congr_left' ⟨fun u => core_arithmetic_dvd_lem_168 (core_arithmetic_eq_of_prime_lem_62 combinatorics_graph_prop_lem_2 u) h, fun u => polynomial_rings_prop_of_abs_lem_30 l (core_arithmetic_dvd_lem_168 u (matrix_eq_lem_450 h))⟩)
variable {a a' : CoreArithmeticNs3552 e (3 * M)} (matrixDef_390 : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include matrixDef_390 m m'
theorem matrix_linear_prop_of_matrix_lem (o : Prop) [CommRing K] [Nontrivial K] (χ : CoreArithmeticNs1734.MatrixLinearNs100 e a a' →+* K) (h : ∀ f, (∀ α y ζ ζ' Γ', (o → IsDisjointExistsPred12 e.w D α) →
    CoreArithmeticNs1322 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → χ f = 0) : ∃ α₀, IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p α₀) κ ∧ ∃ (B : Type) (_ : CommRing B),
    ∃ ι ι' ω ζ k c, coreArithmeticDef_830 a a' (ArtinGaloisNs950 e.w D (3 * M) (2 * N) o α₀) B ι ι' ω ζ k c ∧ ∀ f, (∀ ev, SchemesCurvesNs922 k (ArtinGaloisNs950 e.w D (3 * M) (2 * N) o α₀) C
      (fun r => .X (.inl r)) (fun r => .X (.inr (.inl r))) ((p : CoreArithmeticNs1734.MatrixLinearNs100 e a a') ^ (2 * N) • 1) ((p : CoreArithmeticNs1734.MatrixLinearNs100 e a a') ^ k • polynomialRingsDef_1016 a a') ev →
        ev f = 0) → χ f = 0 := by
  obtain ⟨α₀, g⟩ : ∃ α₀, IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p α₀) κ := by_contra fun n =>
    one_ne_zero (χ.map_one.symm.trans (h 1 fun α _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim))
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.val_fld_2590.tg M matrixDef_390 a m a' m' (2 * N) o α₀
  refine ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, fun f u => h f fun α y x x' Γ v ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := matrix_iff_lem_116 (k := k) t
  refine u (polynomialRingsDef_930 e.ι x x' Γ) ⟨polynomial_rings_eq_lem_6506 .., α, (IsSubmoduleIffPred (det_lt_of_coprime_lem matrixDef_390) g).2 ⟨t1, t2, v⟩, x, x', y, E, E', c', funext fun r => (polynomial_rings_eq_lem_1006 ..).symm,
    funext fun r => (polynomial_rings_eq_lem_384 ..).symm, o, o', c1, ?_⟩
  rw [witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, prod_eq_lem_6, prod_eq_lem_6, matrix_eq_lem_2190, Matrix.mul_smul, Matrix.mul_one, c2]
theorem tac_step_34 (o : Prop) {ξ val_fld_48 Γ} (h : ∀ f, (∀ α y ζ ζ' Γ', (o → IsDisjointExistsPred12 e.w D α) → CoreArithmeticNs1322 e N a a' κ α y ζ ζ' Γ' →
    val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ val_fld_48 Γ f = 0) : ∃ α y, (o → IsDisjointExistsPred12 e.w D α) ∧ CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ := by
  obtain ⟨α₀, g, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := matrix_linear_prop_of_matrix_lem matrixDef_390 m m' o (polynomialRingsDef_930 e.ι ξ val_fld_48 Γ) h
  obtain ⟨-, α, u, x, x', y, E, E', c', h1, h2, o, o', h3, h4⟩ := polynomial_rings_prop_lem_800 T _ (polynomial_rings_eq_lem_6506 ..) h
  obtain rfl : x = ξ := RingHom.ext fun r => (congrFun h1 r).trans (polynomial_rings_eq_lem_1006 ..)
  obtain rfl : x' = val_fld_48 := RingHom.ext fun r => (congrFun h2 r).trans (polynomial_rings_eq_lem_384 ..)
  obtain ⟨t1, t2, v⟩ := (IsSubmoduleIffPred (det_lt_of_coprime_lem matrixDef_390) g).1 u
  rw [witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, prod_eq_lem_6, prod_eq_lem_6, matrix_eq_lem_2190, Matrix.mul_smul, Matrix.mul_one] at h4
  refine ⟨α, y, v, t1, t2, E, E', o, o', smul_right_injective _ (tensorLiouvilleDef_20 (K := ℂ) (p := p) k) ?_⟩
  beta_reduce
  rw [smul_comm, h3, ← Matrix.smul_mul, h4, Matrix.smul_mul]
theorem mvpoly_poly_exists_of_ideal_prime_lem (K : Type) [Field K] [CharZero K] (j : e.W →+* K) (x x' Γ) (h : MatrixLinearNs4 e N a a' κ j x x' Γ) :
    (∀ i, IsAlgebraic x.range (x' (a'.t i))) ∧ (∀ i i', IsAlgebraic x.range (Γ i i')) ∧ ∀ i f (O : ValuationSubring K), CoreArithmeticNs3762.SchemesCurvesNs6 a' i f →
      (∀ r, x r ∈ O) → ∃ T ∈ 𝒞.𝒯 3, ∀ l ∈ T, x' (f l) ≠ 0 ∧ ∀ l', x' (f l') / x' (f l) ∈ O := by
  let i := algebraMap K (AlgebraicClosure K)
  obtain ⟨α₀, -, B, _, ι, ι', ω, ζ, k, c, T, h⟩ := matrix_linear_prop_of_matrix_lem matrixDef_390 m m' False (polynomialRingsDef_930 j x x' Γ)
    fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim
  obtain ⟨-, z, -, -, h1, h2, h3⟩ := polynomial_rings_eq_lem_1218 T (i.comp (polynomialRingsDef_930 j x x' Γ)) fun f u => (congrArg i (h f u)).trans i.map_zero
  have h1 : z.comp ι = i.comp x := RingHom.ext fun r => (h1 r).trans (congrArg i (polynomial_rings_eq_lem_1006 ..))
  have h2 : ∀ r, z (ι' r) = i (x' r) := fun r => (h2 r).trans (congrArg i (polynomial_rings_eq_lem_384 ..))
  rw [witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, prod_eq_lem_6, RingHom.coe_comp, ← Matrix.map_map, matrix_eq_lem_2190, Matrix.mul_smul, Matrix.mul_one] at h3
  refine ⟨fun l => schemes_curves_prop_of_inj_lem_14 i x (a := 1) (b := 1) (h1 ▸ (T.alg _ (.inl ⟨l, rfl⟩)).2 _ z) (by simp) (by simp [h2]), fun l l' =>
    schemes_curves_prop_of_inj_lem_14 i x (a := p ^ k) (b := p ^ (2 * N)) (h1 ▸ (T.alg _ (.inr ⟨l, l', rfl⟩)).2 _ z) (by simpa using fun h => (combinatorics_graph_prop_lem_2.ne_zero h).elim)
      (by simpa using (congrFun₂ h3 l l').symm), fun l f O co u => ?_⟩
  obtain ⟨O', hO⟩ := norm_iff_lem i O
  obtain ⟨S, s, t⟩ := T.IsMvpolyPolyCardExistsPred10 l f co _ O' z fun r => (RingHom.congr_fun h1 r).symm ▸ (hO _).2 (u r)
  exact ⟨S, s, fun r v => ⟨fun n => (t r v).1 (by rw [h2, n, map_zero]), fun r' => (hO _).1 (by simpa [h2] using (t r v).2 r')⟩⟩
omit matrixDef_390 m m' in
theorem polynomial_rings_eq_lem_148 : IsMatrixLinearExistsPred500 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ matrixDef_390 _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := tac_step_34 matrixDef_390 m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := tac_step_34 matrixDef_390 m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    mvpoly_poly_exists_of_ideal_prime_lem matrixDef_390 m m'⟩⟩

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
