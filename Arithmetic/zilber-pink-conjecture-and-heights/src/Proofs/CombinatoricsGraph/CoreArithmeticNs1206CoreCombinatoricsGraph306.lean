import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
open Matrix

section PolynomialRingsLemmasNs
variable {W : Type} [CommRing W]
open Polynomial
def combinatoricsGraphDef_306 (W : Type) [CommRing W] : W[X] →+* MvPowerSeries (Fin 1) W := eval₂RingHom MvPowerSeries.C (MvPowerSeries.X 0)
theorem combinatorics_graph_eq_lem_2276 (a : W) : combinatoricsGraphDef_306 W (C a) = MvPowerSeries.C a := eval₂_C _ _
theorem combinatorics_graph_eq_lem_3598 : combinatoricsGraphDef_306 W X = MvPowerSeries.X 0 := eval₂_X _ _
theorem sumDef_8 (s : Fin 1 →₀ ℕ) : s = Finsupp.single 0 (s 0) := Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
theorem poly_coeff_abs_eq_lem (q : W[X]) (s : Fin 1 →₀ ℕ) : MvPowerSeries.coeff s (combinatoricsGraphDef_306 W q) = q.coeff (s 0) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, coeff_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, combinatorics_graph_eq_lem_2276, combinatorics_graph_eq_lem_3598, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, coeff_C_mul,
      coeff_X_pow]
    congr 2
    exact propext ⟨fun e => by rw [e, Finsupp.single_eq_same], fun e => e ▸ sumDef_8 s⟩
theorem poly_eq_lem_216 : MvPowerSeries.constantCoeff.comp (combinatoricsGraphDef_306 W) = evalRingHom 0 := Polynomial.ringHom_ext (by simp [combinatorics_graph_eq_lem_2276]) (by simp [combinatorics_graph_eq_lem_3598])
def mvpolyPolyIdealDef_138 (p : ℕ) (σ : W →+* W) : W[X] →+* W[X] := eval₂RingHom (C.comp σ) (X ^ p)
theorem poly_nat_deg_le_lem_12 (p : ℕ) (σ : W →+* W) (q : W[X]) : (mvpolyPolyIdealDef_138 p σ q).natDegree ≤ q.natDegree * p := by
  rw [show mvpolyPolyIdealDef_138 p σ = (expand W p : W[X] →+* W[X]).comp (mapRingHom σ) from Polynomial.ringHom_ext (by simp [mvpolyPolyIdealDef_138]) (by simp [mvpolyPolyIdealDef_138])]
  exact (natDegree_expand p _).trans_le (Nat.mul_le_mul_right _ natDegree_map_le)
theorem mvpoly_poly_le_lem_338 (p : ℕ) (σ : W →+* W) : (evalRingHom 1).comp (mvpolyPolyIdealDef_138 p σ) = σ.comp (evalRingHom 1) :=
  Polynomial.ringHom_ext (by simp [mvpolyPolyIdealDef_138]) (by simp [mvpolyPolyIdealDef_138])
theorem combinatorics_graph_eq_lem_442 {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (x : ∀ i, φ (.X i) = .X i ^ p) (c : ∀ a, φ (.C a) = .C (σ a)) : φ.comp (combinatoricsGraphDef_306 W) = (combinatoricsGraphDef_306 W).comp (mvpolyPolyIdealDef_138 p σ) :=
  Polynomial.ringHom_ext (by simp [mvpolyPolyIdealDef_138, combinatorics_graph_eq_lem_2276, c]) (by simp [mvpolyPolyIdealDef_138, combinatorics_graph_eq_lem_3598, x])
theorem coeff_exists_lem_40 {a : W} {f : MvPowerSeries (Fin 1) W} : .C a ∣ f ↔ ∀ j, a ∣ MvPowerSeries.coeff (Finsupp.single 0 j) f := by
  refine ⟨fun ⟨g, e⟩ j => ⟨_, by rw [e, MvPowerSeries.coeff_C_mul]⟩, fun h => ?_⟩
  choose g e using h
  exact ⟨fun s => g (s 0), MvPowerSeries.ext fun s => ((congrArg (MvPowerSeries.coeff · f) (sumDef_8 s)).trans (e _)).trans
    (MvPowerSeries.coeff_C_mul s (fun s => g (s 0)) a).symm⟩
theorem combinatorics_graph_dvd_lem_2 {a : W} {q : W[X]} (h : .C a ∣ combinatoricsGraphDef_306 W q) : a ∣ q.eval 1 := by
  obtain ⟨g, rfl⟩ := (C_dvd_iff_dvd_coeff a q).2 fun j => by simpa [poly_coeff_abs_eq_lem] using coeff_exists_lem_40.1 h j
  simp
def PolynomialRingsNs64 (d : ℕ) (f : MvPowerSeries (Fin 1) W) : Prop := ∃ q : W[X], q.natDegree ≤ d ∧ combinatoricsGraphDef_306 W q = f
variable {d d' : ℕ} {f g : MvPowerSeries (Fin 1) W}
theorem finrank_le_lem_238 : PolynomialRingsNs64 d f ↔ ∀ s : Fin 1 →₀ ℕ, d < s 0 → MvPowerSeries.coeff s f = 0 := by
  refine ⟨fun ⟨q, a, e⟩ s h => by rw [← e, poly_coeff_abs_eq_lem, coeff_eq_zero_of_natDegree_lt (a.trans_lt h)], fun h =>
    ⟨∑ j ∈ Finset.range (d + 1), monomial j (MvPowerSeries.coeff (Finsupp.single 0 j) f), natDegree_sum_le_of_forall_le _ _ fun j a =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 a)), MvPowerSeries.ext fun s => ?_⟩⟩
  simp only [poly_coeff_abs_eq_lem, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with a
  · rw [← sumDef_8]
  · exact (h s (by omega)).symm
theorem PolynomialRingsNs64.mono (a : PolynomialRingsNs64 d f) (h : d ≤ d') : PolynomialRingsNs64 d' f := a.imp fun _ b => ⟨b.1.trans h, b.2⟩
theorem mvpoly_poly_tot_deg_le_lem_164 (a : W) : PolynomialRingsNs64 d (.C a : MvPowerSeries (Fin 1) W) := ⟨C a, by simp, combinatorics_graph_eq_lem_2276 a⟩
theorem matrix_linear_eq_lem_3384 (a : ℤ) : PolynomialRingsNs64 d (a : MvPowerSeries (Fin 1) W) := ⟨a, by simp, map_intCast _ a⟩
theorem PolynomialRingsNs64.add (a : PolynomialRingsNs64 d f) (b : PolynomialRingsNs64 d g) : PolynomialRingsNs64 d (f + g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q + q', natDegree_add_le_of_degree_le a b, by rw [map_add, e, e']⟩
theorem PolynomialRingsNs64.mul (a : PolynomialRingsNs64 d f) (b : PolynomialRingsNs64 d' g) : PolynomialRingsNs64 (d + d') (f * g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q * q', natDegree_mul_le_of_le a b, by rw [map_mul, e, e']⟩
theorem sum_prod_mem_lem_134 {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, PolynomialRingsNs64 d (u i)) : PolynomialRingsNs64 d (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => PolynomialRingsNs64.add) (by simpa using matrix_linear_eq_lem_3384 0) fun i _ => h i
theorem sum_prod_mem_lem_208 {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, PolynomialRingsNs64 d (u i)) : PolynomialRingsNs64 (s.card * d) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_3384 1
  | insert i s a ih => rw [Finset.prod_insert a, Finset.card_insert_of_notMem a, add_comm, add_mul, one_mul]; exact (h i).mul ih
theorem PolynomialRingsNs64.matrix_linear_exists_lem {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (e : φ.comp (combinatoricsGraphDef_306 W) = (combinatoricsGraphDef_306 W).comp (mvpolyPolyIdealDef_138 p σ)) (a : PolynomialRingsNs64 d f) (N : ℕ) : PolynomialRingsNs64 (d * p ^ N) ((φ ^ N) f) := by
  induction N with
  | zero => simpa using a
  | succ N ih =>
    obtain ⟨q, b, c⟩ := ih
    exact ⟨mvpolyPolyIdealDef_138 p σ q, (poly_nat_deg_le_lem_12 p σ q).trans (by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ b), by
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ← c]; exact (RingHom.congr_fun e q).symm⟩
variable {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin 1) W)}
theorem zmod_eq_lem_358 (a : ∀ i j, PolynomialRingsNs64 d (M i j)) (b : ∀ i j, PolynomialRingsNs64 d' (M' i j)) (i j) : PolynomialRingsNs64 (d + d') ((M * M') i j) :=
  sum_prod_mem_lem_134 Finset.univ fun k => (a i k).mul (b k j)
theorem det_tot_deg_le_of_mvpoly_poly_lem_2 (a : ∀ i j, PolynomialRingsNs64 d (M i j)) : PolynomialRingsNs64 (n * d) M.det := by
  rw [det_apply']
  exact sum_prod_mem_lem_134 _ fun σ => by simpa using (matrix_linear_eq_lem_3384 (d := 0) _).mul (sum_prod_mem_lem_208 Finset.univ fun i => a (σ i) i)
theorem nat_deg_iff_lem_10 (a : ∀ i j, PolynomialRingsNs64 d (M i j)) (i j) : PolynomialRingsNs64 (n * d) (M.adjugate i j) := by
  rw [adjugate_apply]
  refine det_tot_deg_le_of_mvpoly_poly_lem_2 fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using matrix_linear_eq_lem_3384 1, by simpa using matrix_linear_eq_lem_3384 0, a u v]
theorem matrix_det_coeff_iff_lem {q : W[X]} : PolynomialRingsNs64 d (combinatoricsGraphDef_306 W q) ↔ q.natDegree ≤ d := ⟨fun h => natDegree_le_iff_coeff_eq_zero.2 fun j a => by
  simpa [poly_coeff_abs_eq_lem] using finrank_le_lem_238.1 h (Finsupp.single 0 j) (by simpa using a), fun h => ⟨q, h, rfl⟩⟩
end PolynomialRingsLemmasNs

theorem MatrixLinearStruct286 {k : Type} [Field k] {n : ℕ} (S : Fin n → Prop) [DecidablePred S] {d : Fin n → k} {P g κ κ' : Matrix (Fin n) (Fin n) k}
    (hP : P = diagonal fun i => if S i then 1 else 0) (hg : IsUnit g.det) (h : IsUnit κ.det) (h' : IsUnit κ'.det)
    (z : ∀ i j, κ' i j = 0 → κ i j = 0) (e : P * g * κ = κ' * diagonal d) :
    IsUnit ((P * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have a : ∀ i, ¬ S i → ∀ j, (κ * diagonal d⁻¹ * κ'⁻¹ : Matrix _ _ k) i j = 0 := fun i s j => (mul_apply ..).trans <| Finset.sum_eq_zero fun c _ => by
    have := congrFun₂ e i c
    rw [mul_assoc, hP, diagonal_mul, ite_eq_right s, zero_mul, mul_diagonal, eq_comm, mul_eq_zero] at this
    rw [mul_diagonal]
    rcases this with t | t
    · rw [z _ _ t, zero_mul, zero_mul]
    · rw [Pi.inv_apply, t, _root_.inv_zero, mul_zero, zero_mul]
  have b : P * g * (κ * diagonal d⁻¹ * κ'⁻¹) * P = P := by
    have : diagonal d * diagonal d⁻¹ * diagonal d = diagonal d := by
      simp only [diagonal_mul_diagonal]; congr; ext i; exact mul_inv_mul_cancel _
    rw [← mul_nonsing_inv_cancel_right (g * κ) (_ * P) (det_mul g κ ▸ hg.mul h), mul_assoc _ P, ← mul_assoc P, ← mul_assoc (P * g),
      ← mul_assoc (P * g), e, mul_assoc _ κ'⁻¹, nonsing_inv_mul_cancel_left _ _ h', mul_assoc κ', mul_assoc κ', this, ← e, mul_assoc P,
      mul_nonsing_inv_cancel_right _ _ (det_mul g κ ▸ hg.mul h)]
  refine isUnit_det_of_right_inverse (B := (κ * diagonal d⁻¹ * κ'⁻¹).submatrix (fun i : {i // S i} => i.1) fun i => i.1) (Matrix.ext fun i j => ?_)
  have c := congrFun₂ b i j
  generalize κ * diagonal d⁻¹ * κ'⁻¹ = M at a c
  generalize P * g = G at c
  rw [hP, mul_diagonal, ite_eq_left j.2, mul_one, mul_apply, ← Fintype.sum_subtype_add_sum_subtype S,
    Finset.sum_eq_zero (f := fun i : {i // ¬ S i} => _) fun b _ => by rw [a _ b.2, mul_zero], add_zero] at c
  refine c.trans ?_
  by_cases q : i = j
  · subst q; simp [i.2]
  · rw [one_apply_ne q, diagonal_apply_ne _ (Subtype.val_injective.ne q)]
theorem det_eq_of_matrix_lem_42 {W K : Type} [CommRing W] [IsLocalRing W] [CommRing K] {ι : W →+* K} (hι : Function.Injective ι) (σ : W →+* W) {n : ℕ}
    (S : Fin n → Prop) [DecidablePred S] {u : Fin n → W} {d : Fin n → K} {g κ : Matrix (Fin n) (Fin n) W} (u1 : ∀ i, S i → u i = 1)
    (u0 : ∀ i, ¬ S i → ¬ IsUnit (u i)) (hg : IsUnit g.det) (h : IsUnit κ.det)
    (e : (diagonal u * g * κ).map ι = (κ.map σ).map ι * diagonal d) :
    IsUnit ((diagonal u * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have h' : IsUnit (κ.map σ).det := σ.map_det κ ▸ h.map σ
  have D : ((κ.map σ)⁻¹ * (diagonal u * g * κ)).IsDiag := fun i j q => hι (by
    rw [← map_apply (f := ι), Matrix.map_mul, e, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ h', Matrix.map_one _ (map_zero ι) (map_one ι),
      one_mul, diagonal_apply_ne _ q, map_zero])
  let ρ := IsLocalRing.residue W
  have E := congrArg (·.map ρ) (mul_nonsing_inv_cancel_left _ (diagonal u * g * κ) h').symm
  rw [← D.diagonal_diag] at E
  simp only [Matrix.map_mul, diagonal_map (map_zero ρ)] at E
  refine isUnit_of_map_unit ρ _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, diagonal_map (map_zero ρ)]
  refine MatrixLinearStruct286 S (congrArg _ (funext fun i => ?_)) (ρ.map_det g ▸ hg.map ρ) (ρ.map_det κ ▸ h.map ρ) (ρ.map_det (κ.map σ) ▸ h'.map ρ) (fun i j z => ?_) E
  · split_ifs with s
    · rw [u1 i s, map_one]
    · exact (IsLocalRing.residue_eq_zero_iff _).2 (u0 i s)
  · exact (IsLocalRing.residue_eq_zero_iff _).2 fun t => (IsLocalRing.residue_eq_zero_iff _).1 z (t.map σ)

theorem combinatorics_graph_eq_lem_20 {G P : Type} [Group G] [Group P] (c : G →* P) (e0 e1 : P →* G) (h0 : ∀ x, e0 (c x) = x) (h1 : ∀ x, e1 (c x) = x)
    (K T : Subgroup G) (L : Subgroup P) (IsTensorLiouvilleLePred : ∀ x ∈ K, c x ∈ L) (eL : ∀ x ∈ L, e1 x ∈ K) (σ : G →* G) (submoduleMatrixSubmoduleDef : ∀ x, σ x ∈ K ↔ x ∈ K)
    (h_step_hyp_38604 : ∀ x ∈ T, σ x ∈ T) {μ ν μ' η g g' k₁ k₂ k₀ k j : G} {U V : P} (s : σ μ = μ ∧ σ ν = ν ∧ σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : g ∈ K ∧ k₁ ∈ K ∧ k₂ ∈ K) (m₀ : k₀ ∈ K ∧ ν⁻¹ * k₀ * ν ∈ K) (mk : k ∈ K ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ K)
    (matrix_linear_mem_of_norm_lem_8 : j ∈ K ∧ ν⁻¹ * j * ν ∈ K) (mU : U ∈ L ∧ (c ν)⁻¹ * U * c ν ∈ L) (matrix_linear_iff_lem_784 : V ∈ L ∧ (c (ν * μ'))⁻¹ * V * c (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ e1 U ∈ T ∧ e1 V ∈ T) (PolynomialRingsNs1206 : η = k₁ * ν * k₂) (CoreArithmeticNs3744 : η⁻¹ * (g⁻¹ * μ) * σ η = g'⁻¹ * μ)
    (E2 : k₁⁻¹ * (g⁻¹ * μ) * σ k₁ = k₀ * σ k * μ' * σ j) (IsArtinGaloisEqPred1428 : e0 U = (j * k₀)⁻¹) (matrix_linear_eq_zero_lem_172 : e0 V = k) :
    ∃ α ∈ L, ∃ β ∈ L, ∃ α' ∈ L, ∃ β' ∈ L, e0 α = 1 ∧ e0 β = 1 ∧ α' = (c η)⁻¹ * α * c η ∧ β' = (c (μ * η))⁻¹ * β * c (μ * η) ∧
      (∃ a b, α = c a * U * c b) ∧ (∃ a b, β = c a * V * c b) ∧ (∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * ((σ (e1 β))⁻¹ * g * e1 α) * κ = σ κ * D) ∧
      ∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * (g' * e1 α' * (e1 β')⁻¹) * κ = σ κ * D := by
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := s
  have eg : g = μ * σ k₁ * (k₀ * σ k * μ' * σ j)⁻¹ * k₁⁻¹ := by rw [← E2]; group
  have h_step_hyp_1498 : g' = μ * (η⁻¹ * (g⁻¹ * μ) * σ η)⁻¹ := by rw [CoreArithmeticNs3744]; group
  have y : μ * k₁ * j⁻¹ * μ'⁻¹ ∈ K := (submoduleMatrixSubmoduleDef _).1 (by
    convert mul_mem (mul_mem (mul_mem m.1 m.2.1) m₀.1) ((submoduleMatrixSubmoduleDef k).2 mk.1) using 1
    simp only [map_mul, map_inv, s1, witt_subspace_eq_lem_2272, eg]; group)
  have b' : (c (μ * η))⁻¹ * (c (μ * k₁ * j⁻¹ * μ'⁻¹ * k⁻¹) * V * c (μ * k₁ * j⁻¹ * μ'⁻¹)⁻¹) * c (μ * η) ∈ L := by
    convert mul_mem (mul_mem (IsTensorLiouvilleLePred _ (mul_mem (inv_mem (mul_mem matrix_linear_mem_of_norm_lem_8.2 m.2.2)) (inv_mem mk.2))) matrix_linear_iff_lem_784.2) (IsTensorLiouvilleLePred _ (mul_mem matrix_linear_mem_of_norm_lem_8.2 m.2.2)) using 1
    simp only [← cm, PolynomialRingsNs1206, map_mul, map_inv]; group
  have D := mul_mem (mul_mem (inv_mem t.2.1) (inv_mem (h_step_hyp_38604 _ t.2.2.2))) t.2.2.1
  refine ⟨c (k₁ * k₀) * U * c (j * k₁⁻¹), mul_mem (mul_mem (IsTensorLiouvilleLePred _ (mul_mem m.2.1 m₀.1)) mU.1) (IsTensorLiouvilleLePred _ (mul_mem matrix_linear_mem_of_norm_lem_8.1 (inv_mem m.2.1))), _,
    mul_mem (mul_mem (IsTensorLiouvilleLePred _ (mul_mem y (inv_mem mk.1))) matrix_linear_iff_lem_784.1) (IsTensorLiouvilleLePred _ (inv_mem y)), _, ?_, _, b', ?_, ?_, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩,
    ⟨_, mul_mem m.2.1 (inv_mem matrix_linear_mem_of_norm_lem_8.1), _, D, ?_⟩, _, mul_mem (eL _ b') (inv_mem (mul_mem matrix_linear_mem_of_norm_lem_8.2 m.2.2)), _,
    mul_mem (mul_mem (inv_mem t.1) D) t.1, ?_⟩
  · convert mul_mem (mul_mem (IsTensorLiouvilleLePred _ (mul_mem (inv_mem m.2.2) m₀.2)) mU.2) (IsTensorLiouvilleLePred _ (mul_mem matrix_linear_mem_of_norm_lem_8.2 m.2.2)) using 1
    simp only [PolynomialRingsNs1206, map_mul, map_inv]; group
  · simp only [map_mul, map_inv, h0, IsArtinGaloisEqPred1428]; group
  · simp only [map_mul, map_inv, h0, matrix_linear_eq_zero_lem_172]; group
  · simp only [map_mul, map_inv, h1, s1, witt_subspace_eq_lem_2272, eg]; group
  · simp only [map_mul, map_inv, h1, s1, s2, witt_subspace_eq_lem_2272, h_step_hyp_1498, eg, PolynomialRingsNs1206]; group

section Core
open Polynomial
variable {n : ℕ} {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
abbrev MatrixLinearNs2886 (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
def matrix_linear_le_lem_562 (f : R →+* S) : (MatrixLinearNs2886 n R)ˣ →* (MatrixLinearNs2886 n S)ˣ := Units.map f.mapMatrix.toMonoidHom
theorem combinatorics_graph_eq_lem_1978 (f : R →+* S) (x : (MatrixLinearNs2886 n R)ˣ) : (matrix_linear_le_lem_562 f x).1 = x.1.map f := rfl
theorem complexAnalyticDef_6 {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : MatrixLinearNs2886 n R) :
    (x.map f).map g = (x.map f').map g' := Matrix.ext fun i j => RingHom.congr_fun e (x i j)
theorem combinatorics_graph_eq_lem_4600 {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : (MatrixLinearNs2886 n R)ˣ) :
    matrix_linear_le_lem_562 g (matrix_linear_le_lem_562 f x) = matrix_linear_le_lem_562 g' (matrix_linear_le_lem_562 f' x) := Units.ext (complexAnalyticDef_6 e x.1)
theorem matrix_eq_lem_2378 (a : R) (x : (MatrixLinearNs2886 n R)ˣ) : matrix_linear_le_lem_562 (evalRingHom a) (matrix_linear_le_lem_562 C x) = x := Units.ext (Matrix.ext fun _ _ => eval_C)
theorem convex_measure_eq_of_nat_deg_lem (ι : R →+* S) (a : R) : (evalRingHom (ι a)).comp (mapRingHom ι) = ι.comp (evalRingHom a) :=
  Polynomial.ringHom_ext (by simp) (by simp)
theorem matrix_sum_eq_lem_194 (f : R →+* S) (a : R) (x : MatrixLinearNs2886 n R) : (a • x).map f = f a • x.map f := Matrix.ext fun _ _ => map_mul f _ _
def CoreArithmeticNs3762 (d : ℕ) (x : MatrixLinearNs2886 n R[X]) : Prop := ∀ i j, (x i j).natDegree ≤ d
theorem CoreArithmeticNs3762.matrix_linear_le_lem_12 {d} {x : MatrixLinearNs2886 n R[X]} (a : CoreArithmeticNs3762 d x) (i j) : PolynomialRingsNs64 d (x.map (combinatoricsGraphDef_306 R) i j) := matrix_det_coeff_iff_lem.2 (a i j)
theorem CoreArithmeticNs3762.mul {d d'} {x y : MatrixLinearNs2886 n R[X]} (a : CoreArithmeticNs3762 d x) (b : CoreArithmeticNs3762 d' y) : CoreArithmeticNs3762 (d + d') (x * y) := fun i j =>
  matrix_det_coeff_iff_lem.1 (congrFun₂ (Matrix.map_mul (L := x) (M := y) (f := combinatoricsGraphDef_306 R)) i j ▸ zmod_eq_lem_358 a.matrix_linear_le_lem_12 b.matrix_linear_le_lem_12 i j :)
theorem nat_deg_eq_lem_52 (x : MatrixLinearNs2886 n R) : CoreArithmeticNs3762 0 (x.map C) := fun _ _ => (natDegree_C _).le
theorem CoreArithmeticNs3762.mvpoly_poly_eq_lem_10 {d} {x : (MatrixLinearNs2886 n R[X])ˣ} (h : CoreArithmeticNs3762 d x.1) (a b : (MatrixLinearNs2886 n R)ˣ) : CoreArithmeticNs3762 d (matrix_linear_le_lem_562 C a * x * matrix_linear_le_lem_562 C b).1 := by
  simpa [combinatorics_graph_eq_lem_1978] using ((nat_deg_eq_lem_52 a.1).mul h).mul (nat_deg_eq_lem_52 b.1)
theorem CoreArithmeticNs3762.core_arithmetic_eq_lem_90 [IsDomain R] {d} {x : (MatrixLinearNs2886 n R[X])ˣ} (h : CoreArithmeticNs3762 d x.1) : CoreArithmeticNs3762 (n * d) x⁻¹.1 := fun i j => by
  obtain ⟨r, -, e⟩ := Polynomial.isUnit_iff.1 (isUnits_det_units x).ringInverse
  rw [coe_units_inv, inv_def, Matrix.smul_apply, ← e]
  exact (natDegree_C_mul_le _ _).trans (matrix_det_coeff_iff_lem.1 (congrFun₂ ((combinatoricsGraphDef_306 R).map_adjugate x.1) i j ▸ nat_deg_iff_lem_10 h.matrix_linear_le_lem_12 i j :))
theorem CoreArithmeticNs3762.convexMeasureDef_16 {ι : R →+* S} (hι : Function.Injective ι) {d} {x : (MatrixLinearNs2886 n R[X])ˣ} (h : CoreArithmeticNs3762 d (matrix_linear_le_lem_562 (mapRingHom ι) x).1) : CoreArithmeticNs3762 d x.1 :=
  fun i j => (natDegree_map_eq_of_injective hι _).ge.trans (h i j)

variable {W K : Type} [CommRing W] [Field K] {ι : W →+* K} (hι : Function.Injective ι)
include hι
theorem has_deriv_eq_lem_108 {a : (MatrixLinearNs2886 n W[X])ˣ} (h : matrix_linear_le_lem_562 (evalRingHom 0) (matrix_linear_le_lem_562 (mapRingHom ι) a) = 1) :
    (a.1.map (combinatoricsGraphDef_306 W)).map MvPowerSeries.constantCoeff = 1 := Matrix.map_injective hι (by
  have := congrArg Units.val ((combinatorics_graph_eq_lem_4600 (convex_measure_eq_of_nat_deg_lem ι 0) a).symm.trans (map_zero ι ▸ h))
  rw [← poly_eq_lem_216] at this
  exact this.trans (Matrix.map_one _ (map_zero ι) (map_one ι)).symm)
theorem val_exists_lem_92 {a a' : (MatrixLinearNs2886 n W[X])ˣ} {ξ : (MatrixLinearNs2886 n K)ˣ} {x : MatrixLinearNs2886 n W} {s : K} (e : x.map ι = s • ξ⁻¹.1)
    (h : matrix_linear_le_lem_562 (mapRingHom ι) a' = (matrix_linear_le_lem_562 C ξ)⁻¹ * matrix_linear_le_lem_562 (mapRingHom ι) a * matrix_linear_le_lem_562 C ξ) :
    a'.1.map (combinatoricsGraphDef_306 W) * x.map MvPowerSeries.C = x.map MvPowerSeries.C * a.1.map (combinatoricsGraphDef_306 W) := by
  have : a'.1 * x.map C = x.map C * a.1 := Matrix.map_injective (f := mapRingHom ι) (Polynomial.map_injective ι hι) (by
    have h := congrArg Units.val (mul_inv_eq_iff_eq_mul.2 h)
    rw [← map_inv] at h
    simp only [Matrix.map_mul]
    rw [complexAnalyticDef_6 (f' := ι) (g' := C) (RingHom.ext fun _ => map_C ι), e, matrix_sum_eq_lem_194, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ h)
  simpa only [Matrix.map_mul, Matrix.map_map, Function.comp_def, combinatorics_graph_eq_lem_2276] using congrArg (·.map (combinatoricsGraphDef_306 W)) this
variable [IsLocalRing W] {σ₀ : W →+* W} {σ : K →+* K} (hσ : σ.comp ι = ι.comp σ₀) {p : ℕ} (hp : ¬ IsUnit (p : W))
  (Q : Fin n → Prop) [DecidablePred Q] {u : Fin n → W} (u1 : ∀ i, Q i → u i = 1) (u0 : ∀ i, ¬ Q i → ¬ IsUnit (u i))
  {μ : (MatrixLinearNs2886 n K)ˣ} (hμ : (diagonal u).map ι = (p : K) • μ⁻¹.1)
include hσ hp u1 u0 hμ
theorem mvpoly_poly_lin_indep_le_lem {x : (MatrixLinearNs2886 n W[X])ˣ} {κ : (MatrixLinearNs2886 n W)ˣ} {D : (MatrixLinearNs2886 n K)ˣ} (hD : ∃ d, D.1 = diagonal d)
    (e : μ⁻¹ * matrix_linear_le_lem_562 ι (matrix_linear_le_lem_562 (evalRingHom 1) x) * matrix_linear_le_lem_562 ι κ = matrix_linear_le_lem_562 σ (matrix_linear_le_lem_562 ι κ) * D) : ¬ (p : MvPowerSeries (Fin 1) W) ∣
      (((diagonal u).map MvPowerSeries.C * x.1.map (combinatoricsGraphDef_306 W) : MatrixLinearNs2886 n _).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det := fun h => by
  obtain ⟨d, hD⟩ := hD
  refine hp (isUnit_of_dvd_unit ?_ (det_eq_of_matrix_lem_42 hι σ₀ Q (d := (p : K) • d) u1 u0 (isUnits_det_units (matrix_linear_le_lem_562 (evalRingHom 1) x)) (isUnits_det_units κ) ?_))
  · have := combinatorics_graph_dvd_lem_2 (a := (p : W)) (q := (((diagonal u).map C * x.1).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) (by
      simpa only [map_natCast, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, Matrix.map_map, Function.comp_def,
        combinatorics_graph_eq_lem_2276] using h)
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul] at this
    convert this using 4
    exacts [Matrix.ext fun _ _ => eval_C.symm, rfl]
  · rw [Matrix.map_mul, Matrix.map_mul, hμ, diagonal_smul, ← hD, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← complexAnalyticDef_6 hσ]
    exact congrArg (fun z : (MatrixLinearNs2886 n K)ˣ => (p : K) • z.1) e
theorem matrix_linear_prop_of_matrix_lem {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (hφ : φ.comp (combinatoricsGraphDef_306 W) = (combinatoricsGraphDef_306 W).comp (mvpolyPolyIdealDef_138 p σ₀))
    (𝒜 : MatrixLinearNs2886 n (MvPowerSeries (Fin 1) W) → Prop) (𝒦 T : Subgroup (MatrixLinearNs2886 n K)ˣ) (L : Subgroup (MatrixLinearNs2886 n K[X])ˣ)
    (h_step_hyp_62784 : ∀ x ∈ 𝒦, ∃ y, matrix_linear_le_lem_562 ι y = x) (lL : ∀ x ∈ L, ∃ y, 𝒜 (y.1.map (combinatoricsGraphDef_306 W)) ∧ matrix_linear_le_lem_562 (mapRingHom ι) y = x) (h_le_hyp_13528 : ∀ x ∈ T, ∃ d, x.1 = diagonal d)
    (IsTensorLiouvilleLePred : ∀ x ∈ 𝒦, matrix_linear_le_lem_562 C x ∈ L) (eL : ∀ x ∈ L, matrix_linear_le_lem_562 (evalRingHom 1) x ∈ 𝒦) (submoduleMatrixSubmoduleDef : ∀ x, matrix_linear_le_lem_562 σ x ∈ 𝒦 ↔ x ∈ 𝒦) (h_step_hyp_38604 : ∀ x ∈ T, matrix_linear_le_lem_562 σ x ∈ T)
    {ν μ' η k₁ k₂ k₀ k j : (MatrixLinearNs2886 n K)ˣ} {g g' : (MatrixLinearNs2886 n W)ˣ} {U V : (MatrixLinearNs2886 n K[X])ˣ} {γ : MatrixLinearNs2886 n W} {z : K} {c : ℕ} (hγ : γ.map ι = z • η⁻¹.1)
    (s : matrix_linear_le_lem_562 σ μ = μ ∧ matrix_linear_le_lem_562 σ ν = ν ∧ matrix_linear_le_lem_562 σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : matrix_linear_le_lem_562 ι g ∈ 𝒦 ∧ k₁ ∈ 𝒦 ∧ k₂ ∈ 𝒦) (m₀ : k₀ ∈ 𝒦 ∧ ν⁻¹ * k₀ * ν ∈ 𝒦) (mk : k ∈ 𝒦 ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ 𝒦)
    (matrix_linear_mem_of_norm_lem_8 : j ∈ 𝒦 ∧ ν⁻¹ * j * ν ∈ 𝒦) (mU : U ∈ L ∧ (matrix_linear_le_lem_562 C ν)⁻¹ * U * matrix_linear_le_lem_562 C ν ∈ L) (matrix_linear_iff_lem_784 : V ∈ L ∧ (matrix_linear_le_lem_562 C (ν * μ'))⁻¹ * V * matrix_linear_le_lem_562 C (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ matrix_linear_le_lem_562 (evalRingHom 1) U ∈ T ∧ matrix_linear_le_lem_562 (evalRingHom 1) V ∈ T) (PolynomialRingsNs1206 : η = k₁ * ν * k₂)
    (CoreArithmeticNs3744 : η⁻¹ * ((matrix_linear_le_lem_562 ι g)⁻¹ * μ) * matrix_linear_le_lem_562 σ η = (matrix_linear_le_lem_562 ι g')⁻¹ * μ) (E2 : k₁⁻¹ * ((matrix_linear_le_lem_562 ι g)⁻¹ * μ) * matrix_linear_le_lem_562 σ k₁ = k₀ * matrix_linear_le_lem_562 σ k * μ' * matrix_linear_le_lem_562 σ j)
    (IsArtinGaloisEqPred1428 : matrix_linear_le_lem_562 (evalRingHom 0) U = (j * k₀)⁻¹) (matrix_linear_eq_zero_lem_172 : matrix_linear_le_lem_562 (evalRingHom 0) V = k) (matrix_linear_eq_lem_1834 : CoreArithmeticNs3762 c U.1) (IsMvpolyPolyDerivEqPred2 : CoreArithmeticNs3762 c V.1)
    {Δ : MatrixLinearNs2886 n (MvPowerSeries (Fin 1) W)} (hΔ : (diagonal u).map MvPowerSeries.C = Δ) :
    ∃ α α' β β' G G' : MatrixLinearNs2886 n (MvPowerSeries (Fin 1) W), (∀ x ∈ ({α, α', β, β'} : Set _), 𝒜 x ∧ x.map MvPowerSeries.constantCoeff = 1) ∧
      α' * γ.map MvPowerSeries.C = γ.map MvPowerSeries.C * α ∧ β' * (γ.map MvPowerSeries.C * Δ) = γ.map MvPowerSeries.C * Δ * β ∧
      G = Δ * ((β.map φ)⁻¹ * g.1.map MvPowerSeries.C * α) ∧ G' * β' = (diagonal u * g'.1).map MvPowerSeries.C * α' ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G'.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (∀ i j, PolynomialRingsNs64 (n * c * p + c) (G i j)) ∧ ∀ i j, PolynomialRingsNs64 c ((β' * γ.map MvPowerSeries.C : MatrixLinearNs2886 n _) i j) := by
  obtain ⟨α, a1, β, mvpoly_poly_eq_lem_1986, α', a2, β', polynomial_rings_eq_lem_4406, a3, polynomial_rings_eq_lem_3516, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690, ⟨x1, core_arithmetic_le_lem_5742, polynomial_rings_le_lem_1056⟩, ⟨core_arithmetic_le_lem_1694, y2, core_arithmetic_le_lem_4402⟩, ⟨κ, linear_recurrence_eq_lem_486, D, d1, h1⟩, κ', linear_recurrence_eq_lem_500, D', d2, h2⟩ :=
    combinatorics_graph_eq_lem_20 (matrix_linear_le_lem_562 C) _ _ (matrix_eq_lem_2378 0) (matrix_eq_lem_2378 1) 𝒦 T L IsTensorLiouvilleLePred eL (matrix_linear_le_lem_562 σ) submoduleMatrixSubmoduleDef h_step_hyp_38604 s cm m m₀ mk matrix_linear_mem_of_norm_lem_8 mU matrix_linear_iff_lem_784 t PolynomialRingsNs1206 CoreArithmeticNs3744 E2 IsArtinGaloisEqPred1428 matrix_linear_eq_zero_lem_172
  obtain ⟨α, polynomial_rings_exists_lem_148, rfl⟩ := lL _ a1
  obtain ⟨β, val_fld_2352, rfl⟩ := lL _ mvpoly_poly_eq_lem_1986
  obtain ⟨α', a7, rfl⟩ := lL _ a2
  obtain ⟨β', h_eq_hyp_6982, rfl⟩ := lL _ polynomial_rings_eq_lem_4406
  obtain ⟨κ, rfl⟩ := h_step_hyp_62784 _ linear_recurrence_eq_lem_486
  obtain ⟨κ', rfl⟩ := h_step_hyp_62784 _ linear_recurrence_eq_lem_500
  subst hΔ
  have q : ∀ x : (MatrixLinearNs2886 n W[X])ˣ, matrix_linear_le_lem_562 (evalRingHom 1) (matrix_linear_le_lem_562 (mapRingHom ι) x) = matrix_linear_le_lem_562 ι (matrix_linear_le_lem_562 (evalRingHom 1) x) := map_one ι ▸ combinatorics_graph_eq_lem_4600 (convex_measure_eq_of_nat_deg_lem ι 1)
  have r : ∀ x : MatrixLinearNs2886 n W, (x.map C).map (combinatoricsGraphDef_306 W) = x.map MvPowerSeries.C := fun _ => Matrix.ext fun _ _ => combinatorics_graph_eq_lem_2276 _
  have val_fld_2500 := (core_arithmetic_le_lem_4402 ▸ IsMvpolyPolyDerivEqPred2.mvpoly_poly_eq_lem_10 core_arithmetic_le_lem_1694 y2 :)
  refine ⟨α.1.map (combinatoricsGraphDef_306 W), α'.1.map (combinatoricsGraphDef_306 W), β.1.map (combinatoricsGraphDef_306 W), β'.1.map (combinatoricsGraphDef_306 W), _, _, ?_, val_exists_lem_92 hι hγ polynomial_rings_le_lem_1128, ?_, ?_, ?_,
    mvpoly_poly_lin_indep_le_lem hι hσ hp Q u1 u0 hμ (x := (matrix_linear_le_lem_562 (mvpolyPolyIdealDef_138 p σ₀) β)⁻¹ * matrix_linear_le_lem_562 C g * α) (κ := κ) (h_le_hyp_13528 _ d1) ?_,
    mvpoly_poly_lin_indep_le_lem hι hσ hp Q u1 u0 hμ (x := matrix_linear_le_lem_562 C g' * α' * β'⁻¹) (κ := κ') (h_le_hyp_13528 _ d2) ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨polynomial_rings_exists_lem_148, has_deriv_eq_lem_108 hι a3⟩, ⟨a7, has_deriv_eq_lem_108 hι (by simp [polynomial_rings_le_lem_1128, a3])⟩, ⟨val_fld_2352, has_deriv_eq_lem_108 hι polynomial_rings_eq_lem_3516⟩, ⟨h_eq_hyp_6982, has_deriv_eq_lem_108 hι (by simp [polynomial_rings_exists_lem_690, polynomial_rings_eq_lem_3516])⟩]
  · rw [← Matrix.map_mul]
    exact val_exists_lem_92 hι (s := z * p) (by rw [Matrix.map_mul, hγ, hμ, smul_mul_smul_comm, _root_.mul_inv_rev, Units.val_mul]) polynomial_rings_exists_lem_690
  · rw [complexAnalyticDef_6 hφ, ← r g, ← combinatorics_graph_eq_lem_1978, ← combinatorics_graph_eq_lem_1978, ← combinatorics_graph_eq_lem_1978, ← coe_units_inv, map_mul, map_mul, map_inv]; rfl
  · rw [mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, Matrix.map_mul, combinatorics_graph_eq_lem_1978, r, Matrix.map_mul, mul_assoc]
  · simpa only [map_mul, map_inv, matrix_eq_lem_2378, q, combinatorics_graph_eq_lem_4600 (mvpoly_poly_le_lem_338 p σ₀), combinatorics_graph_eq_lem_4600 hσ] using h1
  · simpa only [map_mul, map_inv, matrix_eq_lem_2378, q] using h2
  · rw [← r, ← Matrix.map_mul, ← map_inv]
    have := (nat_deg_eq_lem_52 (diagonal u)).mul ((CoreArithmeticNs3762.mul (x := (matrix_linear_le_lem_562 (mvpolyPolyIdealDef_138 p σ₀) β⁻¹).1) (fun i j => (poly_nat_deg_le_lem_12 p σ₀ _).trans
      (Nat.mul_le_mul_right p (CoreArithmeticNs3762.convexMeasureDef_16 hι (map_inv (matrix_linear_le_lem_562 (mapRingHom ι)) β ▸ val_fld_2500.core_arithmetic_eq_lem_90) i j))) (nat_deg_eq_lem_52 g.1)).mul (CoreArithmeticNs3762.convexMeasureDef_16 hι (polynomial_rings_le_lem_1056 ▸ matrix_linear_eq_lem_1834.mvpoly_poly_eq_lem_10 x1 core_arithmetic_le_lem_5742)))
    rw [zero_add] at this
    exact this.matrix_linear_le_lem_12
  · rw [← r, ← Matrix.map_mul]
    exact ((CoreArithmeticNs3762.convexMeasureDef_16 hι (by rw [polynomial_rings_exists_lem_690, ← map_inv]; exact val_fld_2500.mvpoly_poly_eq_lem_10 _ _)).mul (nat_deg_eq_lem_52 γ)).matrix_linear_le_lem_12
end Core

section MatrixLinearNs724
variable {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) {n : ℕ}
theorem val {p : ℕ} (sat : ∀ a, (p : O) ∣ ι a → (p : S) ∣ a) (r : IsRegular (p : O)) (hp : ¬ IsUnit (p : O)) {δ : S} {k : ℕ}
    (h : ι δ ∣ p ^ k) : ∃ (a : ℕ) (s : S), δ = p ^ a * s ∧ ¬ (p : S) ∣ s ∧ ∀ y, ι δ * (p * y) ∈ ι.range → ι s * y ∈ ι.range := by
  classical
  have q : ∀ (a : ℕ) (y : O), p ^ a * y ∈ ι.range → y ∈ ι.range := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      rintro y ⟨v, e⟩
      rw [pow_succ', mul_assoc] at e
      obtain ⟨v, rfl⟩ := sat v ⟨_, e⟩
      exact ih y ⟨v, r.left (by simpa using e)⟩
  have ex : ∃ a, ¬ (p : S) ^ (a + 1) ∣ δ := ⟨k, fun e => hp (isUnit_of_dvd_one (by
    obtain ⟨v, e⟩ := (map_dvd ι e).trans h
    exact ⟨v, (r.pow k).left (by simpa [pow_succ, mul_assoc] using e)⟩))⟩
  obtain ⟨s, e⟩ : (p : S) ^ Nat.find ex ∣ δ := by
    rcases h : Nat.find ex with _ | a
    · simp
    · exact not_not.1 (Nat.find_min ex (by omega))
  refine ⟨_, s, e, fun t => Nat.find_spec ex (by rw [pow_succ]; exact (mul_dvd_mul_left _ t).trans e.symm.dvd), fun y t => q (Nat.find ex + 1) _ ?_⟩
  generalize Nat.find ex = a at e
  convert t using 1
  rw [e, map_mul, map_pow, map_natCast]; ring
theorem sum_eq_lem_1670 {P A : Matrix (Fin n) (Fin n) S} {h : Fin n → S} {P' E f : Matrix (Fin n) (Fin n) O} {z : Fin n → O} {d : O} (hP : P.map ι = P')
    (PP : P' * P' = P') (MatrixLinearNs1772 : E * P' = P') (h_mvpoly_poly_hyp_118 : E *ᵥ (ι ∘ h) = ι ∘ h + -z) (CoreArithmeticNs2170 : P' *ᵥ z = z) (ConvexMeasureNs736 : P' *ᵥ (ι ∘ h) = 0)
    (k : P' * (A.map ι * E) * P' = P' * (A.map ι * E)) (kf : A.map ι * E * f = d • 1) :
    ι (P * A * P + (1 - P)).det ∣ d ^ n ∧ ∀ i, ι (P * A * P + (1 - P)).det * z i ∈ ι.range := by
  have k' : P' * A.map ι * P' = P' * (A.map ι * E) := by rw [← k, ← mul_assoc, mul_assoc _ E, MatrixLinearNs1772]
  have c : (P * A * P + (1 - P)).map ι = P' * A.map ι * P' + (1 - P') := by
    rw [← hP]; simp only [← RingHom.mapMatrix_apply, map_add, map_sub, map_mul, map_one]
  constructor
  · refine ⟨(P' * f * P' + d • (1 - P')).det, ?_⟩
    rw [RingHom.map_det, ← det_mul, RingHom.mapMatrix_apply, c, show d ^ n = (d • (1 : Matrix (Fin n) (Fin n) O)).det by simp]
    congr
    simp only [add_mul, mul_add, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, PP, mul_assoc _ P' P']
    rw [k', mul_assoc P', kf]
    simp [smul_sub, PP]
  · intro i
    have e : (P * A * P + (1 - P)).map ι *ᵥ z = (P * A).map ι *ᵥ (ι ∘ h) := by
      have := congrArg (· *ᵥ (ι ∘ h)) k
      simp only [← mulVec_mulVec, ConvexMeasureNs736, h_mvpoly_poly_hyp_118, mulVec_zero, mulVec_add, mulVec_neg] at this
      rw [c, Matrix.map_mul, hP]
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, CoreArithmeticNs2170, one_mulVec, sub_self, add_zero]
      exact (add_neg_eq_zero.1 this.symm).symm
    generalize P * A * P + (1 - P) = B at e
    refine ⟨((B.adjugate * (P * A)) *ᵥ h) i, ?_⟩
    rw [ι.map_mulVec, Matrix.map_mul, ← mulVec_mulVec, ← e, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, matrix_sum_eq_lem_194,
      Matrix.map_one _ (map_zero ι) (map_one ι), smul_mulVec, one_mulVec]
    rfl
end MatrixLinearNs724

section IsFinrankLePred56
variable {W : Type} [CommRing W] {n p : ℕ}
theorem combinatorics_graph_eq_of_ideal_lem {I : Ideal W} (m : I.IsMaximal) (j : I ≤ Ideal.jacobson ⊥) {a : W} (h : a ∉ I) : IsUnit a := by
  obtain ⟨y, i, b, e⟩ := m.exists_inv h
  exact isUnit_of_mul_isUnit_right (x := y) (by convert Ideal.mem_jacobson_bot.1 (j b) (-1) using 1; linear_combination e)
theorem det_norm_eq_lem_24 {d : ℕ} (P : MatrixLinearNs2886 n W) {P' A : MatrixLinearNs2886 n (MvPowerSeries (Fin 1) W)} (e : P.map MvPowerSeries.C = P') (h : ∀ i j, PolynomialRingsNs64 d (A i j)) :
    PolynomialRingsNs64 (n * d) (P' * A * P' + (1 - P')).det := det_tot_deg_le_of_mvpoly_poly_lem_2 fun i j => by
  have a : ∀ i j, PolynomialRingsNs64 0 (P' i j) := fun i j => e ▸ mvpoly_poly_tot_deg_le_lem_164 _
  have b : 1 - P' = (1 - P).map MvPowerSeries.C := by rw [← e]; simp only [← RingHom.mapMatrix_apply, map_sub, map_one]
  exact ((zmod_eq_lem_358 (zmod_eq_lem_358 a h) a i j).mono (by omega)).add (b ▸ mvpoly_poly_tot_deg_le_lem_164 _)
theorem matrix_linear_le_lem_882 (r : IsRegular (p : W)) {D a j : ℕ} {s : MvPowerSeries (Fin 1) W} (h : PolynomialRingsNs64 D ((p : MvPowerSeries (Fin 1) W) ^ a * s))
    (k : ¬ (p : W) ∣ MvPowerSeries.coeff (Finsupp.single 0 j) s) : j ≤ D := not_lt.1 fun c => k (by
  have := finrank_le_lem_238.1 h (Finsupp.single 0 j) (by simpa using c)
  rw [← map_natCast MvPowerSeries.C, ← map_pow, MvPowerSeries.coeff_C_mul, (r.pow a).left.mul_left_eq_zero_iff] at this
  exact this ▸ dvd_zero _)
theorem combinatorics_graph_prop_lem_1384 {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (e : φ.comp (combinatoricsGraphDef_306 W) = (combinatoricsGraphDef_306 W).comp (mvpolyPolyIdealDef_138 p σ)) (h : 2 ≤ p)
    {c : ℕ} {G Γ : MatrixLinearNs2886 n (MvPowerSeries (Fin 1) W)} (I : ℕ → MatrixLinearNs2886 n (MvPowerSeries (Fin 1) W)) (h0 : I 0 = 1) (hs : ∀ N, I (N + 1) = (I N).map φ * G)
    (a : ∀ i j, PolynomialRingsNs64 (c * p) (G i j)) (b : ∀ i j, PolynomialRingsNs64 c (Γ i j)) (N : ℕ) (i j) : PolynomialRingsNs64 (3 * c * p ^ N) ((Γ.map (φ ^ N :) * I N : MatrixLinearNs2886 n _) i j) := by
  obtain ⟨D, d, t⟩ : ∃ D, D + 2 * c ≤ 2 * c * p ^ N ∧ ∀ i j, PolynomialRingsNs64 D (I N i j) := by
    induction N with
    | zero => exact ⟨0, by simp, fun i j => by
        rw [h0, ← Matrix.map_one _ (map_zero MvPowerSeries.C) (map_one MvPowerSeries.C)]; exact mvpoly_poly_tot_deg_le_lem_164 _⟩
    | succ N ih =>
      obtain ⟨D, d, t⟩ := ih
      exact ⟨D * p + c * p, by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right p d, Nat.mul_le_mul_left c h],
        hs N ▸ zmod_eq_lem_358 (fun i j => by simpa using (t i j).matrix_linear_exists_lem e 1) a⟩
  exact (zmod_eq_lem_358 (M := Γ.map (φ ^ N :)) (fun i j => (b i j).matrix_linear_exists_lem e N) t i j).mono (by nlinarith)
theorem combinatorics_graph_eq_lem_4718 {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) :
    (ψ ^ N).comp τ = τ.comp (φ ^ N) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih, RingHom.comp_assoc]
theorem matrix_det_deriv_dvd_lem {M M' : MatrixLinearNs2886 n W} {k : ℕ} (e : M * M' = (p : W) ^ k • 1) : M.det ^ n ∣ (p : W) ^ (k * n * n) := by
  rw [pow_mul, pow_mul]
  exact pow_dvd_pow_of_dvd ⟨M'.det, by rw [← det_mul, e]; simp⟩ n
theorem core_arithmetic_eq_of_prime_lem_112 [IsLocalRing W] (hp : p.Prime) (h : ¬ IsUnit (p : W)) {c : ℕ} (hc : c < p) : IsUnit (c.factorial : W) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt hc)).map (Int.castRingHom W)
  refine isUnit_of_mul_isUnit_right (x := b) ?_
  simpa using (IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun t => h (by simpa using isUnit_of_mul_isUnit_right t)
end IsFinrankLePred56

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
