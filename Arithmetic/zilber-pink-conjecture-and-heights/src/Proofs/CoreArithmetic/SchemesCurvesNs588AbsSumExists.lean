import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticNs3798

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs588
open Filter PowerSeries Matrix
variable {R R' A A' W n : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [AddCommGroup W] [Fintype n]
  [DecidableEq n] {m m' : ℕ}
attribute [local instance 10000] Ring.toIntAlgebra AddCommGroup.toIntModule

def abs_sum_exists_of_deg_lem (I : Fin m → ℕ) : List (Fin m) := (List.finRange m).flatMap fun i => List.replicate (I i) i
theorem core_arithmetic_eq_lem_23062 (I : Fin m → ℕ) (j : Fin m) : (abs_sum_exists_of_deg_lem I).count j = I j := by
  rw [abs_sum_exists_of_deg_lem, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def tensorPower (D : Fin m → AddMonoid.End W) (I : Fin m → ℕ) : AddMonoid.End W := ((abs_sum_exists_of_deg_lem I).map D).prod
variable {D : Fin m → AddMonoid.End W}
theorem core_arithmetic_eq_lem_12000 : tensorPower D 0 = 1 := by
  rw [tensorPower, show abs_sum_exists_of_deg_lem 0 = [] from List.flatMap_eq_nil_iff.2 fun _ _ => rfl]; rfl
theorem core_arithmetic_eq_lem_15122 (h : ∀ i j, Commute (D i) (D j)) (I : Fin m → ℕ) (j : Fin m) : tensorPower D (I + Pi.single j 1) = tensorPower D I * D j := by
  rw [tensorPower, ((List.perm_iff_count (l₂ := abs_sum_exists_of_deg_lem I ++ [j])).2 fun i => by
    by_cases e : j = i <;> simp [core_arithmetic_eq_lem_23062, e, List.count_singleton]).map D |>.prod_eq'
      (List.pairwise_map.2 (List.pairwise_of_forall h))]
  simp [tensorPower]
namespace CombinatoricsGraphNs812
variable (F : CombinatoricsGraphNs812 A) {F' : CombinatoricsGraphNs812 A'} (u : Fin m → A) (l : W →+ A) {δ : MatrixLinearRingNs4 A}
variable (D) in
def T : W →+ A where
  toFun w := F.S u fun I => l (tensorPower D I w)
  map_zero' := by simp only [map_zero]; exact map_zero _
  map_add' v w := by simp only [map_add]; exact map_add (F.S u) _ _
def MatrixLinearNs1998 (δ : MatrixLinearRingNs4 A) : Prop := δ F.π = 0 ∧ ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k
theorem IsConvexMeasureLePred102 : F.mvpolyPolyIdealDef_138.MatrixLinearNs1998 mvpoly_poly_tot_deg_le_lem := ⟨deriv_coeff_eq_zero_lem_6 _, F.ideal_deriv_coeff_mem_lem⟩
theorem core_arithmetic_eq_zero_lem_262 (a : A) : (C a, a) ∈ matrixLinearDef_1292 constantCoeff := constantCoeff_C a
theorem polynomial_rings_prop_lem_284 {z w : A⟦X⟧ × A} (h : z ∈ F.ev) (k : w ∈ F.ev) (e : z.1 - w.1 = 0) : z.2 = w.2 :=
  sub_eq_zero.1 (F.wittWittMvpolyDef_10 (e ▸ (sub_mem h k : (z.1 - w.1, z.2 - w.2) ∈ _)))
theorem core_arithmetic_eq_lem_32 (w : W) : F.T D 0 l w = l w := (F.core_arithmetic_eq_zero_lem_10 _).trans (by rw [core_arithmetic_eq_lem_12000]; rfl)
variable {F u l}
theorem core_arithmetic_mem_lem_364 {Γ : Subring (A × A')} (c : F.ConvexMeasureGenNs F' Γ) {u' l'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hl : ∀ w, (l w, l' w) ∈ Γ) (w : W) :
    (F.T D u l w, F'.T D u' l' w) ∈ Γ := c.S hu fun _ => hl _
theorem sum_eq_lem_2274 (h : ∀ i j, Commute (D i) (D j)) (r : F.MatrixLinearNs1998 δ) {α : Fin m → A} {ι : Type} [Fintype ι] {β : ι → A} {l' : ι → W →+ A}
    (e : ∀ w, δ (l w) = ∑ j, α j * l (D j w) - ∑ c, β c * l' c w) (w : W) :
    δ (F.T D u l w) = ∑ j, (α j + F.π * δ (u j)) * F.T D u l (D j w) - ∑ c, β c * F.T D u (l' c) w := by
  have c : ∀ I j, D j (tensorPower D I w) = tensorPower D I (D j w) := fun I j => DFunLike.congr_fun
    (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => h j i)).eq w
  refine (F.sum_eq_lem_2542 u _ δ r.1 r.2).trans ?_
  rw [show (fun I => δ (l (tensorPower D I w))) = ∑ j, α j • (fun I => l (tensorPower D I (D j w))) - ∑ c, β c • fun I => l' c (tensorPower D I w) by
    ext I; simp [e, c]]
  simp only [map_sub, map_sum, map_smul, core_arithmetic_eq_lem_15122 h, add_mul, Finset.sum_add_distrib, smul_eq_mul]
  exact (sub_add_eq_add_sub _ _ _).trans rfl
def sumDef_8 (u : Fin m → A) (i : Fin m) : A⟦X⟧ := C (u i) * X
theorem combinatorics_graph_eq_lem_2540 (i : Fin m) : (sumDef_8 u i, (0 : Fin m → A) i) ∈ matrixLinearDef_1292 constantCoeff := show constantCoeff (C (u i) * X) = 0 by simp
theorem core_arithmetic_eq_lem_3370 (i : Fin m) : (sumDef_8 u i, u i) ∈ F.ev := by simpa [sumDef_8] using mul_mem (F.matrix_linear_eq_lem_2896 (u i)) F.ideal_eq_lem_354
theorem sum_exists_lem_194 (i : Fin m) : mvpoly_poly_tot_deg_le_lem (sumDef_8 u i) = C (u i) := by rw [sumDef_8, mvpoly_poly_tot_deg_le_lem.leibniz, deriv_coeff_eq_zero_lem_6, deriv_mem_lem_20]; simp
variable (F u l) in
theorem artin_galois_exists_lem_240 (h : ∀ i j, Commute (D i) (D j)) : ∃ L : W →+ A⟦X⟧, ∀ w, constantCoeff (L w) = l w ∧ (L w, F.T D u l w) ∈ F.ev ∧
    mvpoly_poly_tot_deg_le_lem (L w) = ∑ j, C (F.π * u j) * L (D j w) := ⟨F.mvpolyPolyIdealDef_138.T D (sumDef_8 u) (C.toAddMonoidHom.comp l), fun w =>
  ⟨Eq.trans (core_arithmetic_mem_lem_364 F.zmod_exists_lem_22 combinatorics_graph_eq_lem_2540 (l := C.toAddMonoidHom.comp l) (l' := l) (fun _ => core_arithmetic_eq_zero_lem_262 _) w) (F.core_arithmetic_eq_lem_32 l w), core_arithmetic_mem_lem_364 F.log_height_finrank_ne_zero_lem_6 core_arithmetic_eq_lem_3370 (fun _ => F.matrix_linear_eq_lem_2896 _) w,
    (sum_eq_lem_2274 h F.IsConvexMeasureLePred102 (α := 0) (β := Empty.elim) (l' := Empty.elim) (fun _ => (deriv_coeff_eq_zero_lem_6 _).trans (by simp)) w).trans (by
      simp only [sum_exists_lem_194, map_mul, Pi.zero_apply, zero_add, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; rfl)⟩⟩
end CombinatoricsGraphNs812

structure ArtinGaloisNs2926 (R n : Type) [CommRing R] [Fintype n] (m : ℕ) where
  d : Fin m → MatrixLinearRingNs4 R
  B : Fin m → Matrix n n R
  polynomialRingsDef_124 : ∀ i j f, d i (d j f) = d j (d i f)
  polynomial_rings_eq_of_inj_lem_26 : ∀ i j, (B j).map (d i) + B j * B i = (B i).map (d j) + B i * B j
namespace ArtinGaloisNs2926
open CombinatoricsGraphNs812
variable (a : ArtinGaloisNs2926 R n m) (F : CombinatoricsGraphNs812 A) {F' : CombinatoricsGraphNs812 A'} (x : R →+* A) (u : Fin m → A) {δ : MatrixLinearRingNs4 A}
def deriv_eq_zero_lem (i : Fin m) : AddMonoid.End R := (a.d i).toLinearMap.toAddMonoidHom
@[simp] theorem core_arithmetic_eq_lem_8104 (i : Fin m) (f : R) : a.deriv_eq_zero_lem i f = a.d i f := rfl
def absDef (i : Fin m) : AddMonoid.End (n → R) := AddMonoidHom.mk' (fun v => a.d i ∘ v + v ᵥ* a.B i) fun v w => by
  ext; simp only [add_vecMul, Pi.add_apply, Function.comp_apply, map_add]; ring
theorem core_arithmetic_eq_lem_5668 (i : Fin m) (v : n → R) : a.absDef i v = a.d i ∘ v + v ᵥ* a.B i := rfl
theorem matrix_linear_exists_lem_22 (i j : Fin m) : Commute (a.deriv_eq_zero_lem i) (a.deriv_eq_zero_lem j) := AddMonoidHom.ext (a.polynomialRingsDef_124 i j)
theorem matrix_eq_zero_lem_228 {k : Type} (δ : MatrixLinearRingNs4 A) (M : Matrix k n A) (N : Matrix n n A) : (M * N).map δ = M.map δ * N + M * N.map δ := by
  ext i j; simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]
theorem ArtinGaloisNs78 (i j : Fin m) : Commute (a.absDef i) (a.absDef j) := AddMonoidHom.ext fun v => funext fun c => by
  have e := fun i j => congrFun (congrFun (matrix_eq_zero_lem_228 (a.d i) (of fun _ : Unit => v) (a.B j)) ()) c
  have := congrFun (congrArg (v ᵥ* ·) (a.polynomial_rings_eq_of_inj_lem_26 i j)) c
  change ∀ i j, a.d i ((v ᵥ* a.B j) c) = (a.d i ∘ v ᵥ* a.B j) c + (v ᵥ* (a.B j).map (a.d i)) c at e
  change a.d i (a.d j (v c) + _) + ((a.d j ∘ v + v ᵥ* a.B j) ᵥ* a.B i) c = a.d j (a.d i (v c) + _) + ((a.d i ∘ v + v ᵥ* a.B i) ᵥ* a.B j) c
  simp only [map_add, e, add_vecMul, vecMul_add, vecMul_vecMul, Pi.add_apply, a.polynomialRingsDef_124 i j] at this ⊢
  linear_combination this
theorem core_arithmetic_eq_lem_15248 [Module R W] (h : ∀ i j, Commute (D i) (D j)) (z : ∀ i (f : R) w, D i (f • w) = a.d i f • w + f • D i w)
    {l : W →+ A} (e : ∀ (f : R) w, l (f • w) = x f * l w) (f : R) (w : W) :
    F.T D u l (f • w) = F.T a.deriv_eq_zero_lem u x f * F.T D u l w := by
  obtain ⟨L, hL⟩ := F.artin_galois_exists_lem_240 u l h
  obtain ⟨K, hK⟩ := F.artin_galois_exists_lem_240 u x a.matrix_linear_exists_lem_22
  refine F.polynomial_rings_prop_lem_284 (hL _).2.1 (mul_mem (hK f).2.1 (hL w).2.1)
    (F.mvpoly_poly_eq_lem_20 (g := fun p : R × W => L (p.1 • p.2) - K p.1 * L p.2) (fun p => ?_) (fun I t p => ?_) (f, w))
  · rw [map_sub, map_mul, (hL _).1, (hL _).1, (hK _).1, e]; exact sub_self _
  · convert sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (C (F.π * u j)) (add_mem (t (a.deriv_eq_zero_lem j p.1, p.2)) (t (p.1, D j p.2)))
    rw [map_sub, mvpoly_poly_tot_deg_le_lem.leibniz, (hL _).2.2, (hL _).2.2, (hK _).2.2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [z, map_add, core_arithmetic_eq_lem_8104]; ring
theorem convex_measure_le_lem_2968 {f : R} {s : Finset (Fin m)} (h : ∀ i, a.d i f = if i ∈ s then 1 else 0) :
    F.T a.deriv_eq_zero_lem u x f = x f + ∑ i ∈ s, F.π * u i := by
  obtain ⟨K, hK⟩ := F.artin_galois_exists_lem_240 u x a.matrix_linear_exists_lem_22
  have k : ∀ (f : R) (c : A), mvpoly_poly_tot_deg_le_lem (K f) = C c → K f - (C (x f) + C c * X) = 0 := fun f c e => F.mvpoly_poly_eq_lem_20 (g := fun _ : Unit => _)
    (fun _ => by simp [(hK f).1]) (fun I _ _ => by
      rw [map_sub, map_add, e, mvpoly_poly_tot_deg_le_lem.leibniz, deriv_coeff_eq_zero_lem_6, deriv_coeff_eq_zero_lem_6, deriv_mem_lem_20]; simp) ()
  have o := k 1 0 (by simp [(hK _).2.2])
  rw [map_zero, zero_mul, add_zero, map_one x, map_one C, sub_eq_zero] at o
  exact (F.polynomial_rings_prop_lem_284 (hK f).2.1 (add_mem (F.matrix_linear_eq_lem_2896 _) (mul_mem (F.matrix_linear_eq_lem_2896 _) F.ideal_eq_lem_354)) (k f (∑ i ∈ s, F.π * u i)
    (by simp [(hK _).2.2, h, apply_ite K, o]))).trans (congrArg (x f + ·) (mul_one _))
def polynomial_rings_eq_lem_72 : R →+* A where
  __ := F.T a.deriv_eq_zero_lem u x
  map_one' := (a.convex_measure_le_lem_2968 F x u (s := ∅) fun i => (a.d i).map_one_eq_zero).trans (by simp)
  map_mul' := a.core_arithmetic_eq_lem_15248 F x u a.matrix_linear_exists_lem_22 (fun i f w => ((a.d i).leibniz f w).trans ((add_comm _ _).trans (congrArg (· + _)
    (mul_comm _ _)))) (map_mul x)
def la (b : n) : (n → R) →+ A := (x : R →+ A).comp (Pi.evalAddMonoidHom _ b)
def Y : Matrix n n A := of fun c b => F.T a.absDef u (la x b) (Pi.single c 1)
theorem core_arithmetic_eq_lem_3942 {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (j : Fin m) :
    a.polynomial_rings_eq_lem_72 F x u (t j) = x (t j) + F.π * u j := (a.convex_measure_le_lem_2968 F x u (s := {j}) fun i => by simp [h]).trans (by simp)
theorem core_arithmetic_eq_lem_7378 : a.polynomial_rings_eq_lem_72 F x 0 = x := RingHom.ext (F.core_arithmetic_eq_lem_32 _)
theorem matrix_lt_lem_96 : a.Y F x 0 = 1 := Matrix.ext fun c b => (F.core_arithmetic_eq_lem_32 _ _).trans (by
  by_cases e : c = b <;> simp [la, e, one_apply])
theorem core_arithmetic_mem_lem_766 (v : n → R) (b : n) : F.T a.absDef u (la x b) v = (a.polynomial_rings_eq_lem_72 F x u ∘ v ᵥ* a.Y F x u) b := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  refine Finset.sum_congr rfl fun c _ => a.core_arithmetic_eq_lem_15248 F x u a.ArtinGaloisNs78 (fun i f w => funext fun c => ?_) (fun f w => map_mul x _ _) _ _
  simp [core_arithmetic_eq_lem_5668, smul_vecMul, mul_add, mul_comm, add_assoc, add_left_comm]
variable {F x u}
theorem core_arithmetic_mem_lem_1096 {Γ : Subring (A × A')} (c : F.ConvexMeasureGenNs F' Γ) {u'} {x' : R →+* A'} (hu : ∀ i, (u i, u' i) ∈ Γ) (hx : ∀ f, (x f, x' f) ∈ Γ) :
    (∀ f, (a.polynomial_rings_eq_lem_72 F x u f, a.polynomial_rings_eq_lem_72 F' x' u' f) ∈ Γ) ∧ ∀ i j, (a.Y F x u i j, a.Y F' x' u' i j) ∈ Γ :=
  ⟨core_arithmetic_mem_lem_364 c hu hx, fun _ _ => core_arithmetic_mem_lem_364 c hu (fun _ => hx _) _⟩
theorem witt_subspace_eq_of_ideal_lem_12 (f : A →+* A') (c : F.ConvexMeasureGenNs F' (matrixLinearDef_1292 f)) :
    f.comp (a.polynomial_rings_eq_lem_72 F x u) = a.polynomial_rings_eq_lem_72 F' (f.comp x) (f ∘ u) ∧ (a.Y F x u).map f = a.Y F' (f.comp x) (f ∘ u) :=
  (a.core_arithmetic_mem_lem_1096 c (x' := f.comp x) (u' := f ∘ u) (fun _ => rfl) fun _ => rfl).imp (fun h => RingHom.ext h) fun h => Matrix.ext h
theorem sum_eq_lem_1692 (r : F.MatrixLinearNs1998 δ) {α : Fin m → A} (e : ∀ f, δ (x f) = ∑ j, α j * x (a.d j f)) :
    (∀ f, δ (a.polynomial_rings_eq_lem_72 F x u f) = ∑ j, (α j + F.π * δ (u j)) * a.polynomial_rings_eq_lem_72 F x u (a.d j f)) ∧ (a.Y F x u).map δ =
      (∑ j, (α j + F.π * δ (u j)) • (a.B j).map (a.polynomial_rings_eq_lem_72 F x u)) * a.Y F x u - a.Y F x u * ∑ j, α j • (a.B j).map x := by
  refine ⟨fun f => (sum_eq_lem_2274 a.matrix_linear_exists_lem_22 r (β := Empty.elim) (l' := Empty.elim) (fun f => (e f).trans (by simp)) f).trans
    (sub_zero _), Matrix.ext fun c b => (sum_eq_lem_2274 a.ArtinGaloisNs78 r (α := α) (β := fun c => (∑ j, α j • (a.B j).map x) c b) (l' := la x)
      (fun v => (e _).trans ?_) _).trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => mul_comm _ _))⟩
  · simp only [Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    simp [la, core_arithmetic_eq_lem_5668, vecMul, dotProduct, mul_add, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  · rw [Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, core_arithmetic_mem_lem_766, show a.absDef j (Pi.single c 1) = a.B j c by ext i; by_cases e : i = c <;> simp [core_arithmetic_eq_lem_5668, e]]; rfl
theorem core_arithmetic_mem_of_matrix_lem_34 {Γ : Subring (A × A')} {M N : Matrix n n A} {M' N' : Matrix n n A'} (h : ∀ i j, (M i j, M' i j) ∈ Γ)
    (k : ∀ i j, (N i j, N' i j) ∈ Γ) (i j : n) : ((M * N) i j, (M' * N') i j) ∈ Γ := by
  rw [mul_apply, mul_apply, prod_mk_sum]; exact sum_mem fun c _ => mul_mem (h i c) (k c j)
theorem gen (b : ArtinGaloisNs2926 R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ)
    {y : R' →+* A} {u₀ v : Fin m' → A} (e : b.polynomial_rings_eq_lem_72 F y u₀ = x.comp η) (core_arithmetic_eq_lem_15176 : ∀ k, a.polynomial_rings_eq_lem_72 F x u (t k) = x (t k) + F.π * v k)
    {M N : Matrix n n A} (s : b.Y F y u₀ * M = Γ.map x * N) : b.polynomial_rings_eq_lem_72 F y (u₀ + v) = (a.polynomial_rings_eq_lem_72 F x u).comp η ∧
      b.Y F y (u₀ + v) * M = Γ.map (a.polynomial_rings_eq_lem_72 F x u) * (a.Y F x u * N) := by
  obtain ⟨ρ, r1, r2⟩ := F.rho (m := m)
  have abelianHeightsDef_526 : ρ 0 = 0 := F.reg _ ((r2 0).symm.trans (if_pos rfl))
  obtain ⟨V, hV⟩ : ∃ V : Fin m' → A⟦X⟧, ∀ k, F.mvpolyPolyIdealDef_138.CoreArithmeticNs38 (ideal_eq_lem_56 r1) (sumDef_8 u) (fun I => C (x (tensorPower a.deriv_eq_zero_lem I (t k)))) = V k := ⟨_, fun _ => rfl⟩
  have mvpoly_poly_coeff_le_lem_92 : F.ConvexMeasureGenNs F.mvpolyPolyIdealDef_138 (matrixLinearDef_1292 C) := core_arithmetic_eq_lem_19464 _ (fun k z n => by
    rw [mvpolyPolyIdealDef_138, RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 n, map_zero]) rfl
  have matrix_linear_eq_zero_lem_172 : ∀ k, (C (u₀ k) + V k, u₀ k) ∈ matrixLinearDef_1292 constantCoeff := fun k => by
    have := F.zmod_exists_lem_22.CoreArithmeticNs38 (ideal_eq_lem_56 r1) r1 (fun _ => core_arithmetic_eq_zero_lem_262 _) (combinatorics_graph_eq_lem_2540 (u := u)) fun I => core_arithmetic_eq_zero_lem_262 (x (tensorPower a.deriv_eq_zero_lem I (t k)))
    rw [hV, core_arithmetic_eq_lem_16786, abelianHeightsDef_526, zero_mul] at this
    simpa using add_mem (core_arithmetic_eq_zero_lem_262 (u₀ k)) this
  have PolynomialRingsNs1990 : ∀ k, (C (u₀ k) + V k, (u₀ + v) k) ∈ F.ev := fun k => add_mem (F.matrix_linear_eq_lem_2896 _) (show (_, _) ∈ _ by
    convert F.log_height_finrank_ne_zero_lem_6.CoreArithmeticNs38 (ideal_eq_lem_56 r1) r1 (fun _ => F.matrix_linear_eq_lem_2896 _) (core_arithmetic_eq_lem_3370 (u := u)) fun I => F.matrix_linear_eq_lem_2896 (x (tensorPower a.deriv_eq_zero_lem I (t k)))
    · exact (hV k).symm
    · refine sub_eq_zero.1 (F.reg _ ((mul_sub _ _ _).trans (sub_eq_zero.2 (add_left_cancel ((core_arithmetic_eq_lem_15176 k).symm.trans
        ((F.core_arithmetic_eq_lem_21786 r1 u _ r2).trans ?_))))))
      rw [core_arithmetic_eq_lem_12000]; rfl)
  obtain ⟨a1, a2⟩ := a.sum_eq_lem_1692 (u := sumDef_8 u) (x := C.comp x) F.IsConvexMeasureLePred102 (α := 0) fun f => (deriv_coeff_eq_zero_lem_6 _).trans (by simp)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b.sum_eq_lem_1692 (u := fun k => C (u₀ k) + V k) (x := C.comp y) F.IsConvexMeasureLePred102 (α := 0) fun f => (deriv_coeff_eq_zero_lem_6 _).trans (by simp)
  obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := a.core_arithmetic_mem_lem_1096 F.zmod_exists_lem_22 (x := C.comp x) (x' := x) (combinatorics_graph_eq_lem_2540 (u := u)) fun _ => core_arithmetic_eq_zero_lem_262 _
  obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := b.core_arithmetic_mem_lem_1096 F.zmod_exists_lem_22 (x := C.comp y) (x' := y) matrix_linear_eq_zero_lem_172 fun _ => core_arithmetic_eq_zero_lem_262 _
  obtain ⟨polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := a.core_arithmetic_mem_lem_1096 F.log_height_finrank_ne_zero_lem_6 (x := C.comp x) (x' := x) (core_arithmetic_eq_lem_3370 (u := u)) fun _ => F.matrix_linear_eq_lem_2896 _
  obtain ⟨core_arithmetic_le_lem_4402, val_fld_2500⟩ := b.core_arithmetic_mem_lem_1096 F.log_height_finrank_ne_zero_lem_6 (x := C.comp y) (x' := y) PolynomialRingsNs1990 fun _ => F.matrix_linear_eq_lem_2896 _
  have MatrixLinearNs1474 : ∀ k, mvpoly_poly_tot_deg_le_lem (a.polynomial_rings_eq_lem_72 F.mvpolyPolyIdealDef_138 (C.comp x) (sumDef_8 u) (t k)) = F.mvpolyPolyIdealDef_138.π * mvpoly_poly_tot_deg_le_lem (C (u₀ k) + V k) := fun k => by
    rw [show a.polynomial_rings_eq_lem_72 F.mvpolyPolyIdealDef_138 (C.comp x) (sumDef_8 u) (t k) = C _ + C F.π * V k from hV k ▸ F.mvpolyPolyIdealDef_138.core_arithmetic_eq_lem_21786 (ideal_eq_lem_56 r1) _ _ fun I => by
      rw [show F.mvpolyPolyIdealDef_138.co I = C (F.co I) from ((map_prod C _ _).trans (Finset.prod_congr rfl fun _ _ => mvpoly_poly_coeff_le_lem_92.dp _)).symm,
        ← map_zero C, ← apply_ite C, r2, map_mul]; rfl, map_add, map_add, mvpoly_poly_tot_deg_le_lem.leibniz, deriv_coeff_eq_zero_lem_6, deriv_coeff_eq_zero_lem_6, deriv_coeff_eq_zero_lem_6, smul_zero, add_zero,
      zero_add, zero_add]; rfl
  rw [core_arithmetic_eq_lem_7378] at a3
  rw [matrix_lt_lem_96] at polynomial_rings_le_lem_1128
  rw [e] at polynomial_rings_eq_lem_3516
  simp only [Pi.zero_apply, zero_add, zero_smul, Finset.sum_const_zero, mul_zero, sub_zero, ← MatrixLinearNs1474] at a1 a2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  generalize a.polynomial_rings_eq_lem_72 F.mvpolyPolyIdealDef_138 (C.comp x) (sumDef_8 u) = τ at *
  generalize b.polynomial_rings_eq_lem_72 F.mvpolyPolyIdealDef_138 (C.comp y) _ = τ' at *
  obtain rfl : τ' = τ.comp η := RingHom.ext fun f => sub_eq_zero.1 (F.mvpoly_poly_eq_lem_20 (g := fun f => τ' f - τ (η f))
    (fun f => (map_sub _ _ _).trans (sub_eq_zero.2 ((polynomial_rings_eq_lem_3516 f).trans (a3 _).symm))) (fun I s f => by
      convert sum_mem fun k (_ : k ∈ Finset.univ) => I.mul_mem_left (mvpoly_poly_tot_deg_le_lem (τ (t k))) (s (b.d k f))
      simp only [map_sub, mvpoly_poly_eq_lem_1986, mul_sub, Finset.sum_sub_distrib, a1, h, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j k => _ * (_ * (_ * τ (η (b.d k f)))))]) f)
  refine ⟨RingHom.ext fun f => F.polynomial_rings_prop_lem_284 (core_arithmetic_le_lem_4402 f) (polynomial_rings_le_lem_1056 (η f)) (sub_self _), ?_⟩
  generalize a.Y F.mvpolyPolyIdealDef_138 (C.comp x) (sumDef_8 u) = P at *
  generalize b.Y F.mvpolyPolyIdealDef_138 (C.comp y) _ = Q at *
  have c0 : ∀ M : Matrix n n A, (M.map C).map mvpoly_poly_tot_deg_le_lem = 0 := fun M => Matrix.ext fun _ _ => deriv_coeff_eq_zero_lem_6 _
  have g : (Γ.map τ).map mvpoly_poly_tot_deg_le_lem + Γ.map τ * ∑ j, (F.mvpolyPolyIdealDef_138.π * mvpoly_poly_tot_deg_le_lem (sumDef_8 u j)) • (a.B j).map τ =
      (∑ k, mvpoly_poly_tot_deg_le_lem (τ (t k)) • (b.B k).map (τ.comp η)) * Γ.map τ := by
    rw [show (Γ.map τ).map mvpoly_poly_tot_deg_le_lem = ∑ j, (F.mvpolyPolyIdealDef_138.π * mvpoly_poly_tot_deg_le_lem (sumDef_8 u j)) • (Γ.map (a.d j)).map τ by
      ext i j : 2; simp [a1, Matrix.sum_apply], Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add τ), fl, a1, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_mul, ← smul_mul_assoc]
    congr 1; ext i j : 2; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
  have z : (Q * M.map C - Γ.map τ * (P * N.map C)).map mvpoly_poly_tot_deg_le_lem =
      (∑ k, mvpoly_poly_tot_deg_le_lem (τ (t k)) • (b.B k).map (τ.comp η)) * (Q * M.map C - Γ.map τ * (P * N.map C)) := by
    rw [Matrix.map_sub _ (map_sub (mvpoly_poly_tot_deg_le_lem (A := A))), matrix_eq_zero_lem_228, matrix_eq_zero_lem_228, matrix_eq_zero_lem_228, c0, c0, a2, polynomial_rings_eq_lem_4406, mul_sub, ← mul_assoc _ (Γ.map τ), ← g]
    simp only [mul_zero, add_zero, add_mul, mul_assoc]
  refine Matrix.ext fun i j => F.polynomial_rings_prop_lem_284 (core_arithmetic_mem_of_matrix_lem_34 val_fld_2500 (N := M.map C) (fun _ _ => F.matrix_linear_eq_lem_2896 _) i j) (core_arithmetic_mem_of_matrix_lem_34 (M := Γ.map τ)
    (fun _ _ => polynomial_rings_le_lem_1056 _) (core_arithmetic_mem_of_matrix_lem_34 polynomial_rings_exists_lem_148 (N := N.map C) fun _ _ => F.matrix_linear_eq_lem_2896 _) i j)
      (F.mvpoly_poly_eq_lem_20 (g := fun i => (Q * M.map C - Γ.map τ * (P * N.map C)) i j) (fun i => ?_) (fun I s i => ?_) i)
  · refine Eq.trans (sub_mem (core_arithmetic_mem_of_matrix_lem_34 polynomial_rings_exists_lem_690 (N := M.map C) (N' := M) (fun _ _ => core_arithmetic_eq_zero_lem_262 _) i j) (core_arithmetic_mem_of_matrix_lem_34 (M := Γ.map τ)
      (M' := Γ.map x) (fun _ _ => a3 _) (core_arithmetic_mem_of_matrix_lem_34 polynomial_rings_le_lem_1128 (N := N.map C) (N' := N) fun _ _ => core_arithmetic_eq_zero_lem_262 _) i j)) ?_
    rw [s, one_mul]; exact sub_self _
  · exact (congrArg (· ∈ I) (congrFun (congrFun z i) j)).mpr (sum_mem fun c _ => I.mul_mem_left _ (s c))
theorem IsAbsPropPred42 {t : Fin m → R} (h : ∀ i j, a.d i (t j) = if i = j then 1 else 0) (v : Fin m → A) :
    a.polynomial_rings_eq_lem_72 F x (u + v) = a.polynomial_rings_eq_lem_72 F (a.polynomial_rings_eq_lem_72 F x u) v ∧ a.Y F x (u + v) = a.Y F (a.polynomial_rings_eq_lem_72 F x u) v * a.Y F x u := by
  simpa using a.gen a (.id R) t (by simp [h]) (Γ := 1) (fun i => by
    rw [show (1 : Matrix n n R).map (a.d i) = 0 by ext c e; by_cases l : c = e <;> simp [l]]; simp [h]) rfl
    (a.core_arithmetic_eq_lem_3942 F _ v h) (M := 1) (N := a.Y F x u) (by simp)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (b : ArtinGaloisNs2926 R' n m') (η : R' →+* R) (t : Fin m' → R) (h : ∀ i f, a.d i (η f) = ∑ k, a.d i (t k) * η (b.d k f))
    {Γ : Matrix n n R} (fl : ∀ i, Γ.map (a.d i) + Γ * a.B i = (∑ k, a.d i (t k) • (b.B k).map η) * Γ) {v : Fin m' → A}
    (core_arithmetic_eq_lem_15176 : ∀ k, a.polynomial_rings_eq_lem_72 F x u (t k) = x (t k) + F.π * v k) : b.polynomial_rings_eq_lem_72 F (x.comp η) v = (a.polynomial_rings_eq_lem_72 F x u).comp η ∧
      b.Y F (x.comp η) v * Γ.map x = Γ.map (a.polynomial_rings_eq_lem_72 F x u) * a.Y F x u := by
  simpa only [zero_add, mul_one] using a.gen b η t h fl (b.core_arithmetic_eq_lem_7378 F _) core_arithmetic_eq_lem_15176 (M := Γ.map x) (N := 1) (by simp [matrix_lt_lem_96])
end ArtinGaloisNs2926

end PureShimura.SchemesCurvesNs588
