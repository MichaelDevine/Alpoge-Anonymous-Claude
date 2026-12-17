import Proofs.Padic.PadicMvpolyPoly2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module aux_sym_6671.aux_sym_2902
open aux_sym_6671.E.AuxNs4262 hiding aux_eq_lem_10227 aux_eq_lem_2050
open scoped aux_sym_6671.E.AuxNs4262
open E (AuxStruct297 AuxNs181 aux_sym_7106 aux_sym_274 aux_sym_3254)
open W (aux_sym_8415 aux_sym_816)
variable {n m r : ℕ} {L : MatrixSumStruct n} {D₀ D : AuxStruct54} {ι : aux_sym_3340 D₀ D} {K : Type} [Field K]
variable (L K) in
def aux_decl_292 : Subalgebra K (aux_sym_5046 n K) := Subalgebra.centralizer K (aux_decl_138 L K)
theorem aux_iff_lem_389 {g : aux_sym_5046 n K} : g ∈ aux_decl_292 L K ↔ ∀ X ∈ aux_decl_138 L K, g * X = X * g :=
  (Subalgebra.mem_centralizer_iff K).trans (forall₂_congr fun _ _ => eq_comm)
theorem aux_mem_lem_683 (x : aux_sym_3583 n K) : ad L K x ∈ aux_decl_292 L K := aux_iff_lem_389.2 fun _ c => (aux_sym_3892.1 c x).symm
theorem aux_mem_lem_1039 {g g' : aux_sym_5046 n K} (h : g ∈ aux_decl_292 L K) (i : g * g' = 1) : g' ∈ aux_decl_292 L K := aux_iff_lem_389.2 fun X c => by
  rw [← mul_one (g' * X), ← i, ← mul_assoc, mul_assoc g', ← aux_iff_lem_389.1 h X c, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
variable [CharZero K]
theorem mem_of_ring_hom_lem_17 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {g : aux_sym_5046 n K} (h : g ∈ aux_decl_292 L K) : g.map f ∈ aux_decl_292 L K' :=
  aux_iff_lem_389.2 fun _ => aux_lem_31827 fun ω w => by rw [← eq_of_matrix_ring_hom_lem_15 f, ← Matrix.map_mul, ← Matrix.map_mul, aux_iff_lem_389.1 h _ (aux_mem_lem_1184 w)]
theorem aux_mem_lem_1862 {g : aux_sym_5046 n ℚ} (h : g ∈ aux_decl_292 L ℚ) : aux_sym_3042 K g ∈ aux_decl_292 L K := mem_of_ring_hom_lem_17 (Rat.castHom K) h
theorem aux_iff_lem_606 {l : ℕ} [Fact l.Prime] {g : aux_sym_5046 D.n ℚ_[l]} : aux_sym_9993 D g ↔ g ∈ aux_decl_292 D.L ℚ_[l] :=
  ⟨fun h => aux_iff_lem_389.2 fun _ => aux_lem_31827 fun ω w => h ω (aux_sym_3892.1 w), fun h _ w => aux_iff_lem_389.1 h _ (aux_mem_lem_1184 (aux_sym_3892.2 w))⟩
theorem aux_iff_lem_1560 {g : aux_sym_5046 D.n ℚ} : g ∈ aux_decl_292 D.L ℚ ↔ ∀ ω ∈ W.auxDef_2239 D, g * ω = ω * g := aux_iff_lem_389.trans (forall_congr' fun _ => aux_sym_3892.imp .rfl)
theorem aux_eq_zero_lem_1125 {J} (p : J ∈ aux_sym_8060 L) {v : aux_sym_3583 n K} (h : ∀ i, Pi.single i 1 ⬝ᵥ aux_sym_9261 L K *ᵥ v = 0) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 p) (funext fun i => by simpa using h i)
variable (ι K) in
def aux_sym_10368 : aux_sym_9930 D₀.n D.n K := (aux_sym_9261 D₀.L K)⁻¹ * (aux_sym_3042 K ι)ᵀ * aux_sym_9261 D.L K
theorem aux_eq_lem_4631 (a v) : a ⬝ᵥ aux_sym_9261 D₀.L K *ᵥ aux_sym_10368 ι K *ᵥ v = (aux_sym_3042 K ι *ᵥ a) ⬝ᵥ aux_sym_9261 D.L K *ᵥ v := by
  rw [aux_sym_10368, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (det_ne_zero_lem_7 D₀.mem).isUnit, Matrix.one_mul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem aux_mem_lem_2008 (h : Top.U.aux_sym_10518 D₀.L D.L ι) {ω} (c : ω ∈ aux_decl_138 D.L K) : aux_sym_10368 ι K * ω * aux_sym_3042 K ι ∈ aux_decl_138 D₀.L K :=
  aux_sym_3892.2 fun x => ext_iff_mulVec.2 fun b => sub_eq_zero.1 (aux_eq_zero_lem_1125 D₀.mem fun i => by
    simp only [← mulVec_mulVec]
    rw [mulVec_sub, dotProduct_sub, aux_eq_lem_4631, (h.aux_decl_221 K).aux_sym_1028, aux_eq_lem_14165 c, ← neg_neg (_ ⬝ᵥ _ *ᵥ ad D₀.L K x *ᵥ _), ← aux_eq_lem_8861, aux_eq_lem_4631,
      (h.aux_decl_221 K).aux_sym_1028, aux_eq_lem_8861, neg_neg, sub_self])
structure aux_sym_1042 (ι : aux_sym_3340 D₀ D) where
  m : Fin D.n → ℕ
  O : ∀ j, Fin (m j) → aux_sym_5046 D.n ℤ
  x : ∀ j, Fin (m j) → aux_sym_3583 D₀.n ℤ
  J : aux_sym_9930 D.n D₀.n ℤ
  j : aux_sym_2902.aux_sym_3395 J = ι
  o : ∀ j k, aux_sym_2902.aux_sym_3395 (O j k) ∈ aux_decl_138 D.L ℚ
  one : ∀ j, ∑ k, (O j k * J) *ᵥ x j k = Pi.single j 1
  aux_sym_2211 : Top.U.aux_sym_10518 D₀.L D.L ι
theorem aux_mem_lem_2545 {z : aux_sym_5046 D.n ℤ} (h : E.auxDef_2239 D ⊤ z) : aux_sym_2902.aux_sym_3395 z ∈ aux_decl_138 D.L ℚ := aux_sym_3892.2 fun y => by
  have e : ∀ i, aux_sym_2902.aux_sym_3395 z * aux_sym_5248 D.L ℚ (Pi.single i 1) = aux_sym_5248 D.L ℚ (Pi.single i 1) * aux_sym_2902.aux_sym_3395 z := fun i => by
    have := congrArg (·.map (Int.castRingHom ℚ)) (ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans
      (((h (Pi.single i 1) trivial).2 b trivial).trans (mulVec_mulVec _ _ _)))
    simp only [Matrix.map_mul, aux_eq_lem_10227] at this
    rwa [show Int.castRingHom ℚ ∘ _ = _ from aux_eq_lem_6205 i] at this
  rw [aux_eq_lem_15803, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem nonempty_of_submodule_lem {X : ℕ} (b : aux_sym_8415 D₀ D ι 1 X)
    (h : ∀ a, aux_sym_7755 a ∈ Submodule.span ℤ {v | ∃ z x, E.auxDef_2239 D ⊤ z ∧ v = aux_sym_7836.aux_sym_3395 z *ᵥ ι *ᵥ aux_sym_7755 x}) : Nonempty (aux_sym_1042 ι) := by
  choose m f g e using fun j => Submodule.mem_span_set'.1 (h (Pi.single j 1))
  choose z x c q using fun j k => (g j k).2
  obtain ⟨d, d0, d1, d2⟩ := b.1
  have hj : aux_sym_2902.aux_sym_3395 (ι.map Rat.num) = ι := Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (d1.antisymm d0 ▸ d2 i j))
  refine ⟨⟨m, z, fun j k => f j k • x j k, _, hj, fun j k => aux_mem_lem_2545 (c j k), fun j => aux_injective_lem_79 (Eq.trans ?_ (e j)), b.2.2.1⟩⟩
  refine (map_sum ((Int.castAddHom ℚ).compLeft _) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [mulVec_smul, map_zsmul, q, ← mulVec_mulVec]
  exact congrArg _ ((aux_eq_lem_11509 _ _).trans (congrArg _ ((aux_eq_lem_11509 _ _).trans (congrArg (· *ᵥ _) hj))))
namespace aux_sym_1042
variable (t : aux_sym_1042 ι)
def ex (R : Type) [CommRing R] : aux_sym_5046 D₀.n R →ₗ[R] aux_sym_5046 D.n R where
  toFun g := Matrix.of fun i j => (∑ k, (t.O j k * t.J).map (Int.castRingHom R) *ᵥ g *ᵥ (Int.castRingHom R ∘ t.x j k)) i
  map_add' g g' := Matrix.ext fun i j => by simp only [of_apply, add_mulVec, mulVec_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]
  map_smul' c g := Matrix.ext fun i j => by
    simp only [of_apply, smul_mulVec, mulVec_smul, ← Finset.smul_sum, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
theorem aux_eq_lem_8174 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : aux_sym_5046 D₀.n R) : (t.ex R g).map f = t.ex R' (g.map f) :=
  Matrix.ext fun i j => by simp [ex, mulVec, dotProduct, mul_apply]
theorem aux_lem_14433 {l : ℕ} [Fact l.Prime] (g : aux_sym_5046 D₀.n ℚ_[l]) : ‖t.ex _ g‖ ≤ ‖g‖ := (aux_sym_10707 (norm_nonneg g)).2 fun i j => by
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
  iterate 3 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg g) fun _ _ => ?_
  exact (aux_sym_1545 (IsUltrametricDist.norm_intCast_le_one _ _) _).trans ((aux_sym_10648 (IsUltrametricDist.norm_intCast_le_one _ _) _).trans
    ((aux_sym_10707 (norm_nonneg g)).1 le_rfl _ _))
theorem aux_sym_139 (g : aux_sym_5046 D₀.n K) (j) : t.ex K g *ᵥ Pi.single j 1 =
    ∑ k, aux_sym_3042 K (aux_sym_2902.aux_sym_3395 (t.O j k)) *ᵥ aux_sym_3042 K ι *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) := by
  rw [mulVec_single_one]
  show ∑ k, (t.O j k * t.J).map (Int.castRingHom K) *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_mul, ← mulVec_mulVec, ← congrArg (aux_sym_3042 K) t.j]
  have q : ∀ {a b : ℕ} (A : aux_sym_9930 a b ℤ), aux_sym_3042 K (aux_sym_2902.aux_sym_3395 A) = A.map (Int.castRingHom K) := fun A => Matrix.ext fun _ _ => Rat.cast_intCast _
  rw [q, q]
theorem aux_lem_30449 : t.ex K 1 = 1 := Matrix.ext fun i j => by
  have := congrArg (Int.castRingHom K) (congrFun (t.one j) i)
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, one_mulVec, ← aux_eq_lem_2050, Finset.sum_apply, Function.comp_apply, map_sum] at this ⊢
  rw [this, one_apply, Pi.single_apply, apply_ite (Int.castRingHom K), map_one, map_zero]
include t in
theorem top {V : aux_sym_6650 D.n K} (h : ∀ ω ∈ aux_decl_138 D.L ℚ, ∀ a, aux_sym_3042 K ω *ᵥ aux_sym_3042 K ι *ᵥ a ∈ V) (v : aux_sym_3583 D.n K) : v ∈ V := by
  rw [pi_eq_sum_univ' v]
  refine sum_mem fun j _ => V.smul_mem _ ?_
  rw [← one_mulVec (Pi.single j 1), ← t.aux_lem_30449, aux_sym_139]
  exact sum_mem fun k _ => h _ (t.o j k) _
include t in
theorem inj {A B : aux_sym_9930 D.n r K} (h : ∀ ω ∈ aux_decl_138 D.L K, aux_sym_10368 ι K * ω * A = aux_sym_10368 ι K * ω * B) : A = B :=
  ext_iff_mulVec.2 fun v => sub_eq_zero.1 (aux_eq_zero_lem_1125 D.mem fun i => t.top (V := LinearMap.ker
    ((dotProductBilin K K).flip (aux_sym_9261 D.L K *ᵥ (A *ᵥ v - B *ᵥ v)))) (fun ω w a => show (aux_sym_3042 K ω *ᵥ aux_sym_3042 K ι *ᵥ a) ⬝ᵥ aux_sym_9261 D.L K *ᵥ (A *ᵥ v - B *ᵥ v) = 0 by
      rw [aux_eq_lem_11030 (aux_mem_lem_1184 w), ← aux_eq_lem_4631, mulVec_mulVec _ (aux_sym_10368 ι K), mulVec_sub, mulVec_mulVec, h _ (aux_mem_lem_1184 w), mulVec_mulVec, sub_self,
        mulVec_zero, dotProduct_zero]) _)
include t in
theorem aux_lem_361 {A B : aux_sym_5046 D.n K} (a : A ∈ aux_decl_292 D.L K) (b : B ∈ aux_decl_292 D.L K) (e : A * aux_sym_3042 K ι = B * aux_sym_3042 K ι) : A = B :=
  ext_iff_mulVec.2 (t.top (V := LinearMap.eqLocus A.mulVecLin B.mulVecLin) fun ω w v => show A *ᵥ _ = B *ᵥ _ by
    rw [mulVec_mulVec, mulVec_mulVec _ B, aux_iff_lem_389.1 a _ (aux_mem_lem_1184 w), aux_iff_lem_389.1 b _ (aux_mem_lem_1184 w), ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec _ A, e, mulVec_mulVec _ B])
variable {g g' : aux_sym_5046 D₀.n K} (h : g ∈ aux_decl_292 D₀.L K)
include h
theorem aux_sym_78 {ω} (c : ω ∈ aux_decl_138 D.L K) : aux_sym_10368 ι K * ω * t.ex K g = g * (aux_sym_10368 ι K * ω) := ext_of_mulVec_single fun j => by
  conv_rhs => rw [← one_mulVec (Pi.single j 1), ← t.aux_lem_30449]
  rw [← mulVec_mulVec, aux_sym_139, aux_sym_139, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := aux_iff_lem_389.1 h _ (aux_mem_lem_2008 t.aux_sym_2211 (mul_mem c (aux_mem_lem_1184 (t.o j k))))
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_one] at this ⊢
  rw [this]
theorem aux_eq_lem_16650 : t.ex K g * aux_sym_3042 K ι = aux_sym_3042 K ι * g := t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.aux_sym_78 h c, Matrix.mul_assoc g, aux_iff_lem_389.1 h _ (aux_mem_lem_2008 t.aux_sym_2211 c), Matrix.mul_assoc]
theorem aux_mem_lem_2058 : t.ex K g ∈ aux_decl_292 D.L K := aux_iff_lem_389.2 fun X c' => t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.aux_sym_78 h c, ← Matrix.mul_assoc _ X, Matrix.mul_assoc _ ω, t.aux_sym_78 h (mul_mem c c')]
  simp only [Matrix.mul_assoc]
theorem aux_eq_lem_10596 {A} (a : A ∈ aux_decl_292 D.L K) (e : A * aux_sym_3042 K ι = aux_sym_3042 K ι * g) : t.ex K g = A := t.aux_lem_361 (t.aux_mem_lem_2058 h) a ((t.aux_eq_lem_16650 h).trans e.symm)
theorem aux_eq_lem_6110 (h' : g' ∈ aux_decl_292 D₀.L K) : t.ex K (g * g') = t.ex K g * t.ex K g' :=
  t.aux_eq_lem_10596 (mul_mem h h') (mul_mem (t.aux_mem_lem_2058 h) (t.aux_mem_lem_2058 h')) (by
    rw [Matrix.mul_assoc, t.aux_eq_lem_16650 h', ← Matrix.mul_assoc, t.aux_eq_lem_16650 h, Matrix.mul_assoc])
omit h in
theorem aux_eq_lem_1143 (x : aux_sym_3583 D₀.n K) : t.ex K (ad D₀.L K x) = ad D.L K (aux_sym_3042 K ι *ᵥ x) := t.aux_eq_lem_10596 (aux_mem_lem_683 x) (aux_mem_lem_683 _) (t.aux_sym_2211.aux_decl_221 K x).symm
theorem aux_lem_8271 (a : aux_sym_10576 D₀.L g) : aux_sym_10576 D.L (t.ex K g) := t.top (V := LinearMap.eqLocus (LinearMap.mulLeft K (t.ex K g) ∘ₗ aux_sym_5248 D.L K)
  (LinearMap.mulRight K (t.ex K g) ∘ₗ aux_sym_5248 D.L K ∘ₗ (t.ex K g).mulVecLin)) fun ω w v =>
    show t.ex K g * ad D.L K _ = ad D.L K (t.ex K g *ᵥ _) * t.ex K g by
      have c := aux_mem_lem_1184 (R := K) w
      rw [mulVec_mulVec _ (t.ex K g), aux_iff_lem_389.1 (t.aux_mem_lem_2058 h) _ c, ← mulVec_mulVec, aux_eq_lem_2242 c, aux_eq_lem_2242 c, ← mul_assoc, aux_iff_lem_389.1 (t.aux_mem_lem_2058 h) _ c,
        mulVec_mulVec, t.aux_eq_lem_16650 h, ← mulVec_mulVec, mul_assoc, mul_assoc, ← t.aux_eq_lem_1143, ← t.aux_eq_lem_1143, ← t.aux_eq_lem_6110 h (aux_mem_lem_683 _),
        ← t.aux_eq_lem_6110 (aux_mem_lem_683 _) h, a]
theorem aux_eq_lem_7269 (i : g * g' = 1) : t.ex K g * t.ex K g' = 1 := by rw [← t.aux_eq_lem_6110 h (aux_mem_lem_1039 h i), i, aux_lem_30449]
omit h
theorem aux_mem_lem_63 {a} (m : g ∈ Algebra.adjoin K {ad D₀.L K a}) : t.ex K g ∈ Algebra.adjoin K {ad D.L K (aux_sym_3042 K ι *ᵥ a)} := by
  have l : Algebra.adjoin K {ad D₀.L K a} ≤ aux_decl_292 D₀.L K := Algebra.adjoin_le (Set.singleton_subset_iff.2 (aux_mem_lem_683 a))
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ t.aux_eq_lem_1143 a)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, aux_lem_30449]; exact Subalgebra.smul_mem _ (one_mem _) c
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [t.aux_eq_lem_6110 (l u) (l v)]; exact mul_mem p q
theorem of_prime_lem_125 {l : ℕ} [Fact l.Prime] {g : aux_sym_5046 D₀.n ℚ_[l]} (h : g ∈ aux_decl_292 D₀.L ℚ_[l]) (a : aux_sym_5717 D₀.L g) : aux_sym_5717 D.L (t.ex _ g) :=
  aux_lem_25151 (t.aux_lem_8271 h a.1.2) (mul_eq_one_comm.1 (t.aux_eq_lem_7269 h (aux_lem_273 a.1).1)) ((aux_sym_10707 one_pos.le).1 ((t.aux_lem_14433 _).trans
    ((aux_sym_10707 one_pos.le).2 a.2.1))) ((aux_sym_10707 one_pos.le).1 ((t.aux_lem_14433 _).trans ((aux_sym_10707 one_pos.le).2 a.2.2)))
include t in
theorem aux_sym_5619 {ω} (w : ω ∈ W.auxDef_2239 D₀) : ∃ ω' ∈ W.auxDef_2239 D, ι * ω = ω' * ι := by
  have h : ω ∈ aux_decl_292 D₀.L ℚ := aux_iff_lem_389.2 fun X c => aux_eq_lem_2951 D₀.mem (aux_sym_3892.2 w) c
  refine ⟨t.ex ℚ ω, t.top (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t.ex ℚ ω) ∘ₗ aux_sym_5248 D.L ℚ)
    (LinearMap.mulRight ℚ (t.ex ℚ ω) ∘ₗ aux_sym_5248 D.L ℚ)) fun X c v => show _ * ad D.L ℚ _ = ad D.L ℚ _ * _ from ?_, (t.aux_eq_lem_16650 h).symm⟩
  rw [aux_eq_lem_2242 (aux_mem_lem_1184 c), ← mul_assoc, aux_iff_lem_389.1 (t.aux_mem_lem_2058 h) _ (aux_mem_lem_1184 c), mul_assoc, mul_assoc, ← t.aux_eq_lem_1143, ← t.aux_eq_lem_6110 h (aux_mem_lem_683 _),
    ← t.aux_eq_lem_6110 (aux_mem_lem_683 _) h, w]
end aux_sym_1042
omit [CharZero K]
theorem aux_lem_16080 {α α' : aux_sym_5046 D.n ℚ} (a : aux_sym_10576 D.L α) (i : α * α' = 1) {x} (h : x ∈ D.X) (h' : aux_sym_816 α x ∈ D.X) : D.Hom D α :=
  ⟨a, fun y u => (connectedComponentIn_eq h').ge (aux_mem_lem_231 (α := aux_sym_4062 α) (fun _ => (of_ring_hom_lem_115 (Rat.castHom ℝ) a).aux_sym_8060
    ((aux_eq_lem_15563 α α').symm.trans ((congrArg aux_sym_4062 i).trans aux_eq_lem_4667))) ((connectedComponentIn_eq h).le u))⟩
end aux_sym_6671.E7
