module
public import Proofs.WittVector.WittMvpolySubmodule23
import Proofs.WittVector.WittMvpolyRingHomEq4
import Proofs.WittVector.WittMvpolyRingHom19

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem aux_lem_23598 (z : aux_sym_3628 p ι S) (v : aux_sym_384 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem aux_eq_lem_8218 {z z' : aux_sym_3628 p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [aux_lem_23598, aux_lem_23598]
  exact AuxNs5079.witt_coeff_iff_lem_4.1 (h v.1.1) v.1.2 v.2

theorem aux_eq_lem_16167 (φ : S →ₐ[K] S') (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    φ (ev K dep z Q) = ev K dep (aux_sym_3628.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (aux_sym_3628.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aux_lem_23598, aux_lem_23598, aux_sym_3628.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem aux_sym_3628.eq_of_ring_hom_lem_9 (f : S →+* S') (x y : aux_sym_3628 p ι S) : aux_sym_3628.map f (x + y) = aux_sym_3628.map f x + aux_sym_3628.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem aux_sym_3628.eq_of_ring_hom_lem_69 (f : S →+* S') (z : ι → ℤ) : aux_sym_3628.map f (wittDef_21 p S z) = wittDef_21 p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem witt_lem_63 (z : aux_sym_3628 p ι S) (l : ι) :
    WittVector.truncate (dep l) (aux_sym_3628.map (ev K dep z : AuxStruct4 K dep →+* S) (aux_sym_3790 p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
  rw [aux_sym_3628.map, WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 hj]
  exact aux_lem_23598 z _

theorem aux_eq_lem_5603 (Q : AuxStruct4 K dep) : ev K dep (aux_sym_3790 p dep K) Q = Q := by
  have : ev K dep (aux_sym_3790 p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [aux_lem_23598, AuxNs5079.coeff_lem_88]
    rfl
  exact DFunLike.congr_fun this Q

theorem aux_lem_19101 (Q : AuxStruct4 K dep) : ev K dep (0 : aux_sym_3628 p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : aux_sym_3628 p ι K) = aeval (0 : aux_sym_384 dep → K) := by
    refine algHom_ext fun v => ?_
    rw [aux_lem_23598, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl

theorem witt_eq_lem_2 [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (wittDef_21 p S z l) = WittVector.truncate n (wittDef_21 p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : wittDef_21 p S z' l = wittDef_21 p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [wittDef_21, wittDef_21, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

theorem coeff_eq_lem_134 (z : ι → ℤ) (l : ι) : (wittDef_21 p S z l).coeff 0 = (z l : S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)

theorem aux_eq_lem_4613 (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) : D p K I Q = (aux_sym_1175 p dep K Q).coeff I := rfl

private theorem aux_sym_3628.aux_eq_lem_195 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : aux_sym_3628 p ι A) : aux_sym_3628.map g (aux_sym_3628.map f z) = aux_sym_3628.map (g.comp f) z := by
  funext l
  ext j
  simp only [aux_sym_3628.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem aux_sym_3628.aux_eq_zero_lem_15 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    aux_sym_3628.map f (0 : aux_sym_3628 p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem eq_of_ring_hom_lem_99 {A B : Type} [CommRing A] [CommRing B] (f : AuxStruct4 A dep →+* AuxStruct4 B dep)
    (hf : ∀ v, f (X v) = X v) : aux_sym_3628.map f (aux_sym_3790 p dep A) = aux_sym_3790 p dep B := by
  funext l
  ext1 j
  rw [aux_sym_3628.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [AuxNs5079.coeff_eq_lem_45 hj, AuxNs5079.coeff_eq_lem_45 hj, hf]
  · simp [aux_sym_3790, hj]

omit [Fact p.Prime] in
private theorem mvpoly_alg_hom_eq_lem_26 (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3790 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aux_sym_3790 p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [aux_lem_23598, AuxNs5079.coeff_lem_88, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def aux_sym_352 (x η : aux_sym_3628 p ι S) : AuxStruct4 (AuxStruct4 K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem aux_eq_lem_1972 (x η : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    aux_sym_352 dep K x η (aux_sym_1175 p dep K Q) = ev K dep (x + η) Q := by
  rw [aux_sym_1175, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.aux_eq_lem_195]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, aux_sym_352, aevalTower_comp_C, witt_lem_63]
  congr 1
  refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
  rw [aux_sym_3628.map, WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem aux_eq_lem_5234 (x η : aux_sym_3628 p ι S) (I : aux_sym_87 dep) (R : AuxStruct4 K dep) :
    aux_sym_352 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, aux_sym_352, aevalTower_C]
  simp only [map_pow, aevalTower_X, aux_lem_23598]

omit [Fact p.Prime] in
private theorem aux_eq_lem_1670 (x η : aux_sym_3628 p ι S) {G : AuxStruct4 (AuxStruct4 K dep) dep} {s : Finset (aux_sym_87 dep)} (hs : G.support ⊆ s) :
    aux_sym_352 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => aux_eq_lem_5234 x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem aux_decl_174 (x η : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) {s : Finset (aux_sym_87 dep)} (hs : (aux_sym_1175 p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← aux_eq_lem_1972, aux_eq_lem_1670 x η hs]
  rfl

private theorem ring_hom_coeff_lem (x : aux_sym_3628 p ι S) (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    (ev K dep (aux_sym_3628.map (C : S →+* AuxStruct4 S dep) x + aux_sym_3790 p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (aux_sym_1175 p dep K Q) =
      ev K dep (aux_sym_3628.map (C : S →+* AuxStruct4 S dep) x + aux_sym_3790 p dep S) Q := by
    rw [aux_sym_1175, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.aux_eq_lem_195,
      eq_of_ring_hom_lem_99 (A := AuxStruct4 K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
    rw [aux_sym_3628.map, aux_sym_3628.map, WittVector.map_coeff, WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 hj]
    exact (map_C _ _).trans (congrArg C (aux_lem_23598 x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem aux_lem_13119 : D p K (0 : aux_sym_87 dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (aux_sym_352 dep K (aux_sym_3790 p dep K) 0 : AuxStruct4 (AuxStruct4 K dep) dep →+* AuxStruct4 K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, aux_sym_352, aevalTower_C, aux_eq_lem_5603, constantCoeff_C]
    · rw [RingHom.coe_coe, aux_sym_352, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := aux_eq_lem_1972 (aux_sym_3790 p dep K) 0 Q
  rw [add_zero, aux_eq_lem_5603, ← RingHom.coe_coe, h] at h'
  exact h'

theorem coeff_eq_lem_158 (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← aux_lem_19101 (p := p), ← ring_hom_coeff_lem, aux_sym_3628.aux_eq_zero_lem_15, zero_add, aux_eq_lem_5603]

theorem aux_lem_3213 [DecidableEq ι] (I : aux_sym_87 dep) (Q R : AuxStruct4 K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [aux_eq_lem_4613, map_mul, coeff_mul]
  rfl

theorem aux_eq_lem_3130 [DecidableEq ι] {I a : aux_sym_87 dep} {Q : AuxStruct4 K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, aux_sym_8248 p b = aux_sym_8248 p a + aux_sym_8248 p I := by
  exact AuxNs5079.eq_of_coeff_lem ha

theorem aux_lem_15156 [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : aux_sym_87 dep | aux_sym_8248 p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : aux_sym_384 dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : aux_sym_384 dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem coeff_sum_eq_of_finset_lem_9 (I J : aux_sym_87 dep) (Q : AuxStruct4 K dep) {s : Finset (aux_sym_87 dep)} (hs : (aux_sym_1175 p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : AuxStruct4 K dep, ev K dep (aux_sym_3628.map (C : AuxStruct4 (AuxStruct4 K dep) dep →+* AuxStruct4 (AuxStruct4 (AuxStruct4 K dep) dep) dep)
      (aux_sym_3628.map (C : AuxStruct4 K dep →+* AuxStruct4 (AuxStruct4 K dep) dep) (aux_sym_3790 p dep K))) R = C (C R) := fun R => by
    rw [aux_sym_3628.aux_eq_lem_195]
    have h := aux_eq_lem_16167 (IsScalarTower.toAlgHom K (AuxStruct4 K dep) (AuxStruct4 (AuxStruct4 (AuxStruct4 K dep) dep) dep)) (aux_sym_3790 p dep K) R
    rw [aux_eq_lem_5603] at h
    exact h.symm
  rw [aux_eq_lem_4613 I, aux_sym_1175, ← ring_hom_coeff_lem, aux_sym_3628.eq_of_ring_hom_lem_9, add_assoc, aux_decl_174 _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, ring_hom_coeff_lem, mvpoly_alg_hom_eq_lem_26, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem coeff_eq_lem_67 (I J : aux_sym_87 dep) (R : AuxStruct4 K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : AuxStruct4 K dep, ev K dep (aux_sym_3628.map (C : AuxStruct4 K dep →+* AuxStruct4 (AuxStruct4 K dep) dep) (aux_sym_3790 p dep K)) T = C T := fun T => by
    have h := aux_eq_lem_16167 (IsScalarTower.toAlgHom K (AuxStruct4 K dep) (AuxStruct4 (AuxStruct4 K dep) dep)) (aux_sym_3790 p dep K) T
    rw [aux_eq_lem_5603] at h
    exact h.symm
  rw [aux_eq_lem_4613 J, aux_sym_1175, add_comm, aux_decl_174 _ _ R (s := insert I (aux_sym_1175 p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, mvpoly_alg_hom_eq_lem_26, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, mvpoly_alg_hom_eq_lem_26, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem coeff_sum_mem_lem_7 [Finite ι] [DecidableEq ι] (I J : aux_sym_87 dep) :
    D p K I * D p K J =
      ∑ L ∈ (aux_lem_15156 (p := p) (aux_sym_8248 p I + aux_sym_8248 p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    coeff_sum_eq_of_finset_lem_9 I J Q (s := (aux_lem_15156 (p := p) (aux_sym_8248 p I + aux_sym_8248 p J)).toFinset ∪ (aux_sym_1175 p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem aux_lem_14616 (I J : aux_sym_87 dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, coeff_sum_eq_of_finset_lem_9 I J Q subset_rfl, coeff_sum_eq_of_finset_lem_9 J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [coeff_eq_lem_67]

theorem aux_lem_10795 {A : Type} [CommRing A] (f : K →+* A) (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := ring_hom_coeff_lem (aux_sym_3790 p dep A) I Q
  rw [mvpoly_alg_hom_eq_lem_26] at h
  refine Eq.trans ?_ h
  rw [aux_eq_lem_4613, aux_sym_1175, ev, ev]
  exact congrArg (fun G : AuxStruct4 (AuxStruct4 A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem alg_hom_eq_lem_264 (y : aux_sym_3628 p ι K) (x : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    ev K dep x (aux_sym_79 dep K y Q) = ev K dep (aux_sym_3628.map (algebraMap K S) y + x) Q := by
  rw [aux_sym_79, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.aux_eq_lem_195]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  have hC : (ev K dep x : AuxStruct4 K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, witt_lem_63, hC]

theorem aux_eq_lem_9178 : aux_sym_79 dep K (0 : aux_sym_3628 p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [aux_sym_79, aux_sym_3628.aux_eq_zero_lem_15, zero_add, aux_eq_lem_5603]
  rfl

theorem aux_eq_lem_2881 (y y' : aux_sym_3628 p ι K) (Q : AuxStruct4 K dep) : aux_sym_79 dep K (y + y') Q = aux_sym_79 dep K y (aux_sym_79 dep K y' Q) := by
  conv_rhs => rw [aux_sym_79, alg_hom_eq_lem_264]
  rw [aux_sym_79, aux_sym_3628.eq_of_ring_hom_lem_9, add_comm (aux_sym_3628.map _ y), add_assoc]
  rfl

theorem aux_eq_lem_2235 {y y' : aux_sym_3628 p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    aux_sym_79 dep K y = aux_sym_79 dep K y' := by
  refine aux_eq_lem_8218 fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
  rw [aux_sym_3628.map, aux_sym_3628.map, WittVector.map_coeff, WittVector.map_coeff, AuxNs5079.witt_coeff_iff_lem_4.1 (h l) j hj]

theorem coeff_lem_5 (y : aux_sym_3628 p ι K) (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    (aux_sym_79 dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact ring_hom_coeff_lem y I Q

theorem aux_eq_lem_7879 (y : aux_sym_3628 p ι K) (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    aux_sym_79 dep K y (D p K I Q) = D p K I (aux_sym_79 dep K y Q) := by
  rw [aux_eq_lem_4613 I (aux_sym_79 dep K y Q), aux_sym_1175, alg_hom_eq_lem_264, aux_sym_79, ← ring_hom_coeff_lem, aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.aux_eq_lem_195, add_assoc]
  rfl

theorem aux_lem_22578 [DecidableEq ι] {y : aux_sym_3628 p ι K} {a : aux_sym_87 dep} {Q : AuxStruct4 K dep} (ha : a ∈ (aux_sym_79 dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, aux_sym_8248 p a l ≤ aux_sym_8248 p b l) ∧ ∀ l, y l = 0 → aux_sym_8248 p a l = aux_sym_8248 p b l := by
  rw [mem_support_iff, coeff_lem_5, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : aux_sym_8248 p c l = 0 := by
    rw [aux_sym_8248, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v aux_sym_6589 => ?_
    have h_step_756 : v.1.1 ≠ l := by
      rintro rfl
      refine aux_sym_8036 ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero aux_sym_6589, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 aux_sym_6589)]
    simp [h_step_756]
  rw [e, Pi.add_apply, h0, zero_add]

theorem finsupp_eq_zero_lem_9 [DecidableEq ι] (v u : aux_sym_384 dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t : aux_sym_384 dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [aux_eq_lem_4613, AuxNs5079.coeff_finsupp_eq_lem_13]
  refine ⟨?_, fun h => ?_, add_mem ?_ (AuxNs5079.coeff_mem_lem_12 u _)⟩
  · rintro rfl
    rw [AuxNs5079.coeff_finsupp_eq_zero_lem_2 fun h => lt_irrefl _ h.2]
    simp
  · have aux_sym_8036 : u ≠ v := by
      rintro rfl
      simp at h
    rw [AuxNs5079.coeff_finsupp_eq_zero_lem_2 fun aux_sym_6589 => h.elim (fun h => h aux_sym_6589.1.symm) fun h => lt_asymm h aux_sym_6589.2]
    simp [aux_sym_8036]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem finsupp_lem_14 [DecidableEq ι] (v : aux_sym_384 dep) (Q R : AuxStruct4 K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [aux_lem_3213, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [aux_lem_13119, add_comm]

theorem mvpoly_finsupp_lem_7 [Finite ι] [DecidableEq ι] (v : aux_sym_384 dep) (Q : AuxStruct4 K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : aux_sym_384 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : aux_sym_87 dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [aux_eq_lem_4613, algHom_C]
    change (C (C c) : AuxStruct4 (AuxStruct4 K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [finsupp_lem_14, hQ, Finset.sum_mul]
    have h : Q * D p K (Finsupp.single v 1) (X u) =
        ∑ t : aux_sym_384 dep, D p K (Finsupp.single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

theorem mvpoly_eq_zero_of_finsupp_lem [Finite ι] [DecidableEq ι] {l : ι} {Q : AuxStruct4 K dep}
    (h : ∀ v : aux_sym_384 dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : aux_sym_384 dep) (aux_sym_6589 : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := mvpoly_finsupp_lem_7 (p := p) v Q
    rw [h v aux_sym_6589, Finset.sum_eq_single v, (finsupp_eq_zero_lem_9 v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(finsupp_eq_zero_lem_9 v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans aux_sym_6589
        have h_step_21305 : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (AuxNs5079.aux_eq_lem_6485 hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end aux_sym_4249.AuxNs4096.aux_sym_9450
