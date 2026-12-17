module
public import Proofs.WittVector.WittMvpolySubmodule124
import Proofs.WittVector.WittMvpolyRingHomEq23
import Proofs.WittVector.WittMvpolyRingHom51

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem aux_lem_23598 (z : aux_sym_3628 p ι S) (v : aux_sym_384 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
theorem aux_eq_lem_8218 {z z' : aux_sym_3628 p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' :=
  algHom_ext fun v => by rw [aux_lem_23598, aux_lem_23598]; exact AuxNs5079.witt_coeff_iff_lem_4.1 (h _) _ v.2
theorem aux_eq_lem_16167 (φ : S →ₐ[K] S') (z : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    φ (ev K dep z Q) = ev K dep (aux_sym_3628.map (φ : S →+* S') z) Q := by
  rw [← AlgHom.comp_apply]; congr 1; ext v; simp [aux_lem_23598, aux_sym_3628.map]
theorem aux_sym_3628.eq_of_ring_hom_lem_9 (f : S →+* S') (x y : aux_sym_3628 p ι S) :
    aux_sym_3628.map f (x + y) = aux_sym_3628.map f x + aux_sym_3628.map f y :=
  _root_.funext fun _ => _root_.map_add (WittVector.map f) _ _
theorem aux_sym_3628.eq_of_ring_hom_lem_69 (f : S →+* S') (z : ι → ℤ) : aux_sym_3628.map f (wittDef_21 p S z) = wittDef_21 p S' z :=
  _root_.funext fun _ => _root_.map_intCast (WittVector.map f) _
theorem witt_lem_63 (z : aux_sym_3628 p ι S) (l : ι) :
    WittVector.truncate (dep l) (aux_sym_3628.map (ev K dep z : AuxStruct4 K dep →+* S) (aux_sym_3790 p dep K) l) =
      WittVector.truncate (dep l) (z l) :=
  AuxNs5079.witt_coeff_iff_lem_4.2 fun j h => by
    simp [aux_sym_3628.map, AuxNs5079.coeff_eq_lem_45 h, AuxNs5079.auxDef_156]; exact aux_lem_23598 _ _
theorem aux_eq_lem_5603 (Q : AuxStruct4 K dep) : ev K dep (aux_sym_3790 p dep K) Q = Q := by
  simp [ev, AuxNs5079.coeff_lem_88]
theorem aux_lem_19101 (Q : AuxStruct4 K dep) : ev K dep (0 : aux_sym_3628 p ι K) Q = constantCoeff Q := by
  simp [ev]
theorem witt_eq_lem_2 [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ}
    (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (wittDef_21 p S z l) = WittVector.truncate n (wittDef_21 p S z' l) := by
  have := TruncatedWittVector.charP_zmod p n
  have e : WittVector.truncate n (z l : WittVector p (ZMod p)) =
      WittVector.truncate n (z' l : WittVector p (ZMod p)) := by
    rw [_root_.map_intCast, _root_.map_intCast, CharP.intCast_eq_intCast _ (p ^ n)]
    exact_mod_cast h
  simp only [wittDef_21, ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z l),
    ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z' l)]
  exact AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => by
    simp only [WittVector.map_coeff, AuxNs5079.witt_coeff_iff_lem_4.1 e j hj]
theorem coeff_eq_lem_134 (z : ι → ℤ) (l : ι) : (wittDef_21 p S z l).coeff 0 = (z l : S) :=
  _root_.map_intCast (WittVector.constantCoeff (p := p)) (z l)
theorem aux_eq_lem_4613 (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) : D p K I Q = (aux_sym_1175 p dep K Q).coeff I := rfl
private theorem aux_sym_3628.aux_eq_lem_195 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E)
    (f : A →+* B) (z : aux_sym_3628 p ι A) : aux_sym_3628.map g (aux_sym_3628.map f z) = aux_sym_3628.map (g.comp f) z := rfl
private theorem aux_sym_3628.aux_eq_zero_lem_15 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    aux_sym_3628.map f (0 : aux_sym_3628 p ι A) = 0 :=
  _root_.funext fun _ => _root_.map_zero (WittVector.map f)
private theorem eq_of_ring_hom_lem_99 {A B : Type} [CommRing A] [CommRing B] (f : AuxStruct4 A dep →+* AuxStruct4 B dep)
    (hf : ∀ v, f (X v) = X v) : aux_sym_3628.map f (aux_sym_3790 p dep A) = aux_sym_3790 p dep B := by
  refine _root_.funext fun l => WittVector.ext fun j => ?_
  simp only [aux_sym_3628.map, aux_sym_3790, WittVector.map_coeff, WittVector.coeff_mk]
  split_ifs
  exacts [hf _, _root_.map_zero f]
omit [Fact p.Prime] in
private theorem mvpoly_alg_hom_eq_lem_26 (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3790 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  induction Q using MvPolynomial.induction_on <;>
    simp_all [aux_lem_23598, AuxNs5079.coeff_lem_88, MvPolynomial.algebraMap_apply]
private theorem ring_hom_eq_lem_88 (y : aux_sym_3628 p ι S) (R : AuxStruct4 K dep) :
    ev K dep (aux_sym_3628.map (C : S →+* AuxStruct4 S dep) y) R = C (ev K dep y R) := by
  induction R using MvPolynomial.induction_on <;>
    simp_all [aux_lem_23598, aux_sym_3628.map, MvPolynomial.algebraMap_apply]
omit [Fact p.Prime] in
private theorem ring_hom_alg_hom_eq_lem_35 (φ : AuxStruct4 K dep →ₐ[K] S) : (φ : AuxStruct4 K dep →+* S).comp C = algebraMap K S :=
  RingHom.ext (algHom_C φ)
variable (K dep) in
private def aux_sym_352 (x η : aux_sym_3628 p ι S) : AuxStruct4 (AuxStruct4 K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem aux_eq_lem_1972 (x η : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    aux_sym_352 dep K x η (aux_sym_1175 p dep K Q) = ev K dep (x + η) Q := by
  rw [aux_sym_1175, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.aux_eq_lem_195, show ((aux_sym_352 dep K x η : AuxStruct4 (AuxStruct4 K dep) dep →+* S).comp C)
    = (ev K dep x : AuxStruct4 K dep →+* S) from RingHom.ext fun q => by simp [aux_sym_352]]
  refine congr($(aux_eq_lem_8218 fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, witt_lem_63]
  exact congrArg _ (AuxNs5079.witt_coeff_iff_lem_4.2 fun j h => by
    simp only [aux_sym_3628.map, WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 h]
    exact aevalTower_X _ _ _)
omit [Fact p.Prime] in
private theorem aux_eq_lem_5234 (x η : aux_sym_3628 p ι S) (I : aux_sym_87 dep) (R : AuxStruct4 K dep) :
    aux_sym_352 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [show monomial I R = C R * monomial I 1 by rw [C_mul_monomial, mul_one], _root_.map_mul]
  congr 1
  · exact aevalTower_C _ _ _
  · show eval₂ _ _ _ = aeval _ _
    rw [eval₂_monomial, aeval_monomial, _root_.map_one, _root_.map_one]
omit [Fact p.Prime] in
private theorem aux_eq_lem_1670 (x η : aux_sym_3628 p ι S) {G : AuxStruct4 (AuxStruct4 K dep) dep} {s : Finset (aux_sym_87 dep)}
    (hs : G.support ⊆ s) :
    aux_sym_352 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  simp only [_root_.map_sum, aux_eq_lem_5234]
  exact Finset.sum_subset hs fun I _ h => by simp only [mem_support_iff, not_not] at h; simp [h]
theorem aux_decl_174 (x η : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) {s : Finset (aux_sym_87 dep)}
    (hs : (aux_sym_1175 p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← aux_eq_lem_1972, aux_eq_lem_1670 _ _ hs]; rfl
private theorem ring_hom_coeff_lem (x : aux_sym_3628 p ι S) (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    (ev K dep (aux_sym_3628.map (C : S →+* AuxStruct4 S dep) x + aux_sym_3790 p dep S) Q).coeff I =
      ev K dep x (D p K I Q) := by
  classical
  rw [aux_decl_174 _ _ Q (Finset.subset_insert I _)]
  simp [ring_hom_eq_lem_88, mvpoly_alg_hom_eq_lem_26, coeff_sum, coeff_monomial]
theorem aux_lem_13119 : D p K (0 : aux_sym_87 dep) = 1 := by
  classical
  refine LinearMap.ext fun Q => ?_
  have := aux_decl_174 (aux_sym_3790 p dep K) 0 Q (Finset.subset_insert 0 (aux_sym_1175 p dep K Q).support)
  simp only [add_zero, aux_eq_lem_5603] at this
  simp only [ev, Pi.zero_apply, WittVector.zero_coeff, aeval_zero',
    constantCoeff_monomial] at this
  simpa using this.symm
theorem coeff_eq_lem_158 (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← aux_lem_19101 (p := p), ← ring_hom_coeff_lem, aux_sym_3628.aux_eq_zero_lem_15, zero_add, aux_eq_lem_5603]
theorem aux_lem_3213 [DecidableEq ι] (I : aux_sym_87 dep) (Q R : AuxStruct4 K dep) :
    D p K I (Q * R) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  simp only [aux_eq_lem_4613, _root_.map_mul, coeff_mul]
theorem aux_eq_lem_3130 [DecidableEq ι] {I a : aux_sym_87 dep} {Q : AuxStruct4 K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, aux_sym_8248 p b = aux_sym_8248 p a + aux_sym_8248 p I :=
  AuxNs5079.eq_of_coeff_lem ha
theorem aux_lem_15156 [Finite ι] [DecidableEq ι] (w : ι → ℕ) :
    {a : aux_sym_87 dep | aux_sym_8248 p a = w}.Finite :=
  (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun v : aux_sym_384 dep => w v.1.1)).subset
    fun a ha => ⟨zero_le, fun v => by
      show a v ≤ w v.1.1
      rw [← show aux_sym_8248 p a = w from ha]
      exact Finsupp.le_weight _ (by simp [(Fact.out : p.Prime).ne_zero]) a⟩
private theorem coeff_sum_eq_of_finset_lem_9 (I J : aux_sym_87 dep) (Q : AuxStruct4 K dep) {s : Finset (aux_sym_87 dep)}
    (hs : (aux_sym_1175 p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  rw [← aux_eq_lem_5603 (p := p) (D p K I (D p K J Q)), ← ring_hom_coeff_lem, ← ring_hom_coeff_lem, aux_sym_3628.eq_of_ring_hom_lem_9,
    add_assoc, aux_decl_174 _ _ Q hs]
  simp [coeff_sum, ring_hom_eq_lem_88, aux_eq_lem_5603, ring_hom_coeff_lem, mvpoly_alg_hom_eq_lem_26, coeff_map, smul_eq_C_mul,
    mul_comm]
private theorem coeff_eq_lem_67 (I J : aux_sym_87 dep) (R : AuxStruct4 K dep) :
    (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  conv_lhs => rw [aux_eq_lem_4613, aux_sym_1175, add_comm, aux_decl_174 _ _ R (Finset.subset_insert I _)]
  simp [ring_hom_eq_lem_88, aux_eq_lem_5603, mvpoly_alg_hom_eq_lem_26, coeff_sum, coeff_map, coeff_monomial, mul_comm _ (C _)]
theorem coeff_sum_mem_lem_7 [Finite ι] [DecidableEq ι] (I J : aux_sym_87 dep) :
    D p K I * D p K J =
      ∑ L ∈ (aux_lem_15156 (p := p) (aux_sym_8248 p I + aux_sym_8248 p J)).toFinset,
        (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    coeff_sum_eq_of_finset_lem_9 I J Q (Finset.subset_union_right
      (s₁ := (aux_lem_15156 (p := p) (dep := dep) (aux_sym_8248 p I + aux_sym_8248 p J)).toFinset))]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  by_cases h : (D p K J (monomial L 1)).coeff I = 0
  · simp [h]
  obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 (mem_support_iff.2 h)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  exact (hL (by simpa using e)).elim
theorem aux_lem_14616 (I J : aux_sym_87 dep) : Commute (D p K I) (D p K J) :=
  LinearMap.ext fun Q => by simp only [Module.End.mul_apply, coeff_sum_eq_of_finset_lem_9 _ _ Q subset_rfl, coeff_eq_lem_67 I J]
theorem aux_lem_10795 {A : Type} [CommRing A] (f : K →+* A) (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  have aux_sym_2202 : aux_sym_3628.map (MvPolynomial.map (MvPolynomial.map f))
      (aux_sym_3628.map C (aux_sym_3790 p dep K) + aux_sym_3790 p dep (AuxStruct4 K dep)) =
        aux_sym_3628.map C (aux_sym_3790 p dep A) + aux_sym_3790 p dep (AuxStruct4 A dep) := by
    rw [aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.aux_eq_lem_195, map_comp_C, ← aux_sym_3628.aux_eq_lem_195, eq_of_ring_hom_lem_99 _ fun _ => map_X _ _,
      eq_of_ring_hom_lem_99 _ fun _ => map_X _ _]
  rw [aux_eq_lem_4613, aux_eq_lem_4613, ← coeff_map]
  refine congrArg (fun P : AuxStruct4 (AuxStruct4 A dep) dep => P.coeff I) ?_
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add Q R hQ hR => simp [hQ, hR]
  | mul_X Q v ih =>
    rw [_root_.map_mul, _root_.map_mul, map_X, _root_.map_mul, ih, aux_sym_1175, aux_sym_1175, aux_lem_23598, aux_lem_23598, ← aux_sym_2202,
      _root_.map_mul]; rfl
theorem alg_hom_eq_lem_264 (y : aux_sym_3628 p ι K) (x : aux_sym_3628 p ι S) (Q : AuxStruct4 K dep) :
    ev K dep x (aux_sym_79 dep K y Q) = ev K dep (aux_sym_3628.map (algebraMap K S) y + x) Q := by
  rw [aux_sym_79, aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.aux_eq_lem_195, ring_hom_alg_hom_eq_lem_35]
  refine congr($(aux_eq_lem_8218 fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, witt_lem_63]
theorem aux_eq_lem_9178 : aux_sym_79 dep K (0 : aux_sym_3628 p ι K) = AlgHom.id K _ :=
  AlgHom.ext fun Q => by simp [aux_sym_79, aux_sym_3628.aux_eq_zero_lem_15, aux_eq_lem_5603]
theorem aux_eq_lem_2881 (y y' : aux_sym_3628 p ι K) (Q : AuxStruct4 K dep) :
    aux_sym_79 dep K (y + y') Q = aux_sym_79 dep K y (aux_sym_79 dep K y' Q) := by
  simp only [aux_sym_79]
  rw [aux_eq_lem_16167, aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.aux_eq_lem_195, ring_hom_alg_hom_eq_lem_35, algebraMap_eq]
  refine congr($(aux_eq_lem_8218 fun l => ?_) Q)
  simp only [Pi.add_apply, _root_.map_add, witt_lem_63]; abel
theorem aux_eq_lem_2235 {y y' : aux_sym_3628 p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    aux_sym_79 dep K y = aux_sym_79 dep K y' :=
  aux_eq_lem_8218 fun l => by
    simp only [Pi.add_apply, _root_.map_add]
    congr 1
    exact AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => by
      simp only [aux_sym_3628.map, WittVector.map_coeff, AuxNs5079.witt_coeff_iff_lem_4.1 (h l) j hj]
theorem coeff_lem_5 (y : aux_sym_3628 p ι K) (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    (aux_sym_79 dep K y Q).coeff I = ev K dep y (D p K I Q) :=
  ring_hom_coeff_lem y I Q
theorem aux_eq_lem_7879 (y : aux_sym_3628 p ι K) (I : aux_sym_87 dep) (Q : AuxStruct4 K dep) :
    aux_sym_79 dep K y (D p K I Q) = D p K I (aux_sym_79 dep K y Q) := by
  rw [← aux_eq_lem_5603 (p := p) (aux_sym_79 dep K y (D p K I Q)), ← aux_eq_lem_5603 (p := p) (D p K I (aux_sym_79 dep K y Q)), alg_hom_eq_lem_264,
    ← ring_hom_coeff_lem, ← ring_hom_coeff_lem, alg_hom_eq_lem_264]
  simp only [aux_sym_3628.eq_of_ring_hom_lem_9, aux_sym_3628.aux_eq_lem_195, IsScalarTower.algebraMap_eq K (AuxStruct4 K dep) (AuxStruct4 (AuxStruct4 K dep) dep),
    algebraMap_eq, add_assoc]
theorem aux_lem_22578 [DecidableEq ι] {y : aux_sym_3628 p ι K} {a : aux_sym_87 dep} {Q : AuxStruct4 K dep}
    (ha : a ∈ (aux_sym_79 dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, aux_sym_8248 p a l ≤ aux_sym_8248 p b l) ∧ ∀ l, y l = 0 → aux_sym_8248 p a l = aux_sym_8248 p b l := by
  rw [mem_support_iff, coeff_lem_5, ev, aeval_def, eval₂_eq] at ha
  obtain ⟨c, hc, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := aux_eq_lem_3130 hc
  refine ⟨b, hb, fun l => by simp [e], fun l hl => ?_⟩
  suffices aux_sym_8248 p c l = 0 by simp [e, this]
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v aux_sym_6589 => ?_
  split_ifs with h
  · exact (aux_sym_8036 (by rw [Finset.prod_eq_zero aux_sym_6589 (by simp [h, hl, Finsupp.mem_support_iff.1 aux_sym_6589]),
      mul_zero])).elim
  · simp
theorem finsupp_eq_zero_lem_9 [DecidableEq ι] (v u : aux_sym_384 dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈
      supported K {t : aux_sym_384 dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [aux_eq_lem_4613, AuxNs5079.coeff_finsupp_eq_lem_13]
  refine ⟨fun h => ?_, fun h => ?_, add_mem ?_ (AuxNs5079.coeff_mem_lem_12 u _)⟩
  · subst h; rw [if_pos rfl, AuxNs5079.coeff_finsupp_eq_zero_lem_2 (by simp [AuxNs5079.aux_sym_277]), add_zero]
  · rw [if_neg (by rintro rfl; simp at h), zero_add,
      AuxNs5079.coeff_finsupp_eq_zero_lem_2 (by
        rintro ⟨h1, h2⟩; rcases h with h | h; exacts [h h1.symm, by omega])]
  · split_ifs
    exacts [one_mem _, zero_mem _]
private theorem finsupp_lem_14 [DecidableEq ι] (v : aux_sym_384 dep) (Q R : AuxStruct4 K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [aux_lem_3213, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
  simp [aux_lem_13119, add_comm]
theorem mvpoly_finsupp_lem_7 [Finite ι] [DecidableEq ι] (v : aux_sym_384 dep) (Q : AuxStruct4 K dep) :
    D p K (Finsupp.single v 1) Q =
      ∑ u : aux_sym_384 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [aux_eq_lem_4613, MvPolynomial.algebraMap_apply, coeff_C, eq_comm (a := (0 : aux_sym_87 dep))]
  | add Q R hQ hR => simp [hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q w h =>
    rw [finsupp_lem_14, h]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, add_comm]
theorem mvpoly_eq_zero_of_finsupp_lem [Finite ι] [DecidableEq ι] {l : ι} {Q : AuxStruct4 K dep}
    (h : ∀ v : aux_sym_384 dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : aux_sym_384 dep)
    (aux_sym_6589 : v.1.1 = l) : pderiv v Q = 0 := by
  suffices ∀ k, ∀ v : aux_sym_384 dep, v.1.1 = l → dep l - v.1.2 = k → pderiv v Q = 0 from
    this _ v aux_sym_6589 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v aux_sym_6589 hk
    have key : ∑ u : aux_sym_384 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q =
        D p K (Finsupp.single v 1) (X v) * pderiv v Q := by
      refine Finset.sum_eq_single v (fun u _ huv => ?_) (by simp)
      by_cases hb : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(finsupp_eq_zero_lem_9 v u).2.1 hb, zero_mul]
      push_neg at hb
      have aux_sym_8036 : v.1.2 ≠ u.1.2 := fun e => huv (AuxNs5079.aux_eq_lem_6485 hb.1 e.symm)
      have hu := u.2
      rw [hb.1, aux_sym_6589] at hu
      rw [ih _ (by omega) u (hb.1.trans aux_sym_6589) rfl, mul_zero]
    have := h v aux_sym_6589
    rwa [mvpoly_finsupp_lem_7, key, (finsupp_eq_zero_lem_9 v v).1 rfl, one_mul] at this
end aux_sym_4249.AuxNs4096.aux_sym_9450
