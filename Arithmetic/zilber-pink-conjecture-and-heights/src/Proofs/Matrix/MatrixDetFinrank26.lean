import Proofs.MvPolynomial.MvpolyMatrixDetEq77
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.IntermediateField.IntermediateFieldPolyMatrixMem5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix Complex aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L Filter Topology
variable {D : AuxStruct54} {s : AuxStruct242} {E : aux_sym_2504 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : aux_sym_5046 s.s.N ℂ} {x y : aux_sym_3583 D.n ℝ}
  {Z Z' a : aux_sym_3583 s.s.N ℂ} {Λ : aux_sym_5566.AuxStruct24 s.l} {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℤ}

theorem aux_lem_620 (h : AuxNs1402 s.H s.μ Λ Z) : AuxNs1402 s.H s.μ Λ (-Z) := fun i e => h i (neg_ne_zero.1 e)
theorem aux_lem_26429 (h : AuxNs1402 s.H s.μ Λ Z) (k : AuxNs1402 s.H s.μ Λ Z') : AuxNs1402 s.H s.μ Λ (Z + Z') :=
  aux_sym_8288.add (H := s.H) (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ Λ}) h k
theorem aux_mem_lem_201 (h : aux_sym_5458 s.H Λ q) (k : a ∈ aux_sym_8722 s Λ) : q *ᵥ a ∈ aux_sym_8722 s Λ := 
  show aux_sym_8288 s.H Λ (q *ᵥ a) from h.aux_sym_192 (show aux_sym_8288 s.H Λ a from k) fun _ b _ c => Λ.add_mem b c
theorem complex_lem_288 (k : a ∈ aux_sym_8722 s Λ) : AuxNs1402 s.H s.μ Λ (AuxNs51 s.H s.μ ℂ *ᵥ a) :=
  aux_lem_22630 (by rw [mulVec_mulVec, AuxStruct26]) (aux_mem_lem_201 (aux_lem_25459 Λ.zero_mem _) k)
theorem aux_iff_lem_346 : aux_sym_6854 s Λ a ↔ ∀ Z, AuxNs1402 s.H s.μ Λ Z → AuxNs51 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ a ∈ aux_sym_8722 s Λ :=
  forall₂_congr fun Z _ => forall_congr' fun i => by
    rw [AuxNs51, mulVec_diagonal]; split_ifs with h <;> simp [h]
theorem aux_lem_15554 (h : auxDef_3608 s.H Λ q) (f : AuxNs6441 s.H s.μ q) (k : aux_sym_6854 s Λ a) : aux_sym_6854 s Λ (q *ᵥ a) := aux_iff_lem_346.2 fun Z l i n => by
  by_contra c
  obtain ⟨P, e⟩ := (((aux_sym_123.aux_decl_6.smul (-1)).ex (.const (q *ᵥ a))).aux_sym_378 (AuxNs51 s.H s.μ ℂ)).ev i
  simp only [neg_one_smul] at e
  refine n ((e Z).symm.trans (one_smul ℂ Z ▸ congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z)
    P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (nhdsWithin_univ (0 : ℂ) ▸ eventually_nhds_of_complex_lem_2
      (g := fun z : ℂ => ex s.H (-(z • Z)) * q) ((continuous_lem_131.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
        simpa only [zero_smul, neg_zero, aux_sym_8114, one_mul] using (aux_sym_1573 s).aux_lem_27439 h f)) fun z u => (e (z • Z)).trans ?_)) 1))
  have b := aux_lem_31527 ((aux_sym_1573 s).aux_lem_4144 (aux_lem_620 (of_complex_lem_916 l z))) h
  obtain ⟨W, ⟨w, g⟩, -⟩ := (aux_sym_1573 s).aux_sym_7269 b u
  have := complex_lem_288 (aux_mem_lem_201 (aux_lem_31527 b ((aux_sym_1573 s).aux_lem_4144 w)).2 (aux_iff_lem_346.1 k W w))
  rw [mulVec_mulVec, mulVec_mulVec, ((aux_sym_1573 s).aux_iff_lem_1314.1 g).1, mulVec_mulVec, mul_assoc, mul_assoc, (aux_lem_8271 (complex_eq_zero_lem_43 w)).2, mul_one,
    ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact by_contra fun n => c (this i n).2
theorem aux_eq_lem_3542 (p : AuxNs30 s E Z x) (p' : AuxNs30 s E Z' x) (l : AuxNs1402 s.H s.μ ⊤ Z) (l' : AuxNs1402 s.H s.μ ⊤ Z') : Z = Z' := by
  obtain ⟨q, -, f, e⟩ := aux_eq_lem_7591 (aux_iff_lem_1267.2 p) (aux_iff_lem_1267.2 p')
  obtain ⟨-, ⟨S, h⟩, -⟩ := aux_sym_1498.1 (aux_iff_lem_1267.2 p)
  have := (aux_sym_1573 s).aux_eq_zero_lem_1702 f
  have k : (q * (ex s.H (-Z) * E) : Matrix _ _ ℂ) = ex s.H (-Z' + Z) * (ex s.H (-Z) * E) := e.symm.trans (by
    rw [← Matrix.mul_assoc, ← (aux_sym_1573 s).aux_lem_32162 (aux_lem_26429 (aux_lem_620 l') l) (aux_lem_620 l), add_neg_cancel_right])
  rwa [← h.aux_sym_4847 (aux_sym_1573 s).h, mulVec_mulVec _ q, k, ← mulVec_mulVec, h.aux_sym_4847, (aux_sym_1573 s).aux_eq_lem_10024 (aux_lem_26429 (aux_lem_620 l') l), mulVec_add, (aux_sym_1573 s).aux_eq_zero_lem_1660, zero_add, aux_eq_lem_5308 (aux_lem_26429 (aux_lem_620 l') l),
    neg_add_eq_zero, eq_comm] at this
theorem aux_lem_5686 : Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 U : Set (aux_sym_3583 D.n ℝ))) = aux_sym_13 U := le_antisymm (Submodule.span_le.2
  (Set.image_subset_iff.2 fun _ a => aux_lem_3956.2 fun φ => aux_lem_33201.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)))
  (Submodule.span_mono (Set.image_subset_iff.2 fun _ a => ⟨_, aux_sym_7515 a, rfl⟩))
theorem mem_of_complex_lem_141 (G : AuxStruct27 D U t y) {v : aux_sym_3583 D.n ℂ} (m : v ∈ aux_sym_13 U) : v ∈ aux_sym_4045 D U t y := by
  have k : ∀ (b : aux_sym_3583 D.n ℝ) (W : Submodule ℂ (aux_sym_3583 D.n ℂ)), (∀ u ∈ U, aux_sym_135 (ad D.L ℝ b *ᵥ aux_sym_8218 u) ∈ W) → ∀ v ∈ aux_sym_13 U,
      ad D.L ℂ (aux_sym_135 b) *ᵥ v ∈ W := fun b W h v m => (Submodule.span_le (p := W.comap (ad D.L ℂ (aux_sym_135 b)).mulVecLin)).2
    (Set.image_subset_iff.2 fun u a => by
      rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, complex_eq_lem_106, ← eq_of_matrix_lem_759]; exact h u a) m
  refine ⟨(congrArg (ad D.L ℂ · *ᵥ v) (funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755])).trans (k (aux_sym_8218 (aux_sym_7755 t)) ⊥ (fun u a => by
    rw [aux_eq_lem_7051, G.2.2.1 u a]; exact funext fun i => by simp [aux_sym_135, aux_sym_8218]) v m), fun x n => ?_⟩
  have := k x _ fun u a => aux_lem_5686.le (Submodule.subset_span ⟨_, (aux_lem_1286 (aux_lem_4423 G.1) n).2.2 u a, rfl⟩)
  rw [aux_lem_5686, aux_sym_298.aux_sym_9507.aux_eq_lem_4368]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (this v m)) (this _ (this v m)))
theorem aux_lem_1767 (p : AuxNs30 s E 0 x) (v : aux_sym_3583 D.n ℂ) : AuxNs51 s.H s.μ ℂ *ᵥ E *ᵥ D.pm x *ᵥ v = AuxNs51 s.H s.μ ℂ *ᵥ E *ᵥ v ∧
    (AuxNs51 s.H s.μ ℂ *ᵥ E *ᵥ v = 0 → D.pm x *ᵥ v = 0) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := aux_sym_1498.1 p
  obtain ⟨a, b⟩ := (aux_sym_2245 (h.aux_sym_3044 m)).1 u
  rw [← complex_eq_lem_664.2.1, iff_of_complex_lem_32, complex_eq_lem_664.2.2] at a
  refine ⟨by rw [aux_eq_lem_16556, (h.aux_eq_lem_7527 _ _).2, mulVec_mulVec, b], fun e => (smul_eq_zero.1 ((aux_sym_298.aux_sym_9507.eq_of_complex_lem_819
    (connectedComponentIn_subset _ _ m) v).symm.trans ((h.ker _).1 ?_ x m))).resolve_left (neg_ne_zero.2 I_ne_zero)⟩
  rw [aux_eq_lem_16556, (h.aux_eq_lem_7527 _ _).2, ← a, ← mulVec_mulVec, e, mulVec_zero]
theorem aux_decl_380 (A : matrixDef_109 s U t y Λ E) (l : AuxNs1402 s.H s.μ Λ Z) (p : AuxNs30 s E Z x) (n : x ∈ D.aux_sym_179 U y) (b : aux_sym_3583 D.n ℂ) :
    D.pm x *ᵥ b ∈ aux_sym_13 U ↔ AuxNs51 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ E *ᵥ b ∈ aux_sym_8722 s Λ := by
  have k := aux_lem_1767 (aux_iff_lem_1267.2 p)
  simp only [← mulVec_mulVec] at k
  refine ⟨fun c i e => (complex_lem_288 (aux_mem_lem_201 ((aux_sym_1573 s).aux_lem_4144 (aux_lem_620 l)).2 (A.2.2.le ⟨_, mem_of_complex_lem_141 A.1 c, rfl⟩)) i (by
    rwa [(k b).1])).2, fun c => ?_⟩
  obtain ⟨b', g, e⟩ := A.2.2.ge (aux_mem_lem_201 ((aux_sym_1573 s).aux_lem_4144 l).2 c)
  rw [sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans ((k (b - b')).2 (by
    rw [mulVec_sub, mulVec_sub, mulVec_sub, e, mulVec_mulVec _ (ex s.H (-Z)) (ex s.H Z), (aux_sym_1573 s).aux_eq_lem_14751 l, one_mulVec,
      mulVec_mulVec _ (AuxNs51 _ _ _) (AuxNs51 _ _ _), AuxStruct26, sub_self])))]
  exact aux_lem_5686.le (g.2 x n)
theorem aux_lem_14228 (A : matrixDef_109 s U t y Λ E) (h : auxDef_3608 s.H Λ q) (f : AuxNs6441 s.H s.μ q) : matrixDef_109 s U t y Λ (q * E) :=
  ⟨A.1, aux_lem_1256 A.2.1 h.1 f, Set.Subset.antisymm (Set.forall_mem_image.2 fun b m => mulVec_mulVec b q E ▸
    aux_mem_lem_201 h.2 (A.2.2.le ⟨b, m, rfl⟩)) fun a m => (A.2.2.ge (aux_mem_lem_201 (aux_lem_28887 h).2 m)).imp fun b e => ⟨e.1, by
      rw [← mulVec_mulVec, e.2, mulVec_mulVec, mul_nonsing_inv _ (det_lem_27 h), one_mulVec]⟩⟩
theorem aux_sym_9828 (p : AuxNs30 s E 0 y) : ∃ n, AuxNs1402 s.H (-s.μ) ⊤ n ∧ AuxNs6441 s.H s.μ (ex s.H n) ∧ ex s.H n *ᵥ aux_sym_65 s = E *ᵥ aux_sym_135 y ∧
    n = -I • (aux_sym_65 s - E *ᵥ aux_sym_135 y) := by
  have u := (aux_sym_1498.1 p).2.2
  have l : AuxNs1402 s.H (-s.μ) ⊤ (-I • (aux_sym_65 s - E *ᵥ aux_sym_135 y)) := fun i e => aux_lem_22630 (Λ := ⊤) (aux_sym_8093.1 u) (fun _ _ => trivial) i
    (right_ne_zero_of_mul e)
  have e : ex s.H (-I • (aux_sym_65 s - E *ᵥ aux_sym_135 y)) *ᵥ aux_sym_65 s = E *ᵥ aux_sym_135 y := by
    have w := u.wt complex_eq_lem_664.1
    generalize aux_sym_65 s = c at w ⊢
    rw [aux_decl_427, smul_mulVec] at w
    have w' : ad s.H.L ℂ (-I • (c - E *ᵥ aux_sym_135 y)) *ᵥ c = -(c - E *ᵥ aux_sym_135 y) := by
      rw [aux_eq_lem_10312, mulVec_smul, neg_smul, neg_neg, w]
    rw [ex, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w', mulVec_neg, aux_sym_8511, smul_mulVec,
      aux_sym_6513, smul_zero, neg_zero, smul_zero, add_zero, neg_sub, add_sub_cancel]
  have a := (aux_sym_1573 s).aux_sym_191.aux_lem_4144 l
  exact ⟨_, l, (aux_lem_23147 a.1.2 (mul_nonsing_inv _ (det_lem_27 a))).2 (e.symm ▸ u), e, rfl⟩
theorem aux_sym_7565 (ch : N.aux_sym_8136) (p : AuxNs30 s E 0 y) (e : E *ᵥ aux_sym_135 y = aux_sym_65 s) (m : x ∈ D.X) :
    AuxNs1402 s.H s.μ ⊤ (E *ᵥ D.co y x) ∧ AuxNs30 s E (E *ᵥ D.co y x) x := by
  obtain ⟨k, ⟨S, h⟩, u⟩ := aux_sym_1498.1 p
  obtain ⟨c1, c2, -⟩ := ((ch D).1 y k).2 x m
  have l : AuxNs1402 s.H s.μ ⊤ (E *ᵥ D.co y x) := aux_lem_22630 (by
    rw [← complex_eq_lem_664.2.2, ← e, ← (h.aux_eq_lem_7527 _ _).2, ← aux_eq_lem_16556, c1]) fun _ _ => trivial
  refine ⟨l, (h.aux_lem_20500 u k (aux_lem_8271 (complex_eq_zero_lem_43 l)).1 (aux_lem_8271 (complex_eq_zero_lem_43 l)).2).2 ?_⟩
  rw [N.complexDef_122, eq_of_complex_lem_373, h.aux_sym_3644 k, sub_self, add_zero, show S *ᵥ _ = D.e2 (D.co y x) *ᵥ S *ᵥ E *ᵥ aux_sym_135 y by
    simp only [ex, AuxStruct54.e2, Ring.inverse_eq_inv', add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h.as,
      mulVec_add, mulVec_smul], h.aux_sym_3644 k]
  exact c2
theorem aux_sym_1319 (ch : N.aux_sym_8136) (aux_sym_10256 : F.aux_sym_3740) (A : matrixDef_109 s U t y Λ E) : ∃ k, auxDef_3608 s.H Λ k ∧ AuxNs6441 s.H s.μ k ∧ (k * E) *ᵥ aux_sym_135 y = aux_sym_65 s ∧
    ∀ x ∈ D.X, x ∈ D.aux_sym_179 U y ↔ AuxNs1402 s.H s.μ Λ ((k * E) *ᵥ D.co y x) := by
  obtain ⟨n, l, f, e, d⟩ := aux_sym_9828 A.2.1
  have n1 : aux_sym_8288 s.H Λ (aux_sym_1573 s).h := fun i b => (show s.H.wt i = 0 from (aux_sym_1573 s).aux_lem_11758 i b) ▸ Λ.zero_mem
  have aux_sym_6544 : aux_sym_8288 s.H Λ (E *ᵥ aux_sym_135 y) := A.2.2.le ⟨_, mem_of_complex_lem_141 A.1 (aux_lem_5686.le (Submodule.subset_span ⟨y, A.1.1.2.2, rfl⟩)), rfl⟩
  have aux_sym_1186 : aux_sym_8288 s.H Λ n := by rw [d, sub_eq_add_neg]; exact ((n1.smul I).add aux_sym_6544.aux_sym_191).smul _
  have a := (aux_sym_1573 s).aux_sym_191.aux_lem_4144 (Λ := Λ) fun i b => ⟨(l i b).1, aux_sym_1186 i b⟩
  have B := aux_lem_14228 A (aux_lem_28887 a) (aux_lem_100 f (det_lem_27 a))
  have c : ((ex s.H n)⁻¹ * E) *ᵥ aux_sym_135 y = aux_sym_65 s := by
    rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (det_lem_27 a), one_mulVec]
  refine ⟨_, aux_lem_28887 a, aux_lem_100 f (det_lem_27 a), c, fun x m => ?_⟩
  have c1 := (((ch D).1 y B.2.1.1).2 x m).1
  have w := aux_decl_380 B (Z := 0) (fun _ e => (e rfl).elim) B.2.1 ⟨B.2.1.1, by simp⟩ (D.co y x)
  rw [c1, neg_zero, aux_sym_8114, one_mulVec, aux_eq_lem_5308 (aux_sym_7565 ch B.2.1 c m).1] at w
  rw [(aux_sym_10256 D U y (aux_lem_4423 A.1.1)).2.2.2.2.2.1 x m]
  exact ⟨fun b i e => ⟨((aux_sym_7565 ch B.2.1 c m).1 i e).1, w.1 b.1 i e⟩, fun b => ⟨w.2 fun i e => (b i e).2, _, c1⟩⟩
variable (s Λ) in
def aux_sym_2153 : Submodule ℂ (aux_sym_3583 s.s.N ℂ) := Pi.spanSubset ℂ {i | s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
theorem aux_iff_lem_498 : Z ∈ aux_sym_2153 s Λ ↔ AuxNs1402 s.H s.μ Λ Z := Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)

theorem aux_sym_793 (ch : N.aux_sym_8136) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1028 : auxDef_13910) : eventuallyNhdsDef_12 := fun D s U t y Λ E A => by
  obtain ⟨k, a, f, c, w⟩ := aux_sym_1319 ch aux_sym_10256 A
  have B := aux_lem_14228 A a f
  have o := aux_lem_4423 A.1.1
  have m := A.2.1.1
  refine ⟨?_, ?_, ((eventually_nhds_of_complex_lem_2 (g := fun x => ex s.H (-((k * E) *ᵥ D.co y x)) * k) ((((continuous_lem_131.comp (continuous_const.matrix_mulVec
    continuous_id).neg).mul continuous_const).continuousAt.comp_continuousWithinAt ((((ch D).1 y m).1 y m).mono
      fun _ h => h.1))) ?_).and self_mem_nhdsWithin).mono fun x b => aux_decl_164 (aux_lem_31527 ((aux_sym_1573 s).aux_lem_4144 (aux_lem_620 ((w x b.2.1).1 b.2))) a)
        b.1 (by rw [Matrix.mul_assoc]; exact aux_iff_lem_1267.2 (aux_sym_7565 ch B.2.1 c b.2.1).2)⟩
  · obtain ⟨γ, g, h⟩ := aux_sym_1028 D s E y A.2.1 Λ 0 U y o fun Z v l b => (aux_lem_26269 (E := k * E) (aux_lem_28887 a) (aux_lem_100 f (det_lem_27 a)) Z v l (by
      rwa [nonsing_inv_mul_cancel_left _ _ (det_lem_27 a)])).mono fun z ⟨W, d, e⟩ => ⟨1, one_mem _, _, (w _ e.1).2
        (aux_eq_lem_3542 e (aux_sym_7565 ch B.2.1 c e.1).2 (aux_lem_8932 d) (aux_sym_7565 ch B.2.1 c e.1).1 ▸ d), (aux_sym_10665.P.aux_sym_324 _).symm⟩
    obtain rfl : γ = 1 := Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (zero_dvd_iff.1 ((aux_iff_lem_611.1 g).2 i j)))
    simpa only [aux_sym_10665.P.aux_sym_324, Set.image_id'] using h
  · have z := aux_decl_380 A (Z := 0) (fun _ e => (e rfl).elim) A.2.1 ⟨m, by simp⟩
    simp only [neg_zero, aux_sym_8114, one_mulVec] at z
    rw [← (aux_sym_10256 D U y o).2.2.2.2.2.2.1, show aux_decl_102 s Λ = Module.finrank ℂ (aux_sym_2153 s Λ) from Pi.dim_spanSubset.symm]
    refine (LinearEquiv.ofBijective (((AuxNs51 s.H s.μ ℂ).mulVecLin ∘ₗ E.mulVecLin).restrict (p := D.slice U y) (q := aux_sym_2153 s Λ)
      fun v b => aux_iff_lem_498.2 (complex_lem_288 (A.2.2.le ⟨v, mem_of_complex_lem_141 A.1 b.1, rfl⟩))) ⟨(injective_iff_map_eq_zero _).2 ?_,
        fun ⟨Z, l⟩ => ?_⟩).finrank_eq.symm
    · rintro ⟨_, b, v, rfl⟩ e
      exact Subtype.ext ((aux_lem_1767 A.2.1 v).2 ((aux_lem_1767 A.2.1 v).1.symm.trans (congrArg Subtype.val e)))
    obtain ⟨b, g, rfl⟩ := A.2.2.ge fun i e => (aux_iff_lem_498.1 l i e).2
    exact ⟨⟨_, aux_lem_5686.le (g.2 y ⟨m, by simp⟩), b, rfl⟩, Subtype.ext ((aux_lem_1767 A.2.1 b).1.trans (aux_eq_lem_5308 (aux_iff_lem_498.1 l)))⟩
  simpa only [aux_eq_lem_3542 (aux_sym_7565 ch B.2.1 c m).2 B.2.1 (aux_sym_7565 ch B.2.1 c m).1 fun _ e => (e rfl).elim, neg_zero, aux_sym_8114, one_mul]
    using (aux_sym_1573 s).aux_lem_27439 a f

theorem aux_lem_32770 (ch : N.aux_sym_8136) (aux_sym_10256 : F.aux_sym_3740) : complexDef_303 := fun D s U t y Λ E A a => by
  obtain ⟨k, b, f, c, w⟩ := aux_sym_1319 ch aux_sym_10256 A
  have B := aux_lem_14228 A b f
  obtain ⟨-, ⟨S, h⟩, -⟩ := aux_sym_1498.1 A.2.1
  refine ⟨fun m => ⟨?_, fun Z l i _ => aux_mem_lem_201 ((aux_sym_1573 s).aux_lem_4144 (aux_lem_620 l)).2 m i⟩, fun ⟨e, n⟩ => A.2.2.le
    ⟨S *ᵥ a, ⟨by rw [h.as, e, mulVec_zero], fun x m => aux_lem_5686.ge ((aux_decl_380 B ((w x m.1).1 m) (aux_sym_7565 ch B.2.1 c m.1).2 m _).2 ?_)⟩,
      h.aux_sym_4847 a⟩⟩
  · obtain ⟨v, g, rfl⟩ := A.2.2.ge m
    rw [← h.aux_sym_10896, g.1, mulVec_zero]
  rw [← mulVec_mulVec (S *ᵥ a), h.aux_sym_4847]
  exact aux_iff_lem_346.1 (aux_lem_15554 b f n) _ ((w x m.1).1 m)
theorem aux_sym_123.det {N n : ℕ} {ι : Type} {M : aux_sym_3583 N ℂ → ι → aux_sym_5046 n ℂ} (h : ∀ i a, aux_sym_123 (M · i a)) : aux_sym_123 fun Z i => (M Z i).det := fun i =>
  (congrArg (· ∈ _) (funext fun Z => by simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]; rfl)).mp
    (sum_mem fun (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) => mul_mem (intCast_mem _ (Equiv.Perm.sign σ))
      (prod_mem fun a (_ : a ∈ Finset.univ) => h i (σ a) a))
theorem aux_lem_3528 (l : AuxNs1402 s.H s.μ Λ Z) : (aux_decl_406 s.H s.μ (q * ex s.H (-Z))).adjugate *ᵥ AuxNs51 s.H s.μ ℂ *ᵥ (q * ex s.H (-Z)) *ᵥ (aux_sym_1573 s).h =
    (aux_decl_406 s.H s.μ q).adjugate *ᵥ AuxNs51 s.H s.μ ℂ *ᵥ q *ᵥ (aux_sym_1573 s).h + (aux_decl_406 s.H s.μ q).det • -Z := by
  rw [aux_decl_406, mul_assoc, mul_assoc, (aux_sym_1573 s).aux_eq_lem_1108 (aux_lem_620 l), ← mul_assoc, ← aux_decl_406, ← mulVec_mulVec, (aux_sym_1573 s).aux_eq_lem_10024 (aux_lem_620 l),
    mulVec_add, mulVec_add, mulVec_add, ← congrArg (q *ᵥ ·) (aux_eq_lem_5308 (aux_lem_620 l)), mulVec_mulVec (-Z), mulVec_mulVec (-Z),
    ← mul_assoc, ← aux_eq_lem_9922.1, ← mulVec_mulVec (-Z), aux_eq_lem_5308 (aux_lem_620 l), mulVec_mulVec (-Z), adjugate_mul, smul_mulVec, one_mulVec]
theorem aux_sym_837 : mvpolyComplexEvalDef_30 := by
  intro s Λ q T a hT aux_sym_9054 b m
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (aux_sym_3583 s.s.N ℂ), ∀ z, z ∈ aux_sym_8722 s Λ ↔ z ∈ W := ⟨Pi.spanSubset ℂ {i | s.H.wt i ∈ Λ}, fun _ =>
    (Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)).symm⟩
  have lw : ∀ Z, AuxNs1402 s.H s.μ Λ Z → Z ∈ W := fun Z l => (hW Z).1 fun i e => (l i e).2
  have aux_sym_4711 : ∀ F, aux_sym_123 F → (∀ Z ∈ T, F Z ∈ W) → ∀ Z, AuxNs1402 s.H s.μ Λ Z → F Z ∈ W := fun F f k Z l => (hW _).1 fun i n => by
    obtain ⟨P, e⟩ := f.ev i
    exact by_contra fun c => n ((e Z).symm.trans (aux_sym_9054 P (fun Z t => (e Z).trans (by_contra fun n =>
      c ((hW _).2 (k Z t) i n))) Z l))
  have A : auxDef_3608 s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  have aux_sym_6979 : ∀ v, aux_sym_123 fun Z => AuxNs51 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ v := fun v => by
    simpa only [neg_one_smul] using ((aux_sym_123.aux_decl_6.smul (-1)).ex (.const v)).aux_sym_378 (AuxNs51 s.H s.μ ℂ)
  replace hT : ∀ Z ∈ T, AuxNs1402 s.H s.μ Λ Z ∧ ∃ Z' F, AuxNs1402 s.H s.μ Λ Z' ∧ auxDef_3608 s.H ⊤ F ∧ AuxNs6441 s.H s.μ F ∧
      ex s.H (-Z) * q⁻¹ = F * ex s.H (-Z') := fun Z t => by
    obtain ⟨l, Z', l', f⟩ := hT Z t
    have c := aux_lem_31527 (aux_lem_31527 ((aux_sym_1573 s).aux_lem_4144 (aux_lem_8932 (aux_lem_620 l'))) A) ((aux_sym_1573 s).aux_lem_4144 (aux_lem_8932 l))
    exact ⟨l, Z', _, l', aux_lem_28887 c, aux_lem_100 f (det_lem_27 c), by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (aux_lem_8271 (complex_eq_zero_lem_43 l)).2, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ (det_lem_27 ((aux_sym_1573 s).aux_lem_4144 (aux_lem_620 l')))]⟩
  have s1 := aux_sym_4711 (fun Z => (aux_decl_406 s.H s.μ (ex s.H (-Z) * q⁻¹)).adjugate *ᵥ AuxNs51 s.H s.μ ℂ *ᵥ (ex s.H (-Z) * q⁻¹) *ᵥ (aux_sym_1573 s).h) (by
    simp only [← cramer_eq_adjugate_mulVec, ← mulVec_mulVec]
    refine aux_sym_123.det (M := fun Z i => updateCol _ i _) fun i c j => ?_
    simp only [updateCol_apply]
    split_ifs
    · exact aux_sym_6979 _ c
    · refine (congrArg (· ∈ _) (funext fun Z => ?_)).mp (((aux_sym_6979 (q⁻¹ *ᵥ AuxNs51 s.H s.μ ℂ *ᵥ Pi.single j 1)).add
        (.const ((1 - AuxNs51 s.H s.μ ℂ) *ᵥ Pi.single j 1))) c)
      simp only [mulVec_mulVec, ← add_mulVec]
      simp only [mulVec_single_one, aux_decl_406, mul_assoc, col_apply]) fun Z t => by
    obtain ⟨-, Z', F, l, -, f, e⟩ := hT Z t
    simp only [e, aux_lem_3528 l, (aux_sym_1573 s).aux_eq_zero_lem_1702 f, mulVec_zero, zero_add]
    exact W.smul_mem _ (neg_mem (lw _ l))
  refine aux_iff_lem_346.2 fun Z l => (hW _).2 (aux_sym_4711 _ (aux_sym_6979 b) (fun Z t => ?_) Z l)
  obtain ⟨l, Z', F, l', c, f, e⟩ := hT Z t
  have u := (isUnit_iff_isUnit_det _).1 ((aux_sym_1573 s).aux_lem_27439 c f)
  have aux_sym_6313 : ∀ v, AuxNs51 s.H s.μ ℂ *ᵥ F *ᵥ AuxNs51 s.H s.μ ℂ *ᵥ v = AuxNs51 s.H s.μ ℂ *ᵥ F *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, ((aux_sym_1573 s).aux_iff_lem_1314.1 f).1, mulVec_mulVec]
  have s2 : ∀ V, AuxNs1402 s.H s.μ Λ V → (aux_decl_406 s.H s.μ F).adjugate *ᵥ V ∈ W := fun V k => by
    have d : AuxNs51 s.H s.μ ℂ *ᵥ ad s.H.L ℂ V *ᵥ F *ᵥ (aux_sym_1573 s).h = V := by
      obtain ⟨X, rfl⟩ := mulVec_surjective_iff_isUnit.2 c.1.1 V
      rw [← aux_sym_10576.aux_sym_1028 c.1.2, ← aux_sym_6313, aux_eq_lem_10312, AuxStruct77.aux_eq_lem_6403, show AuxNs51 s.H s.μ ℂ *ᵥ -(aux_sym_6867 s.H s.μ ℂ *ᵥ X) = AuxNs51 s.H s.μ ℂ *ᵥ X from
        funext fun i => by
        simp only [AuxNs51, aux_sym_6867, mulVec_diagonal, Pi.neg_apply]; split_ifs with h <;> simp [h], aux_sym_6313, aux_eq_lem_5308 k]
    have := W.closed_of_finiteDimensional.mem_of_tendsto (b := 𝓝[≠] (0 : ℂ)) ((show Continuous fun z : ℂ =>
      (aux_decl_406 s.H s.μ (ex s.H (z • V) * F)).adjugate *ᵥ (V + z • (2 : ℂ)⁻¹ • AuxNs51 s.H s.μ ℂ *ᵥ ad s.H.L ℂ V ^ 2 *ᵥ F *ᵥ (aux_sym_1573 s).h) by
        have := continuous_lem_131 (s := s)
        unfold aux_decl_406; fun_prop).continuousWithinAt (x := 0)) (eventually_nhdsWithin_of_forall fun z n => by
      have := s1 _ (aux_lem_620 (aux_lem_26429 (of_complex_lem_916 k z) (aux_lem_620 l)))
      simp only [neg_neg, (aux_sym_1573 s).aux_lem_32162 (of_complex_lem_916 k z) (aux_lem_620 l), mul_assoc, e] at this
      rw [← mul_assoc, aux_lem_3528 l', W.add_mem_iff_left (W.smul_mem _ (neg_mem (lw _ l')))] at this
      refine (W.smul_mem_iff n).1 ((congrArg (· ∈ W) ((congrArg _ ?_).trans (mulVec_smul _ _ _))).mp this)
      simp only [← mulVec_mulVec, ex, Ring.inverse_eq_inv', aux_sym_8511, smul_pow, add_mulVec, one_mulVec, smul_mulVec,
        mulVec_add, mulVec_smul, (aux_sym_1573 s).aux_eq_zero_lem_1702 f, d]
      module)
    simpa only [zero_smul, aux_sym_8114, one_mul, add_zero, SetLike.mem_coe] using this
  obtain ⟨v, n, k⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun v n => by
      have g := complex_lem_288 ((hW v).2 n)
      rw [Submodule.mem_comap, mulVecLin_apply, ← add_sub_cancel (AuxNs51 s.H s.μ ℂ *ᵥ v) v, mulVec_add, ← show aux_decl_406 s.H s.μ F *ᵥ
        (v - AuxNs51 s.H s.μ ℂ *ᵥ v) = v - AuxNs51 s.H s.μ ℂ *ᵥ v by
          simp only [aux_decl_406, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub, aux_eq_lem_5308 g]; abel,
        mulVec_mulVec (_ - _), adjugate_mul, smul_mulVec, one_mulVec]
      exact add_mem (s2 _ g) (W.smul_mem _ (sub_mem n (lw _ g))))
    (Submodule.equivMapOfInjective (aux_decl_406 s.H s.μ F).adjugate.mulVecLin (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (by rw [det_adjugate]; exact u.pow _))) W).finrank_eq.symm).ge
    ((hW _).1 (aux_mem_lem_201 ((aux_sym_1573 s).aux_lem_4144 (aux_lem_620 l')).2 m))
  rw [← nonsing_inv_mul_cancel_right q (ex s.H (-Z)) (det_lem_27 A), e, ← mulVec_mulVec, ← mulVec_mulVec, ← k, ← aux_sym_6313, mulVec_mulVec,
    mulVec_mulVec, ← aux_eq_lem_9922.2, mulVecLin_apply, mulVec_mulVec, mul_assoc, mul_adjugate, mul_smul_comm, mul_one, smul_mulVec]
  exact W.smul_mem _ (lw _ (complex_lem_288 ((hW v).2 n)))

variable {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P : aux_sym_3628 e}
theorem aux_eq_lem_646 {c x h} (a : aux_sym_6738 P c x h) : ∃ E, AuxNs30 e.toAuxStruct242 E 0 P.y ∧ P.E = h * E := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, b, -, g⟩, -, E, o, f⟩ := a
  obtain ⟨⟨i, m, -⟩, r, -⟩ := c.fr _ _ _ o
  have := aux_lem_31210 (s := e.toAuxStruct242) (E' := E * AuxNs6498.aux_decl_38 α) ⟨m, by rwa [neg_zero, aux_sym_8114, Matrix.one_mul]⟩ (aux_lem_33225 k) (by
    rw [Matrix.mul_assoc, ← K.aux_eq_lem_12289, aux_eq_lem_8832 k, K.aux_eq_lem_8533, Matrix.mul_one])
  rw [b, ← aux_lem_12298, aux_eq_lem_14076 k, aux_lem_7875] at this
  exact ⟨_, this, by rw [← g, f, Matrix.mul_assoc]⟩
theorem aux_lem_2847 {b γ} {Λ : aux_sym_5566.AuxStruct24 e.l} (B : AuxStruct50 P b γ) (G : AuxStruct27 D U t P.y) (A : matrixDef_269 U t Λ P) : matrixDef_109 e.toAuxStruct242 U t P.y Λ P.E := by
  obtain ⟨h, -, -, f, m, c, x, a, -⟩ := B.2.1
  obtain ⟨E, o, r⟩ := aux_eq_lem_646 a
  exact ⟨G, r ▸ aux_lem_1256 o (of_ring_hom_lem_48 (Λ := ⊤) ⟨(aux_sym_10533 e.hH.1 _).aux_lem_22736 m, fun _ _ _ => trivial⟩ _).1 (aux_decl_667 f _), A⟩
theorem aux_sym_4973 : auxDef_6082 := fun _ _ gt aux_sym_1771 aux_sym_7353 aux_sym_4826 D C g aux_sym_10991 => by
  obtain ⟨c₁, h, h₁⟩ := aux_sym_1771 D C g aux_sym_10991
  obtain ⟨c₂, -, h₂⟩ := aux_sym_7353 D C g aux_sym_10991
  obtain ⟨c₃, -, h₃⟩ := aux_sym_4826 g.toAuxStruct242
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 aux_sym_9222 aux_sym_8421 => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (aux_lem_21089 G.1.2.2 fun z m => by rw [aux_eq_lem_10312, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (aux_lem_2847 B G A)
  refine h₃ p e.toLoc (congrArg AuxStruct292.toAuxStruct242 o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 aux_sym_9222 aux_sym_8421 r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))

end aux_sym_6671.aux_sym_5162.Q
