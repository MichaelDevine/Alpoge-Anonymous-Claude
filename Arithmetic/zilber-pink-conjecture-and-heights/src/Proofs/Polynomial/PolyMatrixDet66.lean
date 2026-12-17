import Proofs.Matrix.MatrixFinrankSubmodule41
import Proofs.Matrix.MatrixTraceSubmoduleIff2
import Proofs.Matrix.MatrixDetFinrankEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A.K
open Matrix aux_sym_6671.L Module Polynomial
open aux_sym_6671.aux_sym_2639 (aux_sym_6650 wt aux_decl_371 aux_sym_9307 AuxNs3201 aux_sym_2728)
open Algebra (adjoin)
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {A M N : aux_sym_5046 n K} {ψ : K → K} {V W I : aux_sym_6650 n K} {a b c s h u v w x y z : aux_sym_3583 n K}
  {μ : K} {p q r : ℤ → Prop}

def aux_sym_8442 (A M : aux_sym_5046 n K) (ψ : K → K) : Prop := ∀ μ v, A *ᵥ v = μ • v → M *ᵥ v = ψ μ • v
def aux_sym_235 (A : aux_sym_5046 n K) : Prop := ∀ W : aux_sym_6650 n K, (∀ (μ : K) v, A *ᵥ v = μ • v → v ∈ W) → ∀ v, v ∈ W
theorem aux_sym_5461 (A : aux_sym_5046 n K) (f : K[X]) : aux_sym_8442 A (aeval A f) fun μ => f.eval μ := fun μ v e => by
  have : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  simp only [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, smul_mulVec, this, Finset.sum_smul, mul_smul]
theorem aux_iff_lem_723 : μ ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem aux_lem_24774 (A : aux_sym_5046 n K) (ψ : K → K) : ∃ M ∈ adjoin K {A}, aux_sym_8442 A M ψ := by
  classical
  refine ⟨_, aeval_mem_adjoin_singleton K A (p := Lagrange.interpolate A.finite_spectrum.toFinset id ψ), fun μ v e => ?_⟩
  obtain rfl | d := eq_or_ne v 0
  · simp
  exact (aux_sym_5461 A _ μ v e).trans (congrArg (· • v) (Lagrange.eval_interpolate_at_node ψ (Set.injOn_id _)
    ((Set.Finite.mem_toFinset _).2 (aux_iff_lem_723.2 ⟨v, d, e⟩))))
theorem aux_exists_lem_476 (m : M ∈ adjoin K {A}) : ∃ ψ, aux_sym_8442 A M ψ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, rfl⟩ := m
  exact ⟨_, aux_sym_5461 A f⟩
theorem aux_sym_235.ext (d : aux_sym_235 A) (e : ∀ (μ : K) v, A *ᵥ v = μ • v → M *ᵥ v = N *ᵥ v) : M = N :=
  ext_iff_mulVec.2 (d (LinearMap.eqLocus M.mulVecLin N.mulVecLin) e)
theorem aux_sym_235.aux_decl_157 (d : aux_sym_235 A) (m : M ∈ adjoin K {A}) : aux_sym_235 M := fun W e => (aux_exists_lem_476 m).elim fun _ k => d W fun μ v f => e _ v (k μ v f)
theorem aux_sym_235.aux_sym_208 (d : aux_sym_235 A) (e : aux_sym_8442 A M ψ) : M ∈ adjoin K {A} := by
  obtain ⟨N, m, f⟩ := aux_lem_24774 A ψ
  rwa [d.ext fun μ v k => (e μ v k).trans (f μ v k).symm]
theorem aux_sym_472 (m : M ∈ adjoin K {A}) (e : ∀ v ∈ W, A *ᵥ v ∈ W) : ∀ v ∈ W, M *ᵥ v ∈ W := by
  induction m using Algebra.adjoin_induction with
  | mem x k => rwa [show x = A from k]
  | algebraMap t => exact fun v k => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem t k
  | add _ _ _ _ f g => exact fun v k => by rw [add_mulVec]; exact add_mem (f v k) (g v k)
  | mul _ _ _ _ f g => exact fun v k => by rw [← mulVec_mulVec]; exact f _ (g v k)
theorem aux_mem_lem_1535 (m : M ∈ adjoin K {A}) (k : N ∈ adjoin K {M}) : N ∈ adjoin K {A} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 m) k
theorem aux_sym_235.aux_decl_130 (d : aux_sym_235 A) (μ : K) : ∃ M ∈ adjoin K {A}, ∀ v, M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v := by
  obtain ⟨M, m, f⟩ := aux_lem_24774 A fun t => (t - μ)⁻¹
  refine ⟨M, m, d (LinearMap.eqLocus (M.mulVecLin ∘ₗ (A - μ • 1).mulVecLin ∘ₗ (A - μ • 1).mulVecLin) (A - μ • 1).mulVecLin)
    fun t v e => show M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v from ?_⟩
  have : (A - μ • 1) *ᵥ v = (t - μ) • v := by rw [sub_mulVec, smul_mulVec, one_mulVec, e, sub_smul]
  simp only [this, mulVec_smul, f t v e, smul_smul]
  rw [mul_self_mul_inv]
theorem aux_sym_235.aux_sym_9828 (d : aux_sym_235 A) : ∃ M ∈ adjoin K {A}, ∀ v, A *ᵥ (v - M *ᵥ A *ᵥ v) = 0 ∧ M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := by
  obtain ⟨M, m, f⟩ := d.aux_decl_130 0
  have c : ∀ v, M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (.refl A)).eq]
  simp only [zero_smul, sub_zero] at f
  exact ⟨M, m, fun v => ⟨by rw [mulVec_sub, ← c, f, sub_self], c v⟩⟩
theorem aux_sym_235.aux_decl_33 (d : aux_sym_235 A) : ∃ (m : ℕ) (e : Basis (Fin m) K (aux_sym_3583 n K)) (t : Fin m → K), ∀ i, A *ᵥ e i = t i • e i := by
  have k : ⊤ ≤ Submodule.span K {v | ∃ μ : K, A *ᵥ v = μ • v} := fun v _ => d _ (fun μ v e => Submodule.subset_span (by exact ⟨μ, e⟩)) v
  have := FiniteDimensional.fintypeBasisIndex (Basis.ofSpan k)
  choose t ht using fun i => Basis.ofSpan_subset k ⟨(Fintype.equivFin _).symm i, rfl⟩
  exact ⟨_, (Basis.ofSpan k).reindex (Fintype.equivFin _), t, fun i => by rw [Basis.reindex_apply]; exact ht i⟩
theorem trace_sum_eq_lem_11 {m : ℕ} (e : Basis (Fin m) K (aux_sym_3583 n K)) {t : Fin m → K} (k : ∀ i, A *ᵥ e i = t i • e i) : A.trace = ∑ i, t i := by
  rw [← trace_toLin'_eq, LinearMap.trace_eq_matrix_trace K e]
  exact Finset.sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, k]
theorem aux_iff_lem_516 : IsNilpotent A ↔ A.charpoly = X ^ n :=
  ⟨fun k => by simpa [sub_eq_zero] using (isNilpotent_charpoly_sub_pow_of_isNilpotent k).eq_zero,
    fun k => ⟨n, by simpa [k] using A.aeval_self_charpoly⟩⟩
section
variable [IsAlgClosed K]
theorem aux_lem_15505 (k : End.IsSemisimple (toLinAlgEquiv' A)) : aux_sym_235 A := fun W e _ =>
  (k.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v f => e μ v (End.mem_eigenspace_iff.1 f))) trivial
theorem aux_lem_7463 (k : (minpoly K A).Separable) : aux_sym_235 A := aux_lem_15505 (End.isSemisimple_of_squarefree_aeval_eq_zero k.squarefree (by
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]))
theorem aux_ne_zero_lem_544 (e : ∀ v ∈ W, A *ᵥ v ∈ W) (m : w ∈ W) (d : w ≠ 0) : ∃ v ∈ W, v ≠ 0 ∧ ∃ μ : K, A *ᵥ v = μ • v := by
  have : Nontrivial W := ⟨⟨⟨w, m⟩, 0, fun k => d (congrArg Subtype.val k)⟩⟩
  obtain ⟨μ, k⟩ := End.exists_eigenvalue (A.mulVecLin.restrict e)
  obtain ⟨v, f⟩ := k.exists_hasEigenvector
  exact ⟨v, v.2, fun z => f.2 (Subtype.ext z), μ, congrArg Subtype.val f.apply_eq_smul⟩
end

variable (L) in
def aux_sym_8534 : aux_sym_3583 n K →ₗ[K] aux_sym_3583 n K →ₗ[K] aux_sym_3583 n K := LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y) (fun x y z => by rw [aux_sym_5935, add_mulVec])
  (fun c x y => by rw [aux_sym_8511, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
variable (L) in
def aux_sym_5781 : aux_sym_3583 n K →ₗ[K] aux_sym_3583 n K →ₗ[K] K := LinearMap.mk₂ K (fun x y => x ⬝ᵥ aux_sym_9261 L K *ᵥ y) (fun _ _ _ => add_dotProduct _ _ _)
  (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => by rw [mulVec_add, dotProduct_add]) fun _ _ _ => by rw [mulVec_smul, dotProduct_smul]
theorem aux_eq_lem_6943 (x y : aux_sym_3583 n K) : aux_sym_5781 L x y = aux_sym_5781 L y x := aux_eq_lem_3627 x y
theorem aux_eq_lem_1869 (x u v : aux_sym_3583 n K) : aux_sym_5781 L (ad L K x *ᵥ u) v = -aux_sym_5781 L u (ad L K x *ᵥ v) := aux_eq_lem_8861 x u v
theorem aux_eq_zero_lem_1820 (e : ad L K x *ᵥ y = 0) : ad L K y *ᵥ x = 0 := by rw [aux_eq_lem_10312, e, neg_zero]
theorem aux_sym_3017 (e : ad L K x *ᵥ y = 0) : Commute (ad L K x) (ad L K y) := sub_eq_zero.1 (by rw [← aux_eq_lem_5927, e, aux_eq_zero_lem_1359])
theorem aux_eq_zero_lem_2174 (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K y)) : aux_sym_5781 L x y = 0 :=
  (trace_eq_lem_82 x y).trans (isNilpotent_trace_of_isNilpotent ((aux_sym_3017 e).isNilpotent_mul_left k)).eq_zero
variable (L h p) in
def aux_sym_11009 : aux_sym_6650 n K := ⨆ i, ⨆ _ : p i, wt L h i
theorem aux_mem_lem_1143 {i : ℤ} (k : p i) (e : ad L K h *ᵥ v = (i : K) • v) : v ∈ aux_sym_11009 L h p :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem k (End.mem_eigenspace_iff.2 e))
theorem aux_lem_12049 (W : aux_sym_6650 n K) (e : ∀ i, p i → ∀ v, ad L K h *ᵥ v = (i : K) • v → v ∈ W) (m : v ∈ aux_sym_11009 L h p) : v ∈ W :=
  (show aux_sym_11009 L h p ≤ W from iSup_le fun i => iSup_le fun k v f => e i k v (End.mem_eigenspace_iff.1 f)) m
theorem aux_lem_11039 (e : ∀ i, p i → q i) (m : v ∈ aux_sym_11009 L h p) : v ∈ aux_sym_11009 L h q := aux_lem_12049 (aux_sym_11009 L h q) (fun i k _ f => aux_mem_lem_1143 (e i k) f) m
theorem aux_lem_1662 : v ∈ aux_decl_371 L h ↔ v ∈ aux_sym_11009 L h fun _ => True := by
  rw [show aux_decl_371 L h = aux_sym_11009 L h fun _ => True from iSup_congr fun i => (iSup_pos (f := fun _ : True => wt L h i) trivial).symm]
theorem aux_mem_lem_1527 (f : aux_decl_371 L h = ⊤) (v : aux_sym_3583 n K) : v ∈ aux_sym_11009 L h fun _ => True := aux_lem_1662.1 (by rw [f]; trivial)
theorem aux_eq_lem_10689 {k : ℤ} (e : ∀ i, p i → i = k) (m : v ∈ aux_sym_11009 L h p) : ad L K h *ᵥ v = (k : K) • v :=
  End.mem_eigenspace_iff.1 (aux_lem_12049 (wt L h k) (fun i t _ f => End.mem_eigenspace_iff.2 (by rw [← e i t]; exact f)) m)
theorem aux_eq_zero_lem_160 (e : ∀ i, p i → i = 0) (m : v ∈ aux_sym_11009 L h p) : ad L K h *ᵥ v = 0 := by simpa using aux_eq_lem_10689 e m
theorem aux_lem_21308 (k : p 0) (e : ad L K h *ᵥ v = 0) : v ∈ aux_sym_11009 L h p := aux_mem_lem_1143 k (by simpa using e)
theorem mem_of_submodule_linear_map_lem_8 {T : Type} [AddCommGroup T] [Module K T] (β : aux_sym_3583 n K →ₗ[K] aux_sym_3583 n K →ₗ[K] T) (W : Submodule K T) (e : ∀ i j x y, p i → q j →
    ad L K h *ᵥ x = (i : K) • x → ad L K h *ᵥ y = (j : K) • y → β x y ∈ W) (m : x ∈ aux_sym_11009 L h p) (m' : y ∈ aux_sym_11009 L h q) : β x y ∈ W :=
  aux_lem_12049 (W.comap (β.flip y)) (fun i k x f => aux_lem_12049 (W.comap (β x)) (fun j t y g => e i j x y k t f g) m') m
theorem aux_mem_lem_2776 (e : ∀ i j, p i → q j → r (i + j)) (m : x ∈ aux_sym_11009 L h p) (m' : y ∈ aux_sym_11009 L h q) : ad L K x *ᵥ y ∈ aux_sym_11009 L h r :=
  mem_of_submodule_linear_map_lem_8 (aux_sym_8534 L) _ (fun i j x y k t f g => aux_mem_lem_1143 (e i j k t) (show ad L K h *ᵥ ad L K x *ᵥ y = _ • ad L K x *ᵥ y by
    rw [aux_sym_211, f, g, aux_sym_8511, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])) m m'
variable [CharZero K]
theorem aux_eq_zero_lem_1517 (e : ∀ i j, p i → q j → i + j ≠ 0) (m : x ∈ aux_sym_11009 L h p) (m' : y ∈ aux_sym_11009 L h q) : aux_sym_5781 L x y = 0 :=
  mem_of_submodule_linear_map_lem_8 (aux_sym_5781 L) ⊥ (fun i j x y k t f g => mul_left_cancel₀ (Int.cast_ne_zero.2 (e i j k t)) (by
    have := aux_eq_lem_1869 (L := L) h x y
    rw [f, g, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
    push_cast; linear_combination this)) m m'
variable (L h p) in
theorem aux_sym_3763 : ∃ M ∈ adjoin K {ad L K h}, ∀ q, ∀ v ∈ aux_sym_11009 L h q,
    M *ᵥ v ∈ aux_sym_11009 L h (fun i => q i ∧ p i) ∧ v - M *ᵥ v ∈ aux_sym_11009 L h fun i => q i ∧ ¬ p i := by
  classical
  obtain ⟨M, m, f⟩ := aux_lem_24774 (ad L K h) fun μ => if ∃ i : ℤ, p i ∧ μ = i then 1 else 0
  refine ⟨M, m, fun q v => aux_lem_12049 ((aux_sym_11009 L h fun i => q i ∧ p i).comap M.mulVecLin ⊓ (aux_sym_11009 L h fun i => q i ∧ ¬ p i).comap
    (.id - M.mulVecLin)) fun i k v e => ?_⟩
  simp only [Submodule.mem_inf, Submodule.mem_comap, mulVecLin_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [f _ v e]
  by_cases t : p i
  · simp only [if_pos (⟨i, t, rfl⟩ : ∃ j : ℤ, p j ∧ (i : K) = j), one_smul, sub_self]
    exact ⟨aux_mem_lem_1143 ⟨k, t⟩ e, zero_mem _⟩
  · simp only [if_neg fun (⟨j, g, g'⟩ : ∃ j : ℤ, p j ∧ (i : K) = j) => t (Int.cast_injective g' ▸ g), zero_smul, sub_zero]
    exact ⟨zero_mem _, aux_mem_lem_1143 ⟨k, t⟩ e⟩
theorem aux_sym_1099 (f : aux_decl_371 L h = ⊤) (nd : ∀ x ∈ V, (∀ y ∈ V, aux_sym_5781 L x y = 0) → x = 0) (e : ∀ v ∈ V, ad L K h *ᵥ v ∈ V) (m : z ∈ V)
    (k : ∀ y ∈ V, y ∈ aux_sym_11009 L h (fun i => ¬ p (-i)) → aux_sym_5781 L z y = 0) : z ∈ aux_sym_11009 L h p := by
  obtain ⟨M, m1, aux_sym_1112⟩ := aux_sym_3763 L h p
  obtain ⟨N, n1, aux_sym_6544⟩ := aux_sym_3763 L h fun i => ¬ p (-i)
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := aux_sym_1112 _ z (aux_mem_lem_1527 f z)
  rw [sub_eq_zero.1 (nd _ (sub_mem m (aux_sym_472 m1 e z m)) fun y t => ?_)]
  · exact aux_lem_11039 (fun _ => And.right) aux_sym_7014
  obtain ⟨aux_sym_2778, y2⟩ := aux_sym_6544 _ y (aux_mem_lem_1527 f y)
  rw [← sub_add_cancel y (N *ᵥ y), map_add, aux_eq_zero_lem_1517 (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) aux_sym_619 y2,
    map_sub, LinearMap.sub_apply, k _ (aux_sym_472 n1 e y t) (aux_lem_11039 (fun _ => And.right) aux_sym_2778),
    aux_eq_zero_lem_1517 (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) aux_sym_7014 aux_sym_2778, sub_self, add_zero]
theorem aux_lem_21075 {P : Type} [AddCommGroup P] [Module K P] [FiniteDimensional K P] (T : End K P) :
    ∃ k : ℕ, ∀ i : ℤ, k ≤ i.natAbs → T.eigenspace i = ⊥ := by
  obtain ⟨k, e⟩ := ((T.finite_hasEigenvalue.preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  exact ⟨k + 1, fun i t => by_contra fun g => by have := e ⟨i, End.hasEigenvalue_iff.2 g, rfl⟩; omega⟩
variable (L x y) in
def AuxNs2139 : Prop := ∀ (m : ℕ) (ρ : aux_sym_3583 n K →ₗ[K] aux_sym_5046 m K), (∀ u v, ρ (Lie.aux_sym_1028 L K u v) = ρ u * ρ v - ρ v * ρ u) →
  (ρ x).charpoly = (ρ y).charpoly
omit [CharZero K] in
theorem AuxNs2139.trans (e : AuxNs2139 L x y) (f : AuxNs2139 L y z) : AuxNs2139 L x z := fun m ρ k => (e m ρ k).trans (f m ρ k)
omit [CharZero K] in
theorem AuxNs2139.symm (e : AuxNs2139 L x y) : AuxNs2139 L y x := fun m ρ k => (e m ρ k).symm
omit [CharZero K] in
theorem AuxNs2139.ad (e : AuxNs2139 L x y) : (ad L K x).charpoly = (ad L K y).charpoly := e n (aux_sym_5248 L K) aux_eq_lem_5927
theorem aux_lem_15732 (m : x ∈ aux_sym_11009 L h (0 ≤ ·)) (m' : y - x ∈ aux_sym_11009 L h (· > 0)) : AuxNs2139 L y x := fun k ρ e => by
  obtain ⟨G, g1, g2, l, aux_sym_8244⟩ : ∃ G : ℤ → Submodule K (aux_sym_5046 k K), (∀ (i j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ G i) ∧
      (∀ i (W : Submodule K (aux_sym_5046 k K)), (∀ (j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ W) → ∀ ⦃X⦄, X ∈ G i → X ∈ W) ∧
      ∃ l : ℕ, G l ≤ ⊥ := ⟨fun i => ⨆ j, ⨆ _ : i ≤ j, End.eigenspace (LinearMap.mulLeft K (ρ h) - LinearMap.mulRight K (ρ h)) j,
    fun i j X t f => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem t (End.mem_eigenspace_iff.2 f)),
    fun i W t => SetLike.le_def.1 (iSup_le fun j => iSup_le fun f X g => t j X f (End.mem_eigenspace_iff.1 g)),
    (aux_lem_21075 _).imp fun l t => iSup₂_le fun j f => (t j (by omega)).le⟩
  have aux_sym_10718 : ∀ i j, ∀ X ∈ G i, ∀ Y ∈ G j, X * Y ∈ G (i + j) := fun i j X f Y g => g2 i ((G (i + j)).comap (LinearMap.mulRight K Y))
    (fun i' X t f => g2 j ((G (i + j)).comap (LinearMap.mulLeft K X)) (fun j' Y t' g => g1 _ (i' + j') (X * Y) (add_le_add t t') (by
      rw [Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← f, ← g]; noncomm_ring)) g) f
  have aux_sym_1654 : ∀ i, ∀ v ∈ aux_sym_11009 L h (i ≤ ·), ρ v ∈ G i := fun i v => aux_lem_12049 ((G i).comap ρ) fun j t v f =>
    g1 i j _ t (by rw [← e, Lie.aux_sym_1028, f, map_smul])
  have aux_sym_4651 : 1 ∈ G 0 := g1 0 0 1 le_rfl (by simp)
  refine eq_of_infinite_eval_eq _ _ ((ρ x).finite_spectrum.infinite_compl.mono fun t f => ?_)
  have f' : IsUnit (t • 1 - ρ x) := Algebra.algebraMap_eq_smul_one (A := aux_sym_5046 k K) t ▸ spectrum.notMem_iff.1 f
  obtain ⟨⟨Y, aux_sym_2778⟩, y2⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft K (t • 1 - ρ x)).restrict (p := G 1) (q := G 1)
    fun Y g => aux_sym_10718 0 1 _ (sub_mem ((G 0).smul_mem t aux_sym_4651) (aux_sym_1654 0 x m)) Y g) (fun Y Z g => Subtype.ext (f'.mul_left_cancel
      (congrArg Subtype.val g))) ⟨_, aux_sym_1654 1 _ m'⟩
  replace y2 : (t • 1 - ρ x) * Y = ρ (y - x) := congrArg Subtype.val y2
  have h_step_28263 : ∀ j : ℕ, Y ^ j ∈ G j := fun j => by
    induction j with
    | zero => exact aux_sym_4651
    | succ j ih => rw [pow_succ]; exact aux_sym_10718 _ _ _ ih _ aux_sym_2778
  have aux_sym_9215 := congrArg (eval 1) (aux_iff_lem_516.1 ⟨l, aux_sym_8244 (h_step_28263 l)⟩)
  rw [eval_charpoly, map_one, eval_pow, eval_X, one_pow] at aux_sym_9215
  rw [Set.mem_setOf, eval_charpoly, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← mul_one (t • 1 - ρ x).det, ← aux_sym_9215, ← det_mul,
    mul_sub, y2, mul_one, map_sub, sub_sub, add_sub_cancel]
theorem aux_lem_9418 (m : y ∈ aux_sym_11009 L h (· > 0)) : IsNilpotent (ad L K y) :=
  aux_iff_lem_516.2 ((aux_lem_15732 (zero_mem _) (by rwa [sub_zero])).ad.trans (aux_iff_lem_516.1 (by rw [aux_eq_zero_lem_1359]; exact .zero)))
omit [CharZero K] in
theorem aux_sym_2886 (s : Lie.Sub L V) (k : ∀ x ∈ V, IsNilpotent (ad L K x)) (e : ∀ x ∈ V, ad L K z *ᵥ x ∈ V) (m : x ∈ V) : aux_sym_5781 L z x = 0 := by
  obtain ⟨l, f⟩ := eq_of_submodule_lem_32 s k
  exact (trace_eq_lem_82 _ _).trans (trace_eq_zero_of_submodule_lem_2 (fun k => (submoduleDef_20 L V)^[k] ⊤) rfl (f ⊤) fun k v c => by
    rw [← mulVec_mulVec]; exact aux_mem_lem_1482 e (fun _ _ => Submodule.mem_top) _ _ (aux_mem_lem_312 k x m v c))

variable {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L)
include aux_sym_5952
theorem aux_eq_zero_lem_1125 (e : ∀ y, aux_sym_5781 L x y = 0) : x = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 aux_sym_5952) (funext fun i => by
  have := (aux_eq_lem_6943 (Pi.single i 1) x).trans (e _)
  rwa [show aux_sym_5781 L _ x = _ from single_dotProduct _ _ i, one_mul] at this)
theorem aux_eq_zero_lem_175 (m : ad L K s ∈ adjoin K {ad L K b}) (e : ad L K b *ᵥ y = 0) : ad L K s *ᵥ y = 0 := aux_eq_zero_lem_300 aux_sym_5952 (by
  rw [aux_eq_lem_5927, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (aux_sym_3017 e).symm).eq, sub_self])
theorem aux_lem_27292 (s : Lie.Sub L V) (u : ∀ x ∈ V, IsNilpotent (ad L K x)) : ∃ h, aux_decl_371 L h = ⊤ ∧ V ≤ aux_sym_11009 L h (· > 0) ∧
    ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → z ∈ aux_sym_11009 L h (0 ≤ ·) := by
  obtain ⟨N, ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩, aux_sym_4537⟩ := (wellFounded_gt (α := aux_sym_6650 n K)).has_min {N | V ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N}
    ⟨V, le_rfl, s, u, fun _ => id⟩
  obtain ⟨m, e⟩ := eq_of_submodule_lem_32 aux_sym_6544 aux_sym_1186
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := K) aux_sym_5952
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := submodule_iff_lem_5 L N
  have l1 : N ≤ Q := fun x a => (aux_sym_1492 x).2 (aux_sym_6544 x a)
  have aux_sym_1247 : N ≤ o Q := fun x a => (aux_sym_9003 _ x).2 fun z b => aux_sym_2886 aux_sym_6544 aux_sym_1186 ((aux_sym_1492 z).1 b) a
  have aux_sym_2187 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (aux_sym_9003 _ _).2 fun w c =>
    neg_eq_zero.1 ((aux_eq_lem_8861 z w x).symm.trans ((aux_sym_9003 _ x).1 b _ (aux_sym_1323 z a w c)))
  have aux_sym_3490 : Q ⊓ o Q = N := ((le_inf l1 aux_sym_1247).eq_of_not_lt (aux_sym_4537 _ ⟨n1.trans (le_inf l1 aux_sym_1247), fun x a z b =>
    ⟨aux_sym_1323 x a.1 z b.1, aux_sym_2187 x a.1 z b.2⟩, fun x a => aux_lem_23781 aux_sym_5952 ((aux_sym_1492 x).1 a.1) fun w c => (aux_sym_9003 _ x).1 a.2 w ((aux_sym_1492 w).2 c),
    fun z a x b => ⟨aux_sym_1323 z ((aux_sym_1492 z).2 (aux_sym_9071 z a)) x b.1, aux_sym_2187 z ((aux_sym_1492 z).2 (aux_sym_9071 z a)) x b.2⟩⟩)).symm
  have aux_sym_10256 : ∀ k, (submoduleDef_20 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => aux_sym_3490.le ⟨(aux_sym_1492 v).2 fun x b => aux_eq_lem_10312 v x ▸ neg_mem (c (aux_mem_lem_312 k x b v a)),
        aux_lem_5241 (fun x b => aux_sym_2187 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := i_sup_eq_lem_8 aux_sym_5952 (e N) (fun x a z b => (aux_sym_9003 _ z).1 (aux_sym_1247 b) x (l1 a)) fun z c =>
    (aux_sym_1492 z).1 ((aux_sym_6212 Q).le ((aux_sym_9003 _ z).2 fun x a => c x (aux_sym_10256 m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun z a => aux_sym_1099 (V := ⊤) h1 (fun x _ k => aux_eq_zero_lem_1125 aux_sym_5952 fun y => k y trivial) (fun _ _ => trivial) trivial
    fun y _ k => aux_sym_2886 aux_sym_6544 aux_sym_1186 (aux_sym_9071 z a) (h2.ge (aux_lem_11039 (q := (· > 0)) (fun i t => by omega) k))⟩
theorem aux_lem_22203 (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K (y - x))) : AuxNs2139 L y x := by
  have z : ∀ w, ad L K w *ᵥ (y - x) = 0 → ∀ v ∈ K ∙ (y - x), ad L K w *ᵥ v ∈ K ∙ (y - x) := fun w f v g => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 g
    rw [mulVec_smul, f, smul_zero]; exact zero_mem _
  obtain ⟨h, -, h2, h3⟩ := aux_lem_27292 aux_sym_5952 (V := K ∙ (y - x)) (fun w f => z w (by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [aux_sym_8511, smul_mulVec, aux_sym_6513, smul_zero])) fun w f => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [aux_sym_8511]; exact k.smul t
  exact aux_lem_15732 (h3 x (z x (by rw [mulVec_sub, e, aux_sym_6513, sub_self]))) (h2 (Submodule.mem_span_singleton_self _))

end aux_sym_6671.LT.A.K
