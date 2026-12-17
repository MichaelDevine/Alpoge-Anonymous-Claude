import Proofs.Polynomial.PolyMatrixTrace4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.L
open Matrix Module
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {N V Q : Submodule K (aux_sym_3583 n K)} {z : aux_sym_3583 n K}

theorem aux_sym_5804 : submoduleDef_20 L N V ≤ Q ↔ ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ Q :=
  Submodule.span_le.trans ⟨fun h x a v b => h ⟨x, a, v, b, rfl⟩, fun h _ ⟨x, a, v, b, e⟩ => e ▸ h x a v b⟩
theorem aux_mem_lem_312 (k : ℕ) : ∀ x ∈ N, ∀ v ∈ (submoduleDef_20 L N)^[k] V, ad L K x *ᵥ v ∈ (submoduleDef_20 L N)^[k + 1] V :=
  aux_sym_5804.1 (Function.iterate_succ_apply' _ k V).ge
theorem aux_mem_lem_1482 (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ v ∈ V, ad L K z *ᵥ v ∈ V) (k : ℕ) :
    ∀ v ∈ (submoduleDef_20 L N)^[k] V, ad L K z *ᵥ v ∈ (submoduleDef_20 L N)^[k] V := by
  induction k with
  | zero => exact h'
  | succ k ih =>
    exact fun v c => (aux_sym_5804 (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a w b => (congrArg (· ∈ _)
      (aux_sym_211 z x w)).mpr (add_mem (aux_mem_lem_312 k _ (h x a) w b) (aux_mem_lem_312 k x a _ (ih w b))))
      ((Function.iterate_succ_apply' _ k V).le c)
theorem aux_lem_5241 (h : ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ V) : Antitone fun k => (submoduleDef_20 L N)^[k] V :=
  Monotone.antitone_iterate_of_map_le (fun _ _ l => aux_sym_5804.2 fun x a v b => aux_sym_5804.1 le_rfl x a v (l b)) (aux_sym_5804.2 h)

section
variable {R : Type} [Field R] [Algebra K R]
theorem alg_hom_eq_of_linear_map_lem_4 (φ : R →ₗ[K] K) (A : aux_sym_5046 n K) (w : aux_sym_3583 n R) : φ ∘ (A.map (algebraMap K R) *ᵥ w) = A *ᵥ (φ ∘ w) :=
  funext fun i => by simp [mulVec, dotProduct, ← Algebra.smul_def]
theorem alg_hom_eq_lem_13 (x : aux_sym_3583 n K) : ad L R (algebraMap K R ∘ x) = (ad L K x).map (algebraMap K R) :=
  Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
theorem aux_lem_14402 {y : aux_sym_3583 n R} (h : y ∈ Submodule.span R ((algebraMap K R ∘ ·) '' (N : Set (aux_sym_3583 n K)))) :
    ∀ φ : R →ₗ[K] K, φ ∘ y ∈ N := by
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x, h, rfl⟩ := h
    exact fun φ => (congrArg (· ∈ N) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
      (congrArg φ (Algebra.algebraMap_eq_smul_one _).symm))).mp (N.smul_mem (φ 1) h)
  | zero => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_zero)).mpr N.zero_mem
  | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_add _ _)).mpr (N.add_mem (hy φ) (hz φ))
  | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft K c)
end

variable [CharZero K] {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L)
include aux_sym_5952
theorem aux_lem_23781 (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ w, (∀ x ∈ N, ad L K w *ᵥ x ∈ N) → w ⬝ᵥ aux_sym_9261 L K *ᵥ z = 0) :
    IsNilpotent (ad L K z) := by
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : Field R) (_ : Algebra K R), IsAlgClosed R ∧ CharZero R :=
    ⟨AlgebraicClosure K, _, inferInstance, inferInstance, inferInstance⟩
  refine (IsNilpotent.map_iff (f := (algebraMap K R).mapMatrix) (map_injective (algebraMap K R).injective)).1
    ((congrArg IsNilpotent (alg_hom_eq_lem_13 z)).mp (of_trace_submodule_lem _ ((Submodule.span R ((algebraMap K R ∘ ·) ''
      (N : Set (aux_sym_3583 n K)))).map (aux_sym_5248 L R)) ?_ fun y k => ?_))
  · rintro _ ⟨x, a, rfl⟩
    refine ⟨_, ?_, aux_eq_lem_5927 _ x⟩
    rw [SetLike.mem_coe, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ a
    rintro _ ⟨x', a', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, alg_hom_eq_lem_13]
    exact Submodule.subset_span ⟨_, h x' a', funext fun i => (algebraMap K R).map_mulVec _ x' i⟩
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := trace_eq_lem_87 aux_sym_5952 y
  rw [← aux_sym_3055]
  refine (forall_dual_apply_eq_zero_iff K _).1 fun φ => Eq.trans ?_ ((aux_eq_lem_3627 _ _).trans (h' (φ ∘ w) fun x a => ?_))
  · rw [← alg_hom_eq_of_linear_map_lem_4, show aux_sym_9261 L R = (aux_sym_9261 L K).map (algebraMap K R) from Matrix.ext fun i j => by simp [aux_sym_9261]]
    simp [dotProduct, ← Algebra.smul_def]
  · obtain ⟨v, v1, v2⟩ := k _ ⟨_, Submodule.subset_span ⟨x, a, rfl⟩, rfl⟩
    rw [aux_eq_lem_10312, neg_mem_iff, ← alg_hom_eq_of_linear_map_lem_4, ← alg_hom_eq_lem_13, aux_eq_lem_10312, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (det_ne_zero_lem_7 (R := R) aux_sym_5952).isUnit) (dotProduct_eq _ _ fun u => (dotProduct_comm _ _).trans ((aux_sym_2416 _ u).trans
        ((congrArg (fun A => (A * ad L R u).trace) v2.symm).trans (((aux_eq_lem_3627 u v).trans (trace_eq_lem_82 v u)).symm.trans
          (dotProduct_comm _ _)))))]
    exact aux_lem_14402 (neg_mem v1) φ

theorem i_sup_eq_lem_8 {m : ℕ} (e : (submoduleDef_20 L N)^[m] N = ⊥) (h : ∀ x ∈ N, ∀ z ∈ N, x ⬝ᵥ aux_sym_9261 L K *ᵥ z = 0)
    (h' : ∀ z, (∀ x ∈ N, x ⬝ᵥ aux_sym_9261 L K *ᵥ z = 0) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N) : ∃ h : aux_sym_3583 n K,
    ⨆ k : ℤ, End.eigenspace (ad L K h).mulVecLin k = ⊤ ∧ N = ⨆ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k := by
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := K) aux_sym_5952
  obtain ⟨G, g1, g2⟩ : ∃ G : ℤ → Submodule K (aux_sym_3583 n K), (∀ k : ℕ, G (k + 1) = (submoduleDef_20 L N)^[k] N) ∧
      ∀ k : ℕ, G (-k) = o ((submoduleDef_20 L N)^[k] N) :=
    ⟨fun j => if 0 < j then (submoduleDef_20 L N)^[(j - 1).toNat] N else o ((submoduleDef_20 L N)^[(-j).toNat] N), fun k => by
      simp [show (0 : ℤ) < k + 1 by omega], fun k => by simp⟩
  have cs : ∀ j : ℤ, (∃ k : ℕ, j = k + 1) ∨ j = -(0 : ℕ) ∨ ∃ k : ℕ, j = -(k + 1 : ℕ) := fun j => by
    rcases lt_trichotomy j 0 with c | c | c
    exacts [.inr (.inr ⟨(-j - 1).toNat, by omega⟩), .inr (.inl c), .inl ⟨(j - 1).toNat, by omega⟩]
  have aux_sym_8244 : ∀ k : ℕ, G (-(k + 1 : ℕ) + 1) = o ((submoduleDef_20 L N)^[k] N) := fun k => (congrArg G (by omega)).trans (g2 k)
  have aux_sym_10718 : ∀ k : ℕ, G (k + 1 + 1) = (submoduleDef_20 L N)^[k + 1] N := fun k => g1 (k + 1)
  have aux_sym_1654 : G (-(0 : ℕ) + 1) = N := g1 0
  have d : ∀ i, G (i + 1) = o (G (-i)) := fun i => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [(aux_sym_10718 k).trans ((congrArg o (g2 (k + 1))).trans (aux_sym_6212 _)).symm, aux_sym_1654.trans ((congrArg o (g2 0)).trans (aux_sym_6212 _)).symm,
      (aux_sym_8244 k).trans (congrArg o ((congrArg G (by omega)).trans (g1 k)).symm)]
  have aux_sym_5420 := aux_lem_5241 fun z a => h' z fun x b => h x b z a
  have a : Antitone G := antitone_int_of_succ_le fun j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [aux_sym_10718, g1]
      exact aux_sym_5420 k.le_succ
    · rw [aux_sym_1654, g2]
      exact fun z a => (aux_sym_9003 _ z).2 fun x b => h x b z a
    · rw [aux_sym_8244, g2]
      exact fun z a => (aux_sym_9003 _ z).2 fun x b => (aux_sym_9003 _ z).1 a x (aux_sym_5420 k.le_succ b)
  have s : ∀ x ∈ N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + 1) := fun x a j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [aux_sym_10718, g1]
      exact aux_mem_lem_312 k x a
    · rw [aux_sym_1654, g2]
      exact fun z b => aux_eq_lem_10312 x z ▸ neg_mem (h' z ((aux_sym_9003 _ z).1 b) x a)
    · rw [aux_sym_8244, g2]
      exact fun z b => (aux_sym_9003 _ _).2 fun v c => neg_eq_zero.1 ((aux_eq_lem_8861 x v z).symm.trans ((aux_sym_9003 _ z).1 b _ (aux_mem_lem_312 k x a v c)))
  have p : ∀ k : ℕ, ∀ x ∈ (submoduleDef_20 L N)^[k] N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + (k + 1)) := fun k => by
    induction k with
    | zero => exact s
    | succ k ih =>
      intro x c j z t
      rw [aux_eq_lem_10312, neg_mem_iff]
      refine (aux_sym_5804 (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a v b => ?_)
        ((Function.iterate_succ_apply' _ k N).le c)
      rw [Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312, neg_mem_iff, eq_sub_of_add_eq (aux_sym_211 x v z).symm]
      exact sub_mem ((congrArg G (by omega)).le (s x a _ _ (ih v b j z t)))
        ((congrArg G (by omega)).le (ih v b _ _ (s x a j z t)))
  replace p : ∀ i, 0 < i → ∀ x ∈ G i, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + i) := fun i c => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [g1 k ▸ p k, by omega, by omega]
  have t : G (-m) = ⊤ := (g2 m).trans (eq_top_iff.2 fun z _ => (aux_sym_9003 _ z).2 fun x a =>
    (congrArg (· ⬝ᵥ _) (e.le a)).trans (zero_dotProduct _))
  obtain ⟨y, hy⟩ := i_sup_eq_of_submodule_lem aux_sym_5952 G m a t ((g1 m).trans e) (fun i j x b z c => by
    rcases lt_or_ge 0 i with k | k
    · exact add_comm j i ▸ p i k x b j z c
    rcases lt_or_ge 0 j with k' | k'
    · exact aux_eq_lem_10312 x z ▸ neg_mem (p j k' z c i x b)
    rw [← sub_add_cancel (i + j) 1, d, aux_sym_9003]
    intro u v
    rw [← neg_eq_zero, ← aux_eq_lem_8861, aux_eq_lem_10312, neg_dotProduct, neg_eq_zero]
    exact (aux_sym_9003 _ z).1 ((d (j - 1)).le ((congrArg G (by omega)).le c)) _ ((congrArg G (by omega)).le
      (p _ (by omega) u v i x b))) fun i z c => (d i).ge ((aux_sym_9003 _ z).2 c)
  exact ⟨y, eq_top_iff.2 (((t.symm.trans (congrArg G (by omega))).trans (hy (-m - 1))).trans_le
    (iSup₂_le_iSup _ _)), (g1 0).symm.trans (hy 0)⟩

omit aux_sym_5952
theorem aux_lem_19232 : Lie.AuxNs3165 := by
  rintro n L K _ _ ⟨J, aux_sym_5952⟩ U s - u
  obtain ⟨N, ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩, aux_sym_4537⟩ := (wellFounded_gt (α := Submodule K (aux_sym_3583 n K))).has_min {N | U ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ g, Lie.AuxNs120 L g → U.map (mulVecLin g) = U → N.map (mulVecLin g) = N}
    ⟨U, le_rfl, s, u, fun _ _ => id⟩
  obtain ⟨m, e⟩ := eq_of_submodule_lem_32 aux_sym_6544 aux_sym_1186
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := K) aux_sym_5952
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := submodule_iff_lem_5 L N
  have l1 : N ≤ Q := fun x a => (aux_sym_1492 x).2 (aux_sym_6544 x a)
  have aux_sym_1247 : N ≤ o Q := fun x a => (aux_sym_9003 _ x).2 fun z b => (trace_eq_lem_82 _ _).trans (trace_eq_zero_of_submodule_lem_2 (fun k => (submoduleDef_20 L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact aux_mem_lem_1482 ((aux_sym_1492 z).1 b) (fun _ _ => Submodule.mem_top) _ _ (aux_mem_lem_312 k x a v c))
  have aux_sym_2187 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (aux_sym_9003 _ _).2 fun w c =>
    neg_eq_zero.1 ((aux_eq_lem_8861 z w x).symm.trans ((aux_sym_9003 _ x).1 b _ (aux_sym_1323 z a w c)))
  have aux_sym_3490 : Q ⊓ o Q = N := ((le_inf l1 aux_sym_1247).eq_of_not_lt (aux_sym_4537 _ ⟨n1.trans (le_inf l1 aux_sym_1247), fun x a z b =>
    ⟨aux_sym_1323 x a.1 z b.1, aux_sym_2187 x a.1 z b.2⟩, fun x a => aux_lem_23781 aux_sym_5952 ((aux_sym_1492 x).1 a.1) fun w c => (aux_sym_9003 _ x).1 a.2 w ((aux_sym_1492 w).2 c),
    fun g a b => by
      obtain ⟨g', e'⟩ := a.1.exists_right_inv
      have i : Function.Injective (mulVecLin g) := mulVec_injective_iff_isUnit.2 a.1
      have k : ∀ V : Submodule K (aux_sym_3583 n K), (∀ x ∈ V, g *ᵥ x ∈ V) → V.map (mulVecLin g) = V := fun V c =>
        Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 c)
          (Submodule.equivMapOfInjective _ i V).finrank_eq.symm
      have aux_sym_5336 := k Q fun z c => (aux_sym_1492 _).2 fun x t => by
        obtain ⟨x', t', rfl⟩ := (aux_sym_9071 g a b).ge t
        exact (aux_sym_9071 g a b).le ⟨_, (aux_sym_1492 z).1 c x' t', aux_sym_10576.aux_sym_1028 a.2 z x'⟩
      rw [Submodule.map_inf _ i, aux_sym_5336, k _ fun x c => (aux_sym_9003 _ _).2 fun z t => ?_]
      obtain ⟨z', t', rfl⟩ := aux_sym_5336.ge t
      rw [mulVecLin_apply, ← vecMul_transpose g z', ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, aux_sym_10576.aux_sym_9261 a.2 e']
      exact (aux_sym_9003 _ x).1 c z' t'⟩)).symm
  have aux_sym_10256 : ∀ k, (submoduleDef_20 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => aux_sym_3490.le ⟨(aux_sym_1492 v).2 fun x b => aux_eq_lem_10312 v x ▸ neg_mem (c (aux_mem_lem_312 k x b v a)),
        aux_lem_5241 (fun x b => aux_sym_2187 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := i_sup_eq_lem_8 aux_sym_5952 (e N) (fun x a z b => (aux_sym_9003 _ z).1 (aux_sym_1247 b) x (l1 a)) fun z c =>
    (aux_sym_1492 z).1 ((aux_sym_6212 Q).le ((aux_sym_9003 _ z).2 fun x a => c x (aux_sym_10256 m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun g a b => h2 ▸ aux_sym_9071 g a b⟩

end aux_sym_6671.L
