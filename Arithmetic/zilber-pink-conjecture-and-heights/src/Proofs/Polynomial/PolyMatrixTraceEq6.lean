import Proofs.Polynomial.PolyMatrixSubmodule14
import Proofs.Polynomial.PolyMatrixSubmodule24

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.W
open Matrix Module aux_sym_6671.L
open Lie (Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : MatrixSumStruct n} {K F ι : Type} [Field K] [Field F] [Fintype ι] {O : ValuationSubring K}
  {φ : O →+* F} {hs : Function.Surjective φ}

theorem poly_aeval_eq_of_ring_hom_lem_2 {R S : Type} [Ring R] [Ring S] (f : R →+* S) (a : R) (p : Polynomial ℤ) :
    Polynomial.aeval (f a) p = f (Polynomial.aeval a p) := Polynomial.aeval_algHom_apply f.toIntAlgHom a p

theorem aux_decl_110 {e : Fin n → aux_sym_5046 n K} (he : CompleteOrthogonalIdempotents e) (i : ∀ χ, matrixDef_318 O (e χ)) {A : aux_sym_5046 n K}
    (a : A ∈ Submodule.span K (Set.range e)) : (∀ c, aux_sym_9732 c A → matrixDef_318 O A) ∧
      (∀ B ∈ Submodule.span K (Set.range e), A * B = B * A) ∧ ∃ B, B * A * A = A := by
  let ψ := AlgHom.ofLinearMap (Fintype.linearCombination K e) (by simp [Fintype.linearCombination_apply, he.complete])
    fun a b => by simp [Fintype.linearCombination_apply, Finset.sum_mul, Finset.mul_sum, he.mul_eq, smul_smul, mul_comm]
  rw [← Fintype.range_linearCombination] at a ⊢
  obtain ⟨a, rfl : ψ a = A⟩ := a
  refine ⟨fun c z => show ∑ χ, a χ • e χ ∈ O.toSubring.matrix from sum_mem fun χ _ j k => ?_, ?_, ψ a⁻¹, ?_⟩
  · have := map_mul ψ (Polynomial.aeval a (aux_decl_54 c)) (Pi.single χ 1)
    rw [show ψ (Polynomial.aeval a (aux_decl_54 c)) = 0 from (Polynomial.aeval_algHom_apply (ψ.restrictScalars ℤ) a _).symm.trans z,
      zero_mul, ← Pi.single_mul_right, mul_one] at this
    refine (smul_eq_zero.1 ((Fintype.linearCombination_apply_single K e _ _).symm.trans this)).elim
      (fun z => O.mul_mem (a χ) _ ?_ (i χ j k)) fun z => by simp [z]
    simp only [map_prod, map_sub, Polynomial.aeval_X, eq_intCast, map_intCast, Finset.prod_apply,
      Finset.prod_eq_zero_iff] at z
    exact z.elim fun l p => (sub_eq_zero.1 p.2).symm ▸ intCast_mem O l
  · rintro _ ⟨b, rfl⟩
    exact (map_mul ψ a b).symm.trans ((congrArg ψ (mul_comm a b)).trans (map_mul ψ b a))
  · rw [← map_mul, ← map_mul]
    exact congrArg ψ (funext fun χ => inv_mul_mul_self (a χ))

theorem aux_sym_10211 (d : aux_sym_3583 n K →ₗ[K] ι → K) (V : aux_sym_10453 n K) (h : ∀ m ∈ V, (∀ i, d m i ∈ O) → ∃ a : aux_sym_3583 n O, O.subtype ∘ a ∈ V ∧
    ∀ i, O.valuation (d (m - O.subtype ∘ a) i) < 1) :
    ∃ e : ι → aux_sym_3583 n O, (∀ q, O.subtype ∘ e q ∈ V) ∧ ∀ m ∈ V, d m = d (∑ q, d m q • O.subtype ∘ e q) := by
  obtain ⟨σ, s1, s2⟩ := aux_decl_279 O LinearMap.id (fun _ h => h) (V.map d)
  let j := (Algebra.linearMap O K).compLeft (Fin n)
  choose e e1 e2 using fun q => Submodule.le_of_le_smul_of_le_jacobson_bot (N := ((V.restrictScalars O).comap j).map
    (d.restrictScalars O ∘ₗ j)) (Submodule.fg_span (Set.finite_range σ)) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun q => by
      obtain ⟨⟨m, p, r⟩, i⟩ := s1 q
      obtain ⟨a, a1, a2⟩ := h m p (r ▸ i)
      rw [← r, ← add_sub_cancel (O.subtype ∘ a) m, map_add, s2 (d (m - _)) ⟨_, sub_mem p a1, rfl⟩]
      exact Submodule.add_mem_sup ⟨a, a1, rfl⟩ (sum_mem fun p _ => Submodule.smul_mem_smul (r := (⟨_,
        (O.valuation_le_one_iff _).1 (a2 p).le⟩ : O)) ((O.valuation_lt_one_iff _).2 (a2 p)) (Submodule.subset_span ⟨p, rfl⟩))))
    (Submodule.subset_span ⟨q, rfl⟩)
  refine ⟨e, e1, fun m p => (s2 _ ⟨m, p, rfl⟩).trans ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_smul, ← e2]; rfl

theorem aux_eq_lem_833 (W : Submodule F (ι → F)) : ∃ V, aux_sym_27 φ hs V = W := by
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := Submodule.exists_fun_fin_finrank_span_eq F (W : Set (ι → F))
  choose b hb using fun j => hs.comp_left (f j)
  refine ⟨Submodule.span K (Set.range fun j => O.subtype ∘ b j), le_antisymm ?_ ((f2.trans W.span_eq).ge.trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨b j, Submodule.subset_span ⟨j, rfl⟩, hb j⟩)))⟩
  rintro _ ⟨a, m, rfl⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 m
  obtain rfl | z := eq_or_ne c 0
  · exact (congrArg (· ∈ W) (funext fun i => (congrArg φ (Subtype.ext (by simpa using (congrFun e i).symm))).trans
      (map_zero φ))).mpr (zero_mem W)
  obtain ⟨j, p, q⟩ := aux_sym_168 (O := O) z
  have r : ∀ i, ((∑ k, ⟨_, q k⟩ * b k i : O) : K) = (c j)⁻¹ * a i := fun i => by
    simp [show (a i : K) = _ from (congrFun e i).symm, Finset.mul_sum, mul_assoc]
  have s : ∀ i, φ (∑ k, ⟨_, q k⟩ * b k i) = (∑ k, φ ⟨_, q k⟩ • f k) i := fun i => by simp [← hb]
  have w := sum_mem (t := .univ) fun k _ => W.smul_mem (φ ⟨_, q k⟩) (f1 k)
  obtain t | t := O.mem_or_inv_mem (c j)
  · exact (congrArg (· ∈ W) (funext fun i => (congrArg _ (s i).symm).trans ((map_mul φ _ _).symm.trans (congrArg φ
      (Subtype.ext ((congrArg _ (r i)).trans (mul_inv_cancel_left₀ p _))))))).mp (W.smul_mem (φ ⟨_, t⟩) w)
  have u : ∑ k, φ ⟨_, q k⟩ • f k = φ ⟨_, t⟩ • φ ∘ a := funext fun i => (s i).symm.trans ((congrArg φ
    (Subtype.ext (r i))).trans (map_mul φ ⟨_, t⟩ _))
  refine (W.smul_mem_iff fun z => one_ne_zero ((map_one φ).symm.trans (.trans (congrArg φ (Subtype.ext
    (inv_mul_cancel₀ p).symm)) (Fintype.linearIndependent_iff.1 aux_sym_2616 _ (u.trans (smul_eq_zero_of_left z _)) j)))).1 (u ▸ w)

variable (O) in
omit [Fintype ι] in
def AuxNs1704 (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < 1
variable [DecidableEq ι]
variable (O) in
def aux_decl_482 {G : Type} [Group G] (v : G → Matrix ι ι K) (B : Set (Matrix ι ι K)) : Prop := ∀ W : Submodule K (ι → K), ∃ E,
  matrixDef_318 O E ∧ (∀ w, E *ᵥ w ∈ W) ∧ (∀ w ∈ W, E *ᵥ w = w) ∧ ∀ s : ι → G, (∀ γ, ∃ i, AuxNs1704 O ((1 - E) * v ((s i)⁻¹ * γ) * E) ∧
    AuxNs1704 O ((1 - E) * v (γ⁻¹ * s i) * E)) → ∀ x ∈ B, matrixDef_318 O x → AuxNs1704 O ((1 - E) * x * E)
theorem aux_sym_9429 {A : Matrix ι ι K} (h : matrixDef_318 O A) : ∃ a, O.subtype.mapMatrix a = A := ⟨of fun i j => ⟨_, h i j⟩, rfl⟩

theorem aux_decl_327 {G : Type} [Group G] (m : G →* Matrix ι ι O) {B : LieSubalgebra K (Matrix ι ι K)}
    (o : aux_decl_482 O (fun γ => O.subtype.mapMatrix (m γ)) B) (W : Submodule F (ι → F))
    (c : (Set.range fun γ => W.map (φ.mapMatrix (m γ)).mulVecLin).encard ≤ Fintype.card ι) :
    ∀ x ∈ matrixDef_219 φ hs B, W.map x.mulVecLin ≤ W := by
  rintro _ ⟨x, p, rfl⟩
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact fun w _ => Subsingleton.elim 0 w ▸ zero_mem W
  obtain ⟨V, rfl⟩ := aux_eq_lem_833 (hs := hs) W
  obtain ⟨E, e0, e1, e2, o⟩ := o V
  obtain ⟨E, rfl⟩ := aux_sym_9429 e0
  have r1 : ∀ w, φ.mapMatrix E *ᵥ w ∈ aux_sym_27 φ hs V := hs.comp_left.forall.2 fun w =>
    ⟨E *ᵥ w, aux_eq_lem_2050 O.subtype E w ▸ e1 _, aux_eq_lem_2050 φ E w⟩
  have r2 : ∀ w ∈ aux_sym_27 φ hs V, φ.mapMatrix E *ᵥ w = w := by
    rintro _ ⟨w, q, rfl⟩
    exact (aux_eq_lem_2050 φ E w).symm.trans (congrArg _ (Subtype.val_injective.comp_left ((aux_eq_lem_2050 O.subtype E w).trans (e2 _ q))))
  have st : ∀ A, AuxNs1704 O ((1 - O.subtype.mapMatrix E) * O.subtype.mapMatrix A * O.subtype.mapMatrix E) ↔
      (aux_sym_27 φ hs V).map (φ.mapMatrix A).mulVecLin ≤ aux_sym_27 φ hs V := fun A => by
    rw [← map_one O.subtype.mapMatrix, ← map_sub, ← map_mul, ← map_mul]
    refine ((forall₂_congr fun i j => (aux_iff_lem_1290 φ hs).symm).trans (Matrix.ext_iff (M := φ.mapMatrix _) (N := 0))).trans ?_
    simp only [map_mul, map_sub, map_one, ext_iff_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, sub_eq_zero]
    exact ⟨fun h _ ⟨w, q, e⟩ => e ▸ r2 w q ▸ (congrArg (· ∈ _) (h w)).mpr (r1 _), fun h w => (r2 _ (h ⟨_, r1 w, rfl⟩)).symm⟩
  obtain ⟨f, -, i⟩ := (Set.finite_of_encard_le_coe c).exists_injOn_of_encard_le (t := (Set.univ : Set ι)) (by simpa using c)
  have k : ∀ a b : G, (aux_sym_27 φ hs V).map (φ.mapMatrix (m a)).mulVecLin = (aux_sym_27 φ hs V).map (φ.mapMatrix (m b)).mulVecLin →
      (aux_sym_27 φ hs V).map (φ.mapMatrix (m (a⁻¹ * b))).mulVecLin ≤ aux_sym_27 φ hs V := fun a b e => by
    rw [map_mul, map_mul, mulVecLin_mul, Submodule.map_comp, ← e, ← Submodule.map_comp, ← mulVecLin_mul, ← map_mul,
      ← map_mul, inv_mul_cancel, map_one, map_one, mulVecLin_one, Submodule.map_id]
  refine (st x).1 (o (Function.invFun fun γ => f ((aux_sym_27 φ hs V).map (φ.mapMatrix (m γ)).mulVecLin)) (fun γ => ?_) _ p
    fun i j => (x i j).2)
  have := i ⟨_, rfl⟩ ⟨γ, rfl⟩ (Function.invFun_eq (f := fun γ => f ((aux_sym_27 φ hs V).map (φ.mapMatrix (m γ)).mulVecLin)) ⟨γ, rfl⟩)
  exact ⟨_, (st _).2 (k _ _ this), (st _).2 (k _ _ this.symm)⟩

variable [CharZero K]
def aux_decl_375 (τ : aux_sym_3583 n K →ₗ[K] Matrix ι ι K) {V : aux_sym_10453 n K} (s : Sub L V)
    (h : ∀ x ∈ V, ∀ y ∈ V, τ (ad L K x *ᵥ y) = τ x * τ y - τ y * τ x) : aux_sym_6682 s →ₗ⁅K⁆ Matrix ι ι K :=
  ⟨τ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem of_matrix_linear_map_lem_7 {τ : aux_sym_3583 n K →ₗ[K] Matrix ι ι K} {V : aux_sym_10453 n K} {s : Sub L V} {h} (i : ∀ x ∈ V, τ x = 0 → x = 0)
    (k : LieAlgebra.IsKilling K (aux_decl_375 τ s h).range) : aux_sym_10233 L V := aux_lem_8060 s ((aux_decl_375 τ s h).equivRangeOfInjective
  ((injective_iff_map_eq_zero _).2 fun x z => Subtype.ext (i _ x.2 z))).symm.isKilling
omit [CharZero K] in
theorem aux_lem_8159 {A B : aux_sym_10453 n K} (a : aux_sym_10233 L A) (b : aux_sym_10233 L B) (c : ∀ x ∈ A, ∀ y ∈ B, ad L K x *ᵥ y = 0) : aux_sym_10233 L (A ⊔ B) := by
  have k : ∀ x ∈ A, ∀ y ∈ B, ∀ x' ∈ A, ∀ y' ∈ B, ad L K (x + y) *ᵥ (x' + y') = ad L K x *ᵥ x' + ad L K y *ᵥ y' :=
    fun x p y q x' p' y' q' => by simp [aux_sym_5935, add_mulVec, mulVec_add, c x p y' q', aux_eq_lem_10312 y x', c x' p' y q]
  refine ⟨fun _ m _ l => ?_, fun _ m h => ?_⟩ <;> obtain ⟨x, p, x', p', rfl⟩ := Submodule.mem_sup.1 m
  · obtain ⟨y, q, y', q', rfl⟩ := Submodule.mem_sup.1 l
    exact (congrArg (· ∈ _) (k x p x' p' y q y' q')).mpr (Submodule.add_mem_sup (a.1 x p y q) (b.1 x' p' y' q'))
  have h := fun y q y' q' => ((congrArg _ (k x p x' p' y q y' q')).trans (k x p x' p' _ (a.1 x p y q) _
    (b.1 x' p' y' q'))).symm.trans (h _ (Submodule.add_mem_sup q q'))
  rw [a.2 x p fun y q => by simpa [Lie.aux_sym_1028] using h y q 0 (zero_mem B), b.2 x' p' fun y q => by
    simpa [Lie.aux_sym_1028] using h 0 (zero_mem A) y q, add_zero]

variable [CharZero F] [IsAlgClosed K]
theorem aux_sym_4802 {τ : aux_sym_3583 n K →ₗ[K] Matrix ι ι K} {V : aux_sym_10453 n K} (s : aux_sym_10233 L V) (h) {t : K} (ht : t ∉ O)
    (u : ∀ x ∈ V, (∀ a ∈ V, matrixDef_318 O (τ a) → (τ x * τ a).trace ∈ O) → matrixDef_318 O (τ x)) :
    LieAlgebra.IsKilling F (matrixDef_219 φ hs (aux_decl_375 τ s.1 h).range) :=
  of_matrix_trace_lem_2 ht _ (fun Q q _ ⟨x, e⟩ => e ▸ s.aux_sym_3853 (Q := Q.comap τ) (fun a p b r => (congrArg (· ∈ Q) (h a p b r)).mpr
    (q _ ⟨⟨a, p⟩, rfl⟩ _ ⟨⟨b, r⟩, rfl⟩)) x.2) (by rintro _ ⟨x, rfl⟩ a; exact u _ x.2 fun y p => a _ ⟨⟨y, p⟩, rfl⟩)

include hs in
theorem aux_decl_25 (aux_sym_1372 : matrixSubmoduleSubgroupDef) {J} (aux_sym_5952 : J ∈ aux_sym_8060 L) (hQ : ∀ q : ℚ, (q : K) ∈ O) {t : K} (ht : t ∉ O) {c₀ : ℕ} {U : aux_sym_10453 n K}
    (d : Loc L ι c₀ O 1 U) (o : aux_decl_482 O (fun γ : d.Γ => γ.1.2.1) (d.ρ '' U)) : AuxNs882 L O 1 U := by
  obtain ⟨Z, 𝔢, 𝔰, e, ρ, Γ, ⟨⟨aux_sym_549, h_step_24557, aux_sym_9174, le⟩, ⟨aux_sym_6010, aux_sym_9789⟩, it, fx⟩, ⟨he, aux_sym_1889, 𝔱, aux_sym_4070, aux_sym_7758, aux_sym_7413⟩, ⟨_, aux_sym_1326⟩, ⟨inj, rep⟩, grp⟩ := d
  dsimp only at o
  replace aux_sym_549 := aux_lem_19419 aux_sym_549
  replace h_step_24557 := aux_lem_19419 h_step_24557
  replace aux_sym_9174 := aux_lem_19419 aux_sym_9174
  simp only [AuxNs882, one_smul] at aux_sym_1889 rep aux_sym_1326 ⊢
  have := aux_decl_184 φ hs
  have aux_sym_9412 : Function.Injective (O.subtype.mapMatrix (m := ι)) := map_injective Subtype.val_injective
  have aux_sym_4565 : ∀ {x : aux_sym_3583 n K}, AuxStruct101 O x → ∃ a, O.subtype ∘ a = x := fun h => ⟨fun i => ⟨_, h i⟩, rfl⟩
  have a1 : ∀ {x : aux_sym_3583 n K}, AuxStruct101 O x → matrixDef_318 O (ad L K x) := fun h => (aux_sym_4565 h).elim fun a e i j =>
    e ▸ aux_eq_lem_10227 O.subtype a ▸ (ad L O a i j).2
  have tr : ∀ {A B : aux_sym_5046 n K}, matrixDef_318 O A → matrixDef_318 O B → (A * B).trace ∈ O := fun a b =>
    sum_mem fun i _ => mul_mem (S := Subring _) (s := O.toSubring.matrix) a b i i
  have a2 : ∀ {x : aux_sym_3583 n K}, matrixDef_318 O (ad L K x) → AuxStruct101 O x := fun {x} h => one_smul K x ▸ aux_lem_21338 (V := ⊤) (φ := φ) (hs := hs)
    (fun y _ a => aux_eq_zero_lem_699 aux_sym_5952 fun z _ => (aux_eq_lem_3627 z y).trans (a z ((hs.comp_left z).imp fun _ e => ⟨trivial, e⟩))) x trivial
    fun a _ p => trace_eq_lem_82 (L := L) x a ▸ tr h (a1 p)
  have a3 : ∀ s ∈ 𝔱 ⊔ Z, ∀ c, aux_sym_9732 c (ad L K s) → AuxStruct101 O s := fun s m c z => a2 ((aux_decl_110 he aux_sym_1889 (aux_sym_7413 s m)).1 c z)
  have or : ∀ u ∈ U, ∀ a ∈ 𝔢, u ⬝ᵥ aux_sym_9261 L K *ᵥ a = 0 := fun u p a q => (aux_eq_lem_3627 u a).trans (aux_sym_549.aux_sym_3853 (Q := aux_sym_9551 L u)
    (fun a p' b _ => (aux_eq_lem_8861 a b u).trans (by rw [show ad L K a *ᵥ u = 0 from aux_sym_9789 a p' u p]; simp)) q :)
  obtain ⟨π, p1, p2⟩ : ∃ π : End K (aux_sym_3583 n K), (∀ a ∈ 𝔢, π a = 0) ∧ ∀ u ∈ U, π u = u := by
    obtain ⟨C, l, c⟩ := (Submodule.disjoint_def.2 fun x p q => h_step_24557.2 x q fun y r => aux_sym_9789 x p _ (h_step_24557.1 x q y r)).exists_isCompl
    exact ⟨.ofIsCompl c 0 U.subtype, fun a p => LinearMap.ofIsCompl_apply_left c ⟨a, l p⟩,
      fun a p => LinearMap.ofIsCompl_apply_right c ⟨a, p⟩⟩
  have aux_sym_838 : ∀ s ∈ 𝔢 ⊔ U, π s ∈ U ∧ s - π s ∈ 𝔢 ∧ (AuxStruct101 O s → AuxStruct101 O (π s)) ∧
      ∀ s' ∈ 𝔢 ⊔ U, π (ad L K s *ᵥ s') = ad L K (π s) *ᵥ π s' := fun s m => by
    obtain ⟨a, p, u, q, rfl⟩ := Submodule.mem_sup.1 m
    rw [map_add, p1 a p, p2 u q, zero_add, add_sub_cancel_right]
    refine ⟨q, p, fun h i => (add_mem_cancel_left (aux_sym_1326 a p (fun b r w => ?_) i)).1 (h i), fun s m => ?_⟩
    · have := trace_eq_lem_82 (L := L) _ b ▸ tr (a1 h) (a1 w)
      rwa [add_dotProduct, or u q b r, add_zero] at this
    obtain ⟨b, r, v, w, rfl⟩ := Submodule.mem_sup.1 m
    simp [aux_sym_5935, add_mulVec, mulVec_add, aux_eq_lem_10312 u b, show ad L K b *ᵥ u = 0 from aux_sym_9789 b r u q, p1 b r, p2 v w,
      show ad L K a *ᵥ v = 0 from aux_sym_9789 a p v w, show π (ad L K a *ᵥ b) = 0 from p1 _ (aux_sym_549.1 a p b r),
      show π (ad L K u *ᵥ v) = ad L K u *ᵥ v from p2 _ (h_step_24557.1 u q v w)]
  have hU : 𝔰.map π ≤ U := fun _ ⟨s, m, e⟩ => e ▸ (aux_sym_838 s (le m)).1
  have sh : Sub L (𝔰.map π) := by
    rintro _ ⟨s, m, rfl⟩ _ ⟨s', m', rfl⟩
    exact ⟨_, aux_sym_9174.1 s m s' m', (aux_sym_838 s (le m)).2.2.2 s' (le m')⟩
  have aux_sym_6347 : ∀ γ ∈ Γ, ∀ x ∈ 𝔰.map π, γ.1.1 *ᵥ x ∈ 𝔰.map π := fun γ a x m => by
    obtain ⟨g1, g2, -⟩ := (grp γ a).2.2 x (hU m)
    obtain ⟨s, m, rfl⟩ := m
    obtain ⟨s, m, b, q, r⟩ := Submodule.mem_sup.1 (g2 (sub_sub_cancel s (π s) ▸ sub_mem (Submodule.mem_sup_left m)
      (Submodule.mem_sup_right (aux_sym_838 s (le m)).2.1)))
    exact ⟨s, m, by rw [← p2 _ g1, ← r, map_add, p1 b q, add_zero]⟩
  obtain ⟨τ, t1⟩ : ∃ τ : aux_sym_3583 n F →ₗ[F] Matrix ι ι F, ∀ a t, O.subtype ∘ a ∈ U → O.subtype.mapMatrix t = ρ (O.subtype ∘ a) →
      φ.mapMatrix t = τ (φ ∘ a) := by
    obtain ⟨f, f1, f2⟩ := aux_decl_279 O LinearMap.id (fun _ h => h) U
    choose R hR using fun p => aux_sym_9429 ((rep _ (f1 p).1).2.1 (f1 p).2)
    refine ⟨Fintype.linearCombination F fun p => φ.mapMatrix (R p), fun a t m q => ?_⟩
    rw [show t = ∑ p, a p • R p from aux_sym_9412 (by
      rw [q, f2 _ m, map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, ← hR]; rfl), map_sum]
    exact Finset.sum_congr rfl fun p _ => Matrix.ext fun _ _ => map_mul φ _ _
  have t2 := fun (a : aux_sym_3583 n O) (m : O.subtype ∘ a ∈ 𝔰.map π) => aux_sym_9429 ((rep _ (hU m)).2.1 fun i => (a i).2)
  have aux_sym_9222 : ∀ x ∈ aux_sym_27 φ hs (𝔰.map π), ∀ y ∈ aux_sym_27 φ hs (𝔰.map π), τ (ad L F x *ᵥ y) = τ x * τ y - τ y * τ x := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    obtain ⟨s, u⟩ := t2 a p
    obtain ⟨t, v⟩ := t2 b q
    rw [← t1 a s (hU p) u, ← t1 b t (hU q) v, ← map_mul, ← map_mul, ← map_sub, ← aux_lem_20762]
    exact (t1 _ _ (aux_lem_20762 O.subtype a b ▸ hU (sh _ p _ q)) (by
      rw [map_sub, map_mul, map_mul, u, v, aux_lem_20762]; exact ((rep _ (hU p)).1 _ (hU q)).symm)).symm
  have := aux_sym_9174.aux_sym_9261
  have tt : ∀ x ∈ 𝔱, ∀ y ∈ 𝔱, ad L K x *ᵥ y = 0 := fun x p y q => aux_eq_zero_lem_300 aux_sym_5952 ((aux_eq_lem_5927 x y).trans (sub_eq_zero.2
    ((aux_decl_110 he aux_sym_1889 (aux_sym_7413 x (Submodule.mem_sup_left p))).2.1 _ (aux_sym_7413 y (Submodule.mem_sup_left q)))))
  let H : LieSubalgebra K (aux_sym_6682 aux_sym_9174.1) := ⟨𝔱.comap 𝔰.subtype, fun p q => (congrArg (· ∈ 𝔱) (tt _ p _ q)).mpr (zero_mem _)⟩
  have := aux_sym_5874 (H := H) (fun x p y q => Subtype.ext (tt _ p _ q)) fun y a => aux_sym_7758 _ y.2 fun x p => (aux_eq_lem_10312 _ x).trans
    (neg_eq_zero.2 ((aux_decl_110 he aux_sym_1889 (aux_sym_7413 x (Submodule.mem_sup_left p))).2.2.elim fun B r => by
      rw [← r, ← mulVec_mulVec, ← mulVec_mulVec]
      exact (congrArg (B *ᵥ ·) (congrArg Subtype.val (a ⟨x, aux_sym_4070 p⟩ p))).trans (mulVec_zero B)))
  obtain ⟨κ, _, ⟨b⟩⟩ := aux_decl_33 H
  let σ := aux_decl_375 (ρ ∘ₗ π) aux_sym_9174.1 fun x p y q => (congrArg ρ ((aux_sym_838 x (le p)).2.2.2 y (le q))).trans
    ((rep _ (aux_sym_838 x (le p)).1).1 _ (aux_sym_838 y (le q)).1)
  have ih := fun i => (aux_sym_838 _ (le (b.h i).2)).2.2.1 ((aux_exists_lem_205 b (aux_decl_375 (aux_sym_5248 L K) aux_sym_9174.1 fun x _ y _ => aux_eq_lem_5927 x y) i).elim
    (a3 _ (Submodule.mem_sup_left (b.h' i).2)))
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := submodule_eq_zero_lem_3 b σ (φ := φ) (hs := hs) hQ fun i => (rep _ (aux_sym_838 _ (le (b.h i).2)).1).2.1 (ih i)
  choose m hm using fun γ : Γ => aux_sym_9429 (grp _ γ.2).2.1
  let m' : Γ →* Matrix ι ι O := ⟨⟨m, aux_sym_9412 ((hm 1).trans (map_one _).symm)⟩, fun a b => aux_sym_9412 (by rw [map_mul, hm, hm, hm]; rfl)⟩
  have aux_sym_4629 : ∀ (γ : Γ) t, ∀ x ∈ 𝔰.map π, O.subtype.mapMatrix t = ρ x →
      O.subtype.mapMatrix (m γ * t * m γ⁻¹) = ρ (γ.1.1.1 *ᵥ x) := fun γ t x p q => by
    rw [map_mul, map_mul, q, hm, hm, ((grp _ γ.2).2.2 x (hU p)).2.2]
    exact γ.1.2.mul_inv_cancel_right _
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_1372 F ι (matrixDef_219 φ hs (H.map σ)) (aux_decl_375 τ (aux_mem_lem_1999 sh) aux_sym_9222).range (matrixDef_219 φ hs σ.range) _
    (φ.mapMatrix.toMonoidHom.comp m').toHomUnits.range (aux_sym_4802 (φ := φ) (hs := hs) h_step_24557 (fun x p => (rep x p).1) ht
      fun x p => (rep x p).2.2)
    (fun x p => (Submodule.span_le (p := (aux_decl_375 τ (aux_mem_lem_1999 sh) aux_sym_9222).range.toSubmodule)).2 (by
      rintro _ ⟨i, T, q, rfl⟩
      obtain ⟨a, r⟩ := aux_sym_4565 (ih i)
      exact ⟨⟨_, a, ⟨_, (b.h i).2, r.symm⟩, rfl⟩, (t1 a T (r ▸ (aux_sym_838 _ (le (b.h i).2)).1) (r ▸ q)).symm⟩) (aux_sym_8407 x p))
    (by
      rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
      obtain ⟨t, q⟩ := t2 a p
      exact ⟨t, p.elim fun s r => ⟨⟨s, r.1⟩, (congrArg ρ r.2).trans q.symm⟩, t1 a t (hU p) q⟩)
    (fun _ ⟨t, ⟨s, p⟩, q⟩ => ⟨t, ⟨⟨_, (aux_sym_838 _ (le s.2)).1⟩, p⟩, q⟩)
    (fun x p => Submodule.span_mono (by
      rintro _ ⟨i, T, q, rfl⟩
      exact ⟨⟨T, ⟨_, (b.h' i).2, q.symm⟩, rfl⟩, (aux_exists_lem_205 b σ i).imp fun c z => (poly_aeval_eq_of_ring_hom_lem_2 (φ.mapMatrix (m := ι)) T (aux_decl_54 c)).trans
        ((congrArg φ.mapMatrix (aux_sym_9412 ((poly_aeval_eq_of_ring_hom_lem_2 _ T _).symm.trans (by rw [q, map_zero]; exact z)))).trans (map_zero _))⟩) (aux_sym_8407 x p))
    (fun x p => ⟨by
      rintro ⟨t, ⟨y, q, r⟩, rfl⟩ _ ⟨t', ⟨y', q', r'⟩, rfl⟩
      rw [Ring.lie_def, ← map_mul, ← map_mul, show t' * t = t * t' from aux_sym_9412 (by
        rw [map_mul, map_mul, ← r, ← r']
        exact sub_eq_zero.1 ((σ.map_lie y' y).symm.trans ((congrArg σ (Subtype.ext (tt _ q' _ q))).trans (map_zero σ)))),
        sub_self], aux_sym_6691 x p⟩) aux_sym_5404
    (by
      rintro _ ⟨γ, rfl⟩
      have k : ∀ t, φ.mapMatrix (m γ * t * m γ⁻¹) = _ := fun t => (map_mul _ _ _).trans (congrArg (· * _) (map_mul _ _ _))
      constructor
      · rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
        obtain ⟨t, q⟩ := t2 a p
        obtain ⟨g, r⟩ := aux_sym_9429 (grp _ γ.2).1
        have u : O.subtype ∘ (g *ᵥ a) = γ.1.1.1 *ᵥ (O.subtype ∘ a) := (aux_eq_lem_2050 _ g a).trans (congrArg (· *ᵥ _) r)
        exact ⟨⟨_, g *ᵥ a, u ▸ aux_sym_6347 _ γ.2 _ p, rfl⟩, (t1 _ _ (u ▸ hU (aux_sym_6347 _ γ.2 _ p)) (u ▸ aux_sym_4629 γ t _ p q)).symm.trans
          ((k t).trans (congrArg (_ * · * _) (t1 a t (hU p) q)))⟩
      · rintro _ ⟨t, ⟨s, q⟩, rfl⟩
        obtain ⟨s', p, r⟩ := aux_sym_6347 _ γ.2 _ ⟨s.1, s.2, rfl⟩
        exact ⟨_, ⟨⟨s', p⟩, (congrArg ρ r).trans (aux_sym_4629 γ t _ ⟨s.1, s.2, rfl⟩ q.symm).symm⟩, k t⟩)
    fun W c => aux_decl_327 m' (B := (aux_decl_375 ρ h_step_24557.1 fun x p => (rep x p).1).range) (fun V => (o V).imp fun E h => ⟨h.1, h.2.1, h.2.2.1, fun s a _ ⟨x, r⟩ => h.2.2.2 s
      (fun γ => (a γ).imp fun i p => by simp only [← hm]; exact p) _ ⟨x.1, x.2, r⟩⟩) W (le_trans (Set.encard_le_encard
        (by rintro _ ⟨γ, rfl⟩; exact ⟨_, ⟨γ, rfl⟩, rfl⟩)) c)
  obtain ⟨f, f1, f2⟩ := aux_sym_10211 (O := O) (ι := ι × ι) ((LinearMap.pi fun p => entryLinearMap K K p.1 p.2) ∘ₗ ρ) (𝔰.map π)
    fun x p i => by
      obtain ⟨t, q⟩ := aux_sym_9429 (A := ρ x) fun j k => i (j, k)
      obtain ⟨⟨_, a, r, rfl⟩, u⟩ := aux_sym_1323.ge ⟨t, p.elim fun s r => ⟨⟨s, r.1⟩, (congrArg ρ r.2).trans q.symm⟩, rfl⟩
      obtain ⟨t', q'⟩ := t2 a r
      refine ⟨a, r, fun j => show O.valuation (ρ _ j.1 j.2) < 1 from ?_⟩
      rw [map_sub, ← q, ← q', ← map_sub]
      exact (aux_iff_lem_1290 φ hs).1 ((map_sub φ _ _).trans (sub_eq_zero.2 (congrFun₂ ((t1 a t' (hU r) q').trans u) _ _).symm))
  have aux_sym_3055 : aux_sym_10233 L (aux_sym_27 φ hs (𝔰.map π)) := of_matrix_linear_map_lem_7 (by
    rintro _ ⟨a, p, rfl⟩ z
    obtain ⟨t, q⟩ := t2 a p
    have := inj (hU p) (hU (sum_mem fun j _ => Submodule.smul_mem _ _ (f1 j))) (Matrix.ext fun i j => congrFun (f2 _ p) (i, j))
    rw [show a = ∑ j : ι × ι, t j.1 j.2 • f j from funext fun i => Subtype.ext ((congrFun this i).trans (by
      simp only [LinearMap.comp_apply, ← q]; simp))]
    have z : ∀ i j, φ (t i j) = 0 := congrFun₂ ((t1 a t (hU p) q).trans z)
    exact funext fun i => by simp [z]) (aux_sym_1323 ▸ aux_sym_1492)
  have aux_sym_2416 : aux_sym_10233 L (aux_sym_27 φ hs 𝔢) := of_matrix_linear_map_lem_7 (τ := aux_sym_5248 L F) (s := aux_mem_lem_1999 aux_sym_549.1) (h := fun x _ y _ => aux_eq_lem_5927 x y)
    (fun x _ => aux_eq_zero_lem_300 aux_sym_5952) (by
      refine (congrArg (fun S : LieSubalgebra F (aux_sym_5046 n F) => LieAlgebra.IsKilling F S) (le_antisymm ?_ ?_)).mpr
        (aux_sym_4802 (φ := φ) (hs := hs) (τ := aux_sym_5248 L K) aux_sym_549 (fun x _ y _ => aux_eq_lem_5927 x y) ht fun x p a => a1 (aux_sym_1326 x p fun y q r =>
          trace_eq_lem_82 (L := L) x y ▸ a y q (a1 r)))
      · rintro _ ⟨⟨_, a, p, rfl⟩, rfl⟩
        exact ⟨ad L O a, ⟨⟨_, p⟩, (aux_eq_lem_10227 (L := L) O.subtype a).symm⟩, aux_eq_lem_10227 φ a⟩
      · rintro _ ⟨t, ⟨⟨x, p⟩, q⟩, rfl⟩
        obtain ⟨a, rfl⟩ := aux_sym_4565 (a2 (x := x) fun i j => (congrArg (· ∈ O) (congrFun₂ q i j)).mpr (t i j).2)
        obtain rfl : ad L O a = t := map_injective Subtype.val_injective ((aux_eq_lem_10227 O.subtype a).trans q)
        exact ⟨⟨_, a, p, rfl⟩, (aux_eq_lem_10227 (L := L) φ a).symm⟩)
  have l := sup_le_sup_left hU 𝔢
  have pm : 𝔢 ⊔ 𝔰.map π ≤ (𝔰.map π).comap π := sup_le (fun a p => (congrArg (· ∈ 𝔰.map π) (p1 a p)).mpr (zero_mem _))
    fun a p => (congrArg (· ∈ 𝔰.map π) (p2 a (hU p))).mpr p
  have mp : ∀ x ∈ 𝔢 ⊔ U, π x ∈ 𝔰.map π → x ∈ 𝔢 ⊔ 𝔰.map π := fun x p q =>
    sub_add_cancel x (π x) ▸ Submodule.add_mem_sup (aux_sym_838 x p).2.1 q
  have aux_sym_2730 := aux_lem_8159 aux_sym_549 h_step_24557 aux_sym_9789
  have aux_sym_9490 : aux_sym_27 φ hs 𝔢 ⊔ aux_sym_27 φ hs (𝔰.map π) = aux_sym_27 φ hs (𝔢 ⊔ 𝔰.map π) := le_antisymm (sup_le
    (fun _ a => a.imp fun _ p => ⟨Submodule.mem_sup_left p.1, p.2⟩) fun _ a => a.imp fun _ p =>
      ⟨Submodule.mem_sup_right p.1, p.2⟩) (by
    rintro _ ⟨a, p, rfl⟩
    obtain ⟨c, q⟩ := aux_sym_4565 ((aux_sym_838 _ (l p)).2.2.1 fun i => (a i).2)
    exact sub_add_cancel (φ ∘ a) (φ ∘ c) ▸ Submodule.add_mem_sup ⟨a - c, (q ▸ (aux_sym_838 _ (l p)).2.1 : _ - O.subtype ∘ c ∈ 𝔢),
      funext fun _ => map_sub φ _ _⟩ ⟨c, q ▸ pm p, rfl⟩)
  have := aux_decl_173 hQ (fun x p y q => mp _ (aux_sym_2730.1 x (l p) y (l q)) ((congrArg (· ∈ 𝔰.map π) ((aux_sym_838 x (l p)).2.2.2 y (l q))).mpr
    (sh _ (pm p) _ (pm q)))) (aux_sym_9490 ▸ aux_lem_8159 aux_sym_2416 aux_sym_3055 (by
      rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
      exact aux_sym_2057 (aux_sym_9789 _ p _ (hU q)))) (it.trans (Submodule.span_mono fun z a =>
        ⟨a.1, a3 z (Submodule.mem_sup_right a.1) _ a.2, _, a.2⟩)) aux_sym_5952 aux_sym_2730 l (sup_assoc Z 𝔢 U ▸ aux_sym_6010) fun a h =>
    show _ ≤ LinearMap.ker (ad L K a).mulVecLin from sup_le (fun x p => h x (Submodule.mem_sup_right
      (Submodule.mem_sup_left p))) (fx a fun x p => h x (sup_le (sup_le_sup_left le_sup_left Z)
        (fun s q => Submodule.mem_sup_right (mp s (le q) ⟨s, q, rfl⟩)) p))
  refine fun x p h => one_smul K x ▸ this x (Submodule.mem_sup_right p) fun a q r => ?_
  rw [← sub_add_cancel a (π a), mulVec_add, dotProduct_add, or x p _ (aux_sym_838 a q).2.1, zero_add]
  exact h _ (aux_sym_838 a q).1 ((aux_sym_838 a q).2.2.1 r)

end aux_sym_6671.aux_sym_3199.W
