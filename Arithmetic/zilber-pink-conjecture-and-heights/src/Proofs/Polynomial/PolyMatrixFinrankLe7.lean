import Proofs.MvPolynomial.MvpolyPolyMatrix214
import Proofs.Matrix.MatrixDetTraceEq3
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs1657
open Matrix Filter Topology aux_sym_6671.L Polynomial

theorem aux_sym_10541 {F A ι : Type} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A] (f : ι → A) (T : Set ι) {a : A}
    (h : a ∈ Algebra.adjoin F (f '' T)) : a ∈ Submodule.span F
      {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ Module.finrank F A ∧ b = (w.map f).prod} := by
  let W := fun m => Submodule.span F {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ m ∧ b = (w.map f).prod}
  have aux_sym_1403 : ∀ m, W m ≤ W (m + 1) := fun m => Submodule.span_mono fun _ ⟨w, a, b, c⟩ => ⟨w, a, b.trans m.le_succ, c⟩
  have st : ∀ m, ∀ x ∈ T, ∀ b ∈ W m, f x * b ∈ W (m + 1) := fun m x hx =>
    (Submodule.span_le (p := (W (m + 1)).comap (LinearMap.mulLeft F (f x)))).2 fun _ ⟨w, a, b, c⟩ =>
      Submodule.subset_span ⟨x :: w, List.forall_mem_cons.2 ⟨hx, a⟩, Nat.succ_le_succ b, by rw [c]; simp⟩
  have o : ∀ m, 1 ∈ W m := fun m => Submodule.subset_span ⟨[], by simp, m.zero_le, rfl⟩
  have all : ∀ m, W (m + 1) ≤ W m → ∀ w : List ι, (∀ x ∈ w, x ∈ T) → (w.map f).prod ∈ W m := fun m s w => by
    induction w with
    | nil => exact fun _ => o m
    | cons x w ih => exact fun a => s (st m x (a x List.mem_cons_self) _ (ih fun y hy => a y (List.mem_cons_of_mem _ hy)))
  have P : ∀ m, W (m + 1) ≤ W m ∨ m < Module.finrank F (W (m + 1)) := fun m => by
    induction m with
    | zero => exact (em _).imp_right fun n => (Nat.zero_le _).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (aux_sym_1403 0) n))
    | succ m ih =>
      rcases ih with s | s
      · exact .inl (Submodule.span_le.2 fun _ ⟨w, a, _, c⟩ => c ▸ aux_sym_1403 m (all m s w a))
      · exact (em _).imp_right fun n => (Nat.succ_le_of_lt s).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (aux_sym_1403 _) n))
  have s := (P _).resolve_right (Submodule.finrank_le _).not_gt
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h
  refine Submodule.span_le.2 (fun b hb => ?_) h
  induction hb using Submonoid.closure_induction_left with
  | one => exact o _
  | mul_left _ hx _ _ ih => obtain ⟨x, hx, rfl⟩ := hx; exact s (st _ x hx _ ih)

variable {D : AuxStruct54} {R S : Type} [CommRing R] [CommRing S]
theorem aux_eq_lem_10227 (f : R →+* S) (x : aux_sym_3583 D.n R) : f.mapMatrix (ad D.L R x) = ad D.L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_2050 {n : ℕ} (f : R →+* S) (A : aux_sym_5046 n R) (x : aux_sym_3583 n R) : f.mapMatrix A *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) :=
  funext fun i => (f.map_mulVec A x i).symm
theorem aux_sym_9171 {n : ℕ} (f : R →+* S) (i : Fin n) : f ∘ (Pi.single i 1 : aux_sym_3583 n R) = Pi.single i 1 :=
  funext fun k => by by_cases e : k = i <;> simp [e]
theorem top {n : ℕ} (W : Submodule S (aux_sym_3583 n S)) (f : R →+* S) (h : ∀ x, f ∘ x ∈ W) (x : aux_sym_3583 n S) : x ∈ W := by
  rw [pi_eq_sum_univ' x]
  exact sum_mem fun i _ => W.smul_mem _ (aux_sym_9171 f i ▸ h _)
theorem aux_lem_2096 [Algebra ℚ R] : Function.Injective (ad D.L R) := (injective_iff_map_eq_zero (aux_sym_5248 D.L R)).2 fun x e => by
  have u : IsUnit (aux_sym_9261 D.L R) := by
    rw [show aux_sym_9261 D.L R = (algebraMap ℚ R).mapMatrix (aux_sym_9261 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm]
    exact ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 D.mem).isUnit).map _
  obtain ⟨v, aux_sym_6589⟩ := u.exists_left_inv
  rw [← one_mulVec x, ← aux_sym_6589, ← mulVec_mulVec, show aux_sym_9261 D.L R *ᵥ x = 0 from funext fun i => by
    rw [← single_one_dotProduct i (_ *ᵥ x), trace_eq_lem_82, show ad D.L R x = 0 from e, mul_zero, trace_zero]; rfl, mulVec_zero]
variable (D R) in
abbrev AuxNs31 : Subalgebra R (aux_sym_5046 D.n R) := Algebra.adjoin R (Set.range (ad D.L R))
theorem aux_sym_7747 (x : aux_sym_3583 D.n R) : ad D.L R x ∈ AuxNs31 D R := Algebra.subset_adjoin ⟨x, rfl⟩
abbrev aux_sym_3042 (R : Type) [CommRing R] [Algebra ℚ R] {n : ℕ} : aux_sym_5046 n ℚ →ₐ[ℚ] aux_sym_5046 n R := (Algebra.ofId ℚ R).mapMatrix
theorem aux_sym_4224 [Algebra ℚ R] (x : aux_sym_3583 D.n ℚ) : aux_sym_3042 R (ad D.L ℚ x) = ad D.L R (algebraMap ℚ R ∘ x) := aux_eq_lem_10227 (algebraMap ℚ R) x
theorem mem_of_subalgebra_lem_32 [Algebra ℚ R] {T : Set (aux_sym_5046 D.n ℚ)} (B : Subalgebra R (aux_sym_5046 D.n R)) (h : ∀ a ∈ T, aux_sym_3042 R a ∈ B) {a}
    (ha : a ∈ Algebra.adjoin ℚ T) : aux_sym_3042 R a ∈ B := Algebra.adjoin_le (S := (B.restrictScalars ℚ).comap (aux_sym_3042 R)) h ha
structure aux_sym_9224 (p : aux_sym_5046 D.n R) : Prop where
  id : p * p = p
  l : ∀ x, p * ad D.L R x = ad D.L R (p *ᵥ x)
  r : ∀ x, ad D.L R x * p = ad D.L R (p *ᵥ x)
variable {p : aux_sym_5046 D.n R}
theorem aux_sym_9224.map (h : aux_sym_9224 p) (f : R →+* S) : aux_sym_9224 (f.mapMatrix p) := ⟨by rw [← map_mul, h.id],
  top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ aux_sym_5248 D.L S) (aux_sym_5248 D.L S ∘ₗ mulVecLin _)) f fun x => by
    show f.mapMatrix p * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [aux_eq_lem_2050, ← aux_eq_lem_10227, ← aux_eq_lem_10227, ← map_mul, h.l],
  top (LinearMap.eqLocus (LinearMap.mulRight S _ ∘ₗ aux_sym_5248 D.L S) (aux_sym_5248 D.L S ∘ₗ mulVecLin _)) f fun x => by
    show ad D.L S (f ∘ x) * f.mapMatrix p = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [aux_eq_lem_2050, ← aux_eq_lem_10227, ← aux_eq_lem_10227, ← map_mul, h.r]⟩
theorem aux_sym_9224.aux_sym_1126 (h : aux_sym_9224 p) {c} (hc : c ∈ AuxNs31 D R) : p * c = c * p :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute hc (by rintro _ ⟨x, rfl⟩; exact (h.l x).trans (h.r x).symm)
theorem aux_sym_9224.mul (h : aux_sym_9224 p) {c} (hc : c ∈ AuxNs31 D R) (d) : p * (c * d) = p * c * (p * d) := by
  rw [← mul_assoc (p * c), mul_assoc p c p, ← h.aux_sym_1126 hc, ← mul_assoc p p, h.id, mul_assoc]
theorem aux_sym_9224.aux_sym_1028 (h : aux_sym_9224 p) (x y) : p *ᵥ ad D.L R x *ᵥ y = ad D.L R (p *ᵥ x) *ᵥ p *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, h.r, mulVec_mulVec, h.id, h.l]
theorem aux_sym_9224.aux_sym_294 (h : aux_sym_9224 p) (W : Submodule R (aux_sym_5046 D.n R)) (h1 : p ∈ W) (h2 : ∀ x, p * ad D.L R x ∈ W)
    (h3 : ∀ c ∈ AuxNs31 D R, ∀ d ∈ AuxNs31 D R, p * c ∈ W → p * d ∈ W → p * c * (p * d) ∈ W) {c} (hc : c ∈ AuxNs31 D R) : p * c ∈ W := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact h2 x
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact W.smul_mem _ h1
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | mul x y a b hx hy => rw [h.mul a]; exact h3 x a y b hx hy

theorem aux_decl_416 [Algebra ℚ R] (h : aux_sym_9224 p) (ψ : aux_sym_5046 D.n R ≃ₗ[R] aux_sym_5046 D.n R) (h1 : ψ p = p)
    (h2 : ∀ c ∈ AuxNs31 D R, ∀ d ∈ AuxNs31 D R, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d))
    (h3 : ∀ x, ∃ x', ψ (ad D.L R (p *ᵥ x)) = ad D.L R (p *ᵥ x')) :
    ∃ u, N.AuxNs120 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ c ∈ AuxNs31 D R, ψ (p * c) * u = u * (p * c) := by
  choose v aux_sym_6589 using h3
  obtain ⟨m, hm⟩ : ∃ m : aux_sym_5046 D.n R, ∀ i, m *ᵥ Pi.single i 1 = v (Pi.single i 1) :=
    ⟨(of fun i => v (Pi.single i 1))ᵀ, fun i => mulVec_single_one _ i⟩
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ : ∃ w : aux_sym_5046 D.n R, p * w = w ∧ ∀ x, ψ (ad D.L R (p *ᵥ x)) = ad D.L R (w *ᵥ x) :=
    ⟨p * m, by rw [← mul_assoc, h.id], fun x => by
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, sum_eq_of_finset_lem_161, aux_sym_8511, map_sum, map_smul, aux_sym_6589, ← mulVec_mulVec, hm]⟩
  have aux_sym_9490 : w * p = w := mulVec_injective (funext fun x => aux_lem_2096 (by
    rw [← mulVec_mulVec, ← aux_sym_2416, ← aux_sym_2416, mulVec_mulVec, h.id]))
  have aux_sym_4648 : ∀ x, w * ad D.L R x = ad D.L R (w *ᵥ x) * w := fun x => mulVec_injective (funext fun y => aux_lem_2096 (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_5927, ← aux_sym_2416, ← aux_sym_2416, ← aux_sym_2416, h.aux_sym_1028, aux_eq_lem_5927, map_sub, ← h.l, ← h.l,
      h2 _ (aux_sym_7747 x) _ (aux_sym_7747 y), h2 _ (aux_sym_7747 y) _ (aux_sym_7747 x)]))
  have u1 : (w + (1 - p)) * p = w := by rw [add_mul, sub_mul, aux_sym_9490, one_mul, h.id, sub_self, add_zero]
  have aux_sym_8753 : p * (w + (1 - p)) = w := by rw [mul_add, mul_sub, aux_sym_3055, mul_one, h.id, sub_self, add_zero]
  have aux_sym_10939 : (w + (1 - p)) * (1 - p) = 1 - p := by rw [mul_sub, u1, mul_one, add_sub_cancel_left]
  have h_step_39768 : ∀ x, ad D.L R (w *ᵥ x) * (w + (1 - p)) = w * ad D.L R x := fun x => by
    rw [aux_sym_4648, ← aux_sym_3055, ← mulVec_mulVec, ← h.r, aux_sym_3055, mul_assoc, aux_sym_8753, mul_assoc, aux_sym_3055]
  refine ⟨w + (1 - p), ⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun x => ?_), fun x => ?_⟩,
    u1.trans aux_sym_8753.symm, aux_sym_10939, fun c hc => ?_⟩
  · let W := LinearMap.range (aux_sym_5248 D.L R ∘ₗ mulVecLin p)
    have a : W ≤ W.comap ψ.toLinearMap := by rintro _ ⟨x, rfl⟩; exact ⟨_, (aux_sym_6589 x).symm⟩
    have b := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W _ a) fun z => by
      obtain ⟨z, rfl⟩ := W.mkQ_surjective z
      exact ⟨W.mkQ (ψ.symm z), congrArg W.mkQ (ψ.apply_symm_apply z)⟩
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero W).1 ((injective_iff_map_eq_zero _).1 b
      (W.mkQ (ψ.symm (ad D.L R (p *ᵥ x)))) ((Submodule.Quotient.mk_eq_zero W).2 ⟨x, (ψ.apply_symm_apply _).symm⟩))
    have c := aux_lem_2096 ((aux_sym_2416 z).symm.trans (ψ.eq_symm_apply.1 hz))
    exact ⟨p *ᵥ z + (1 - p) *ᵥ x, by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, u1, aux_sym_10939, c, sub_mulVec, one_mulVec, add_sub_cancel]⟩
  · rw [add_mulVec, aux_sym_5935, add_mul (ad _ _ _), h_step_39768, add_mul, sub_mulVec, one_mulVec, aux_sym_6328, ← h.r, ← mul_one_sub, mul_assoc,
      one_sub_mul p (w + _), aux_sym_8753, add_sub_cancel_left, mul_one_sub, one_sub_mul, h.l, h.r]
  · refine h.aux_sym_294 (LinearMap.eqLocus (LinearMap.mulRight R _ ∘ₗ ψ.toLinearMap) (LinearMap.mulLeft R _)) ?_ (fun x => ?_)
      (fun c a d b e f => ?_) hc
    · show ψ p * _ = _ * p
      rw [h1, u1, aux_sym_8753]
    · show ψ _ * _ = _ * (p * _)
      rw [← mul_assoc, u1, h.l, aux_sym_2416, h_step_39768]
    · have e : ψ _ * _ = _ * _ := e
      have f : ψ _ * _ = _ * _ := f
      show ψ _ * _ = _ * _
      rw [h2 c a d b, mul_assoc, f, ← mul_assoc, e, mul_assoc]

theorem gen (el : nhdsNormExpDef) [Algebra ℚ R] {U c S O} (t : D.AuxNs458 U D.y₀) (s : D.aux_sym_179 U D.y₀ = D.X) (hc : c ∈ D.X) (hS : S ∈ 𝓝[D.X] c)
    (hO : O ∈ 𝓝 (1 : aux_sym_5046 D.n ℝ)) (W : Submodule R (aux_sym_3583 D.n R)) (b : ∀ x ∈ W, ∀ y ∈ W, ad D.L R x *ᵥ y ∈ W)
    (h : ∀ α, ∀ y ∈ S, ∀ x, aux_sym_10005 D α y x → aux_sym_4062 α ∈ O → algebraMap ℚ R ∘ x ∈ W) : ∀ x ∈ U, algebraMap ℚ R ∘ x ∈ W :=
  ((el D).2.2.2.2 U t s c hc).2 S hS ((W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ R).compLeft _))
    (fun x hx y hy => by
      have := b _ hx _ hy
      rwa [show ((Algebra.linearMap ℚ R).compLeft _) x = algebraMap ℚ R ∘ x from rfl, ← aux_eq_lem_10227,
        show ((Algebra.linearMap ℚ R).compLeft _) y = algebraMap ℚ R ∘ y from rfl, aux_eq_lem_2050] at this)
    fun y hy cm x hx => (((el D).1 y cm).2.1 x hx O hO).elim fun α a => h α y hy x a.1 a.2

end aux_sym_6671.aux_sym_2962.AuxNs1657
