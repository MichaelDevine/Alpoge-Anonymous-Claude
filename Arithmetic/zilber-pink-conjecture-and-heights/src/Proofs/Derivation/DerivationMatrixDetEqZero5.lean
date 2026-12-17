import Proofs.Derivation.DerivationMatrixDet48

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C.U
open Matrix Finset Complex Filter Topology aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P
open aux_sym_2962 (AuxStruct76)
open aux_sym_2962.Ab (aux_sym_9192 aux_lem_29810)
open AuxNs6498 (aux_decl_38)

theorem eq_zero_of_linear_map_complex_lem_7 {V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (A : Module.End ℂ V) (B : Module.End ℂ W) (f : V →ₗ[ℂ] W) (s : Function.Surjective f) (c : ∀ v, f (A v) = B (f v)) {w : W}
    (h : B w = 0) : ∃ v m, f v = w ∧ (A ^ (m + 1)) v = 0 := by
  obtain ⟨m, ⟨a, b⟩, m0⟩ := ((A.eventually_isCompl_ker_pow_range_pow.and B.eventually_isCompl_ker_pow_range_pow).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 m0
  have p : ∀ k v, f ((A ^ k) v) = (B ^ k) (f v) := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun v => by rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, c]
  obtain ⟨v, rfl⟩ := s w
  obtain ⟨v₀, h0, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (a.sup_eq_top.ge (Submodule.mem_top (x := v)))
  have : (B ^ (m + 1)) (f (v₀ + (A ^ (m + 1)) x)) = 0 := by rw [pow_succ B, Module.End.mul_apply, h, map_zero]
  rw [map_add, map_add, ← p, LinearMap.mem_ker.1 h0, map_zero, zero_add] at this
  exact ⟨v₀, m, by rw [map_add, Submodule.disjoint_def.1 b.disjoint _ this ⟨_, (p _ x).symm⟩, add_zero], h0⟩
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n : ℕ} {c : aux_sym_7961.AuxNs165 μ n} {y : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M}
local notation "w243174" => algebraMap ℂ (aux_sym_601.M μ)
theorem aux_decl_208 (hy : y ∈ D.X) {S : Set μ.M} (h : ∀ a ∈ S, aux_sym_9184 μ y a 0 ∧ ∀ z, μ.ξ z a ∈ S) {a} (m : a ∈ S) : a = 0 := by
  have aux_sym_5420 := fun {x} (p : x ∈ D.X) {a} (o : a ∈ μ.O x) => (aux_sym_9192 K.toAuxStruct68 p).1 ((μ.hom x p).2.2.2 a o).2.2.2.1
  have k : ∀ w (j : ℕ), ∀ x ∈ D.X, a ∈ μ.O x → aux_sym_9184 μ x ((μ.ξ (K.B *ᵥ w))^[j] a)
      (iteratedFDeriv ℂ j (fun v => μ.val (K.pt v) a) (K.cd x) fun _ => w) := fun w j => by
    induction j with
    | zero => exact fun x p o => ⟨o, by simp [(K.bij.2 x p).2.1]⟩
    | succ j ih =>
      intro x p o
      rw [Function.iterate_succ_apply', iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply
        (AnalyticOnNhd.iteratedFDeriv (s := {K.cd x}) (fun _ e => e ▸ aux_sym_5420 p o) j _ rfl).differentiableAt]
      refine ⟨mem_of_complex_lem_68 p (ih x p o).1 _, (((μ.hom x p).2.2.2 _ (ih x p o).1).2.2.2.2.2 w).symm.trans (congrArg (fun L : _ →L[ℂ] ℂ => L w)
        (EventuallyEq.fderiv_eq ((((aux_lem_29810 K.toAuxStruct68 p).1 ((μ.hom x p).2.2.2 a o).2.2.1).and
          (K.op.1.eventually_mem (K.bij.2 x p).1)).mono fun v q => ?_)))⟩
      have := (ih _ (K.bij.1 v q.2).1 q.1).2
      rwa [(K.bij.1 v q.2).2] at this
  obtain ⟨p, r, b⟩ := aux_sym_5420 hy (h a m).1.1
  refine ((μ.hom y hy).2.2.2 a (h a m).1.1).2.2.2.2.1 ((aux_lem_29810 K.toAuxStruct68 hy).2 ?_)
  filter_upwards [Metric.eball_mem_nhds _ b.r_pos] with v q
  have := b.hasSum_iteratedFDeriv (y := v - K.cd y) (by simpa [edist_eq_enorm_sub] using q)
  have it : ∀ j : ℕ, (μ.ξ (K.B *ᵥ (v - K.cd y)))^[j] a ∈ S := fun j => by
    induction j with
    | zero => exact m
    | succ j ih => rw [Function.iterate_succ_apply']; exact (h _ ih).2 _
  simp only [fun j => (k (v - K.cd y) j y hy (h a m).1.1).2.symm.trans (h _ (it j)).1.2, smul_zero, add_sub_cancel] at this
  exact this.unique hasSum_zero
theorem eq_of_submodule_complex_lem (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (hy : y ∈ D.X) (W : Submodule ℂ (aux_sym_3583 D.n ℂ)) (aux_sym_7403 : ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W)
    (p : ∀ x, D.pm y *ᵥ x ∈ W) (k : ∀ x, aux_sym_2312 D x → x ∈ W) : W = ⊤ := by
  by_contra ne
  obtain ⟨f, aux_sym_1305, le⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 ne)
  obtain ⟨z, hz⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (aux_sym_10665.P.aux_sym_5271 (D := D))) fun i => f (Pi.single i 1)
  have e : ∀ x, z ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ x = f x := fun x => by
    rw [dotProduct_mulVec, show _ ᵥ* _ = _ from hz, f.pi_apply_eq_sum_univ]
    exact sum_congr rfl fun i _ => (mul_comm _ _).trans (congrArg (x i * f ·) (funext fun j => by simp [Pi.single_apply, eq_comm]))
  have w : aux_sym_2312 D (star z) := aux_lem_3757 ch aux_sym_1524 aux_sym_4680 hy fun Z _ => by
    rw [← star_star Z, ← eq_of_complex_lem_596, ← eq_of_complex_lem_1003, star_eq_zero]
    refine eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ fun u => ?_)
    rw [← dotProduct_mulVec, ← toBilin'_apply']
    refine (aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231 y _ u).symm.trans ((toBilin'_apply' _ _ _).trans ?_)
    have a := aux_sym_7403 (star Z) _ (p u)
    simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, add_dotProduct, smul_dotProduct, aux_eq_lem_8861, e,
      show f _ = 0 from le (p u), show f _ = 0 from le a, show f _ = 0 from le (aux_sym_7403 (star Z) _ a), neg_zero, smul_zero, add_zero]
  have := eq_zero_of_complex_lem_130 w (by rw [star_star, e]; exact le (k _ w))
  exact aux_sym_1305 (LinearMap.ext fun x => by rw [← e, star_eq_zero.1 this]; exact zero_dotProduct _)
section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : Fin n → Matrix σ σ μ.M} {A : Matrix σ σ μ.M} {l : Fin n → σ → μ.M}
variable (c Γ) in
def aux_sym_5 (i : Fin n) : (σ → μ.M) →ₗ[ℂ] σ → μ.M := (c.δ i).toLinearMap.compLeft σ + (Γ i).vecMulLinear.restrictScalars ℂ
omit [DecidableEq σ] in
theorem aux_eq_lem_13941 (i s) : aux_sym_5 c Γ i s = c.δ i ∘ s + s ᵥ* Γ i := rfl
omit [DecidableEq σ] in
theorem aux_eq_lem_10757 (i) (f : μ.M) (s) : aux_sym_5 c Γ i (f • s) = c.δ i f • s + f • aux_sym_5 c Γ i s := funext fun k => by
  simp [aux_eq_lem_13941, smul_vecMul]; ring
theorem aux_lem_3436 (p : μ.AuxNs1905 α π) (f : aux_sym_4062 α *ᵥ y = y) (hy : y ∈ D.X) {a} (h : a ∈ μ.O y) : aux_sym_9184 μ y (π a) (μ.val y a) :=
  have := ((p a).2 y hy).1.2 (f.symm ▸ h); ⟨this, (((p a).2 y hy).2 this).trans (congrArg (μ.val · a) f)⟩
theorem aux_sym_216 (r : c.aux_sym_8954 y) (p : μ.AuxNs1905 α π) (f : aux_sym_4062 α *ᵥ y = y) (o : ∀ i j, l i j ∈ μ.O y ∧ ∀ k, Γ i j k ∈ μ.O y) {A₀} (h_step_37086 : AuxNs3395 μ y A A₀)
    (fl : ∀ i, A.map (c.δ i) + A * Γ i = (∑ j, c.δ i (π (c.t j)) • (Γ j).map π) * A)
    (aux_sym_7980 : ∀ b, (π ∘ l b) ᵥ* A = ∑ i, c.δ i (π (c.t b)) • l i) {V : ValuationSubring ℂ} {e : ℂ} (e0 : e ≠ 0) (e1 : V.valuation e < 1)
    {x : Fin n → aux_sym_3583 D.n ℂ} {z : Fin n → ℂ} (aux_sym_1143 : ∀ a, V.valuation (z a) = V.valuation e ∧ aux_decl_38 α *ᵥ x a = z a • x a)
    (d : (of fun b a => μ.val y (μ.ξ (x a) (c.t b))).det ≠ 0) {u : σ → ℂ} {z₀ : ℂ} {m : ℕ} (v : V.valuation z₀ = V.valuation e)
    (g : (A₀ - z₀ • 1) ^ m *ᵥ u = 0) (u0 : ∀ b, (μ.val y ∘ l b) ⬝ᵥ u = 0) : ∃ S : Submodule (μ.O y) (σ → μ.M),
      (∀ b, l b ∈ S) ∧ ∀ s ∈ S, (∀ i, aux_sym_5 c Γ i s ∈ S) ∧ aux_sym_9184 μ y (s ⬝ᵥ (aux_sym_2996 ∘ u)) 0 := by
  have hy := r.1
  have h_step_29963 := fun b a => mem_of_complex_lem_68 hy (r.2 b).1 (x a)
  obtain ⟨du, h_step_15509⟩ := AuxNs3395.aux_decl_130 hy (S := of fun b a => μ.ξ (x a) (c.t b)) (fun b a => ⟨h_step_29963 b a, rfl⟩) d
  have aux_sym_8907 := mul_nonsing_inv _ du
  have aux_sym_10074 := nonsing_inv_mul _ du
  generalize (of fun b a => μ.ξ (x a) (c.t b))⁻¹ = G at h_step_15509 aux_sym_8907 aux_sym_10074
  let aux_sym_8270 : Fin n → (σ → μ.M) →ₗ[ℂ] σ → μ.M := fun a => ∑ i, μ.ξ (x a) (c.t i) • aux_sym_5 c Γ i
  let Q : (σ → μ.M) →ₗ[ℂ] σ → μ.M := A.vecMulLinear.restrictScalars ℂ ∘ₗ π.toLinearMap.compLeft σ
  have hQ : ∀ s, Q s = (π ∘ s) ᵥ* A := fun _ => rfl
  have Qs : ∀ (f : μ.M) s, Q (f • s) = π f • Q s := fun f s => by
    rw [hQ, hQ, ← smul_vecMul]; exact congrArg (· ᵥ* A) (funext fun k => map_mul π _ _)
  have h_step_7930 : ∀ a f, ∑ i, μ.ξ (x a) (c.t i) * c.δ i (π f) = z a • π (μ.ξ (x a) f) := fun a f => by
    rw [← c.ch, (p f).1, (aux_sym_1143 a).2, map_smul, Derivation.smul_apply, map_smul]
  have cm : ∀ a s, aux_sym_8270 a (Q s) = z a • Q (aux_sym_8270 a s) := fun a s => by
    have : ∀ i, aux_sym_5 c Γ i (Q s) = (c.δ i ∘ π ∘ s) ᵥ* A + ∑ j, c.δ i (π (c.t j)) • Q (s ᵥ* Γ j) := fun i => by
      rw [aux_eq_lem_13941, hQ, show c.δ i ∘ ((π ∘ s) ᵥ* A) = (c.δ i ∘ π ∘ s) ᵥ* A + (π ∘ s) ᵥ* A.map (c.δ i) from funext fun k => by
        simp [vecMul, dotProduct, ← sum_add_distrib, add_comm, mul_comm], vecMul_vecMul, add_assoc, ← vecMul_add, fl, ← vecMul_vecMul,
        vecMul_sum, sum_vecMul]
      exact congrArg _ (sum_congr rfl fun j _ => by
        rw [vecMul_smul, smul_vecMul, hQ]; exact congrArg (_ • · ᵥ* A) (funext fun k => (π.toRingHom.map_vecMul _ _ k).symm))
    simp only [aux_sym_8270, LinearMap.sum_apply, LinearMap.smul_apply, this, aux_eq_lem_13941 (s := s), smul_add, sum_add_distrib, map_add, smul_sum, smul_smul]
    congr 1
    · simp only [← smul_vecMul, ← sum_vecMul, hQ]
      rw [← algebraMap_smul μ.M]
      exact congrArg (· ᵥ* A) (funext fun k => by simp [h_step_7930, c.ch (x a) (s k), Algebra.smul_def])
    · rw [sum_comm]
      simp only [← sum_smul, h_step_7930, map_sum, Qs, smul_sum, smul_assoc]
  let s : List (Fin n) × Fin n → σ → μ.M := fun w => w.1.foldr (aux_sym_8270 · ·) (∑ b, G w.2 b • l b)
  have eg : ∀ w a, (∀ k, s (w, a) k ∈ μ.O y) ∧ (w.map z).prod • Q (s (w, a)) = z a • s (w, a) := fun w a => by
    induction w with
    | nil =>
      refine ⟨fun k => (congrArg (· ∈ _) (Finset.sum_apply k univ fun b => G a b • l b)).mpr <| sum_mem fun b _ => mul_mem (h_step_15509 a b).1 (o b k).1, ?_⟩
      have : G.map π * (of fun b i => c.δ i (π (c.t b))) = diagonal (aux_sym_2996 ∘ z) * G := by
        rw [← mul_one (of _), ← aux_sym_8907, ← mul_assoc (of _), show (of fun b i => c.δ i (π (c.t b))) * (of fun b a => μ.ξ (x a) (c.t b)) =
          (of fun b a => μ.ξ (x a) (c.t b)).map π * diagonal (aux_sym_2996 ∘ z) from Matrix.ext fun b a => by
            simpa [mul_apply (M := of _), mul_comm, Algebra.smul_def] using h_step_7930 a (c.t b), ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, aux_sym_10074]
        simp
      simp only [s, List.foldr_nil, List.map_nil, List.prod_nil, one_smul, map_sum, Qs, fun b => (hQ (l b)).trans (aux_sym_7980 b), smul_sum, smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by
        rw [← sum_smul, ← smul_assoc, Algebra.smul_def (z a)]; exact congrArg (· • l i) ((congrFun₂ this a i).trans (diagonal_mul _ _ _ _))
    | cons j w ih =>
      refine ⟨fun k => ?_, by rw [List.map_cons, List.prod_cons, mul_comm, mul_smul]; erw [← cm, ← map_smul, ih.2, map_smul]; rfl⟩
      show aux_sym_8270 j (s (w, a)) k ∈ _
      simp only [aux_sym_8270, LinearMap.sum_apply, Finset.sum_apply]
      exact sum_mem fun i _ => mul_mem (h_step_29963 i j) (add_mem ((r.2 i).2 _ (ih.1 k)) (sum_mem (t := univ) fun q _ => mul_mem (ih.1 q) ((o i q).2 k)))
  have aux_sym_3044 : ∀ {S : Submodule (μ.O y) (σ → μ.M)} {f : Fin n → μ.M} {t : Fin n → σ → μ.M}, (∀ a, f a ∈ μ.O y) → (∀ a, t a ∈ S) →
      ∑ a, f a • t a ∈ S := fun h h' => sum_mem fun a _ => Submodule.smul_mem _ ⟨_, h a⟩ (h' a)
  refine ⟨.span _ (Set.range s), fun b => ?_, fun t h => ?_⟩
  · convert aux_sym_3044 (h_step_29963 b) fun a => Submodule.subset_span (Set.mem_range_self (f := s) ([], a))
    simp only [s, List.foldr_nil, smul_sum, smul_smul]
    rw [sum_comm]
    simp [← sum_smul, fun i => (show ∑ a, μ.ξ (x a) (c.t b) * G a i = _ from congrFun₂ aux_sym_8907 b i), one_apply]
  induction h using Submodule.span_induction with
  | zero => exact ⟨fun i => (map_zero (aux_sym_5 c Γ i)).symm ▸ zero_mem _, (zero_dotProduct (aux_sym_2996 ∘ u)).symm ▸ aux_sym_9184.aux_sym_256 hy⟩
  | add _ _ _ _ a b => exact ⟨fun i => (map_add (aux_sym_5 c Γ i) _ _).symm ▸ add_mem (a.1 i) (b.1 i), by simpa using a.2.add hy b.2⟩
  | smul f t m a => exact ⟨fun i => (aux_eq_lem_10757 i f.1 t).symm ▸ add_mem (Submodule.smul_mem _ ⟨_, (r.2 i).2 _ f.2⟩ m)
      (Submodule.smul_mem _ f (a.1 i)), (smul_dotProduct f.1 t _).symm ▸ mul_zero (μ.val y f) ▸ aux_sym_9184.mul hy ⟨f.2, rfl⟩ a.2⟩
  | mem t m =>
    obtain ⟨⟨w, a⟩, rfl⟩ := m
    refine ⟨fun i => ?_, ?_⟩
    · convert aux_sym_3044 (fun j => (h_step_15509 j i).1) fun j => Submodule.subset_span (Set.mem_range_self (f := s) (j :: w, a))
      show _ = ∑ j, G j i • aux_sym_8270 j (s (w, a))
      simp only [aux_sym_8270, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum, smul_smul]
      rw [sum_comm]
      simp [← sum_smul, fun q => (show ∑ a, G a i * μ.ξ (x a) (c.t q) = _ from
        (sum_congr rfl fun _ _ => mul_comm _ _).trans (congrFun₂ aux_sym_8907 q i)), one_apply]
    rcases w with _ | ⟨j, w⟩
    · simpa [s, sum_dotProduct] using aux_sym_9184.sum_lem_43 hy fun b => ⟨(h_step_15509 a b).1,
        u0 b ▸ aux_sym_9184.aux_decl_262 hy (fun k => ⟨(o b k).1, rfl⟩) fun k => aux_sym_9184.const hy (u k)⟩
    obtain ⟨aux_sym_9003, q⟩ := eg (j :: w) a
    have κ : ∀ w : List (Fin n), V.valuation (w.map z).prod = V.valuation e ^ w.length := fun w => by
      induction w with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, (aux_sym_1143 i).1, List.length_cons, pow_succ']
    have h_step_29649 := (κ (j :: w)).trans_lt (pow_lt_one₀ zero_le' e1 w.length.succ_ne_zero)
    generalize ((j :: w).map z).prod = aux_sym_6518 at q h_step_29649
    have q' : aux_sym_6518 • (μ.val y ∘ s (j :: w, a)) ᵥ* (A₀ - z₀ • 1) = (z a - aux_sym_6518 * z₀) • (μ.val y ∘ s (j :: w, a)) := by
      rw [vecMul_sub, vecMul_smul, vecMul_one, smul_sub, sub_smul, smul_smul]
      exact congrArg (· - _) (funext fun k => ((aux_sym_9184.aux_decl_262 hy (fun i => aux_lem_3436 p f hy (aux_sym_9003 i)) fun i => h_step_37086 i k).smul hy aux_sym_6518).2.symm.trans
        ((congrArg _ (congrFun q k)).trans (aux_sym_9184.smul hy _ ⟨aux_sym_9003 k, rfl⟩).2))
    refine (?_ : (μ.val y ∘ s (j :: w, a)) ⬝ᵥ u = 0) ▸ aux_sym_9184.aux_decl_262 hy (fun k => ⟨aux_sym_9003 k, rfl⟩) fun k => aux_sym_9184.const hy (u k)
    generalize μ.val y ∘ s (j :: w, a) = ρ at q'
    have aux_sym_9569 : ∀ m : ℕ, aux_sym_6518 ^ m • ρ ᵥ* (A₀ - z₀ • 1) ^ m = (z a - aux_sym_6518 * z₀) ^ m • ρ := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ' aux_sym_6518, pow_succ, mul_smul, ← vecMul_vecMul, ← smul_vecMul (aux_sym_6518 ^ m), ih, smul_vecMul, smul_comm, q', smul_smul, pow_succ]
    have := congrArg (· ⬝ᵥ u) (aux_sym_9569 m)
    simp only [smul_dotProduct, ← dotProduct_mulVec, g, dotProduct_zero, smul_zero] at this
    refine (smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.2 fun h => h_step_29649.ne ?_))
    exact mul_right_cancel₀ ((map_ne_zero V.valuation).2 e0) (by rw [one_mul, ← v, ← map_mul, ← h, (aux_sym_1143 a).1, v])
end
def aux_sym_4831 (a : μ.M) : Prop := ∀ γ ∈ D.aux_sym_5807 3, ∀ π, μ.AuxNs1905 (aux_sym_5088 γ) π → π a = a
theorem eq_of_submodule_linear_map_lem_3 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (lv : F.aux_sym_3085) (aux_sym_7230 : auxDef_1437) (aux_sym_5987 : ∀ W : Submodule ℂ (aux_sym_3583 D.n ℂ), (∀ x, aux_sym_2312 D x → x ∈ W) →
      (∀ γ ∈ D.aux_sym_5807 3, ∀ x ∈ W, aux_decl_38 (aux_sym_5088 γ) *ᵥ x ∈ W) → ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W) {N : ℕ} {P : aux_sym_6279 μ.M N n} {e Z : aux_sym_5046 N μ.M}
    {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (is : D.AuxNs199 D α) (f : aux_sym_4062 α *ᵥ y = y) {V : ValuationSubring ℂ} {ε : ℂ}
    (e0 : ε ≠ 0) (e1 : V.valuation ε < 1)
    (le : LinearMap.range (D.pm y).mulVecLin ≤ ⨆ l, ⨆ _ : V.valuation l = V.valuation ε, Module.End.eigenspace (aux_decl_38 α).mulVecLin l)
    (p : μ.AuxNs1905 α π) (r : c.aux_sym_8954 y) (h1 : ∀ i, P.t i = c.t i ∧ aux_sym_4831 (c.t i) ∧ ∀ a, P.d i a = c.δ i a)
    (h2 : ∀ i j, (P.l i j ∈ μ.O y ∧ aux_sym_4831 (P.l i j)) ∧ ∀ k, P.Γ i j k ∈ μ.O y ∧ aux_sym_4831 (P.Γ i j k) ∧ e j k ∈ μ.O y ∧ Z j k ∈ μ.O y ∧ aux_sym_4831 (Z j k))
    (h3 : Z * (of fun i => P.aux_sym_3864 (w i) (b i)) = 1) (rk : (P.l.map (μ.val y)).rank = n)
    (fl : ∀ i, e.map (P.d i) + e * P.Γ i = P.aux_sym_281 π.toRingHom (P.d i) * e) (aux_sym_7980 : P.l.map π * e = (of fun b i => P.d i (π (P.t b))) * P.l)
    (u a) : c.row u a = (P.aux_sym_3864 u a ᵥ* Z) ᵥ* of fun i => c.row (w i) (b i) := by
  have hy := r.1
  have aux_sym_692 := (aux_lem_1693 is).1
  have h_step_21741 : ∀ i, ⇑(P.d i) = c.δ i := fun i => funext (h1 i).2.2
  simp only [aux_sym_6279.aux_sym_281, h_step_21741, fun i => (h1 i).1] at fl aux_sym_7980
  let R₀ := of fun b => μ.val y ∘ c.row [] b
  let E := {x | ∃ z, V.valuation z = V.valuation ε ∧ aux_decl_38 α *ᵥ x = z • x}
  have sp : ∀ W : Submodule ℂ _, E ⊆ W → ∀ x, D.pm y *ᵥ x ∈ W := fun W h x =>
    (le.trans (iSup₂_le fun z v x m => h ⟨z, v, Module.End.mem_eigenspace_iff.1 m⟩)) ⟨x, rfl⟩
  have top : Submodule.span ℂ (R₀.mulVecLin '' E) = ⊤ := top_unique fun v _ => by
    rw [← Submodule.map_span, ← one_mulVec v, ← aux_sym_1139 r, ← mulVec_mulVec]
    generalize (K.B * of fun p a => μ.val y (c.δ a (μ.v p))) *ᵥ v = x
    refine ⟨_, sp _ Submodule.subset_span x, sub_eq_zero.1 ((mulVec_sub R₀ _ x).symm.trans (funext fun b =>
      (((aux_sym_7230 D K μ n c).2 y r).1 _).1.2 ?_ [] b le_rfl))⟩
    rw [mulVec_sub, aux_sym_2902.Ab.aux_eq_lem_4174 hy, sub_self]
  have := Submodule.exists_fun_fin_finrank_span_eq ℂ (R₀.mulVecLin '' E)
  rw [show Module.finrank ℂ (Submodule.span ℂ (R₀.mulVecLin '' E)) = n by rw [top]; simp] at this
  obtain ⟨g, g1, -, g2⟩ := this
  choose x hx using g1
  choose z hz using fun a => (hx a).1
  have dt : (of fun b a => μ.val y (μ.ξ (x a) (c.t b))).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (by
    convert g2 using 1; ext a b; exact (of_complex_list_lem r [] b (x a)).2.trans (congrFun (hx a).2 b)))).ne_zero
  have aux_sym_7167 : ∀ b, (π ∘ c.row [] b) ᵥ* (aux_decl_38 α).map (algebraMap ℂ μ.M) = ∑ i, c.δ i (π (c.t b)) • c.row [] i := fun b =>
    (alg_hom_complex_eq_of_det_lem c aux_sym_692 p [] b).symm.trans (funext fun k => (c.ch _ _).trans (by simp [aux_sym_7961.AuxNs165.row, pull, mul_comm]))
  have h_step_46119 : AuxNs3395 μ y (of fun b i => c.δ i (π (c.t b))) _ := fun b i => ⟨(r.2 i).2 _ (aux_lem_3436 p f hy (r.2 b).1).1, rfl⟩
  have ev : ∀ {κ : Type} [Fintype κ] {L : Matrix (Fin n) κ μ.M} {A : Matrix κ κ μ.M} {A₀}, (∀ i j, L i j ∈ μ.O y) → AuxNs3395 μ y A A₀ →
      L.map π * A = (of fun b i => c.δ i (π (c.t b))) * L →
      L.map (μ.val y) * A₀ = (of fun b i => μ.val y (c.δ i (π (c.t b)))) * L.map (μ.val y) := fun o h_step_37086 q => Matrix.ext fun i j =>
    (AuxNs3395.mul hy (fun i j => aux_lem_3436 p f hy (o i j)) h_step_37086 i j).2.symm.trans ((congrArg (μ.val y) (congrFun₂ q i j)).trans
      (AuxNs3395.mul hy h_step_46119 (fun i j => ⟨o i j, rfl⟩) i j).2)
  have aux_sym_8995 : AuxNs3395 μ y e (e.map (μ.val y)) := fun j k => ⟨((h2 a j).2 k).2.2.1, rfl⟩
  have v1 := ev (L := of (c.row [])) (aux_sym_7001 r []) (AuxNs3395.const hy (aux_decl_38 α)) (Matrix.ext fun b k => (congrFun (aux_sym_7167 b) k).trans (Finset.sum_apply _ _ _))
  have v2 := ev (fun i j => (h2 i j).1.1) aux_sym_8995 aux_sym_7980
  obtain ⟨X, hX⟩ := matrix_eq_lem_2 rk
  have h_step_27279 : ∀ u a k, P.aux_sym_3864 u a k ∈ μ.O y ∧ aux_sym_4831 (P.aux_sym_3864 u a k) := fun u a => by
    induction u with
    | nil => exact fun k => (h2 a k).1
    | cons i u ih =>
      refine fun k => ⟨add_mem ((congrArg (· ∈ _) ((h1 i).2.2 _)).mpr ((r.2 i).2 _ (ih k).1)) (sum_mem (t := univ) fun q _ => mul_mem (ih q).1 ((h2 i q).2 k).1), fun γ m π p =>
        (map_add π _ _).trans (congrArg₂ _ ?_ ((map_sum π _ univ).trans (sum_congr rfl fun q _ => (map_mul π _ _).trans
          (congrArg₂ _ ((ih q).2 γ m π p) (((h2 i q).2 k).2.1 γ m π p)))))⟩
      have aux_sym_10248 := (aux_lem_1693 ((lv D 3).2 γ (((lv D 3).1 γ).1 m).1)).1
      have := sum_eq_lem_272 c (pull c aux_sym_10248 p) i (P.aux_sym_3864 u a k)
      simp only [fun j => (congrArg ((pull c aux_sym_10248 p).δ i) ((h1 j).2.1 γ m π p)).symm.trans ((pull c aux_sym_10248 p).dt i j), ite_mul, one_mul, zero_mul,
        sum_ite_eq, mem_univ, if_true] at this
      rw [h_step_21741]
      exact (eq_of_derivation_complex_lem_20 _ _).symm.trans ((congrArg _ ((ih k).2 γ m π p)).trans this)
  have aux_sym_2814 : ∀ k, (P.aux_sym_3864 u a ᵥ* Z) k ∈ μ.O y ∧ aux_sym_4831 ((P.aux_sym_3864 u a ᵥ* Z) k) := fun k =>
    ⟨sum_mem (t := univ) fun q _ => mul_mem (h_step_27279 u a q).1 ((h2 a q).2 k).2.2.2.1, fun γ m π p => (map_sum π _ univ).trans (sum_congr rfl fun q _ =>
      (map_mul π _ _).trans (congrArg₂ _ ((h_step_27279 u a q).2 γ m π p) (((h2 a q).2 k).2.2.2.2 γ m π p)))⟩
  have aux_sym_5621 : (P.aux_sym_3864 u a ᵥ* Z) ᵥ* (of fun i => P.aux_sym_3864 (w i) (b i)) = P.aux_sym_3864 u a := by rw [vecMul_vecMul, h3, vecMul_one]
  generalize P.aux_sym_3864 u a ᵥ* Z = η at aux_sym_2814 aux_sym_5621 ⊢
  let ρ := c.row u a - ∑ i, η i • c.row (w i) (b i)
  let W : Submodule ℂ (aux_sym_3583 D.n ℂ) := LinearMap.ker ((dotProductBilin μ.M μ.M ρ).restrictScalars ℂ ∘ₗ (Algebra.linearMap ℂ μ.M).compLeft _)
  have aux_sym_5687 : ∀ x, x ∈ W ↔ ρ ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0 := fun _ => Iff.rfl
  have aux_sym_5653 : ∀ x, aux_sym_2312 D x → x ∈ W := fun x k => by simp [aux_sym_5687, ρ, sum_dotProduct, (aux_sym_7230 D K μ n c).1 x k]
  have := eq_of_submodule_complex_lem ch aux_sym_1524 hy W (aux_sym_5987 W aux_sym_5653 fun γ m x q => ?_) (sp W fun x₀ ⟨z₀, v, q⟩ => ?_) aux_sym_5653
  · refine funext fun k => sub_eq_zero.1 ?_
    simpa [ρ, dotProduct, Pi.single_apply, apply_ite (algebraMap ℂ μ.M), vecMul] using (aux_sym_5687 _).1 (this.ge (Submodule.mem_top (x := Pi.single k 1)))
  · have aux_sym_6690 := (lv D 3).2 γ (((lv D 3).1 γ).1 m).1
    obtain ⟨π, p⟩ := μ.pull _ (aux_sym_5026 aux_sym_6690)
    rw [aux_eq_lem_15646] at p
    have fx := eq_of_det_alg_hom_lem (aux_lem_1693 aux_sym_6690).1 p fun b => (h1 b).2.1 γ m π p
    have : (π ∘ ρ) ᵥ* (aux_decl_38 (aux_sym_5088 γ)).map (algebraMap ℂ μ.M) = ρ := by
      rw [show π ∘ ρ = π ∘ c.row u a - ∑ i, η i • (π ∘ c.row (w i) (b i)) from funext fun k => by
        simp [ρ, fun i => (aux_sym_2814 i).2 γ m π p], sub_vecMul, sum_vecMul]
      simp only [smul_vecMul, fx, ρ]
    rw [aux_sym_5687, ← this, ← dotProduct_mulVec] at q
    refine (map_eq_zero π).1 (Eq.trans ?_ q)
    simp [dotProduct, mulVec]
  obtain ⟨x', m, a1, a2⟩ := eq_zero_of_linear_map_complex_lem_7 (toLin' (e.map (μ.val y) - z₀ • 1)) (toLin' ((of fun b i => μ.val y (c.δ i (π (c.t b)))) - z₀ • 1))
    (toLin' (P.l.map (μ.val y))) (fun v => ⟨X *ᵥ v, by simp [hX]⟩) (fun v => by simp [mulVec_sub, mulVec_smul, v2])
    (w := -(R₀ *ᵥ x₀)) (by
      rw [map_neg, neg_eq_zero, toLin'_apply, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_smul, ← q, mulVec_mulVec, mulVec_mulVec]
      exact sub_eq_zero.2 (congrArg (· *ᵥ x₀) v1.symm))
  have co := fun (A : aux_sym_5046 D.n ℂ) o h_step_37086 fl aux_sym_7980 => aux_sym_216 (Γ := fun i => fromBlocks 0 0 0 (P.Γ i)) (A := fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e)
    (l := fun b => Sum.elim (c.row [] b) (P.l b)) r p f o (A₀ := fromBlocks A 0 0 (e.map (μ.val y))) h_step_37086 fl aux_sym_7980 e0 e1 hz dt
    (u := Sum.elim x₀ x') (m := m + 1) v
  generalize aux_decl_38 α = A at aux_sym_7167 q
  have c1 : ∀ i, (fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e).map (c.δ i) + fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e * fromBlocks 0 0 0 (P.Γ i) =
      (∑ j, c.δ i (π (c.t j)) • (fromBlocks 0 0 0 (P.Γ j)).map π) * fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e := fun i => by
    ext (j | j) (k | k)
    iterate 3 simp [mul_apply, Matrix.sum_apply]
    simpa [mul_apply, Matrix.sum_apply] using congrFun₂ (fl i) j k
  have c2 : ∀ b, (π ∘ Sum.elim (c.row [] b) (P.l b)) ᵥ* fromBlocks (A.map (algebraMap ℂ μ.M)) 0 0 e =
      ∑ i, c.δ i (π (c.t b)) • Sum.elim (c.row [] i) (P.l i) := fun b => by
    ext (k | k)
    · simpa [vecMul, dotProduct] using congrFun (aux_sym_7167 b) k
    · simpa [vecMul, dotProduct, mul_apply] using congrFun₂ aux_sym_7980 b k
  have aux_sym_10146 : (fromBlocks A 0 0 (e.map (μ.val y)) - z₀ • 1) ^ (m + 1) *ᵥ Sum.elim x₀ x' = 0 := by
    rw [← toLin'_pow, toLin'_apply] at a2
    rw [show fromBlocks A 0 0 (e.map (μ.val y)) - z₀ • 1 = fromBlocks (A - z₀ • 1) 0 0 (e.map (μ.val y) - z₀ • 1) by
      ext (j | j) (k | k) <;> simp [one_apply], fromBlocks_diagonal_pow, fromBlocks_mulVec, pow_succ (A - _), ← mulVec_mulVec]
    simp [a2, sub_mulVec, smul_mulVec, q]
  obtain ⟨S, s1, s2⟩ := co A (fun i j => ⟨by cases j; exacts [aux_sym_7001 r _ _ _, (h2 _ _).1.1], fun k => by
      cases j <;> cases k; exacts [zero_mem _, zero_mem _, zero_mem _, ((h2 _ _).2 _).1]⟩)
    (fun j k => by cases j <;> cases k; exacts [aux_sym_9184.const hy _, aux_sym_9184.aux_sym_256 hy, aux_sym_9184.aux_sym_256 hy, aux_sym_8995 _ _]) c1 c2 aux_sym_10146 fun b => by
      rw [Sum.comp_elim, sumElim_dotProduct_sumElim]; exact add_eq_zero_iff_neg_eq.2 (congrFun a1 b).symm
  have aux_sym_8643 : ∀ i (s : aux_sym_3583 D.n μ.M) (t : aux_sym_3583 N μ.M), aux_sym_5 c (fun i => fromBlocks 0 0 0 (P.Γ i)) i (Sum.elim s t) =
      Sum.elim (c.δ i ∘ s) (c.δ i ∘ t + t ᵥ* P.Γ i) := fun i s t => by ext (k | k) <;> simp [aux_eq_lem_13941, vecMul_fromBlocks]
  have h_step_29777 : ∀ u a, Sum.elim (c.row u a) (P.aux_sym_3864 u a) ∈ S := fun u a => by
    induction u with
    | nil => exact s1 a
    | cons i u ih => have := (s2 _ ih).1 i; rw [aux_sym_8643] at this; nth_rewrite 2 [← h_step_21741] at this; exact this
  refine aux_decl_208 hy (S := {g | ∃ s, Sum.elim s (0 : aux_sym_3583 N μ.M) ∈ S ∧ g = s ⬝ᵥ (algebraMap ℂ μ.M ∘ x₀)}) ?_ ⟨ρ, ?_, rfl⟩
  · rintro _ ⟨s, m, rfl⟩
    refine ⟨by simpa [Sum.comp_elim, sumElim_dotProduct_sumElim] using (s2 _ m).2, fun z => ⟨μ.ξ z ∘ s, ?_, by simp [dotProduct, mul_comm]⟩⟩
    convert S.sum_mem (t := univ) fun i _ => S.smul_mem ⟨_, mem_of_complex_lem_68 hy (r.2 i).1 z⟩ ((s2 _ m).1 i)
    ext (k | k) <;> simp [aux_sym_8643, Subalgebra.smul_def, ← c.ch]
  · convert S.sub_mem (h_step_29777 u a) (S.sum_mem (t := univ) fun i _ => S.smul_mem ⟨_, (aux_sym_2814 i).1⟩ (h_step_29777 (w i) (b i)))
    ext (k | k)
    · simp [ρ, Subalgebra.smul_def]
    · simpa [Subalgebra.smul_def, vecMul, dotProduct, eq_sub_iff_add_eq] using congrFun aux_sym_5621 k

end aux_sym_4729.C.U
