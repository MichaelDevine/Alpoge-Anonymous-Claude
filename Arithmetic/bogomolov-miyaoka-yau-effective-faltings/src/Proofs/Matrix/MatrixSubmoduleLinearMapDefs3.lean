import Proofs.Matrix.MatrixDetLinearMapNeZero2
import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs2

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g c : ℕ}

structure AuxNs5517 (Ω : Matrix (Fin g) (Fin g) ℂ) (e : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114
    (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, matrixComplexDef_131 Ω (e a) = N *ᵥ matrixComplexDef_131 Ω a
  adjoint : ∀ a b, auxDef_850 (e a) b = auxDef_850 a (e b)
  idempotent : ∀ a, e (e a) = e a

structure AuxNs5788 (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ)
    (T : auxDef_5114 (Fin c) →ₗ[ℝ] auxDef_5114 (Fin g)) :
    Prop where
  aux_sym_5808 : AuxNs628 Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, matrixComplexDef_131 Ω (T a) = A *ᵥ matrixComplexDef_131 Ω' a
  form : ∀ a b, auxDef_850 (T a) (T b) = auxDef_850 a b
  integral : ∀ a l, T a = aux_sym_1429 l → ∃ l', a = aux_sym_1429 l'

def auxDef_3356 (g : ℕ) : AddSubgroup (auxDef_5114 (Fin g)) :=
  (AddMonoidHom.mk' aux_sym_1429 aux_eq_lem_5877).range

def auxDef_7210 (Λ : AddSubgroup (auxDef_5114 (Fin g))) : AddSubgroup (auxDef_5114 (Fin g)) where
  carrier := {b | AuxNs1177 Λ b}
  add_mem' := AuxNs1177.add
  zero_mem' _ _ := ⟨0, by simp [auxDef_850]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [aux_eq_lem_11572, e, Int.cast_neg]⟩

def matrixComplexDef_189 : Prop :=
  ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (auxDef_5114 (Fin g)))
  (S : Set (auxDef_5114 (Fin g) → ℂ)), AuxNs628 Ω → Even N → N ≠ 0 →
    (∀ F ∈ S, AuxNs6166 N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, AuxNs5517 Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (auxDef_1742 g N ^ 2).factorial • (x - e x) = (N : ℝ) • aux_sym_1429 l

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Filter Topology

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)} {T : auxDef_5114 (Fin c) →ₗ[ℝ] auxDef_5114
    (Fin g)} {Λ : AddSubgroup (auxDef_5114 (Fin g))}

theorem aux_sym_8435.eq_zero_of_complex_lem_6 {k : ℝ} {F : auxDef_5114 (Fin g) → ℂ} (hF : AuxNs4011 Ω k F)
    {v w : auxDef_5114 (Fin g)}
    (hw : matrixComplexDef_131 Ω w = Complex.I • matrixComplexDef_131 Ω v) (zero : ∀ t : ℝ, F (t • v) = 0) (t : ℝ) :
      F (t • w) = 0 := by
  obtain ⟨f, hf, h⟩ := hF
  have aux_sym_5420 : AnalyticOnNhd ℂ (fun z : ℂ => f (z • matrixComplexDef_131 Ω v)) Set.univ := fun z _ =>
    (hf.comp (differentiable_id.smul_const _)).analyticAt z
  have real : ∀ s : ℝ, f ((s : ℂ) • matrixComplexDef_131 Ω v) = 0 := fun s => by
    have := zero s
    rw [h, complex_eq_lem_556] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  have lim : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (f := fun s : ℝ => (s : ℂ))
      fun s hs => by simpa using hs
  have all := aux_sym_5420.eq_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    (lim.frequently (Frequently.of_forall real))
  rw [h, complex_eq_lem_556, hw, smul_smul, congrFun all (t * Complex.I), mul_zero]

private theorem complex_eq_lem_253 (a : auxDef_5114 (Fin g)) (i : Fin g) :
    (matrixComplexDef_131 Ω a i).re = (Ω.map Complex.re *ᵥ a.1 + a.2) i := by
  simp [matrixComplexDef_131, complexDef_592, mulVec, dotProduct]

private theorem complex_eq_lem_145 (a : auxDef_5114 (Fin g)) (i : Fin g) :
    (matrixComplexDef_131 Ω a i).im = (Ω.map Complex.im *ᵥ a.1) i := by
  simp [matrixComplexDef_131, complexDef_592, mulVec, dotProduct]

private theorem complex_eq_lem_625 {a b : auxDef_5114 (Fin g)}
    (h : matrixComplexDef_131 Ω b = Complex.I • matrixComplexDef_131 Ω a) :
    Ω.map Complex.re *ᵥ b.1 + b.2 = -(Ω.map Complex.im *ᵥ a.1) ∧
      Ω.map Complex.im *ᵥ b.1 = Ω.map Complex.re *ᵥ a.1 + a.2 :=
  ⟨funext fun i => by rw [← complex_eq_lem_253, h, Pi.neg_apply, ← complex_eq_lem_145]; simp,
    funext fun i => by rw [← complex_eq_lem_145, h, ← complex_eq_lem_253]; simp⟩

private theorem complex_eq_lem_273 (h : AuxNs628 Ω) {a b x y : auxDef_5114
    (Fin g)} (hb : matrixComplexDef_131 Ω b = Complex.I • matrixComplexDef_131 Ω a)
    (hy : matrixComplexDef_131 Ω y = Complex.I • matrixComplexDef_131 Ω x) :
    auxDef_850 b x = b.1 ⬝ᵥ Ω.map Complex.im *ᵥ y.1 + x.1 ⬝ᵥ Ω.map Complex.im *ᵥ a.1 := by
  have s : (Ω.map Complex.re *ᵥ b.1) ⬝ᵥ x.1 = b.1 ⬝ᵥ Ω.map Complex.re *ᵥ x.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq]
  rw [auxDef_850, (complex_eq_lem_625 hy).2, eq_sub_of_add_eq' (complex_eq_lem_625 hb).1,
    sub_dotProduct, neg_dotProduct, s,
    dotProduct_add, dotProduct_comm x.1]
  ring

private theorem eq_of_complex_lem_1027 (h : AuxNs628 Ω) {a b x y : auxDef_5114
    (Fin g)} (hb : matrixComplexDef_131 Ω b = Complex.I • matrixComplexDef_131 Ω a)
    (hy : matrixComplexDef_131 Ω y = Complex.I • matrixComplexDef_131 Ω x) :
      auxDef_850 b x = auxDef_850 y a := by
  have s : ∀ u v : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ v = v ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq, dotProduct_comm]
  rw [complex_eq_lem_273 h hb hy, complex_eq_lem_273 h hy hb, s b.1,
    s x.1]

private theorem eq_zero_of_complex_lem_38 (h : AuxNs628 Ω) {a b : auxDef_5114 (Fin g)}
    (hb : matrixComplexDef_131 Ω b = Complex.I • matrixComplexDef_131 Ω a)
    (zero : auxDef_850 b a = 0) : a = 0 := by
  have nonneg : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u => h.2.posSemidef.dotProduct_mulVec_nonneg u
  have eq : ∀ u : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ u ≤ 0 → u = 0 := fun u hu =>
    by_contra fun aux_sym_8036 => (h.2.dotProduct_mulVec_pos aux_sym_8036).not_ge hu
  rw [complex_eq_lem_273 h hb hb] at zero
  have h₁ := eq a.1 (by linarith [nonneg b.1])
  have h₂ := eq b.1 (by linarith [nonneg a.1])
  have h₃ := (complex_eq_lem_625 hb).2
  rw [h₁, h₂, mulVec_zero, mulVec_zero, zero_add] at h₃
  exact Prod.ext h₁ h₃.symm

private def linearMapDef_103 (g : ℕ) : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g)) :=
  LinearMap.mk₂ ℝ auxDef_850 aux_eq_lem_14358 aux_eq_lem_9340
    aux_eq_lem_13444 aux_eq_lem_6360

private theorem aux_eq_lem_7356 (a b : auxDef_5114 (Fin g)) : linearMapDef_103 g a b = auxDef_850 a b := rfl

theorem iff_of_submodule_complex_lem_2 (h : AuxNs628 Ω) (W : Submodule ℝ (auxDef_5114 (Fin g)))
    (hW : ∀ v ∈ W, ∀ w, matrixComplexDef_131 Ω w = Complex.I • matrixComplexDef_131 Ω v → w ∈ W) :
      ∃ e, AuxNs5517 Ω e ∧ ∀ x, e x = x ↔ x ∈ W := by
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  have aux_sym_5952 : ∀ a, matrixComplexDef_131 Ω (P.symm (Complex.I • P a)) = Complex.I • matrixComplexDef_131 Ω a :=
    fun a => by
    rw [← hP, P.apply_symm_apply]
  have refl : (linearMapDef_103 g).IsRefl := fun a b hab => by
    rw [aux_eq_lem_7356] at hab ⊢
    rw [aux_eq_lem_3594, hab, neg_zero]
  have hc : IsCompl W ((linearMapDef_103 g).orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx =>
        Subtype.ext (eq_zero_of_complex_lem_38 h (aux_sym_5952 x) (hx ⟨_, hW x x.2 _ (aux_sym_5952 x)⟩)))
  have aux_sym_940 :
    ∀ y ∈ (linearMapDef_103 g).orthogonal W, P.symm (Complex.I • P y) ∈ (linearMapDef_103 g).orthogonal W :=
    fun y hy w hw => by
      rw [aux_eq_lem_7356, aux_eq_lem_3594, eq_of_complex_lem_1027 h (aux_sym_5952 y) (aux_sym_5952 w),
        neg_eq_zero]
      exact hy _ (hW w hw _ (aux_sym_5952 w))
  obtain ⟨e, left, right⟩ : ∃ e : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g), (∀ x ∈ W, e x = x) ∧
      ∀ x ∈ (linearMapDef_103 g).orthogonal W, e x = 0 :=
    ⟨W.projection _ hc, fun x => Submodule.projection_apply_of_mem_left hc,
      fun x => Submodule.projection_apply_of_mem_right hc⟩
  have split : ∀ x, ∃ u ∈ W, ∃ v ∈ (linearMapDef_103 g).orthogonal W, u + v = x := fun x =>
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
  have mem : ∀ x, e x ∈ W := fun x => by
    obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := split x
    rwa [map_add, left u hu, right v aux_sym_6589, add_zero]
  have comm : ∀ z, P (e (P.symm (Complex.I • z))) = Complex.I • P (e (P.symm z)) := fun z => by
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := split x
    rw [P.symm_apply_apply, map_add, smul_add, map_add, map_add, map_add e, left u hu, right v aux_sym_6589,
      left _ (hW u hu _ (aux_sym_5952 u)), right _ (aux_sym_940 v aux_sym_6589), add_zero, add_zero, P.apply_symm_apply]
  let L : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ :=
    { toFun := fun z => P (e (P.symm z))
      map_add' := fun _ _ => by simp
      map_smul' := fun c z => by
        have parts : ∀ z : Fin g → ℂ, c • z = c.re • z + c.im • Complex.I • z := fun z => by
          conv_lhs => rw [← c.re_add_im, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [RingHom.id_apply, parts, parts, ← comm]
        simp }
  refine ⟨e, ⟨⟨LinearMap.toMatrix' L, fun a => ?_⟩, fun a b => ?_, fun a => left _ (mem a)⟩,
    fun x => ⟨fun hx => hx ▸ mem x, left x⟩⟩
  · rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [L]
  · obtain ⟨u, hu, v, aux_sym_6589, rfl⟩ := split a
    obtain ⟨u', hu', v', hv', rfl⟩ := split b
    rw [map_add, map_add, left u hu, right v aux_sym_6589, left u' hu', right v' hv', add_zero, add_zero,
      aux_eq_lem_14358,
      aux_eq_lem_13444, aux_eq_lem_3594 u' v,
        show auxDef_850 u v' = 0 from hv' u hu, show auxDef_850 u' v = 0 from aux_sym_6589 u' hu',
      neg_zero]

theorem AuxNs5517.aux_lem_479 (h : AuxNs5517 Ω e) : AuxNs5517 Ω (LinearMap.id - e) := by
  obtain ⟨A, hA⟩ := h.linear
  refine ⟨⟨1 - A, fun a => ?_⟩, fun a b => ?_, fun a => by simp [h.idempotent]⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_add_neg, aux_eq_lem_8354, aux_eq_lem_2546, hA,
      sub_mulVec,
      one_mulVec, sub_eq_add_neg]
  · have := h.adjoint a b
    rw [← aux_eq_lem_7356, ← aux_eq_lem_7356] at this ⊢
    simp [this]

private theorem aux_eq_lem_14755 (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_1429 (l - l') = aux_sym_1429 l - aux_sym_1429 l' := by
  ext <;> simp [aux_sym_1429]

private theorem ne_zero_of_nhds_lem (w : auxDef_5114 (Fin g)) {U : Set (auxDef_5114 (Fin g))}
    (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ l, n • w - aux_sym_1429 l ∈ U := by
  let F : ℕ → (Fin g → ℤ) × (Fin g → ℤ) := fun n => (fun i => ⌊(n • w).1 i⌋, fun i => ⌊(n • w).2 i⌋)
  have aux_sym_2926 : ∀ n, n • w - aux_sym_1429 (F n) ∈ Metric.closedBall (0 : auxDef_5114 (Fin g)) 1 :=
    fun n => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le,
      fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le⟩
  obtain ⟨x, -, φ, hφ, lim⟩ := (isCompact_closedBall (0 : auxDef_5114 (Fin g)) 1).tendsto_subseq aux_sym_2926
  have := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  rw [sub_self] at this
  obtain ⟨k, hk⟩ := (this.eventually_mem hU).exists
  have lt : φ k < φ (k + 1) := hφ k.lt_succ_self
  refine ⟨φ (k + 1) - φ k, Nat.sub_ne_zero_of_lt lt, F (φ (k + 1)) - F (φ k), ?_⟩
  convert hk using 1
  rw [aux_eq_lem_14755, sub_nsmul _ lt.le]
  simp only [Function.comp_apply]
  abel

theorem AuxNs5517.aux_lem_21336 (h : AuxNs5517 Ω e)
    (discrete : ∀ K, IsCompact K →
      {y ∈ K | ∃ l, y = aux_sym_1429 l - e (aux_sym_1429 l)}.Finite) :
    ∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (aux_sym_1429 l) = aux_sym_1429 l' := by
  classical
  obtain ⟨U, hU, fixed⟩ : ∃ U ∈ 𝓝 (0 : auxDef_5114 (Fin g)), ∀ w, e w = w → ∀ l,
    w - aux_sym_1429 l ∈ U → e (aux_sym_1429 l) = aux_sym_1429 l := by
    have fin := (discrete _ (isCompact_closedBall (0 : auxDef_5114 (Fin g)) 1)).subset
      (Set.sdiff_subset (t := {0}))
    have cont : Continuous fun x => e x - x := e.continuous_of_finiteDimensional.sub continuous_id
    refine ⟨_, cont.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero, sub_zero] using inter_mem (Metric.closedBall_mem_nhds
        (0 : auxDef_5114 (Fin g)) one_pos)
        (fin.isClosed.isOpen_compl.mem_nhds fun k => k.2 rfl)), fun w hw l hl => ?_⟩
    rw [Set.mem_preimage, map_sub, hw, sub_sub_sub_cancel_left] at hl
    by_contra aux_sym_8036
    exact hl.2 ⟨⟨hl.1, l, rfl⟩, fun k => aux_sym_8036 (sub_eq_zero.1 k).symm⟩
  have span : ∀ y, e y ∈ Submodule.span ℝ {x | e x = x ∧ ∃ l, x = aux_sym_1429 l} := fun y => by
    refine (Submodule.closed_of_finiteDimensional _).closure_subset
      (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn, l, hl, hl'⟩ :=
      ne_zero_of_nhds_lem (e y) (inter_mem hU (Metric.ball_mem_nhds 0 hε))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨(n : ℝ)⁻¹ • aux_sym_1429 l, Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fixed _ (by rw [map_nsmul, h.idempotent]) l hl, l, rfl⟩), ?_⟩
    rw [mem_ball_zero_iff] at hl'
    rw [dist_eq_norm, ← inv_smul_smul₀ (zero_lt_one.trans_le hn').ne' (e y), ← smul_sub, norm_smul,
      Nat.cast_smul_eq_nsmul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using inv_le_one_of_one_le₀ hn')).trans_lt hl'
  obtain ⟨b, hb, hs, li⟩ := exists_linearIndependent ℝ {x | e x = x ∧ ∃ l, x = aux_sym_1429 l}
  have small : ∀ᶠ x in 𝓝 (0 : auxDef_5114 (Fin g)), ∀ w ∈ b, |linearMapDef_103 g w x| < 1 :=
    (eventually_all_finite li.setFinite).2 fun w _ =>
      (linearMapDef_103 g w).continuous_of_finiteDimensional.abs.continuousAt.eventually_lt
        continuousAt_const (by simp)
  have aux_sym_805 : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (aux_sym_1429 l) = aux_sym_1429 l' := fun l => by
    obtain ⟨n, hn, l', hl, hl'⟩ := ne_zero_of_nhds_lem (e (aux_sym_1429 l)) (inter_mem hU small)
    refine ⟨n, hn, l', sub_eq_zero.1 ?_⟩
    have fix : e (n • e (aux_sym_1429 l)) = n • e (aux_sym_1429 l) := by
      rw [map_nsmul, h.idempotent]
    have fix' : e (n • e (aux_sym_1429 l) - aux_sym_1429 l') = n • e
      (aux_sym_1429 l) - aux_sym_1429 l' := by rw [map_sub, fix, fixed _ fix l' hl]
    have zero : ∀ w ∈ Submodule.span ℝ b,
      linearMapDef_103 g w (n • e (aux_sym_1429 l) - aux_sym_1429 l') = 0 := fun w hw => by
      refine Submodule.span_le
        (p := LinearMap.ker ((linearMapDef_103 g).flip (n • e (aux_sym_1429 l) - aux_sym_1429 l'))).2
        (fun w hw => ?_) hw
      obtain ⟨hw₁, k, rfl⟩ := hb hw
      have lt := hl' _ hw
      change linearMapDef_103 g (aux_sym_1429 k) (n • e (aux_sym_1429 l) - aux_sym_1429 l') = 0
      rw [map_sub, map_nsmul, aux_eq_lem_7356, aux_eq_lem_7356, ← h.adjoint, hw₁,
        aux_eq_lem_11825, aux_eq_lem_11825,
        nsmul_eq_mul] at lt ⊢
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast lt)
    generalize n • e (aux_sym_1429 l) - aux_sym_1429 l' = x at fix' zero
    have key := zero _ (hs ▸ span (x.2, -x.1))
    rw [aux_eq_lem_7356, h.adjoint, fix', auxDef_850, neg_dotProduct, sub_neg_eq_add] at key
    have p : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ u := fun u => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
      (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
  choose n hn m hm using aux_sym_805
  obtain ⟨s, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ s, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (s : Set _))
    using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by
      rw [hk, mul_nsmul, hm, aux_eq_lem_14980, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [aux_eq_zero_lem_1519]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [aux_eq_lem_5877, aux_eq_lem_5877, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [aux_eq_lem_14980, aux_eq_lem_14980, map_smul, smul_comm, hk]⟩

end AuxNs4304

end
